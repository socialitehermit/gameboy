import * as THREE from 'three';
import { GLTFLoader } from 'three/addons/loaders/GLTFLoader.js';
import { OrbitControls } from 'three/addons/controls/OrbitControls.js';
import { RoomEnvironment } from 'three/addons/environments/RoomEnvironment.js';

export const COLORWAYS = [
  { id: 'cloud', name: 'Cloud (DMG)', hex: '#D4D2C9' },
  { id: 'midnight', name: 'Midnight', hex: '#22252A' },
  { id: 'volt', name: 'Volt', hex: '#E4BF24' },
  { id: 'inferno', name: 'Inferno', hex: '#C4372B' },
  { id: 'wave', name: 'Wave', hex: '#2A8B8C' },
  { id: 'bubblegum', name: 'Bubblegum', hex: '#D46A94' },
];

const CLOUD_ID = 'cloud';
const PBT_DARK = '#22252B';
const PBT_MAROON = '#8E2044';

const NODE = {
  shell: 'CaseShell',
  dpad: 'ButtonDpad',
  a: 'ButtonA',
  b: 'ButtonB',
  start: 'ButtonStart',
  select: 'ButtonSelect',
  glass: 'ScreenGlass',
  lcd: 'ScreenLCD',
};

const REQUIRED_NODES = Object.values(NODE);
const CLICKABLE_ROOTS = [NODE.dpad, NODE.a, NODE.b, NODE.start, NODE.select];
const NODE_TO_BUTTON = {
  [NODE.a]: 'a',
  [NODE.b]: 'b',
  [NODE.start]: 'start',
  [NODE.select]: 'select',
};
const BUTTON_NAMES = new Set(['up', 'down', 'left', 'right', 'a', 'b', 'start', 'select']);

const HERO_CAMERA = new THREE.Vector3(0.18, 0.05, 3.38);
const HERO_TARGET = new THREE.Vector3(0, -0.06, 0);
const CAMERA_FOV = 40;
const MIN_DISTANCE = 2.0;
const MAX_DISTANCE = 4.5;
const MIN_POLAR = 0.25;
const MAX_POLAR = Math.PI - 0.35;
const BUTTON_TRAVEL = 0.022;
const DPAD_TILT = 0.17;
const DPAD_TRAVEL = 0.008;

const AXIS_X = new THREE.Vector3(1, 0, 0);
const AXIS_Y = new THREE.Vector3(0, 1, 0);
const AXIS_NEG_Z = new THREE.Vector3(0, 0, -1);

const PBT_PRESS_TINT = 0.7;
const DPAD_PRESS_TINT = 0.82;

function registerBaseColors(map, materials, color) {
  for (const mat of materials) map.set(mat, new THREE.Color(color));
}

function modelUrl() {
  return new URL('./assets/modretro.glb', import.meta.url).href;
}

function standardParams(color, roughness, metalness, envMapIntensity) {
  return { color, roughness, metalness, envMapIntensity };
}

// Re-tune every mesh under a named node. Source PBR materials are updated in place so any
// normal/AO maps from the GLB survive; non-standard materials are replaced.
function tuneNodeMaterials(node, params) {
  const result = [];
  node.traverse((obj) => {
    if (!obj.isMesh || !obj.material) return;
    const wasArray = Array.isArray(obj.material);
    const source = wasArray ? obj.material : [obj.material];
    const tuned = source.map((mat) => {
      if (mat && mat.isMeshStandardMaterial) {
        mat.color.set(params.color);
        mat.roughness = params.roughness;
        mat.metalness = params.metalness;
        if (params.envMapIntensity !== undefined) mat.envMapIntensity = params.envMapIntensity;
        mat.needsUpdate = true;
        return mat;
      }
      const next = new THREE.MeshStandardMaterial({
        color: params.color,
        roughness: params.roughness,
        metalness: params.metalness,
        envMapIntensity: params.envMapIntensity ?? 1,
      });
      if (mat) {
        if (mat.map) next.map = mat.map;
        if (mat.normalMap) next.normalMap = mat.normalMap;
        if (mat.normalScale) next.normalScale.copy(mat.normalScale);
        if (mat.side !== undefined) next.side = mat.side;
        if (mat.transparent) {
          next.transparent = mat.transparent;
          next.opacity = mat.opacity;
        }
      }
      return next;
    });
    obj.material = wasArray ? tuned : tuned[0];
    result.push(...tuned);
  });
  return result;
}

// Bounding-box center expressed in the node's own local space.
function localBoundingBoxCenter(node) {
  node.updateWorldMatrix(true, true);
  const inverseWorld = new THREE.Matrix4().copy(node.matrixWorld).invert();
  const relative = new THREE.Matrix4();
  const box = new THREE.Box3();
  node.traverse((child) => {
    if (!child.isMesh || !child.geometry) return;
    if (!child.geometry.boundingBox) child.geometry.computeBoundingBox();
    const local = child.geometry.boundingBox;
    if (!local) return;
    relative.multiplyMatrices(inverseWorld, child.matrixWorld);
    box.union(local.clone().applyMatrix4(relative));
  });
  return box.isEmpty() ? new THREE.Vector3() : box.getCenter(new THREE.Vector3());
}

function disposeObjectTree(root) {
  const geometries = new Set();
  const materials = new Set();
  const textures = new Set();
  root.traverse((obj) => {
    if (obj.geometry) geometries.add(obj.geometry);
    if (!obj.material) return;
    const list = Array.isArray(obj.material) ? obj.material : [obj.material];
    for (const mat of list) {
      if (mat) materials.add(mat);
    }
  });
  for (const mat of materials) {
    for (const key of Object.keys(mat)) {
      const value = mat[key];
      if (value && value.isTexture) textures.add(value);
    }
    if (typeof mat.dispose === 'function') mat.dispose();
  }
  for (const tex of textures) tex.dispose();
  for (const geo of geometries) geo.dispose();
}

export async function createModRetroViewer(containerEl, lcdCanvas, callbacks = {}) {
  if (!containerEl) throw new Error('createModRetroViewer requires a container element');
  if (!lcdCanvas) throw new Error('createModRetroViewer requires an LCD canvas');
  const cb = callbacks || {};

  let renderer;
  try {
    renderer = new THREE.WebGLRenderer({ antialias: true, alpha: true, powerPreference: 'high-performance' });
  } catch (err) {
    throw new Error(`WebGL unavailable: ${err && err.message ? err.message : err}`);
  }

  let cleanedUp = false;
  let modelRoot = null;
  let resizeObserver = null;
  let activePointer = null;
  let currentColorway = COLORWAYS[0].id;
  let signing = false;
  let scene = null;
  let camera = null;
  let controls = null;
  let pmrem = null;
  let envTarget = null;
  let canvasTexture = null;
  let signingLight = null;
  let nodes = {};
  let caseMats = [];
  let aMats = [];
  let bMats = [];
  let dpadMats = [];
  let startMats = [];
  let selectMats = [];
  const baseColors = new Map();
  const rigs = new Map();
  const pressed = new Set();
  let onPointerDown = null;
  let onPointerMove = null;
  let onPointerLeave = null;
  let onLostPointerCapture = null;
  let onPointerRelease = null;

  const domEl = renderer.domElement;
  domEl.style.display = 'block';
  domEl.style.width = '100%';
  domEl.style.height = '100%';
  domEl.style.touchAction = 'none';
  domEl.style.cursor = 'grab';
  domEl.setAttribute('aria-label', '3D ModRetro Chromatic. Drag to orbit, scroll to zoom, click the buttons.');
  containerEl.appendChild(domEl);

  function cleanup() {
    if (cleanedUp) return;
    cleanedUp = true;
    activePointer = null;
    if (renderer) renderer.setAnimationLoop(null);
    if (resizeObserver) resizeObserver.disconnect();
    if (onPointerDown) domEl.removeEventListener('pointerdown', onPointerDown, true);
    if (onPointerMove) domEl.removeEventListener('pointermove', onPointerMove);
    if (onPointerLeave) domEl.removeEventListener('pointerleave', onPointerLeave);
    if (onLostPointerCapture) domEl.removeEventListener('lostpointercapture', onLostPointerCapture);
    if (onPointerRelease) {
      window.removeEventListener('pointerup', onPointerRelease, true);
      window.removeEventListener('pointercancel', onPointerRelease, true);
    }
    if (controls) controls.dispose();
    if (modelRoot) {
      if (scene) scene.remove(modelRoot);
      disposeObjectTree(modelRoot);
      modelRoot = null;
    }
    if (canvasTexture) canvasTexture.dispose();
    if (envTarget) envTarget.dispose();
    if (pmrem) pmrem.dispose();
    if (renderer) {
      renderer.dispose();
      try {
        renderer.forceContextLoss();
      } catch {
        // context already gone
      }
    }
    if (domEl.parentNode) domEl.parentNode.removeChild(domEl);
  }

  try {
    renderer.setPixelRatio(Math.min(window.devicePixelRatio || 1, 2));
    renderer.setClearColor(0x000000, 0);
    renderer.outputColorSpace = THREE.SRGBColorSpace;
    renderer.toneMapping = THREE.ACESFilmicToneMapping;
    renderer.toneMappingExposure = 1.0;

    scene = new THREE.Scene();
    camera = new THREE.PerspectiveCamera(CAMERA_FOV, 420 / 540, 0.1, 40);
    camera.position.copy(HERO_CAMERA);
    camera.lookAt(HERO_TARGET);

    pmrem = new THREE.PMREMGenerator(renderer);
    const room = new RoomEnvironment();
    envTarget = pmrem.fromScene(room, 0.04);
    scene.environment = envTarget.texture;
    scene.environmentIntensity = 0.55;
    if (typeof room.dispose === 'function') room.dispose();
    pmrem.dispose();
    pmrem = null;

    const keyLight = new THREE.DirectionalLight(0xfff6ea, 1.1);
    keyLight.position.set(2.2, 2.8, 3.4);
    scene.add(keyLight);

    const fillLight = new THREE.DirectionalLight(0xdce7ff, 0.3);
    fillLight.position.set(-2.8, 0.6, 2.4);
    scene.add(fillLight);

    const rimLight = new THREE.DirectionalLight(0xffffff, 0.9);
    rimLight.position.set(-1.4, 2.4, -2.8);
    scene.add(rimLight);

    signingLight = new THREE.PointLight(0xffb347, 0, 3.6, 2);
    signingLight.position.set(0.55, 0.85, 0.55);
    scene.add(signingLight);

    canvasTexture = new THREE.CanvasTexture(lcdCanvas);
    canvasTexture.flipY = true;
    canvasTexture.magFilter = THREE.NearestFilter;
    canvasTexture.minFilter = THREE.NearestFilter;
    canvasTexture.generateMipmaps = false;
    canvasTexture.colorSpace = THREE.SRGBColorSpace;
    canvasTexture.needsUpdate = true;

    controls = new OrbitControls(camera, domEl);
    controls.enableDamping = true;
    controls.dampingFactor = 0.08;
    controls.enablePan = false;
    controls.minDistance = MIN_DISTANCE;
    controls.maxDistance = MAX_DISTANCE;
    controls.minPolarAngle = MIN_POLAR;
    controls.maxPolarAngle = MAX_POLAR;
    controls.rotateSpeed = 0.85;
    controls.zoomSpeed = 0.8;
    controls.target.copy(HERO_TARGET);
    controls.update();

    const loader = new GLTFLoader();
    const gltf = await loader.loadAsync(modelUrl());
    if (cleanedUp) throw new Error('Viewer was destroyed while loading');

    modelRoot = gltf.scene;
    scene.add(modelRoot);
    modelRoot.updateMatrixWorld(true);

    const requiredSet = new Set(REQUIRED_NODES);
    nodes = {};
    modelRoot.traverse((obj) => {
      if (obj.name && requiredSet.has(obj.name) && !nodes[obj.name]) nodes[obj.name] = obj;
    });
    const missing = REQUIRED_NODES.filter((name) => !nodes[name]);
    if (missing.length) {
      throw new Error(`modretro.glb is missing required nodes: ${missing.join(', ')}`);
    }

    // Isolate materials shared across different semantic nodes before re-tuning them.
    const semanticNodes = [
      NODE.shell, NODE.glass, NODE.dpad, NODE.a, NODE.b, NODE.start, NODE.select, NODE.lcd,
    ].map((name) => [name, nodes[name]]);
    const owners = new Map();
    for (const [key, node] of semanticNodes) {
      node.traverse((obj) => {
        if (!obj.isMesh || !obj.material) return;
        const list = Array.isArray(obj.material) ? obj.material : [obj.material];
        for (const mat of list) {
          if (!mat) continue;
          if (!owners.has(mat)) owners.set(mat, new Set());
          owners.get(mat).add(key);
        }
      });
    }
    for (const [, node] of semanticNodes) {
      node.traverse((obj) => {
        if (!obj.isMesh || !obj.material) return;
        const detach = (mat) => {
          if (!mat) return mat;
          const shared = owners.get(mat);
          if (shared && shared.size > 1) {
            const copy = mat.clone();
            owners.set(copy, new Set([...shared]));
            return copy;
          }
          return mat;
        };
        obj.material = Array.isArray(obj.material) ? obj.material.map(detach) : detach(obj.material);
      });
    }

    const cloud = COLORWAYS[0];
    caseMats = tuneNodeMaterials(nodes[NODE.shell], standardParams(cloud.hex, 0.42, 0.38, 1.0));
    tuneNodeMaterials(nodes[NODE.glass], standardParams('#14161A', 0.18, 0.1, 1.0));
    dpadMats = tuneNodeMaterials(nodes[NODE.dpad], standardParams(PBT_DARK, 0.58, 0.08, 0.8));
    startMats = tuneNodeMaterials(nodes[NODE.start], standardParams(PBT_DARK, 0.58, 0.08, 0.8));
    selectMats = tuneNodeMaterials(nodes[NODE.select], standardParams(PBT_DARK, 0.58, 0.08, 0.8));
    aMats = tuneNodeMaterials(nodes[NODE.a], standardParams(PBT_MAROON, 0.58, 0.08, 0.8));
    bMats = tuneNodeMaterials(nodes[NODE.b], standardParams(PBT_MAROON, 0.58, 0.08, 0.8));

    registerBaseColors(baseColors, caseMats, cloud.hex);
    registerBaseColors(baseColors, dpadMats, PBT_DARK);
    registerBaseColors(baseColors, startMats, PBT_DARK);
    registerBaseColors(baseColors, selectMats, PBT_DARK);
    registerBaseColors(baseColors, aMats, PBT_MAROON);
    registerBaseColors(baseColors, bMats, PBT_MAROON);

    // ScreenLCD is unlit and untonemapped so the 4-shade LCD stays pixel-exact.
    const lcdMaterial = new THREE.MeshBasicMaterial({ map: canvasTexture, toneMapped: false });
    nodes[NODE.lcd].traverse((obj) => {
      if (!obj.isMesh) return;
      const old = Array.isArray(obj.material) ? obj.material : [obj.material];
      for (const mat of old) {
        if (mat) mat.dispose();
      }
      obj.material = lcdMaterial;
    });

    // Press rigs: remember rest pose and the parent-local direction that moves a button into the shell.
    modelRoot.updateMatrixWorld(true);
    for (const name of [NODE.a, NODE.b, NODE.start, NODE.select, NODE.dpad]) {
      const node = nodes[name];
      const parentQuat = new THREE.Quaternion();
      if (node.parent) node.parent.getWorldQuaternion(parentQuat);
      const rig = {
        node,
        basePos: node.position.clone(),
        baseQuat: node.quaternion.clone(),
        pressDir: AXIS_NEG_Z.clone().applyQuaternion(parentQuat),
        parentQuat,
        parentQuatInv: parentQuat.clone().invert(),
        centerWorld: null,
      };
      if (name === NODE.dpad) {
        rig.centerWorld = localBoundingBoxCenter(node).applyMatrix4(node.matrixWorld);
      }
      rigs.set(name, rig);
    }

    function tintMaterials(materials, active, factor) {
      for (const mat of materials) {
        const base = baseColors.get(mat);
        if (!base) continue;
        mat.color.copy(base);
        if (active) mat.color.multiplyScalar(factor);
      }
    }

    function refreshPressVisual() {
      for (const nodeName of [NODE.a, NODE.b, NODE.start, NODE.select]) {
        const rig = rigs.get(nodeName);
        if (!rig) continue;
        rig.node.position.copy(rig.basePos);
        if (pressed.has(NODE_TO_BUTTON[nodeName])) {
          rig.node.position.addScaledVector(rig.pressDir, BUTTON_TRAVEL);
        }
      }
      const dpadRig = rigs.get(NODE.dpad);
      if (dpadRig) {
        const up = pressed.has('up') ? 1 : 0;
        const down = pressed.has('down') ? 1 : 0;
        const left = pressed.has('left') ? 1 : 0;
        const right = pressed.has('right') ? 1 : 0;
        const any = up + down + left + right > 0;
        const rx = (down - up) * DPAD_TILT;
        const ry = (right - left) * DPAD_TILT;
        const deltaWorld = new THREE.Quaternion()
          .setFromAxisAngle(AXIS_X, rx)
          .multiply(new THREE.Quaternion().setFromAxisAngle(AXIS_Y, ry));
        // Express the world-axis tilt in the parent's frame: L' = (P^-1 * D * P) * L
        const deltaLocal = deltaWorld
          .premultiply(dpadRig.parentQuatInv)
          .multiply(dpadRig.parentQuat);
        dpadRig.node.quaternion.copy(deltaLocal).multiply(dpadRig.baseQuat);
        dpadRig.node.position.copy(dpadRig.basePos);
        if (any) dpadRig.node.position.addScaledVector(dpadRig.pressDir, DPAD_TRAVEL);
      }
      // A shallow front-on tilt/offset is subtle at the hero angle, so pressed keys also darken briefly.
      tintMaterials(aMats, pressed.has('a'), PBT_PRESS_TINT);
      tintMaterials(bMats, pressed.has('b'), PBT_PRESS_TINT);
      tintMaterials(startMats, pressed.has('start'), PBT_PRESS_TINT);
      tintMaterials(selectMats, pressed.has('select'), PBT_PRESS_TINT);
      tintMaterials(dpadMats, pressed.has('up') || pressed.has('down') || pressed.has('left') || pressed.has('right'), DPAD_PRESS_TINT);
      modelRoot.updateMatrixWorld(true);
    }

    function pressVisual(name, down) {
      const key = String(name || '').toLowerCase();
      if (!BUTTON_NAMES.has(key)) return false;
      const want = Boolean(down);
      if (pressed.has(key) === want) return false;
      if (want) pressed.add(key);
      else pressed.delete(key);
      refreshPressVisual();
      return true;
    }

    const raycaster = new THREE.Raycaster();
    const pointerNdc = new THREE.Vector2();
    const clickTargets = CLICKABLE_ROOTS.map((name) => nodes[name]);

    function hitButtonName(clientX, clientY) {
      const rect = domEl.getBoundingClientRect();
      if (!rect.width || !rect.height) return null;
      pointerNdc.x = ((clientX - rect.left) / rect.width) * 2 - 1;
      pointerNdc.y = -((clientY - rect.top) / rect.height) * 2 + 1;
      raycaster.setFromCamera(pointerNdc, camera);
      const hits = raycaster.intersectObjects(clickTargets, true);
      if (!hits.length) return null;
      const hit = hits[0];
      let obj = hit.object;
      while (obj && !NODE_TO_BUTTON[obj.name] && obj.name !== NODE.dpad) obj = obj.parent;
      if (!obj) return null;
      if (obj.name !== NODE.dpad) return NODE_TO_BUTTON[obj.name];
      const center = rigs.get(NODE.dpad).centerWorld;
      const dx = hit.point.x - center.x;
      const dy = hit.point.y - center.y;
      if (Math.abs(dx) >= Math.abs(dy)) return dx >= 0 ? 'right' : 'left';
      return dy >= 0 ? 'up' : 'down';
    }

    onPointerDown = (e) => {
      if (e.pointerType === 'mouse' && e.button !== 0) return;
      if (activePointer) return;
      const name = hitButtonName(e.clientX, e.clientY);
      if (!name) return;
      activePointer = { pointerId: e.pointerId, name };
      controls.enabled = false;
      e.stopImmediatePropagation();
      e.preventDefault();
      try {
        domEl.setPointerCapture(e.pointerId);
      } catch {
        // capture unsupported; window listeners still catch the release
      }
      domEl.style.cursor = 'pointer';
      pressVisual(name, true);
      if (typeof cb.onButtonDown === 'function') cb.onButtonDown(name);
    };

    function releaseActive(e) {
      if (!activePointer) return;
      if (e && e.pointerId !== undefined && e.pointerId !== activePointer.pointerId) return;
      const { pointerId, name } = activePointer;
      activePointer = null;
      controls.enabled = true;
      try {
        if (domEl.hasPointerCapture(pointerId)) domEl.releasePointerCapture(pointerId);
      } catch {
        // already released
      }
      pressVisual(name, false);
      if (typeof cb.onButtonUp === 'function') cb.onButtonUp(name);
    }

    onPointerRelease = (e) => {
      releaseActive(e);
    };

    onLostPointerCapture = (e) => {
      releaseActive(e);
    };

    onPointerMove = (e) => {
      if (activePointer || e.pointerType === 'touch') return;
      if (e.buttons !== 0) {
        domEl.style.cursor = 'grabbing';
        return;
      }
      domEl.style.cursor = hitButtonName(e.clientX, e.clientY) ? 'pointer' : 'grab';
    };

    onPointerLeave = () => {
      if (!activePointer && domEl.style.cursor !== 'grab') domEl.style.cursor = 'grab';
    };

    domEl.addEventListener('pointerdown', onPointerDown, true);
    domEl.addEventListener('pointermove', onPointerMove);
    domEl.addEventListener('pointerleave', onPointerLeave);
    domEl.addEventListener('lostpointercapture', onLostPointerCapture);
    window.addEventListener('pointerup', onPointerRelease, true);
    window.addEventListener('pointercancel', onPointerRelease, true);

    function resize() {
      if (cleanedUp) return;
      const width = containerEl.clientWidth;
      const height = containerEl.clientHeight;
      if (!width || !height) return;
      renderer.setPixelRatio(Math.min(window.devicePixelRatio || 1, 2));
      renderer.setSize(width, height, false);
      camera.aspect = width / height;
      camera.updateProjectionMatrix();
    }

    resizeObserver = new ResizeObserver(resize);
    resizeObserver.observe(containerEl);
    resize();

    function updateScreen() {
      if (cleanedUp || !canvasTexture) return;
      canvasTexture.needsUpdate = true;
    }

    function setColorway(id) {
      const cw = COLORWAYS.find((c) => c.id === id);
      if (!cw) return false;
      currentColorway = cw.id;
      registerBaseColors(baseColors, caseMats, cw.hex);
      for (const mat of caseMats) mat.color.set(cw.hex);
      const abColor = cw.id === CLOUD_ID ? PBT_MAROON : PBT_DARK;
      registerBaseColors(baseColors, aMats, abColor);
      registerBaseColors(baseColors, bMats, abColor);
      refreshPressVisual();
      return true;
    }

    function resetCamera() {
      if (cleanedUp) return;
      camera.position.copy(HERO_CAMERA);
      controls.target.copy(HERO_TARGET);
      controls.update();
    }

    function setSigning(isSigning) {
      signing = Boolean(isSigning);
      if (!signing && signingLight) signingLight.intensity = 0;
    }

    renderer.setAnimationLoop(() => {
      if (cleanedUp) return;
      controls.update();
      if (signingLight) {
        const target = signing ? 0.55 + 0.35 * Math.sin(performance.now() * 0.009) : 0;
        signingLight.intensity += (target - signingLight.intensity) * 0.25;
      }
      renderer.render(scene, camera);
    });

    return {
      updateScreen,
      setColorway,
      resetCamera,
      setSigning,
      pressVisual,
      destroy: cleanup,
      getColorway: () => currentColorway,
    };
  } catch (err) {
    cleanup();
    throw err;
  }
}
