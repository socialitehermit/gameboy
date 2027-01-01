import { handleApi, apiBoot } from '../_lib/arcade.js';

export function onRequestPost(context) {
  return handleApi(() => apiBoot(context));
}
