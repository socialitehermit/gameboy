import { handleApi, apiRelease } from '../_lib/arcade.js';

export function onRequestPost(context) {
  return handleApi(() => apiRelease(context));
}
