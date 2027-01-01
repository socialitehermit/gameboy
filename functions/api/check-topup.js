import { handleApi, apiCheckTopup } from '../_lib/arcade.js';

export function onRequestPost(context) {
  return handleApi(() => apiCheckTopup(context));
}
