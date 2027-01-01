import { handleApi, apiStep } from '../_lib/arcade.js';

export function onRequestPost(context) {
  return handleApi(() => apiStep(context));
}
