import { handleApi, apiStatus } from '../_lib/arcade.js';

export function onRequestGet(context) {
  return handleApi(() => apiStatus(context));
}
