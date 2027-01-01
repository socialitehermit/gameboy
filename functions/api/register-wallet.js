import { handleApi, apiRegisterWallet } from '../_lib/arcade.js';

export function onRequestPost(context) {
  return handleApi(() => apiRegisterWallet(context));
}
