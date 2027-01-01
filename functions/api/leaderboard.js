import { handleApi, apiLeaderboard } from '../_lib/arcade.js';

export function onRequestGet(context) {
  return handleApi(() => apiLeaderboard(context));
}
