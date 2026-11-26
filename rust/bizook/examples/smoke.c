/* C link-and-run check for include/bizook3.h.
 *   cc -O2 -Iinclude examples/smoke.c <target>/release/libbizook3.a -o smoke && ./smoke */
#include "bizook3.h"
#include <stdio.h>
#include <string.h>

int main(void) {
  enum { N = 300 };
  static uint8_t witness[16 * N], form[16 * N], target[16];
  /* witness[i] = i+2 (as a field element); cell 2 = cell 0 * cell 1 = 2*3 = 6 (carry-less);
   * cell 4 = cell 3 squared = 5^2 = 0x11; cell 7 = 1 lies in GF(2^16). */
  for (int i = 0; i < N; i++) witness[16 * i] = (uint8_t)(i + 2);
  witness[16 * 2] = 6;
  witness[16 * 4] = 0x11;
  witness[16 * 7] = 1;
  form[16 * 5] = 1; /* <form, witness> = witness[5] = 7 */
  target[0] = 7;
  Bz3Triple triples[2] = {{0, 1, 2}, {3, 3, 4}};
  uint32_t members[1] = {7};
  uint8_t root[32];
  Bz3Handle *h = NULL;
  if (bz3_commit(witness, N, triples, 2, members, 1, &h, root) != 0) {
    printf("commit failed: %s\n", bz3_last_error());
    return 1;
  }
  Bz3Buffer proof = {0};
  if (bz3_prove(h, form, target, (const uint8_t *)"smoke", 5, &proof) != 0) {
    printf("prove failed: %s\n", bz3_last_error());
    return 1;
  }
  int ok = bz3_verify(N, triples, 2, members, 1, root, form, target, (const uint8_t *)"smoke", 5, proof.data, proof.len);
  int other = bz3_verify(N, triples, 2, members, 1, root, form, target, (const uint8_t *)"smokf", 5, proof.data, proof.len);
  target[0] = 6;
  int wrong = bz3_verify(N, triples, 2, members, 1, root, form, target, (const uint8_t *)"smoke", 5, proof.data, proof.len);
  Bz3Buffer again = {0};
  int reuse = bz3_prove(h, form, target, NULL, 0, &again);
  printf("security_bits=%u proof_bytes=%zu accept=%d wrong_context=%d wrong_target=%d reuse=%d (%s)\n",
         bz3_security_bits(), proof.len, ok, other, wrong, reuse, bz3_last_error());
  bz3_buffer_free(&proof);
  bz3_handle_free(h);
  return !(ok == 1 && other == 0 && wrong == 0 && reuse == -1);
}
