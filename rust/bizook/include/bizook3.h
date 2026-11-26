#ifndef BIZOOK3_H
#define BIZOOK3_H
#include <stddef.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif

/* bizook3: zero-knowledge opening of one linear form over GF(2^128), with
 * product triples and GF(2^16) membership. Experimental; the construction has
 * no published security proof (see DESIGN.md).
 *
 * Field elements are 16 bytes, little-endian, polynomial basis modulo
 * x^128+x^7+x^2+x+1. All input pointers stay owned by the caller. */
typedef struct Bz3Handle Bz3Handle;
typedef struct {
  uint32_t left, right, output; /* witness[left] * witness[right] = witness[output] */
} Bz3Triple;
typedef struct {
  uint8_t *data;
  size_t len;
} Bz3Buffer;

/* Commit to n witness elements. `members` are strictly increasing indices whose
 * values must lie in GF(2^16). The same n, triples and members must be given
 * to bz3_verify. Fails if the witness violates a triple or a membership.
 * Returns 0 and a handle on success, -1 on error. */
int bz3_commit(const uint8_t *witness, size_t n, const Bz3Triple *triples,
               size_t ntriples, const uint32_t *members, size_t nmembers,
               Bz3Handle **out, uint8_t root[32]);
/* Prove <form, witness> = target together with every triple and membership.
 * `form` is n elements, `target` one element. A handle opens once: a second
 * call fails, as does a call after a failed proof attempt.
 * Returns 0 and a buffer to release with bz3_buffer_free, or -1. */
int bz3_prove(Bz3Handle *h, const uint8_t *form, const uint8_t *target,
              const uint8_t *context, size_t context_len, Bz3Buffer *out);
/* 1 = accepted, 0 = rejected, -1 = unusable arguments. Needs no witness. */
int bz3_verify(size_t n, const Bz3Triple *triples, size_t ntriples,
               const uint32_t *members, size_t nmembers, const uint8_t root[32],
               const uint8_t *form, const uint8_t *target,
               const uint8_t *context, size_t context_len,
               const uint8_t *proof, size_t proof_len);
void bz3_handle_free(Bz3Handle *h);
void bz3_buffer_free(Bz3Buffer *buffer);
/* Text of the last error on the calling thread; valid until its next failure. */
const char *bz3_last_error(void);
/* Target bits per round: 110, or the BZ3_SEC environment override (read once). */
uint32_t bz3_security_bits(void);

#ifdef __cplusplus
}
#endif
#endif
