#include <pari/pari.h>
#include <string.h>
void start_pari(void) { pari_init(128LL << 20, 500000); }
void stop_pari(void) { pari_close(); }
void factor_p(const char *num, char *res, size_t size) {
  pari_sp av = avma;
  GEN t = strtoi(num);
  GEN v = gcoeff(factorint(t, 0), 1, 1);
  if (!isprime(v))
    abort();
  char *s = GENtostr(v);
  size_t n = strlen(s) + 1;
  if (n > size)
    abort();
  memcpy(res, s, n);
  pari_free(s);
  avma = av;
}
