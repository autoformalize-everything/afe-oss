/* The C side of bridge/tests/RunLibrary.lean: compress the same inputs with the C library
   (blockSize100k 1, verbosity 0, workFactor 0) and print each stream in hex. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "bzlib.h"

static unsigned char *lcg(int n, int k) {
  unsigned char *out = malloc(n ? n : 1);
  unsigned long x = 12345;
  for (int i = 0; i < n; i++) {
    x = (x * 1103515245UL + 12345UL) % 2147483648UL;
    out[i] = (unsigned char)((x / 65536) % k);
  }
  return out;
}

static void report(const char *name, unsigned char *in, int n) {
  unsigned int cap = n + n / 100 + 600;
  char *out = malloc(cap);
  int r = BZ2_bzBuffToBuffCompress(out, &cap, (char *)in, n, 1, 0, 0);
  printf("%s %d ", name, r);
  for (unsigned int i = 0; i < cap; i++) printf("%02x", (unsigned char)out[i]);
  printf("\n");
  free(out);
}

int main(void) {
  const char *hello = "hello hello hello, bzip2 lifted to Lean\n";
  report("hello", (unsigned char *)hello, (int)strlen(hello));
  report("empty", (unsigned char *)"", 0);
  unsigned char *run = malloc(2000);
  memset(run, 97, 2000);
  report("run2000", run, 2000);
  report("lcg3000mod256", lcg(3000, 256), 3000);
  report("lcg20000mod4", lcg(20000, 4), 20000);
  return 0;
}
