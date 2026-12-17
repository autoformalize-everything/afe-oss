/* The simplest function with a reachable goto: a forward jump to a label at the end.
   It meets the spec in Spec.v, yet VST's semax_body for it is false (Final.v). */
int forward_exit(int x) {
  int r;
  if (x < 0) { r = -1; goto out; }
  r = x;
 out:
  return r;
}

int main(void) { return 0; }
