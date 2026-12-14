/* BZ2_hbAssignCodes (upstream/huffman.c:152-166) with RefinedC annotations: the function text is
   upstream's, plus [[rc::...]] lines (tools/check_source.py checks that). The spec is in
   proofs/hb_assign_codes/assign_codes.v. */
#include <refinedc.h>

//@rc::import assign_codes from bzip2rc.src.hb_assign_codes

typedef int Int32;
typedef unsigned char UChar;

/*---------------------------------------------------*/
[[rc::parameters("cp : loc", "lp : loc", "c : {list Z}", "L : {list Z}", "mn : Z", "mx : Z", "a : nat")]]
[[rc::args("cp @ &own<array<i32, {c `at_type` int i32}>>", "lp @ &own<array<u8, {L `at_type` int u8}>>")]]
[[rc::args("mn @ int<i32>", "mx @ int<i32>", "a @ int<i32>")]]
[[rc::requires("{0 ≤ mn}", "{mn ≤ mx}", "{mx ≤ 20}", "{(a ≤ 258)%nat}")]]
[[rc::requires("{(a ≤ length L)%nat}", "{(a ≤ length c)%nat}")]]
[[rc::ensures("own cp : array<i32, {(ac_before L a mn (mx + 1) (c, 0)).1 `at_type` int i32}>")]]
[[rc::ensures("own lp : array<u8, {L `at_type` int u8}>")]]
[[rc::tactics("all: try ac_solve.")]]
void BZ2_hbAssignCodes ( Int32 *code,
                         UChar *length,
                         Int32 minLen,
                         Int32 maxLen,
                         Int32 alphaSize )
{
   Int32 n, vec, i;

   vec = 0;
   [[rc::exists("nv : Z")]]
   [[rc::inv_vars("n : nv @ int<i32>", "i : uninit<i32>")]]
   [[rc::inv_vars("vec : {(ac_before L a mn nv (c, 0)).2} @ int<i32>")]]
   [[rc::inv_vars("code : cp @ &own<array<i32, {(ac_before L a mn nv (c, 0)).1 `at_type` int i32}>>")]]
   [[rc::constraints("{mn ≤ nv}", "{nv ≤ mx + 1}", "{0 ≤ mn}", "{mx ≤ 20}", "{(a ≤ 258)%nat}")]]
   [[rc::constraints("{(a ≤ length L)%nat}", "{(a ≤ length c)%nat}")]]
   for (n = minLen; n <= maxLen; n++) {
      [[rc::exists("nv : Z", "j : nat")]]
      [[rc::inv_vars("n : nv @ int<i32>", "i : j @ int<i32>")]]
      [[rc::inv_vars("vec : {(ac_inner L nv j (ac_before L a mn nv (c, 0))).2} @ int<i32>")]]
      [[rc::inv_vars("code : cp @ &own<array<i32, {(ac_inner L nv j (ac_before L a mn nv (c, 0))).1 `at_type` int i32}>>")]]
      [[rc::constraints("{(j ≤ a)%nat}", "{mn ≤ nv}", "{nv ≤ mx}", "{0 ≤ mn}", "{mx ≤ 20}", "{(a ≤ 258)%nat}")]]
      [[rc::constraints("{(a ≤ length L)%nat}", "{(a ≤ length c)%nat}")]]
      for (i = 0; i < alphaSize; i++)
         if (length[i] == n) { code[i] = vec; vec++; };
      vec <<= 1;
   }
}
