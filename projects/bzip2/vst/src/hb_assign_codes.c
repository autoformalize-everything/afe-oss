/* BZ2_hbAssignCodes: upstream/huffman.c:152-166 verbatim, with only the two typedefs it needs
   (from upstream/bzlib_private.h). tools/check_source.py checks the function text. clightgen
   turns this file into proof/hb_assign_codes.v; the spec and proof are in proof/. */
typedef int Int32;
typedef unsigned char UChar;

/*---------------------------------------------------*/
void BZ2_hbAssignCodes ( Int32 *code,
                         UChar *length,
                         Int32 minLen,
                         Int32 maxLen,
                         Int32 alphaSize )
{
   Int32 n, vec, i;

   vec = 0;
   for (n = minLen; n <= maxLen; n++) {
      for (i = 0; i < alphaSize; i++)
         if (length[i] == n) { code[i] = vec; vec++; };
      vec <<= 1;
   }
}
