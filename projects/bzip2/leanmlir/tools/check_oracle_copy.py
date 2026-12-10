"""Check that Bzip2LeanMLIR/Oracle.lean's `assignCodes` is the Oracle's, text for text.

Run from projects/bzip2/leanmlir. Exits nonzero on a difference.
"""
import re
import sys

def block(path):
    text = open(path, encoding="utf-8").read()
    m = re.search(r"^/-- `BZ2_hbAssignCodes` \(`huffman\.c:152-166`\).*?^  return code$",
                  text, re.S | re.M)
    if not m:
        sys.exit(f"check_oracle_copy: assignCodes not found in {path}")
    return m.group(0)

orig = block("../oracle/Bzip2/Oracle/Compress/Huffman.lean")
copy = block("Bzip2LeanMLIR/Oracle.lean")
if orig != copy:
    sys.exit("check_oracle_copy: Bzip2LeanMLIR/Oracle.lean's assignCodes differs from the Oracle's")
print("check_oracle_copy: assignCodes is the Oracle's text")
