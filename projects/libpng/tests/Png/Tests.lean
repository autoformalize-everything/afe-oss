/-!
`lake test`: the golden vectors. None yet: the `libpng/tests/golden` task replaces this file
with a driver for `tests/vectors`.
-/

/-- Exits 0: no golden vectors yet. -/
def main : IO UInt32 := do
  IO.println "libpng_tests: no golden vectors yet"
  return 0
