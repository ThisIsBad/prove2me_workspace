import Mathlib

namespace KarpLiptonOM

/-- Encoding of a tuple of binary strings as one string over `{0, 1, #}` (Hirsch–Volkovich, *The Ultimate Karp–Lipton Collapse*, STOC 2027 submission manuscript (sha256 aca09a2b…7c62fd1b), §A.2.1, p.20:
"strings … are identified with tuples of strings"; "pairs are encoded in a length-regular way").
The components are written one after the other, bit `b` as `some b`, separated by `none`.

**Formalization Note** `tupleEnc [x] = x` (bitwise), so a machine on input `x` reads `x`; a tuple
`(x, y, r)` is read as `x # y # r`. For a fixed number of components the encoding is injective and
the length of the encoding of `(x, w)` is `|x| + |w| + 1`; every use fixes the number of components. -/
def tupleEnc (l : List (List Bool)) : List (Option Bool) :=
  List.intercalate [none] (l.map (fun u => u.map some))

end KarpLiptonOM
