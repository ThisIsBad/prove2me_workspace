import Mathlib

namespace OnlineCRS.Combine

/-- **Tape alphabet for the machines of Definition 1.7.**
Feldman, Svensson, Zenklusen, *Online Contention Resolution Schemes*, arXiv:1508.00142v2, Definition 1.7, p. 4 (efficiency): auxiliary encoding for "a polynomial time algorithm".

`Sym = Fin 4`: symbols `0`, `1` are bits, `2` separates the numerator and denominator of a
rational, `3` separates items.

**Formalization Note.** Reading 6: Definition 1.7's "polynomial time" is read in Mathlib's
Turing-machine model `Turing.TM2ComputableInPolyTime`, which needs a fixed encoding of inputs as
lists of symbols. The encoding is fixed here (never a parameter); numbers are binary, via
Mathlib's `Computability.encodeNat`, so input length is the usual bit length. -/
abbrev Sym : Type := Fin 4

end OnlineCRS.Combine
