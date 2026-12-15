import Mathlib

namespace GaussToomCook

/-- **The norm `Nr(p)` of a Gaussian integer**, Spiizer, Steiner, *Rational and Gaussian long integer multiplication*, manuscript (STOC 2027 submission; sha256 f50b5362…27ad70), §9.2, proof of
Proposition 9.1, p. 31 (PDF 33): `Nr(p) = |ℤ[i]/pℤ[i]|`, the number of residue classes modulo `p`.

**Formalization Note.** Defined as the natural number `|a² + b²|` for `p = a + bi`, i.e. the absolute
value of Mathlib's `Zsqrtd.norm`. For `p ≠ 0` this is the cardinality of `ℤ[i]/pℤ[i]`; the paper only
evaluates `Nr` at Gaussian primes and at nonzero divisors `λ`. -/
def Nr (p : GaussianInt) : ℕ := (Zsqrtd.norm p).natAbs

end GaussToomCook
