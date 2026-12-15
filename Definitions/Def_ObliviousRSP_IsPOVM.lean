import Mathlib

open scoped ComplexOrder

namespace ObliviousRSP

/-- Leung–Shor, *Oblivious remote state preparation*, arXiv:quant-ph/0201008v1, p.2 ("Alice's operation `E_φ`, with only classical output, is just a POVM"): a POVM on
`ℂ^α` with outcome set `M` is a family `E : M → Matrix α α ℂ` of positive semidefinite
matrices summing to the identity.

**Formalization Note.** The outcome type `M` is arbitrary (no `Fintype`, no `Countable`;
the paper's p.5 allows messages of variable length), so the sum is Mathlib's unconditional
`HasSum` in the product topology of `Matrix α α ℂ`, not a finite sum and not a `tsum` (whose
junk value `0` would hide non-summability). -/
def IsPOVM {M α : Type} [Fintype α] [DecidableEq α] (E : M → Matrix α α ℂ) : Prop :=
  (∀ m, (E m).PosSemidef) ∧ HasSum E 1

end ObliviousRSP
