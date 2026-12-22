import Mathlib

namespace TeschlQM.TraceClass

open scoped InnerProductSpace

/-- A fixed (choice of) orthonormal basis of `ℌ`, indexed by a subset of `ℌ`. -/
noncomputable def someONB (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : HilbertBasis (Classical.choose (exists_hilbertBasis ℂ H) : Set H) ℂ H :=
  Classical.choose (Classical.choose_spec (exists_hilbertBasis ℂ H))

/-- Teschl (6.26), p. 143: the **trace** `tr(K) = ∑_n ⟨φ_n, Kφ_n⟩`, computed in one fixed orthonormal
basis `{φ_n}` of `ℌ`. By Lemma 6.15 the series converges and its value does not depend on the basis
when `K` is trace class; only that case is ever used. (For a non-summable family Mathlib's `tsum` is
`0`, so the value off the trace class carries no meaning.) -/
noncomputable def trace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (K : H →L[ℂ] H) : ℂ :=
  ∑' n, ⟪someONB H n, K (someONB H n)⟫_ℂ

end TeschlQM.TraceClass
