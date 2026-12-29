import Mathlib
import Definitions.Def_NKtLB_Supplement_rnKt
import Definitions.Def_NKtLB_toEReal

namespace NKtLB.Supplement

/-- **Gap-MrnKtP[s₁, s₂]** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), §1.2.4, p.12): "Fix two functions `s₁, s₂ : ℕ → ℕ`. We let
Gap-MrnKtP[s₁, s₂] be the following promise problem: Given `x ∈ {0,1}^*`, decide whether
`rnKt(x) ≤ s₁(|x|)` ("yes" case) or `rnKt(x) > s₂(|x|)` ("no" case)."

The pair `(YES, NO)`.

**Formalization Note.** `rnKt = rnKt_{2/3}` (p.22), unrelativized. Thresholds are real-valued
(`γ·n`, `2^{log^γ n}`, `n − d log n`), so no rounding is introduced; for integer thresholds this is
the printed problem. The NO side is strict (`>`), as printed. -/
noncomputable def GapMrnKtP (U : Machine) (s₁ s₂ : ℕ → ℝ) : Set (List Bool) × Set (List Bool) :=
  ({x | toEReal (rnKt U ∅ (2 / 3) x []) ≤ ((s₁ x.length : ℝ) : EReal)},
   {x | ((s₂ x.length : ℝ) : EReal) < toEReal (rnKt U ∅ (2 / 3) x [])})

end NKtLB.Supplement
