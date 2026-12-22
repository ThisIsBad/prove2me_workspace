import Mathlib
import Definitions.Def_SSNonExt_TV
import Definitions.Def_QuadExt_Main_Sources
import Definitions.Def_QuadExt_Main_Closeness
import Definitions.Def_QuadExt_Main_Pure

namespace QuadExt.Main

/-- **Lemma 9.2** (p. 31): for every constant `A` in `ℓ = O(log(1/ε))` there is a constant `B` such
that a quadratic source `X = f(U_{k+ℓ})` with `H^ε_∞(X) ≥ k`, `ℓ ≤ A·log₂(1/ε)`, that is not
`q`-pure is `Bε`-close to a convex combination of affine sources with entropy at least
`q − B·log₂(1/ε)`. -/
theorem lemma_9_2 :
    ∀ A : ℝ, 0 < A → ∃ B : ℝ, 0 < B ∧
    ∀ (n k ℓ : ℕ) (ε q : ℝ) (f : (Fin (k + ℓ) → ZMod 2) → (Fin n → ZMod 2)),
      0 < ε → (ℓ : ℝ) ≤ A * Real.logb 2 (1 / ε) →
      IsQuadraticMap f → SmoothMinEntropyGE ε (source f) k → ¬ IsPure q f →
      CloseToMixture (B * ε) (source f) fun Q =>
        IsAffineSource Q ∧ q - B * Real.logb 2 (1 / ε) ≤ SSNonExt.minEntropy Q := by sorry

end QuadExt.Main

