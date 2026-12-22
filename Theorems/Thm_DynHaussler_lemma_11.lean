import Mathlib
import Definitions.Def_DynHaussler_rank

set_option autoImplicit false

namespace DynHaussler

/-- **Lemma 11 (Gluing shattered trees).** Let `V ⊆ [0,1]^X`, `x ∈ X`, and `z_1 − z_0 ≥ η`. If both
classes `{f ∈ V : f(x) ≤ z_0}` and `{f ∈ V : f(x) ≥ z_1}` have rank at least an integer `r ≥ 0`,
then `sfat_η(V) ≥ r + 1`.
Shao–Tao, *A Sharp Dynamic Haussler Lemma*, arXiv:2610.29898 (held version, sha256 b9ad736f…), Lemma 11, p.18 (PDF p.20); the scale `η > 0` is fixed in Section 4.1.

**Formalization Note** "Rank at least `r ≥ 0`" uses the rank wrapper `rank` (`⊥` for the empty
class, the paper's `sfat_η(∅) = −1`), so it forces both classes to be nonempty. Section 4.1 also
has `η < 1`; it is not assumed here. -/
theorem lemma_11 {X : Type*} [Nonempty X] (η : ℝ) (hη : 0 < η) (V : Set (X → ℝ))
    (hV01 : ∀ f ∈ V, ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (x : X) (z₀ z₁ : ℝ) (hz : η ≤ z₁ - z₀)
    (r : ℕ) (h₀ : (((r : ℕ∞)) : WithBot ℕ∞) ≤ rank η {f ∈ V | f x ≤ z₀})
    (h₁ : (((r : ℕ∞)) : WithBot ℕ∞) ≤ rank η {f ∈ V | z₁ ≤ f x}) :
    ((r : ℕ∞) + 1) ≤ NondualOpt.sfat V η := by sorry

end DynHaussler

