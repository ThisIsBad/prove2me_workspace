import Mathlib
import Definitions.Def_GarberOLO_Alg3_Setting

open scoped RealInnerProductSpace

namespace GarberOLO.Alg3

/-- **The α-approximate linear optimization oracle O_K** (§2.1).
Garber, *Efficient Online Linear Optimization with Approximation Algorithms*, arXiv:1709.03093v1, §2.1, p. 4 (unnumbered display):
"∀ c ∈ ℝᵈ₊ : O_K(c) ∈ K and O_K(c) · c ≤ α min_{x∈K} x · c if α ≥ 1;
O_K(c) · c ≥ α max_{x∈K} x · c if α < 1."

`IsApproxOracle S OK` says: for every `c` with nonnegative coordinates, `OK c ∈ K`; if
`1 ≤ α` then `⟪OK c, c⟫ ≤ α ⟪x, c⟫` for every `x ∈ K`; if `α < 1` then
`α ⟪x, c⟫ ≤ ⟪OK c, c⟫` for every `x ∈ K`.

**Formalization Note.** The oracle is any function `ℝᵈ → ℝᵈ`; only its values on ℝᵈ₊ are
constrained (the paper's O_K is defined on ℝᵈ₊ only, and the algorithms never query it
elsewhere). The bounds against min/max are written pointwise ("for every x ∈ K"), which is
equivalent to the min/max form because K is compact and, by the first clause at `c = 0`,
nonempty, so the min and max are attained. -/
def IsApproxOracle {d : ℕ} (S : Setting d)
    (OK : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ c : EuclideanSpace ℝ (Fin d), (∀ i, 0 ≤ c i) →
    OK c ∈ S.K ∧
    (1 ≤ S.α → ∀ x ∈ S.K, ⟪OK c, c⟫ ≤ S.α * ⟪x, c⟫) ∧
    (S.α < 1 → ∀ x ∈ S.K, S.α * ⟪x, c⟫ ≤ ⟪OK c, c⟫)

end GarberOLO.Alg3
