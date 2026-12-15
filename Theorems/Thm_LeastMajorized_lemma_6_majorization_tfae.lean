import Mathlib
import Definitions.Def_RetailVariety_Fashion_Majorization
import Definitions.Def_LeastMajorized_SchurConvex

namespace LeastMajorized

/-- **Lemma 6** (characterizations of majorization), Schoot Uiterkamp, *A characterization of
simultaneous optimization, majorization, and (bi)submodular polyhedra*, arXiv:2201.06596v2, p.7
(the paper refers to Marshall–Olkin–Arnold, Propositions 1.A.2, 1.A.8, 4.B.1–4.B.4). Given
vectors `x, y ∈ ℝⁿ`, the following statements are equivalent:
1. `x ≺ y`;
2. `Φ(x) ≤ Φ(y)` for all continuous Schur-convex functions `Φ`;
3. `Σ_{i∈N} φ(xᵢ) ≤ Σ_{i∈N} φ(yᵢ)` for all continuous convex functions `φ`;
4. `x(N) = y(N)` and `Σ_{i∈N} max(0, α − xᵢ) ≤ Σ_{i∈N} max(0, α − yᵢ)` for all `α ∈ ℝ`.

**Formalization Note** `ℝⁿ` is `Fin n → ℝ`; `x ≺ y` is the published
`RetailVariety.Fashion.Majorized` (decreasing rearrangements, equal totals, top-`k` partial
sums). `Φ : ℝⁿ → ℝ` is continuous for the product topology; `φ : ℝ → ℝ` is convex on `ℝ` and
continuous. -/
theorem lemma_6_majorization_tfae {n : ℕ} (x y : Fin n → ℝ) :
    List.TFAE
      [RetailVariety.Fashion.Majorized x y,
       ∀ Φ : (Fin n → ℝ) → ℝ, Continuous Φ → SchurConvex Φ → Φ x ≤ Φ y,
       ∀ φ : ℝ → ℝ, ConvexOn ℝ Set.univ φ → Continuous φ →
         ∑ i, φ (x i) ≤ ∑ i, φ (y i),
       ∑ i, x i = ∑ i, y i ∧
         ∀ α : ℝ, ∑ i, max 0 (α - x i) ≤ ∑ i, max 0 (α - y i)] := by sorry

end LeastMajorized

