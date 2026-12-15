import Mathlib
import Definitions.Def_BoundInfo_Horodecki

set_option autoImplicit false

open Classical

namespace BoundInfo

/-- Lemma I.1 (GGK criterion for coset filters), arXiv:2607.25838v2, p. 18: for a subspace
`L ≤ F₃ⁿ`, `e ∉ L`, `C = L + e` and the sets `A₁ = L`, `A₂ = B₁ = C`, `B₂ = L + 2e = −C` of
(I.23), the strict GGK inequality for `n` copies of the source (I.1) is equivalent to
`∑_{d ∈ G(C)} W(d) > √((∑_{d ∈ −C} W(d)) (∑_{d ∈ L} W(d)))` (I.25). -/
theorem lemma_I_1 (n : ℕ) (L : Submodule (ZMod 3) (Fin n → ZMod 3)) (e : Fin n → ZMod 3)
    (he : e ∉ L) (α : ℝ) (h₂ : 2 ≤ α) (h₅ : α ≤ 5) :
    GGKInequality (horSource α) n (coset L 0) (coset L e) (coset L e) (coset L (2 • e)) ↔
      Real.sqrt ((∑ d ∈ (coset L e).image (fun d => -d), wordWeight α d) *
          (∑ d ∈ coset L 0, wordWeight α d)) <
        ∑ d ∈ goodSet (coset L e), wordWeight α d := by sorry

end BoundInfo

