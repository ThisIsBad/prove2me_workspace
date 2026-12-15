import Mathlib
import Definitions.Def_BlottoFPTAS_Main_Anchors

open MeasureTheory

namespace BlottoFPTAS.Main

/-- **Lemma E.1** (Bichler, Ghosh, arXiv:2611.05221, held version sha256 cac3638e…, p. 64).
Fix `m ≥ 2` battlefields with positive values `w` summing to one, `e = 2^{-a}`, a label table in
which every label has probability `1/K` on every battlefield, an anchor table `u` satisfying the
static constraints (rows spend at most one), and opposing budgets `0 < β₀ < β`. Let `u′` be an
anchor table in `P(γ)` for some `γ > β`, or the all-zero table if no tuple has score greater than
`h*`. Then every row spends at most one under `u′`, and `U_w(u′; β) ≤ U_w(u; β₀) + m/S`. -/
theorem lemma_E_1 {m R : ℕ} (hm : 2 ≤ m) (a : ℕ) (ha : 1 ≤ a) (w : Fin m → ℝ)
    (hw : ∀ j, 0 < w j) (hsum : ∑ j, w j = 1) (hR : 0 < R)
    (lab : Fin R → Fin m → Fin (Klab a)) (hlab : EachLabelOneOverK a lab)
    (u : Fin m → Fin (Klab a) → ℝ) (hu : IsStatic a u lab) (β₀ β : ℝ) (hβ₀ : 0 < β₀)
    (hβ : β₀ < β) (u' : Fin m → Fin (Klab a) → ℝ)
    (hu' : (∃ γ : ℝ, β < γ ∧ InP a w u β₀ lab γ u') ∨
      ((∀ l : Fin m → Fin (Klab a), tupleScore a w l ≤ hStar a w u β₀) ∧ u' = 0)) :
    (∀ i, ∑ j, u' j (lab i j) ≤ 1) ∧
      U w (tableLaw a u' lab) β ≤ U w (tableLaw a u lab) β₀ + m / Sscore m a := by sorry

end BlottoFPTAS.Main

