import Definitions.Def_HarmonicRanking_Main_Supplement_Proposals

set_option autoImplicit false

namespace HarmonicRanking.Main.Supplement

theorem theorem_2_1 (g : ℝ → ℝ → ℝ)
    (hg : ∀ x ∈ Rank, ∀ y ∈ Rank, 0 < g x y ∧ g x y < 1)
    (hcomp : ∀ x ∈ Rank, ∀ y ∈ Rank, g x y + g y x = 1) :
    (LongCycleFree g ↔
      ∃ h : ℝ → ℝ, (∀ x ∈ Rank, 0 < h x) ∧
        ∀ x ∈ Rank, ∀ y ∈ Rank, g x y = h y / (h x + h y)) ∧
    (∀ h h' : ℝ → ℝ, (∀ x ∈ Rank, 0 < h x) →
      (∀ x ∈ Rank, ∀ y ∈ Rank, g x y = h y / (h x + h y)) →
      (∀ x ∈ Rank, 0 < h' x) →
      (∀ x ∈ Rank, ∀ y ∈ Rank, g x y = h' y / (h' x + h' y)) →
      ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Rank, h' x = c * h x) := by sorry

end HarmonicRanking.Main.Supplement

