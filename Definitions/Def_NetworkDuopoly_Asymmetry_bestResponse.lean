import Definitions.Def_NetworkDuopoly_Asymmetry_revenue

namespace NetworkDuopoly.Asymmetry

/- Imported declaration bodies (verbatim), included for standalone audit.
noncomputable def revenue (α γ x y : ℝ) : EReal :=
  if x = 0 then 0
  else if 0 < x ∧ x + y < 1 then
    ((x * (α + γ * x / 2 - Real.log x + Real.log (1 - x - y)) : ℝ) : EReal)
  else ⊥
-/

def bestResponse (α γ y : ℝ) : Set ℝ :=
  {x | x ∈ Set.Icc (0 : ℝ) 1 ∧
    ∀ u ∈ Set.Icc (0 : ℝ) 1, revenue α γ u y ≤ revenue α γ x y}

def IsEquilibrium (α γ x y : ℝ) : Prop :=
  x ∈ bestResponse α γ y ∧ y ∈ bestResponse α γ x

end NetworkDuopoly.Asymmetry
