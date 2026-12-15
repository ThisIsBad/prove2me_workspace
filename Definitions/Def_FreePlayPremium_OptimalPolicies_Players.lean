import Mathlib

open Set

namespace FreePlayPremium.OptimalPolicies

structure PlayerParameters where
  v : ℝ
  down : ℝ
  up : ℝ

/-- Standing assumptions, p. 7; the two unequal regimes are specified by the theorems. -/
def PlayerParameters.Valid (P : PlayerParameters) : Prop :=
  0 < P.down ∧ P.down < P.v ∧ 0 < P.up ∧ P.up < P.v

/-- Premium-minus-free utility after cancellation of the common friction cost. -/
def utilityDifference (P : PlayerParameters) (s p : ℝ) : ℝ :=
  P.down - p - (P.down - P.up) * s

/-- Definition 1, with its strict endpoint tests unchanged. -/
def Stable (P : PlayerParameters) (p s : ℝ) : Prop :=
  (s = 0 ∧ utilityDifference P 0 p < 0) ∨
  (s = 1 ∧ 0 < utilityDifference P 1 p) ∨
  (0 < s ∧ s < 1 ∧ utilityDifference P s p = 0 ∧ P.up < P.down)

/-- Population-average utility with the common term -1/n removed; at stable
interior shares both class utilities agree, and at endpoints only the present class counts. -/
def averageUtilityWithoutFriction (P : PlayerParameters) (s p : ℝ) : ℝ :=
  P.v + s * (1 - s) * (P.down - P.up) - s * p

/-- Player preference selects the highest-utility stable equilibrium, p. 8. -/
def SelectedStable (P : PlayerParameters) (p s : ℝ) : Prop :=
  Stable P p s ∧ ∀ z : ℝ, Stable P p z →
    averageUtilityWithoutFriction P z p ≤ averageUtilityWithoutFriction P s p

noncomputable def interiorShare (P : PlayerParameters) (p : ℝ) : ℝ :=
  (P.down - p) / (P.down - P.up)

/-- The response stipulated in Problem (3), independent of the claim of stability.
The equality regime is unused; the last branch makes the function total. -/
noncomputable def premiumShare (P : PlayerParameters) (p : ℝ) : ℝ :=
  if P.up < P.down then
    if p < P.up then 1 else if p ≤ P.down then interiorShare P p else 0
  else if p ≤ P.down then 1 else 0

end FreePlayPremium.OptimalPolicies
