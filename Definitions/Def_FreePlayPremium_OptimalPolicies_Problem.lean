import Definitions.Def_FreePlayPremium_OptimalPolicies_ScalarControl
import Definitions.Def_FreePlayPremium_OptimalPolicies_Players
import Definitions.Def_FreePlayPremium_OptimalPolicies_AdvertisingCost

open MeasureTheory Set

namespace FreePlayPremium.OptimalPolicies

/-- Problem (3) data; admissibility and parameter hypotheses are separate. -/
structure Problem where
  players : PlayerParameters
  horizon : ℝ
  discount : ℝ
  cost : ℝ → ℝ

def Problem.Valid (M : Problem) : Prop :=
  M.players.Valid ∧ M.players.down ≠ M.players.up ∧
  0 < M.horizon ∧ 0 ≤ M.discount ∧ AdvertisingCost M.cost

/-- The nonsingular state drift, Eq. (5), including the value a-1 at zero. -/
noncomputable def Problem.system (M : Problem) : ScalarControlSystem where
  horizon := M.horizon
  initial := 0
  states := Icc 0 1
  controls := {u | 0 ≤ u.1 ∧ 0 ≤ u.2}
  drift := fun n u =>
    (u.1 + averageUtilityWithoutFriction M.players (premiumShare M.players u.2) u.2 * n - 1) * (1 - n)

def ControlPath.advertising (q : ControlPath) (t : ℝ) : ℝ := (q.control t).1

def ControlPath.price (q : ControlPath) (t : ℝ) : ℝ := (q.control t).2

/-- Payment per active player: zero includes a free premium offer. -/
noncomputable def payment (P : PlayerParameters) (p : ℝ) : ℝ := premiumShare P p * p

noncomputable def Problem.discountedRevenue (M : Problem) (q : ControlPath) (t : ℝ) : ℝ :=
  q.state t * payment M.players (q.price t) * Real.exp (-M.discount * t)

/-- Subtracting C(0) makes expenditure nonnegative without assuming C(0)=0. -/
noncomputable def Problem.incrementalCost (M : Problem) (q : ControlPath) (t : ℝ) : ℝ :=
  (M.cost (q.advertising t) - M.cost 0) * Real.exp (-M.discount * t)

/-- Revenue integrability and cost measurability are automatic for the source data,
but explicit here to guard the integral conventions. Infinite expenditure is allowed. -/
def Problem.Feasible (M : Problem) (q : ControlPath) : Prop :=
  M.system.Admissible q ∧
  IntegrableOn (M.discountedRevenue q) (Icc 0 M.horizon) ∧
  AEMeasurable (M.incrementalCost q) (volume.restrict (Icc 0 M.horizon))

/-- Finite revenue minus the finite baseline cost and the extended nonnegative
incremental expenditure. Infinite expenditure gives minus infinity, never zero. -/
noncomputable def Problem.profit (M : Problem) (q : ControlPath) : EReal :=
  ((∫ t in Icc 0 M.horizon, M.discountedRevenue q t -
    M.cost 0 * Real.exp (-M.discount * t)) : ℝ) -
  ((∫⁻ t in Icc 0 M.horizon, ENNReal.ofReal (M.incrementalCost q t)) : EReal)

/-- Global maximization against every feasible policy, with no shape restriction. -/
def Problem.GloballyOptimal (M : Problem) (q : ControlPath) : Prop :=
  M.Feasible q ∧ ∀ z : ControlPath, M.Feasible z → M.profit z ≤ M.profit q

end FreePlayPremium.OptimalPolicies
