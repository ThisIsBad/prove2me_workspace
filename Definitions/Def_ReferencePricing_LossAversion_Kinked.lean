import Mathlib
import Definitions.Def_RobustBooking_Shared_Assumptions
open RobustBooking.Shared

namespace ReferencePricing.LossAversion

/-- The kinked reference effect (4), p. 421: `R_K(x, r) = R_G(x, r)` for gains `x ≥ 0` and
`R_L(x, r)` for losses `x < 0`. The page writes `1_{x≥0} R_G + 1_{x≤0} R_L`, which counts
`x = 0` twice; since `R_G(0, r) = R_L(0, r) = 0` both readings agree. -/
noncomputable def RK (RG RL : ℝ → ℝ → ℝ) (x r : ℝ) : ℝ :=
  if 0 ≤ x then RG x r else RL x r

/-- The smooth convex combination (8), p. 422: `R_θ(x, r) = θ R_G(x, r) + (1 − θ) R_L(x, r)`.
`R_0 = R_L` and `R_1 = R_G`. -/
def Rtheta (RG RL : ℝ → ℝ → ℝ) (θ x r : ℝ) : ℝ :=
  θ * RG x r + (1 - θ) * RL x r

/-- Assumption 4 (Kinked Reference Effect), p. 421: `R_L` and `R_G` are twice differentiable,
increasing in `x` (on the gains `[r − p̄, r]` reachable from `P = [0, p̄]`), `R_G − R_L` is single
crossing in `x` (a unique zero on `[r − p̄, r]`, for `r ∈ P`), and `λ_L(r) > λ_G(r)` for all `r`
(loss aversion). -/
structure Assumption4 (pbar : ℝ) (RG RL : ℝ → ℝ → ℝ) : Prop where
  smooth_gain : Assumption2 RG
  smooth_loss : Assumption2 RL
  monotone_gain : ∀ r ∈ Set.Icc (0 : ℝ) pbar, MonotoneOn (fun x => RG x r) (Set.Icc (r - pbar) r)
  monotone_loss : ∀ r ∈ Set.Icc (0 : ℝ) pbar, MonotoneOn (fun x => RL x r) (Set.Icc (r - pbar) r)
  single_crossing : ∀ r ∈ Set.Icc (0 : ℝ) pbar,
    ∃! x : ℝ, x ∈ Set.Icc (r - pbar) r ∧ RG x r - RL x r = 0
  loss_aversion : ∀ r : ℝ, refSlope RG r < refSlope RL r

/-- Assumption 5 (Gain/Loss Profit), p. 422: the short-term profits `Π_G` and `Π_L` of the smooth
reference effects `R_G`, `R_L` satisfy Assumption 3. -/
structure Assumption5 (pbar : ℝ) (d : ℝ → ℝ) (RG RL : ℝ → ℝ → ℝ) : Prop where
  gain : Assumption3 pbar d RG
  loss : Assumption3 pbar d RL

end ReferencePricing.LossAversion
