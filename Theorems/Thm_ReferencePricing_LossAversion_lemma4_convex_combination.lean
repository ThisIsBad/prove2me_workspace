import Mathlib
import Definitions.Def_RobustBooking_Shared_optPrice
import Definitions.Def_ReferencePricing_LossAversion_Kinked
open RobustBooking.Shared

namespace ReferencePricing.LossAversion

/-- Lemma 4, Popescu and Wu 2007, p. 422: under Assumptions 1, 4, 5, for every `θ ∈ [0, 1]` the
problem (P_θ) with reference effect `R_θ = θ R_G + (1 − θ) R_L` satisfies Assumptions 1–3; its value
function dominates that of the kinked problem (K), `V_θ(r) ≥ V_K(r)` on `P`; and every steady
state of (P_θ) is a steady state of (K). -/
theorem lemma4_convex_combination (pbar α β : ℝ) (d : ℝ → ℝ) (RG RL : ℝ → ℝ → ℝ)
    (hpbar : 0 < pbar) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hd : Differentiable ℝ d)
    (hA1K : Assumption1 pbar d (RK RG RL))
    (hA1G : Assumption1 pbar d RG) (hA1L : Assumption1 pbar d RL)
    (hA4 : Assumption4 pbar RG RL) (hA5 : Assumption5 pbar d RG RL)
    (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (Assumption1 pbar d (Rtheta RG RL θ) ∧ Assumption2 (Rtheta RG RL θ) ∧
        Assumption3 pbar d (Rtheta RG RL θ)) ∧
      (∀ r ∈ Set.Icc (0 : ℝ) pbar,
        value (profit d (RK RG RL)) α β pbar r ≤ value (profit d (Rtheta RG RL θ)) α β pbar r) ∧
      (∀ p : ℝ, IsSteadyState (profit d (Rtheta RG RL θ)) α β pbar p →
        IsSteadyState (profit d (RK RG RL)) α β pbar p) := by sorry

end ReferencePricing.LossAversion

