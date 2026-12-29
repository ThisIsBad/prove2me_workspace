import Mathlib
import Definitions.Def_EthierKurtz_SDEState
import Definitions.Def_EthierKurtz_IsStandardBrownian
import Definitions.Def_GPhNGIDiffusion_EMError_Diffusion
import Definitions.Def_UnifErgHW_Diffusion_Lyapunov
import Definitions.Def_SWSSNet_Diffusion_Network

open Matrix MeasureTheory Filter
open scoped NNReal BigOperators

namespace SWSSNet.Diffusion

/-!
Hmedi, Arapostathis & Pang, arXiv:2009.01942v3, §4.2 (p. 18) and §6.1 (p. 25): the limiting
controlled diffusion `dX_t = b(X_t, U_t) dt + Σ dW_t` (41) under stationary Markov controls, its
strong solutions and transition laws, transience, and the Lyapunov function `V_{ε,S}`.

Strong solutions are the published `UnifErgHW.Diffusion.IsStrongSolution` (integral form of the
additive-noise SDE, measurable time marginals, each marginal a measurable functional of the stopped
Brownian path).
-/

variable {I J : ℕ}

/-- `Σ := diag(√(2λ_1), …, √(2λ_I))` of (41), p. 18. -/
noncomputable def Sigma (N : TreeNetwork I J) : Matrix (Fin I) (Fin I) ℝ :=
  Matrix.diagonal fun i => Real.sqrt (2 * N.lam i)

/-- A stationary Markov control `v ∈ U_sm` (p. 18): a Borel measurable map `ℝ^I → U = ∆_I × ∆_J`. -/
def IsMarkovControl (v : EthierKurtz.SDEState I → (Fin I → ℝ) × (Fin J → ℝ)) : Prop :=
  Measurable v ∧ ∀ x, IsControlValue (v x)

/-- The drift `x ↦ b(x, v(x))` under the stationary Markov control `U_t = v(X_t)`, for the drift
(42) with constant vector `hv` (`hv = h` of (12) gives the paper's `b`). -/
noncomputable def markovDrift (N : TreeNetwork I J) (hv : Fin I → ℝ)
    (v : EthierKurtz.SDEState I → (Fin I → ℝ) × (Fin J → ℝ)) :
    EthierKurtz.SDEState I → EthierKurtz.SDEState I :=
  fun x => driftH N hv (v x) x

/-- Strong solutions of `dX_t = b(X_t) dt + σ dW_t` exist from every initial point: for every
`x` there is a probability space carrying a standard Brownian motion `B` and a strong solution `X`
driven by `B` with `X_0 = x`. -/
def HasStrongSolutions (b : EthierKurtz.SDEState I → EthierKurtz.SDEState I)
    (σ : Matrix (Fin I) (Fin I) ℝ) : Prop :=
  ∀ x : EthierKurtz.SDEState I, ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Pr : Measure Ω)
    (_ : IsProbabilityMeasure Pr) (B X : ℝ≥0 → Ω → EthierKurtz.SDEState I),
    EthierKurtz.IsStandardBrownian Pr B ∧ UnifErgHW.Diffusion.IsStrongSolution Pr b σ B X x

/-- `P` is the transition probability `P_t(x, ·)` of the strong solutions of
`dX_t = b(X_t) dt + σ dW_t`: on every probability space carrying a standard Brownian motion `B`,
every strong solution driven by `B` and started at `x` has law `P t x` at time `t`. -/
def IsStrongTransition (b : EthierKurtz.SDEState I → EthierKurtz.SDEState I)
    (σ : Matrix (Fin I) (Fin I) ℝ)
    (P : ℝ≥0 → EthierKurtz.SDEState I → Measure (EthierKurtz.SDEState I)) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (B X : ℝ≥0 → Ω → EthierKurtz.SDEState I) (x : EthierKurtz.SDEState I),
    EthierKurtz.IsStandardBrownian Pr B → UnifErgHW.Diffusion.IsStrongSolution Pr b σ B X x →
    ∀ t, Pr.map (X t) = P t x

/-- Transience of `dX_t = b(X_t) dt + σ dW_t`: every strong solution, driven by a standard
Brownian motion and started at any point, satisfies `|X_t| → ∞` almost surely as `t → ∞`. -/
def IsTransient (b : EthierKurtz.SDEState I → EthierKurtz.SDEState I)
    (σ : Matrix (Fin I) (Fin I) ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (B X : ℝ≥0 → Ω → EthierKurtz.SDEState I) (x : EthierKurtz.SDEState I),
    EthierKurtz.IsStandardBrownian Pr B → UnifErgHW.Diffusion.IsStrongSolution Pr b σ B X x →
    ∀ᵐ ω ∂Pr, Tendsto (fun t => ‖X t ω‖) atTop atTop

/-- `V_{ε,S}(x) := exp(ε‖x‖²_S (1 + ‖x‖²_S)^{−1/2})` with `‖x‖²_S = ⟨x, Sx⟩` (p. 25). -/
noncomputable def lyapVS (ε : ℝ) (S : Matrix (Fin I) (Fin I) ℝ) (x : EthierKurtz.SDEState I) : ℝ :=
  Real.exp (ε * (WithLp.ofLp x ⬝ᵥ S *ᵥ WithLp.ofLp x) /
    Real.sqrt (1 + WithLp.ofLp x ⬝ᵥ S *ᵥ WithLp.ofLp x))

end SWSSNet.Diffusion
