import Mathlib
import Definitions.Def_EthierKurtz_IsStandardBrownian
import Definitions.Def_GPhNGIDiffusion_OccupationCLT_Model

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GPhNGIDiffusion.OccupationCLT

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- `X` is the solution flow of `dX_t = b(X_t) dt + σ dB_t` driven by the path `B`: for every
starting point `x` and every `ω`, the path `t ↦ X x t ω` is continuous and
`X^x_t = x + ∫₀ᵗ b(X^x_s) ds + σ B_t` for all `t ≥ 0`. The noise is additive, so this is a
pathwise integral equation (no stochastic integral). -/
def IsSolution (b : E d → E d) (σ : Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d) : Prop :=
  ∀ x ω, Continuous (fun t => X x t ω) ∧
    ∀ t : ℝ≥0, X x t ω = x + (∫ s in (0 : ℝ)..(t : ℝ), b (X x s.toNNReal ω)) + mat σ (B t ω)

/-- `(P, B, X)` realizes the limiting diffusion (1.1) of the model `M`: `B` is a standard
`d`-dimensional Brownian motion under the probability measure `P`, and `X` is the solution
flow of `dX_t = g(X_t) dt + σ dB_t`. -/
def IsDiffusion (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d)
    (X : E d → ℝ≥0 → Ω → E d) : Prop :=
  IsProbabilityMeasure P ∧ EthierKurtz.IsStandardBrownian P B ∧ IsSolution M.g M.σ B X

/-- The Markov semigroup `P_t h(x) = E h(X^x_t)`. -/
noncomputable def semigroup (P : Measure Ω) (X : E d → ℝ≥0 → Ω → E d) (t : ℝ≥0)
    (h : E d → ℝ) (x : E d) : ℝ :=
  ∫ ω, h (X x t ω) ∂P

/-- `μ` is an invariant measure of `(P_t)`: `∫ P_t(x, A) μ(dx) = μ(A)` for every `t ≥ 0` and
every Borel set `A`, where `P_t(x, A) = P(X^x_t ∈ A)`. -/
def IsInvariant (P : Measure Ω) (X : E d → ℝ≥0 → Ω → E d) (μ : Measure (E d)) : Prop :=
  ∀ (t : ℝ≥0) (A : Set (E d)), MeasurableSet A → ∫⁻ x, P (X x t ⁻¹' A) ∂μ = μ A

end GPhNGIDiffusion.OccupationCLT
