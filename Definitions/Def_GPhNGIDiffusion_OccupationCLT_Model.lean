import Mathlib

open Matrix
open scoped BigOperators

namespace GPhNGIDiffusion.OccupationCLT

/-- The parameters of the limiting diffusion of the `G/Ph/n + GI` queue in the Halfin–Whitt
regime (Jin, Pang, Xu & Xu, arXiv:2209.07361v1, pp. 2–3), in dimension `d` (the number of
service phases), with their standing assumptions:
* `α > 0` (patience rate), `β ∈ ℝ` (arrival slack);
* `p ∈ ℝᵈ` with non-negative entries summing to one;
* service rates `vₖ > 0`;
* `P` sub-stochastic (non-negative entries, row sums at most one), `Pᵢᵢ = 0`, `I − P` invertible;
* the mean condition `ζ = e′R⁻¹p = 1` with `R = (I − P′) diag(v)`;
* uniform ellipticity of `σσ′`: `ξ′σσ′ξ ≥ c ξ′ξ` for some `c > 0`.
The paper's explicit formula for `σσ′` is not imposed: the results use only ellipticity
(Remark 1.1). -/
structure Model (d : ℕ) where
  α : ℝ
  β : ℝ
  p : Fin d → ℝ
  v : Fin d → ℝ
  P : Matrix (Fin d) (Fin d) ℝ
  σ : Matrix (Fin d) (Fin d) ℝ
  α_pos : 0 < α
  p_nonneg : ∀ i, 0 ≤ p i
  p_sum : ∑ i, p i = 1
  v_pos : ∀ i, 0 < v i
  P_nonneg : ∀ i j, 0 ≤ P i j
  P_rowSum : ∀ i, ∑ j, P i j ≤ 1
  P_diag : ∀ i, P i i = 0
  P_inv : IsUnit (1 - P)
  mean_one : ∑ i, ((((1 : Matrix (Fin d) (Fin d) ℝ) - Pᵀ) * diagonal v)⁻¹ *ᵥ p) i = 1
  elliptic : ∃ c : ℝ, 0 < c ∧ ∀ ξ : Fin d → ℝ, c * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ ((σ * σᵀ) *ᵥ ξ)

variable {d : ℕ}

/-- The state space `ℝᵈ` with the Euclidean norm `|·|`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A `d × d` matrix acting on `ℝᵈ` as a continuous linear map; its norm is `‖·‖_op`. -/
noncomputable abbrev mat (A : Matrix (Fin d) (Fin d) ℝ) : E d →L[ℝ] E d :=
  Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A

/-- `R = (I − P′) diag(v)`. -/
def Model.R (M : Model d) : Matrix (Fin d) (Fin d) ℝ :=
  ((1 : Matrix (Fin d) (Fin d) ℝ) - M.Pᵀ) * diagonal M.v

/-- The vector `p` as a point of `ℝᵈ`. -/
def Model.pE (M : Model d) : E d := WithLp.toLp 2 M.p

/-- `e′x = x₁ + ⋯ + x_d`. -/
def eDot (x : E d) : ℝ := ∑ i, x i

/-- The matrix `(R − αI) p e′`. -/
def Model.Q (M : Model d) : Matrix (Fin d) (Fin d) ℝ :=
  (M.R - M.α • (1 : Matrix (Fin d) (Fin d) ℝ)) * vecMulVec M.p (fun _ => (1 : ℝ))

/-- The drift `g(x) = −βp − Rx + (R − αI)p (e′x)⁺` of (1.1). -/
noncomputable def Model.g (M : Model d) (x : E d) : E d :=
  -(M.β • M.pE) - mat M.R x + max (eDot x) 0 • mat (M.R - M.α • 1) M.pE

/-- `C_op = ‖R‖_op + ‖(R − αI)pe′‖_op`, (1.8). -/
noncomputable def Model.Cop (M : Model d) : ℝ := ‖mat M.R‖ + ‖mat M.Q‖

end GPhNGIDiffusion.OccupationCLT
