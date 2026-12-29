import Mathlib
import Definitions.Def_EthierKurtz_SDEState

open Matrix

namespace GPhNGIDiffusion.EMError

/-- A `d × d` matrix acting on the Euclidean state space `ℝ^d = EuclideanSpace ℝ (Fin d)`:
`A x` is the usual matrix–vector product. -/
noncomputable def mv {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x : EthierKurtz.SDEState d) :
    EthierKurtz.SDEState d :=
  WithLp.toLp 2 (A *ᵥ WithLp.ofLp x)

/-- Operator norm `‖A‖_op = sup_{|u| = 1} |A u|` with respect to the Euclidean norm `|·|`
(§1.4, p. 7). -/
noncomputable def opNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ u : EthierKurtz.SDEState d, ‖u‖ = 1 ∧ r = ‖mv A u‖}

/-- Hilbert–Schmidt norm `‖A‖_HS = (∑_{i,j} A_{ij}²)^{1/2}` (§1.4, p. 7). -/
noncomputable def hsNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, A i j ^ 2)

/-- The parameters of the limiting diffusion of the `G/Ph/n + GI` queue in the Halfin–Whitt
regime (Jin, Pang, Xu & Xu, arXiv:2209.07361v1, §1.1, pp. 2–3):
* `α > 0` the patience rate, `β ∈ ℝ` the slack in the arrival rate;
* `p ∈ ℝ^d` with nonnegative entries summing to one;
* `v ∈ ℝ^d` the (positive) service rates of the phases;
* `P` a sub-stochastic phase-transition matrix with `P_ii = 0` and `I − P` invertible;
* the Ph distribution has mean one: `ζ = e′R⁻¹p = 1`, where `R = (I − P′) diag(v)`;
* the diffusion matrix `σ` is uniformly elliptic: `ξ′σσ′ξ ≥ c ξ′ξ` for some `c > 0`.
The paper gives an explicit formula for `σσ′` (p. 3) but notes (Remark 1.1) that the explicit form
of `σ` is not important for its results; `σ` is therefore a general matrix with the paper's standing
ellipticity assumption. -/
structure Model (d : ℕ) where
  α : ℝ
  β : ℝ
  p : Fin d → ℝ
  v : Fin d → ℝ
  P : Matrix (Fin d) (Fin d) ℝ
  σ : Matrix (Fin d) (Fin d) ℝ
  hα : 0 < α
  hp_nonneg : ∀ i, 0 ≤ p i
  hp_sum : ∑ i, p i = 1
  hv : ∀ i, 0 < v i
  hP_nonneg : ∀ i j, 0 ≤ P i j
  hP_rowsum : ∀ i, ∑ j, P i j ≤ 1
  hP_diag : ∀ i, P i i = 0
  hP_inv : IsUnit (1 - P).det
  hζ : ∑ i, (((1 - Pᵀ) * diagonal v)⁻¹ *ᵥ p) i = 1
  hell : ∃ c : ℝ, 0 < c ∧ ∀ ξ : Fin d → ℝ, c * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ ((σ * σᵀ) *ᵥ ξ)

namespace Model

variable {d : ℕ}

/-- `R = (I − P′) diag(v)` (p. 2). -/
noncomputable def R (M : Model d) : Matrix (Fin d) (Fin d) ℝ :=
  (1 - M.Pᵀ) * diagonal M.v

/-- The piecewise-linear drift `g(x) = −βp − Rx + (R − αI)p (e′x)⁺` of (1.1), where
`e = (1, …, 1)′` and `y⁺ = max{0, y}` (p. 2). -/
noncomputable def drift (M : Model d) (x : EthierKurtz.SDEState d) : EthierKurtz.SDEState d :=
  WithLp.toLp 2 (-(M.β • M.p) - M.R *ᵥ WithLp.ofLp x
    + max 0 (∑ i, x i) • ((M.R - M.α • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ M.p))

/-- `C_op = ‖R‖_op + ‖(R − αI)pe′‖_op` (1.8), p. 8. -/
noncomputable def Cop (M : Model d) : ℝ :=
  opNorm M.R + opNorm ((M.R - M.α • (1 : Matrix (Fin d) (Fin d) ℝ)) * Matrix.of (fun i _ => M.p i))

/-- `C̃_op = C_op + ‖σσ′‖_HS + 1 + ‖R − αI‖_op + |β|` (1.9), p. 8. -/
noncomputable def Ctop (M : Model d) : ℝ :=
  M.Cop + hsNorm (M.σ * M.σᵀ) + 1 + opNorm (M.R - M.α • (1 : Matrix (Fin d) (Fin d) ℝ)) + |M.β|

end Model

end GPhNGIDiffusion.EMError
