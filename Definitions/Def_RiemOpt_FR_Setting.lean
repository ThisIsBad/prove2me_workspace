import Mathlib
import Definitions.Def_RiemOpt_BFGS_Setting

open Bundle Manifold
open scoped ContDiff

namespace RiemOpt.FR

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- `grad` is a Riemannian gradient field of `f` (p. 599): `∇f(x) ∈ T_xM` is the Riesz
representative of `Df(x)`, i.e. `g_x(∇f(x), v) = RiemOpt.BFGS.Df(x)v` for all `v ∈ T_xM`. -/
def IsGradient (f : M → ℝ) (grad : (x : M) → TangentSpace 𝓘(ℝ, E) x) : Prop :=
  ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x), inner ℝ (grad x) v = RiemOpt.BFGS.Df f x v

/-- The strong RiemOpt.BFGS.Wolfe conditions (pp. 600–601): (1a) together with (2),
`|RiemOpt.BFGS.Df(R_x(αp)) T^{R_x}_{x,R_x(αp)} p| ≤ −c₂ RiemOpt.BFGS.Df(x)p`. -/
def StrongWolfe (f : M → ℝ) (R : (x : M) → TangentSpace 𝓘(ℝ, E) x → M) (c₁ c₂ : ℝ) (x : M)
    (p : TangentSpace 𝓘(ℝ, E) x) (α : ℝ) : Prop :=
  f (R x (α • p)) ≤ f x + c₁ * α * RiemOpt.BFGS.Df f x p ∧
    |RiemOpt.BFGS.Df f (R x (α • p)) (RiemOpt.BFGS.transport R x (α • p) p)| ≤ -(c₂ * RiemOpt.BFGS.Df f x p)

/-- The transported previous direction `T^{R_{x_k}}_{x_k,x_{k+1}} p_k = DR_{x_k}(α_k p_k) p_k`
(p. 610), read as a vector of `T_{x_{k+1}}M`. This reading is meaningful because a run always
carries the equation `x_{k+1} = R_{x_k}(α_k p_k)` (see `IsFRRun.step`); in particular its norm
below is the Riemannian norm of `T_{x_{k+1}}M`. -/
noncomputable def transportedDir (R : (x : M) → TangentSpace 𝓘(ℝ, E) x → M) (x : ℕ → M)
    (p : (k : ℕ) → TangentSpace 𝓘(ℝ, E) (x k)) (α : ℕ → ℝ) (k : ℕ) :
    TangentSpace 𝓘(ℝ, E) (x (k + 1)) :=
  RiemOpt.BFGS.transport R (x k) (α k • p k) (p k)

/-- The angle between the search direction and the negative gradient (p. 601):
`cos θ_k = −RiemOpt.BFGS.Df(x_k)p_k / (‖RiemOpt.BFGS.Df(x_k)‖_{x_k} ‖p_k‖_{x_k})`. -/
noncomputable def cosTheta (f : M → ℝ) (x : ℕ → M) (p : (k : ℕ) → TangentSpace 𝓘(ℝ, E) (x k))
    (k : ℕ) : ℝ :=
  -RiemOpt.BFGS.Df (E := E) f (x k) (p k) / (‖RiemOpt.BFGS.Df (E := E) f (x k)‖ * ‖p k‖)

/-- A run of Algorithm 1 (p. 600) with descent directions and RiemOpt.BFGS.Wolfe step lengths (1a), (1b),
`0 < c₁ < c₂ < 1`, for a fixed retraction family `R`:
`x (k+1) = R_{x_k}(α_k p_k)`, `α_k > 0`, `Df(x_k)p_k < 0`, and `f` is differentiable. -/
structure IsWolfeRun (f : M → ℝ) (R : (x : M) → TangentSpace 𝓘(ℝ, E) x → M) (c₁ c₂ : ℝ)
    (x : ℕ → M) (p : (k : ℕ) → TangentSpace 𝓘(ℝ, E) (x k)) (α : ℕ → ℝ) : Prop where
  isRetraction : RiemOpt.BFGS.IsRetraction R
  differentiable : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f
  c₁_pos : 0 < c₁
  c₁_lt_c₂ : c₁ < c₂
  c₂_lt_one : c₂ < 1
  step : ∀ k, x (k + 1) = R (x k) (α k • p k)
  step_pos : ∀ k, 0 < α k
  descent : ∀ k, RiemOpt.BFGS.Df (E := E) f (x k) (p k) < 0
  wolfe : ∀ k, RiemOpt.BFGS.Wolfe f R c₁ c₂ (x k) (p k) (α k)

/-- A non-terminating run of Algorithm 1 with the Fletcher–Reeves search direction and strong
RiemOpt.BFGS.Wolfe step lengths (p. 610), `0 < c₁ < c₂ < 1`, for a fixed retraction family `R` and a gradient
field `grad` of `f`:
* `x (k+1) = R_{x_k}(α_k p_k)` with `α_k > 0`, and `α_k` satisfies (1a) and (2);
* `p_0 = −∇f(x_0)` (`β_0 = 0`) and
  `p_{k+1} = −∇f(x_{k+1}) + β_{k+1} T^{R_{x_k}}_{x_k,x_{k+1}} p_k`,
  `β_{k+1} = ‖RiemOpt.BFGS.Df(x_{k+1})‖² / ‖RiemOpt.BFGS.Df(x_k)‖²`;
* `f` is differentiable and `Df(x_k) ≠ 0` for all `k` (the algorithm never stops).
Descent of `p_k` is not assumed. -/
structure IsFRRun (f : M → ℝ) (R : (x : M) → TangentSpace 𝓘(ℝ, E) x → M)
    (grad : (x : M) → TangentSpace 𝓘(ℝ, E) x) (c₁ c₂ : ℝ)
    (x : ℕ → M) (p : (k : ℕ) → TangentSpace 𝓘(ℝ, E) (x k)) (α : ℕ → ℝ) : Prop where
  isRetraction : RiemOpt.BFGS.IsRetraction R
  differentiable : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f
  isGradient : IsGradient f grad
  c₁_pos : 0 < c₁
  c₁_lt_c₂ : c₁ < c₂
  c₂_lt_one : c₂ < 1
  step : ∀ k, x (k + 1) = R (x k) (α k • p k)
  step_pos : ∀ k, 0 < α k
  strongWolfe : ∀ k, StrongWolfe f R c₁ c₂ (x k) (p k) (α k)
  dir_zero : p 0 = -grad (x 0)
  dir_succ : ∀ k, p (k + 1) = -grad (x (k + 1)) +
    (‖RiemOpt.BFGS.Df (E := E) f (x (k + 1))‖ ^ 2 / ‖RiemOpt.BFGS.Df (E := E) f (x k)‖ ^ 2) • transportedDir R x p α k
  nonstationary : ∀ k, RiemOpt.BFGS.Df (E := E) f (x k) ≠ 0

/-- The pull-backs `f_{R_{x_k}}` are Lipschitz continuously differentiable on `span{p_k}` with
uniform Lipschitz constant `L` (Theorem 2, p. 601). On the line `span{p_k}` the pull-back is
`h_k(t) = f(R_{x_k}(t p_k))`; its derivative at `s p_k`, as a functional on `span{p_k}`, has norm
`|h_k'(s)| / ‖p_k‖`, so the condition reads: `h_k` is differentiable and
`|h_k'(s) − h_k'(t)| ≤ L |s − t| ‖p_k‖²` for all `s, t ∈ ℝ`. -/
def LineLipschitz (f : M → ℝ) (R : (x : M) → TangentSpace 𝓘(ℝ, E) x → M) (x : ℕ → M)
    (p : (k : ℕ) → TangentSpace 𝓘(ℝ, E) (x k)) (L : ℝ) : Prop :=
  ∀ k, Differentiable ℝ (fun t : ℝ ↦ f (R (x k) (t • p k))) ∧
    ∀ s t : ℝ, |deriv (fun r : ℝ ↦ f (R (x k) (r • p k))) s -
        deriv (fun r : ℝ ↦ f (R (x k) (r • p k))) t| ≤ L * |s - t| * ‖p k‖ ^ 2

end RiemOpt.FR
