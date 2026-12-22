import Mathlib

/-!
C. L. Fefferman, *Existence and smoothness of the Navier–Stokes equation*, Clay Mathematics
Institute Millennium Prize Problem description (2000), pp. 1–2.

The objects of equations (1)–(4), (6), (7): the unknown velocity `u(x,t) ∈ ℝⁿ` and pressure
`p(x,t) ∈ ℝ` for `x ∈ ℝⁿ`, `t ≥ 0`; the divergence; the admissible initial data `u⁰`; and the
notion of a "physically reasonable" solution (smooth, with bounded energy).  The external force
`f` is identically zero throughout, as in statement (A).

Conventions.  `Vec n` is `ℝⁿ` with its Euclidean norm.  A time-dependent vector field is a
function `u : ℝ → Vec n → Vec n`, so `u t` is the velocity field at time `t` and `u t x` is
Fefferman's `u(x,t)`.  The Laplacian `Δ` is Mathlib's Laplacian on real inner product spaces
(the sum of the second derivatives along an orthonormal basis, applied componentwise), and
`∇` is Mathlib's gradient.
-/

namespace NavierStokes

open scoped ContDiff InnerProductSpace Gradient
open Laplacian MeasureTheory

/-- Euclidean space `ℝⁿ`. -/
abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The `i`-th standard unit vector `e_i` of `ℝⁿ`. -/
noncomputable def e {n : ℕ} (i : Fin n) : Vec n := EuclideanSpace.single i 1

/-- Fefferman (2): the divergence `div v = ∑ᵢ ∂vᵢ/∂xᵢ` of a vector field `v : ℝⁿ → ℝⁿ`,
computed from the Fréchet derivative: `∂vᵢ/∂xᵢ (x) = (Dv(x) e_i)_i`. -/
noncomputable def div {n : ℕ} (v : Vec n → Vec n) (x : Vec n) : ℝ :=
  ∑ i, fderiv ℝ v x (e i) i

/-- `|∇v|² = ∑ᵢ ∑ⱼ (∂vᵢ/∂xⱼ)²`, the squared Frobenius norm of the Jacobian of `v` at `x`,
written as `∑ⱼ ‖Dv(x) e_j‖²`. -/
noncomputable def gradNormSq {n : ℕ} (v : Vec n → Vec n) (x : Vec n) : ℝ :=
  ∑ j, ‖fderiv ℝ v x (e j)‖ ^ 2

/-- Fefferman's admissible initial data: `u⁰` is a `C^∞` divergence-free vector field on `ℝⁿ`
satisfying the decay condition (4):
`|∂ₓ^α u⁰(x)| ≤ C_{αK} (1 + |x|)^{-K}` on `ℝⁿ`, for any `α` and `K`.
The multi-index bound is recorded through the norm of the `k`-th Fréchet derivative,
in the equivalent form `(1 + |x|)^K ‖D^k u⁰(x)‖ ≤ C_{kK}`. -/
structure IsInitialData {n : ℕ} (u₀ : Vec n → Vec n) : Prop where
  smooth : ContDiff ℝ ∞ u₀
  divFree : ∀ x, div u₀ x = 0
  decay : ∀ k K : ℕ, ∃ C : ℝ, ∀ x, (1 + ‖x‖) ^ K * ‖iteratedFDeriv ℝ k u₀ x‖ ≤ C

/-- `(u, p)` is a physically reasonable solution of the Navier–Stokes equations with viscosity
`ν`, zero external force and initial datum `u₀`, on the set `S ⊆ ℝ` of times (`S = [0, ∞)` or
`S = [0, T)`).  The fields are:

* `smooth_u`, `smooth_p`: Fefferman (6), `p, u ∈ C^∞(ℝⁿ × S)`, i.e. the maps
  `(t, x) ↦ u(x,t)` and `(t, x) ↦ p(x,t)` are `C^∞` on `S × ℝⁿ` (up to the boundary of `S`);
* `momentum`: Fefferman (1) with `f ≡ 0`, at every time `t ∈ S` with `t > 0` and every `x`:
  `∂u/∂t + ∑ⱼ uⱼ ∂u/∂xⱼ = ν Δu − ∇p`, where `∑ⱼ uⱼ ∂u/∂xⱼ` is the derivative of `u(·,t)` at
  `x` in the direction `u(x,t)`;
* `divFree`: Fefferman (2), `div u(·,t) = 0` for every `t ∈ S`;
* `initial`: Fefferman (3), `u(x,0) = u⁰(x)`;
* `boundedEnergy`: Fefferman (7), `∫_{ℝⁿ} |u(x,t)|² dx < C` for all `t ∈ S`, with the
  integral taken as a Lebesgue integral in `[0, ∞]` (so it is `∞` when `u(·,t) ∉ L²`). -/
structure IsSolutionOn {n : ℕ} (ν : ℝ) (u₀ : Vec n → Vec n)
    (u : ℝ → Vec n → Vec n) (p : ℝ → Vec n → ℝ) (S : Set ℝ) : Prop where
  smooth_u : ContDiffOn ℝ ∞ (Function.uncurry u) (S ×ˢ Set.univ)
  smooth_p : ContDiffOn ℝ ∞ (Function.uncurry p) (S ×ˢ Set.univ)
  momentum : ∀ t ∈ S, 0 < t → ∀ x,
    deriv (fun s => u s x) t + fderiv ℝ (u t) x (u t x) = ν • Δ (u t) x - ∇ (p t) x
  divFree : ∀ t ∈ S, ∀ x, div (u t) x = 0
  initial : u 0 = u₀
  boundedEnergy : ∃ C : ℝ, ∀ t ∈ S, ∫⁻ x, ‖u t x‖ₑ ^ 2 < ENNReal.ofReal C

/-- `(u, p)` is a physically reasonable solution on `ℝⁿ × [0, ∞)`: Fefferman's (1), (2), (3),
(6), (7) with `f ≡ 0`. -/
def IsSolution {n : ℕ} (ν : ℝ) (u₀ : Vec n → Vec n)
    (u : ℝ → Vec n → Vec n) (p : ℝ → Vec n → ℝ) : Prop :=
  IsSolutionOn ν u₀ u p (Set.Ici 0)

end NavierStokes
