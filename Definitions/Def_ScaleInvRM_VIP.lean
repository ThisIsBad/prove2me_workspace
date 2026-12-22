import Mathlib
import Definitions.Def_ScaleInvRM_Basic

namespace ScaleInvRM

/-!
# Section 5: ε-VIP, the weighted Minty property and Assumptions 5.2–5.4, 5.6

Zhang, Anagnostides and Sandholm, arXiv:2510.04407v3, Section 5.1, pp. 10–13 (PDF 12–15):
the ε-approximate variational inequality problem, Assumption 5.1 (weighted Minty property),
Assumption 5.2 (protocol), Assumption 5.3 (scale-invariant RVU bound), Assumption 5.4 (no movement
until nonzero utility) and Assumption 5.6 (one-step improvement).

**Formalization Note.**
* Players are a finite type `ι`; player `i` has the strategy set `X i ⊆ ℝ^{d i}` (vectors
  `Fin (d i) → ℝ`); a joint point is `x : (i : ι) → Fin (d i) → ℝ` and `jointSet X` is
  `X = X₁ × ⋯ × Xₙ`. `F : Joint d → Joint d` is the operator, `F x i` its block `F_i(x)`.
* Norms are Euclidean (footnote 3 leaves them unspecified up to constants): per block `l2`, and
  `jnorm z = √(∑ᵢ ‖zᵢ‖₂²)` on joint vectors. `LipschitzOnJoint X F` is Lipschitz continuity of `F`
  on `X` in this norm.
* Utility-maximization sign convention (footnote 2): `x` is an ε-VIP solution if `x ∈ X` and
  `⟨F(x), x' − x⟩ = ∑ᵢ ⟨Fᵢ(x), x'ᵢ − xᵢ⟩ ≤ ε` for all `x' ∈ X`.
* Assumptions 5.3, 5.4 and 5.6 are properties of **one regret minimizer's run**, given as the
  pre-iterates `x̃(t)` (`xt`), predictions `m(t)`, iterates `x(t)` and utilities `u(t)` on a set
  `Xi`; the theorems apply them to every player `i`. `≲` and `≳` hide constants that do not depend on
  the horizon `T` (p. 10, PDF 12; p. 15, PDF 17); they are existential constants chosen after the
  run and before `T`.
  - `RVUBound` (Assumption 5.3): `∃ C > 0, ∃ β > 0, ∀ T, Reg(T) ≤ C·√(∑_{t ≤ T} ‖u(t) − m(t)‖²) −
    β ∑_{t ≤ T} ‖x(t) − x̃(t)‖²`. (`≲` applied to the right side `√(…) − β∑…` gives
    `C√(…) − Cβ∑…`, which is this form with `β := Cβ`.)
  - `NoMovementUntilNonzero` (Assumption 5.4): the start `x̃(1)` is in the **relative interior** of
    `Xi` (the paper asks `Xi` full-dimensional and `x̃(1) ∈ int Xi`); at every round `t ≥ 1`, if
    `u(τ) = 0` for all `τ < t` then `m(t) = 0` and `x(t) = x̃(t) = x̃(1)`, otherwise
    `m(t) = Fᵢ(x̃(t))`, passed as `f t`.
  - `OneStepImprovement` (Assumption 5.6): `∃ c > 0, ∀ T, ∀ t ∈ [1, T]`,
    `c · max_{x' ∈ Xi} ⟨m(t), x' − x̃(t)⟩ ≤ ‖x(t) − x̃(t)‖ · √(∑_{τ=1}^T ‖u(τ) − m(τ)‖²)`. The
    printed denominator `√(∑_{t=1}^T ‖u(t) − m(t)‖²)` reuses the free index `t` as the bound
    variable; it is read as the sum over the horizon `τ = 1, …, T`, in multiplied-out form.
* `regret`, `sSup` of a continuous linear function over `Xi`: the theorems assume each `Xi`
  nonempty and compact.
-/

open Finset

/-- Joint points `x = (x₁, …, xₙ)`, `xᵢ ∈ ℝ^{d i}`. -/
abbrev Joint {ι : Type} (d : ι → ℕ) : Type := (i : ι) → Fin (d i) → ℝ

/-- The Euclidean norm `√(∑ᵢ ‖zᵢ‖₂²)` of a joint vector. -/
noncomputable def jnorm {ι : Type} [Fintype ι] {d : ι → ℕ} (z : Joint d) : ℝ :=
  Real.sqrt (∑ i, ∑ k, z i k ^ 2)

/-- The product set `X = X₁ × ⋯ × Xₙ`. -/
def jointSet {ι : Type} {d : ι → ℕ} (X : (i : ι) → Set (Fin (d i) → ℝ)) : Set (Joint d) :=
  {x | ∀ i, x i ∈ X i}

/-- `F` is Lipschitz on `X` (Euclidean norms). -/
def LipschitzOnJoint {ι : Type} [Fintype ι] {d : ι → ℕ} (X : (i : ι) → Set (Fin (d i) → ℝ))
    (F : Joint d → Joint d) : Prop :=
  ∃ L : ℝ, ∀ x ∈ jointSet X, ∀ y ∈ jointSet X, jnorm (F x - F y) ≤ L * jnorm (x - y)

/-- `x` is an `ε`-approximate VIP solution: `x ∈ X` and `∑ᵢ ⟨Fᵢ(x), x'ᵢ − xᵢ⟩ ≤ ε` for all `x' ∈ X`. -/
def IsApproxVIPSol {ι : Type} [Fintype ι] {d : ι → ℕ} (X : (i : ι) → Set (Fin (d i) → ℝ))
    (F : Joint d → Joint d) (ε : ℝ) (x : Joint d) : Prop :=
  x ∈ jointSet X ∧ ∀ x' ∈ jointSet X, ∑ i, dot (F x i) (x' i - x i) ≤ ε

/-- **Assumption 5.1 (weighted Minty property).** There are weights `wᵢ > 0` and a point `x* ∈ X`
with `∑ᵢ wᵢ ⟨Fᵢ(x), x*ᵢ − xᵢ⟩ ≥ 0` for all `x ∈ X`. -/
def WeightedMinty {ι : Type} [Fintype ι] {d : ι → ℕ} (X : (i : ι) → Set (Fin (d i) → ℝ))
    (F : Joint d → Joint d) : Prop :=
  ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ ∃ xs ∈ jointSet X, ∀ x ∈ jointSet X,
    0 ≤ ∑ i, w i * dot (F x i) (xs i - x i)

/-- **Assumption 5.2 (protocol).** At every round `t ≥ 1` the pre-iterate `x̃(t)` and the iterate
`x(t)` lie in `X`, and the utility is `u(t) = F(x(t))`. (The predictions `m(t)` are arbitrary
vectors.) -/
def Protocol {ι : Type} {d : ι → ℕ} (X : (i : ι) → Set (Fin (d i) → ℝ)) (F : Joint d → Joint d)
    (xt x u : ℕ → Joint d) : Prop :=
  ∀ t : ℕ, 1 ≤ t → xt t ∈ jointSet X ∧ x t ∈ jointSet X ∧ u t = F (x t)

/-- **Assumption 5.3 (scale-invariant RVU bound)** for one regret minimizer on `Xi`:
`Reg(T) ≲ √(∑_{t=1}^T ‖u(t) − m(t)‖²) − β ∑_{t=1}^T ‖x(t) − x̃(t)‖²` with time-independent constants. -/
def RVUBound {E : Type} [Fintype E] (Xi : Set (E → ℝ)) (xt m x u : ℕ → E → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ β : ℝ, 0 < β ∧ ∀ T : ℕ,
    regret Xi x u T ≤ C * Real.sqrt (∑ t ∈ Icc 1 T, l2 (u t - m t) ^ 2) -
      β * ∑ t ∈ Icc 1 T, l2 (x t - xt t) ^ 2

/-- **Assumption 5.4 (no movement until nonzero utility)** for one regret minimizer on `Xi`, with
`f t = Fᵢ(x̃(t))`: the start `x̃(1)` lies in the relative interior of `Xi`; while every past utility is
`0` the prediction is `0` and `x(t) = x̃(t) = x̃(1)`; afterwards `m(t) = Fᵢ(x̃(t))`. -/
def NoMovementUntilNonzero {E : Type} [Fintype E] (Xi : Set (E → ℝ)) (xt m x u f : ℕ → E → ℝ) :
    Prop :=
  xt 1 ∈ intrinsicInterior ℝ Xi ∧
  ∀ t : ℕ, 1 ≤ t →
    ((∀ τ : ℕ, 1 ≤ τ → τ < t → u τ = 0) → m t = 0 ∧ x t = xt 1 ∧ xt t = xt 1) ∧
    (¬ (∀ τ : ℕ, 1 ≤ τ → τ < t → u τ = 0) → m t = f t)

/-- **Assumption 5.6 (one-step improvement)** for one regret minimizer on `Xi`:
`‖x(t) − x̃(t)‖ ≳ max_{x' ∈ Xi} ⟨m(t), x' − x̃(t)⟩ / √(∑_{τ=1}^T ‖u(τ) − m(τ)‖²)` for every horizon
`T` and round `t ≤ T`, in multiplied-out form with a time-independent `c > 0`. -/
def OneStepImprovement {E : Type} [Fintype E] (Xi : Set (E → ℝ)) (xt m x u : ℕ → E → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ T t : ℕ, 1 ≤ t → t ≤ T →
    c * sSup ((fun x' : E → ℝ => dot (m t) (x' - xt t)) '' Xi) ≤
      l2 (x t - xt t) * Real.sqrt (∑ τ ∈ Icc 1 T, l2 (u τ - m τ) ^ 2)

end ScaleInvRM
