import Mathlib
import Definitions.Def_PGLandscape_Closure_MDP

namespace PGLandscape.Closure

open MeasureTheory ProbabilityTheory

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- A stationary point (Definition 1, p. 8) of `f` on `X ⊆ ℝ^d`: `x ∈ X`, `f` is differentiable at
`x`, and `⟨x' − x, ∇f(x)⟩ ≥ 0` for every `x' ∈ X`. -/
def IsStationary {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (X : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  x ∈ X ∧ DifferentiableAt ℝ f x ∧ ∀ x' ∈ X, 0 ≤ inner ℝ (x' - x) (gradient f x)

/-- `(c, µ)`-gradient dominance over `X` (Definition 2, (8), p. 9): `c > 0`, `µ ≥ 0`, and for every
`x ∈ X`, `f` is differentiable at `x` and
`min_{x' ∈ X} f(x') ≥ f(x) + min_{x' ∈ X} [c ⟨∇f(x), x' − x⟩ + (µ/2) ‖x − x'‖₂²]`,
written without real infima: every lower bound `m` of the bracket over `X` satisfies
`f(x) + m ≤ f(y)` for every `y ∈ X`. -/
def IsGradDominated {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (X : Set (EuclideanSpace ℝ (Fin d)))
    (c μ : ℝ) : Prop :=
  0 < c ∧ 0 ≤ μ ∧ ∀ x ∈ X, DifferentiableAt ℝ f x ∧ ∀ y ∈ X, ∀ m : ℝ,
    (∀ x' ∈ X, m ≤ c * inner ℝ (gradient f x) (x' - x) + μ / 2 * ‖x - x'‖ ^ 2) → f x + m ≤ f y

/-- The parameterized policy class `Π_Θ = {π_θ : θ ∈ Θ}` (p. 6): `Θ ⊂ ℝ^d` is convex, the
parameterization `θ ↦ π_θ` is given on all of `ℝ^d` (Condition 0 differentiates at points near `Θ`),
and `π_θ ∈ Π` for `θ ∈ Θ`. -/
def IsPolicyClass {d : ℕ} (M : MDP S A) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (πθ : EuclideanSpace ℝ (Fin d) → MPolicy S A) : Prop :=
  Convex ℝ Θ ∧ ∀ θ ∈ Θ, IsFeasible M (πθ θ)

/-- The policy gradient objective in the parameter, `ℓ(θ) = ℓ(π_θ)` (p. 6). -/
noncomputable def lossParam {d : ℕ} (M : MDP S A) (πθ : EuclideanSpace ℝ (Fin d) → MPolicy S A)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  loss M (πθ θ)

/-- The single-period objective `θ̄ ↦ B(θ̄ | η_{π_θ}, J_{π_θ})` of the policy `π_θ`. -/
noncomputable def piObjective {d : ℕ} (M : MDP S A) (πθ : EuclideanSpace ℝ (Fin d) → MPolicy S A)
    (θ θbar : EuclideanSpace ℝ (Fin d)) : ℝ :=
  bellmanObj M (πθ θbar).1 (occupancy M (πθ θ)) (costToGo M (πθ θ))

/-- Condition 0 (Differentiability, p. 13), in the joint form the proof of Lemma 6 (p. 39) uses: for each
`θ ∈ Θ`, `(θ̄, θ') ↦ B(θ̄ | η_{π_θ'}, J_{π_θ})` is continuously differentiable on an open set containing
`(θ, θ)`. Its two partial maps at `(θ, θ)` are the two functions of the printed Condition 0. -/
def Condition0 {d : ℕ} (M : MDP S A) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (πθ : EuclideanSpace ℝ (Fin d) → MPolicy S A) : Prop :=
  ∀ θ ∈ Θ, ∃ U : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)), IsOpen U ∧ (θ, θ) ∈ U ∧
    ContDiffOn ℝ 1
      (fun p => bellmanObj M (πθ p.1).1 (occupancy M (πθ p.2)) (costToGo M (πθ θ))) U

/-- Condition 1 (Closure under policy improvement, p. 13): for each `π ∈ Π_Θ` there is `π⁺ ∈ Π_Θ`
with `B(π⁺ | η_π, J_π) = min_{π' ∈ Π} B(π' | η_π, J_π)`. -/
def Condition1 {d : ℕ} (M : MDP S A) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (πθ : EuclideanSpace ℝ (Fin d) → MPolicy S A) : Prop :=
  ∀ θ ∈ Θ, ∃ θplus ∈ Θ, ∀ π' : MPolicy S A, IsFeasible M π' →
    piObjective M πθ θ θplus ≤ bellmanObj M π'.1 (occupancy M (πθ θ)) (costToGo M (πθ θ))

/-- Condition 2.A (p. 14): for each `π ∈ Π_Θ`, `θ̄ ↦ B(θ̄ | η_π, J_π)` has no suboptimal stationary
points on `Θ`. -/
def Condition2A {d : ℕ} (M : MDP S A) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (πθ : EuclideanSpace ℝ (Fin d) → MPolicy S A) : Prop :=
  ∀ θ ∈ Θ, ∀ θbar, IsStationary (piObjective M πθ θ) Θ θbar →
    ∀ θ' ∈ Θ, piObjective M πθ θ θbar ≤ piObjective M πθ θ θ'

/-- Condition 2.B (p. 14): for each `π ∈ Π_Θ`, `θ̄ ↦ B(θ̄ | η_π, J_π)` is `(c, µ)`-gradient dominated
over `Θ`. -/
def Condition2B {d : ℕ} (M : MDP S A) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (πθ : EuclideanSpace ℝ (Fin d) → MPolicy S A) (c μ : ℝ) : Prop :=
  ∀ θ ∈ Θ, IsGradDominated (piObjective M πθ θ) Θ c μ

/-- `κ` satisfies (13) (Definition 3, p. 16): `‖J − J*‖_{1,ρ} ≤ κ/(1−γ) ‖J − TJ‖_{1,ρ}` for every
`J ∈ J_Θ`, with `J* = J_{π*}`. The effective concentrability coefficient `κ_ρ` is the smallest such
scalar, so "`κ_ρ ≤ κ`" is exactly `IsConcBound … κ`. -/
def IsConcBound {d : ℕ} (M : MDP S A) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (πθ : EuclideanSpace ℝ (Fin d) → MPolicy S A) (πstar : MPolicy S A) (κ : ℝ) : Prop :=
  ∀ θ ∈ Θ, ∫ s, |costToGo M (πθ θ) s - costToGo M πstar s| ∂M.ρ ≤
    κ / (1 - M.γ) * ∫ s, |costToGo M (πθ θ) s - bellmanOpt M (costToGo M (πθ θ)) s| ∂M.ρ

end PGLandscape.Closure
