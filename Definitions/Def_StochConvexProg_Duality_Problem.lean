import Mathlib

open MeasureTheory

namespace StochConvexProg.Duality

/-- Rockafellar–Wets (1976), pp. 173–174: the data of the two-stage stochastic convex program and the
standing assumptions "in force throughout the paper" (p. 174). Lean index `i : Fin m` is the paper's
`i + 1`; `f₁₀`, `f₂₀` are the cost functions (index 0). -/
structure Problem (S : Type*) [MeasurableSpace S] (σ : Measure S) (n₁ n₂ m₁ m₂ : ℕ) where
  C₁ : Set (Fin n₁ → ℝ)
  C₂ : Set (Fin n₂ → ℝ)
  f₁₀ : (Fin n₁ → ℝ) → ℝ
  f₁ : Fin m₁ → (Fin n₁ → ℝ) → ℝ
  f₂₀ : S → (Fin n₁ → ℝ) → (Fin n₂ → ℝ) → ℝ
  f₂ : Fin m₂ → S → (Fin n₁ → ℝ) → (Fin n₂ → ℝ) → ℝ
  C₁_convex : Convex ℝ C₁
  C₁_closed : IsClosed C₁
  C₁_nonempty : C₁.Nonempty
  C₂_convex : Convex ℝ C₂
  C₂_closed : IsClosed C₂
  C₂_nonempty : C₂.Nonempty
  f₁₀_convex : ConvexOn ℝ Set.univ f₁₀
  f₁_convex : ∀ i, ConvexOn ℝ Set.univ (f₁ i)
  f₂₀_convex : ∀ s, ConvexOn ℝ Set.univ (fun x : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) => f₂₀ s x.1 x.2)
  f₂_convex : ∀ i s, ConvexOn ℝ Set.univ (fun x : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) => f₂ i s x.1 x.2)
  f₂₀_measurable : ∀ x₁ x₂, Measurable (fun s => f₂₀ s x₁ x₂)
  f₂₀_integrable : ∀ x₁ x₂, Integrable (fun s => f₂₀ s x₁ x₂) σ
  f₂_measurable : ∀ i x₁ x₂, Measurable (fun s => f₂ i s x₁ x₂)
  f₂_bounded : ∀ i x₁ x₂, ∃ B : ℝ, ∀ s, |f₂ i s x₁ x₂| ≤ B

/-- p. 174: `X = Rⁿ¹ × ℒ^∞_{n₂}`. -/
abbrev XSpace {S : Type*} [MeasurableSpace S] (σ : Measure S) (n₁ n₂ : ℕ) :=
  (Fin n₁ → ℝ) × Lp (Fin n₂ → ℝ) ⊤ σ

/-- p. 174: `U = R^{m₁} × ℒ^∞_{m₂}`. -/
abbrev USpace {S : Type*} [MeasurableSpace S] (σ : Measure S) (m₁ m₂ : ℕ) :=
  (Fin m₁ → ℝ) × Lp (Fin m₂ → ℝ) ⊤ σ

/-- (1.4)–(1.5), pp. 174–175: `x` satisfies the constraints perturbed by `u`, the second-stage ones
almost surely. -/
def Problem.Feasible {S : Type*} [MeasurableSpace S] {σ : Measure S} {n₁ n₂ m₁ m₂ : ℕ}
    (pr : Problem S σ n₁ n₂ m₁ m₂) (x : XSpace σ n₁ n₂) (u : USpace σ m₁ m₂) : Prop :=
  x.1 ∈ pr.C₁ ∧ (∀ i, pr.f₁ i x.1 ≤ u.1 i) ∧
    ∀ᵐ s ∂σ, x.2 s ∈ pr.C₂ ∧ ∀ i, pr.f₂ i s x.1 (x.2 s) ≤ u.2 s i

/-- pp. 174–175: `F(x, u)` is the expected cost (1.3) if (1.4)–(1.5) hold, `+∞` otherwise. -/
noncomputable def Problem.F {S : Type*} [MeasurableSpace S] {σ : Measure S} {n₁ n₂ m₁ m₂ : ℕ}
    (pr : Problem S σ n₁ n₂ m₁ m₂) (x : XSpace σ n₁ n₂) (u : USpace σ m₁ m₂) : EReal := by
  classical
  exact if pr.Feasible x u then ((pr.f₁₀ x.1 + ∫ s, pr.f₂₀ s x.1 (x.2 s) ∂σ : ℝ) : EReal) else ⊤

end StochConvexProg.Duality
