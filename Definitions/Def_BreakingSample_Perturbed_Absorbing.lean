import Mathlib
import Definitions.Def_BreakingSample_Perturbed_Model

namespace BreakingSample.Perturbed

/-- The kernel of the (s,a)-absorbing MDP `M_{s,a,u}` of (39), arXiv:2005.12900v8, p. 15: the row `(s,a)`
becomes the point mass at `s`; every other row is that of `P`. -/
def absorbKernel {S A : Type*} [DecidableEq S] [DecidableEq A] (P : S → A → S → ℝ) (s : S) (a : A) :
    S → A → S → ℝ :=
  fun s₁ a₁ s₂ => if s₁ = s ∧ a₁ = a then (if s₂ = s then 1 else 0) else P s₁ a₁ s₂

/-- The reward of `M_{s,a,u}` (p. 15): `u` at `(s,a)`, unchanged elsewhere. -/
def absorbReward {S A : Type*} [DecidableEq S] [DecidableEq A] (r : S → A → ℝ) (s : S) (a : A)
    (u : ℝ) : S → A → ℝ :=
  fun s₁ a₁ => if s₁ = s ∧ a₁ = a then u else r s₁ a₁

/-- The net (42), p. 16: `{−n ε, …, −ε, 0, ε, …, n ε}` for the largest integer `n` with
`n ε < 1/(1−γ)`. -/
def epsNet (γ ε : ℝ) : Set ℝ :=
  {u | ∃ k : ℤ, u = k * ε ∧ |(k : ℝ)| * ε < 1 / (1 - γ)}

/-- The separation event `B_ω` of (41), p. 16, for the MDP `(P, r, γ)`: at every state one action beats
every other action by at least `ω` in `Q⋆`. -/
def IsSeparated {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] [Nonempty A]
    (P : S → A → S → ℝ) (r : S → A → ℝ) (γ ω : ℝ) : Prop :=
  ∀ s, ∃ a₀, ∀ a, a ≠ a₀ → optQ P r γ s a + ω ≤ optQ P r γ s a₀

end BreakingSample.Perturbed
