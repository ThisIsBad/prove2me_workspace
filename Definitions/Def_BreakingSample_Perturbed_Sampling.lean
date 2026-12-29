import Mathlib

namespace BreakingSample.Perturbed

open MeasureTheory

/-- A data set of the generative model (§2.1, p. 5): for each pair `(s,a)`, `N` next states
`s^i_{s,a}`, `i = 1, …, N` (here indexed by `Fin N`). -/
abbrev Samples (S A : Type*) (N : ℕ) : Type _ := S → A → Fin N → S

/-- The empirical kernel (3), p. 5: `P̂(s'|s,a) = (1/N) ∑ᵢ 1{s^i_{s,a} = s'}`. -/
noncomputable def empKernel {S A : Type*} [DecidableEq S] {N : ℕ} (x : Samples S A N)
    (s : S) (a : A) (s' : S) : ℝ :=
  ((Finset.univ.filter (fun i => x s a i = s')).card : ℝ) / N

/-- The probability of the data set `x` when all samples are independent and `s^i_{s,a} ∼ P(·|s,a)`. -/
noncomputable def sampleWeight {S A : Type*} [Fintype S] [Fintype A] {N : ℕ}
    (P : S → A → S → ℝ) (x : Samples S A N) : ℝ :=
  ∏ s, ∏ a, ∏ i, P s a (x s a i)

/-- The probability `ℙ(E)` of an event `E` of the data set. -/
noncomputable def sampleProb {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (P : S → A → S → ℝ) (N : ℕ) (E : Samples S A N → Prop) : ℝ := by
  classical exact ∑ x : Samples S A N, if E x then sampleWeight P x else 0

/-- The law `Unif(0, ξ)` of the threshold `ς` in (10), p. 8. -/
noncomputable def unifInterval (ξ : ℝ) : Measure ℝ :=
  ProbabilityTheory.cond volume (Set.Icc 0 ξ)

/-- The law of the perturbation `ζ = (ζ(s,a))` of (8), p. 7, and (45), p. 17: independent `Unif(0, ξ)`
entries, i.e. the uniform law on the cube `[0, ξ]^{S×A}`. -/
noncomputable def unifCube (S A : Type*) [Fintype S] [Fintype A] (ξ : ℝ) : Measure (S → A → ℝ) :=
  ProbabilityTheory.cond volume (Set.univ.pi fun _ : S => Set.univ.pi fun _ : A => Set.Icc 0 ξ)

/-- The probability of an event `E` of the data set and of an independent auxiliary draw `z ∼ μ`:
`∑_x ℙ(x) · μ{z | E x z}`. For a non-measurable section `μ` is the outer measure, so a bound
`jointProb … ≤ δ` on a failure event is never weaker than the measurable statement. -/
noncomputable def jointProb {S A Z : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    [MeasurableSpace Z] (P : S → A → S → ℝ) (N : ℕ) (μ : Measure Z)
    (E : Samples S A N → Z → Prop) : ℝ :=
  ∑ x : Samples S A N, sampleWeight P x * (μ {z | E x z}).toReal

end BreakingSample.Perturbed
