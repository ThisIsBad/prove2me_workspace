import Mathlib

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped MeasureTheory

namespace GenEllipPot.Potential

/-- The information at time `t` together with the unknown parameter. -/
def condSigma {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (F : Filtration ℕ (inferInstance : MeasurableSpace Ω))
    (Θ : Ω → Fin d → ℝ) (t : ℕ) : MeasurableSpace Ω :=
  F t ⊔ MeasurableSpace.comap Θ inferInstance

/-- The conditional covariance matrix of the parameter, entry by entry. -/
def postCov {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (F : Filtration ℕ (inferInstance : MeasurableSpace Ω))
    (Θ : Ω → Fin d → ℝ) (t : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => μ[fun ω' =>
    (Θ ω' i - μ[fun x => Θ x i | F t] ω') *
    (Θ ω' j - μ[fun x => Θ x j | F t] ω') | F t] ω

/-- Entrywise conditional expectation of the next posterior covariance. -/
def meanPostCov {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (F : Filtration ℕ (inferInstance : MeasurableSpace Ω))
    (Θ : Ω → Fin d → ℝ) (t : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => μ[fun ω' => postCov μ F Θ (t + 1) ω' i j | F t] ω

/-- The log-determinant potential `f(Σ,x)` of Lemma 2.2. -/
def potF {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (x : ℝ) : ℝ :=
  Real.log ((1 + x • S).det)

/-- The standing probabilistic assumptions of Section 2, with square integrability
of each observation made explicit to rule out the totalized zero variance. -/
structure Model (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (d : ℕ) where
  F : Filtration ℕ (inferInstance : MeasurableSpace Ω)
  Θ : Ω → Fin d → ℝ
  A : ℕ → Ω → Fin d → ℝ
  Y : ℕ → Ω → ℝ
  σ : ℝ
  measurable_Θ : Measurable Θ
  norm_Θ : ∀ᵐ ω ∂μ, Θ ω ⬝ᵥ Θ ω ≤ 1
  measurable_A : ∀ t, 1 ≤ t → Measurable[F t] (A t)
  norm_A : ∀ t, 1 ≤ t → ∀ᵐ ω ∂μ, A t ω ⬝ᵥ A t ω ≤ 1
  measurable_Y : ∀ t, 1 ≤ t → Measurable[F (t + 1)] (Y t)
  memLp_Y : ∀ t, 1 ≤ t → MemLp (Y t) 2 μ
  mean_Y : ∀ t, 1 ≤ t →
    μ[Y t | condSigma F Θ t] =ᵐ[μ] fun ω => Θ ω ⬝ᵥ A t ω
  variance_Y : ∀ t, 1 ≤ t →
    ∀ᵐ ω ∂μ, condVar (condSigma F Θ t) (Y t) μ ω ≤ σ ^ 2

/-- The accumulated posterior quadratic form from rounds one through `T`. -/
def rewardSum {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (F : Filtration ℕ (inferInstance : MeasurableSpace Ω))
    (Θ : Ω → Fin d → ℝ) (A : ℕ → Ω → Fin d → ℝ)
    (T : ℕ) (ω : Ω) : ℝ :=
  ∑ t ∈ Finset.Icc 1 T,
    A t ω ⬝ᵥ (postCov μ F Θ t ω *ᵥ A t ω)

end GenEllipPot.Potential
