import Mathlib

namespace JointMixND.QuadOT.Supplement

open MeasureTheory ProbabilityTheory Matrix

/-- (16), p. 16: `P` is the elliptical law `E_n(μ, S, ψ)`: a probability law on `ℝⁿ` with
characteristic function `t ↦ exp(i tᵀμ) ψ(tᵀ S t)`, `S` symmetric positive semidefinite,
`ψ : ℝ₊ → ℝ` (values of `ψ` on negative reals are irrelevant). -/
def IsElliptical {n : ℕ} (ψ : ℝ → ℝ) (μ : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (P : Measure (Fin n → ℝ)) : Prop :=
  IsProbabilityMeasure P ∧ S.PosSemidef ∧
    ∀ t : Fin n → ℝ,
      ∫ x, Complex.exp (((∑ j, t j * x j : ℝ) : ℂ) * Complex.I) ∂P =
        Complex.exp (((∑ j, t j * μ j : ℝ) : ℂ) * Complex.I) * ((ψ (t ⬝ᵥ (S *ᵥ t)) : ℝ) : ℂ)

/-- p. 17: an elliptical law is non-degenerate if none of its marginals is a point mass. -/
def IsNondegenerate {n : ℕ} (P : Measure (Fin n → ℝ)) : Prop :=
  ∀ (i : Fin n) (a : ℝ), P.map (fun x => x i) ≠ Measure.dirac a

/-- p. 17: `P` belongs to the class `E(ψ)` (in dimension `n`): a non-degenerate elliptical law with
characteristic generator `ψ`, in a positive dimension. -/
def InClass {n : ℕ} (ψ : ℝ → ℝ) (P : Measure (Fin n → ℝ)) : Prop :=
  0 < n ∧ (∃ (μ : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ), IsElliptical ψ μ S P) ∧
    IsNondegenerate P

/-- "`ψ` is a characteristic generator" (Theorem 6, p. 17), read as: `E(ψ)` is nonempty, i.e. some
non-degenerate elliptical law of some positive dimension has generator `ψ`. -/
def HasNondegenerateMember (ψ : ℝ → ℝ) : Prop :=
  ∃ (n : ℕ) (P : Measure (Fin n → ℝ)), InClass ψ P

/-- The law of a `k`-dimensional standard Gaussian vector `Z`. -/
noncomputable def stdGaussianVec (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi (fun _ : Fin k => gaussianReal 0 1)

/-- The law of `μ + √W A Z`, with `W ∼ ν` independent of the standard Gaussian `Z ∈ ℝᵏ`,
`μ ∈ ℝⁿ`, `A ∈ ℝ^{n×k}`. -/
noncomputable def gvmLaw {n k : ℕ} (ν : Measure ℝ) (μ : Fin n → ℝ) (A : Matrix (Fin n) (Fin k) ℝ) :
    Measure (Fin n → ℝ) :=
  (ν.prod (stdGaussianVec k)).map (fun p => μ + Real.sqrt p.1 • (A *ᵥ p.2))

/-- p. 17: `E(ψ)` is a Gaussian variance mixture family with mixing law `ν` (the law of a
nonnegative random variable `W`): every member `X` of `E(ψ)`, in every dimension, satisfies
`X =d μ + √W A Z` for some `μ`, `k`, `A`. -/
def IsGVMFamilyVia (ψ : ℝ → ℝ) (ν : Measure ℝ) : Prop :=
  IsProbabilityMeasure ν ∧ ν (Set.Iio 0) = 0 ∧
    ∀ (n : ℕ) (P : Measure (Fin n → ℝ)), InClass ψ P →
      ∃ (μ : Fin n → ℝ) (k : ℕ) (A : Matrix (Fin n) (Fin k) ℝ), P = gvmLaw ν μ A

/-- p. 17: `E(ψ)` is a Gaussian variance mixture family (for some nonnegative `W`). -/
def IsGVMFamily (ψ : ℝ → ℝ) : Prop := ∃ ν : Measure ℝ, IsGVMFamilyVia ψ ν

/-- p. 18: the class `E(ψ)` is Gaussian: every member, in every dimension, is a Gaussian law. -/
def IsGaussianClass (ψ : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (P : Measure (Fin n → ℝ)), InClass ψ P → IsGaussian P

end JointMixND.QuadOT.Supplement
