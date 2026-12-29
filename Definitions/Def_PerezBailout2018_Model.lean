import Definitions.Def_PerezRefracted2018_Model

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false
namespace PerezBailout2018
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ}

abbrev Policy := PerezRefracted2018.Policy

def Standing (X : SpectrallyNegativeLevy P F) (δ : ℝ) : Prop :=
  0 < δ ∧ (X.BoundedVariation → δ < X.drift) ∧
  ¬ X.HasMonotonePaths ∧ F.IsRightContinuous ∧
  (∀ A : Set Ω, P A = 0 → MeasurableSet[F 0] A) ∧ Integrable (X.X 1) P

/-- Section 2.2. The density is time/sample jointly measurable and adapted;
no threshold rule or minimality is required of a general strategy. The
cumulative regulator values at zero are their post-initial-action values,
with preinitial values zero. Thus L(0)=0 and R(0) may be positive. -/
def IsAdmissible (X : SpectrallyNegativeLevy P F) (δ q x : ℝ)
    (D : Policy Ω) : Prop :=
  Adapted F D.V ∧ RefractedLevy2010.Regular D.V ∧
  PerezYamazaki2018.IsRegulator P F D.L ∧
  PerezYamazaki2018.IsRegulator P F D.R ∧
  (∃ ℓ : ℝ≥0 → Ω → ℝ, Adapted F ℓ ∧ Measurable (Function.uncurry ℓ) ∧
    ∀ᵐ ω ∂P, (∀ t, ℓ t ω ∈ Icc 0 δ) ∧
      ∀ t, D.L t ω = ∫ s in (0:ℝ)..(t:ℝ), ℓ s.toNNReal ω) ∧
  (∀ᵐ ω ∂P, ∀ t, D.V t ω = x+X.X t ω-D.L t ω+D.R t ω ∧ 0 ≤ D.V t ω) ∧
  ∀ᵐ ω ∂P, (∫⁻ t in Ici (0:ℝ), ENNReal.ofReal (Real.exp (-q*t))
    ∂(PerezYamazaki2018.pathMeasure (fun s => D.R s ω))) < ⊤

/-- Equation (2), counting the time-zero injection atom. -/
def dividendPayment (P : Measure Ω) (q : ℝ) (D : Policy Ω) : ℝ≥0∞ :=
  PerezYamazaki2018.payments P q D.L PerezYamazaki2018.forever
def injectionPayment (P : Measure Ω) (q : ℝ) (D : Policy Ω) : ℝ≥0∞ :=
  PerezYamazaki2018.payments P q D.R PerezYamazaki2018.forever

/-- Positive dividends are necessarily bounded in expectation by δ/q;
injection costs need only be almost-sure finite in the paper; their
expectation may be infinite. Extended reals avoid dropping that case. -/
def policyValue (P : Measure Ω) (q β : ℝ) (D : Policy Ω) : EReal :=
  (dividendPayment P q D : EReal) - (β : EReal)*(injectionPayment P q D : EReal)
abbrev fixedPolicyValue := @policyValue

def optimum (X : SpectrallyNegativeLevy P F) (δ q β x : ℝ) : EReal :=
  sSup {v | ∃ D : Policy Ω, IsAdmissible X δ q x D ∧ v = policyValue P q β D}

/-- Section 3: exact physical refraction/reflection equations, including b=0. -/
def IsBarrier (X : SpectrallyNegativeLevy P F) (δ b x : ℝ)
    (D : Policy Ω) : Prop :=
  0 ≤ b ∧ PerezRefracted2018.IsPolicy X δ b x D

/-- The truncation convention is the one used in the original source. -/
abbrev jumpResidual := SpectrallyNegativeLevy.generatorIntegrand
abbrev generator := @SpectrallyNegativeLevy.generator
def shiftedGenerator (X : SpectrallyNegativeLevy P F) (δ : ℝ)
    (v : ℝ → ℝ) (x : ℝ) : ℝ := generator X v x - δ*deriv v x

/-- "Sufficiently smooth" in Lemma 5.1. The extension below zero is
the value corresponding to immediate bail-out at price β, not a freely
chosen continuation whose generator could be made artificially low. -/
def VerificationRegular (X : SpectrallyNegativeLevy P F) (β : ℝ)
    (v : ℝ → ℝ) : Prop :=
  Continuous v ∧ (∀ x ≤ 0, v x = v 0+β*x) ∧
  (if X.BoundedVariation then ContDiffOn ℝ 1 v (Ioi 0)
    else ContDiffOn ℝ 2 v (Ioi 0) ∧ ContDiffAt ℝ 1 v 0) ∧
  ∀ x > 0, IntegrableOn (jumpResidual v x) (Iio 0) X.ν

/-- Exactly the variational inequalities (20), with the supremum replaced
by its equivalent universal quantification over the compact rate interval. -/
def VerificationInequalities (X : SpectrallyNegativeLevy P F)
    (δ q β : ℝ) (v : ℝ → ℝ) : Prop :=
  (∀ x > 0, ∀ r ∈ Icc 0 δ, generator X v x-q*v x+r*(1-deriv v x) ≤ 0) ∧
  (∀ x > 0, deriv v x ≤ β) ∧
  (∃ m > 0, ∀ x ≥ 0, -m < v x)

end PerezBailout2018

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical PerezRefracted2018
open scoped NNReal ENNReal Topology BigOperators Classical
noncomputable section
set_option autoImplicit false
namespace PerezBailout2018

/-- The shifted positive-discount scale tail in the source's f(b). -/
def scaleTail (W : ScaleFamily) (q φ b : ℝ) : ℝ :=
  ∫ y in Ioi (0:ℝ), Real.exp (-φ*y)*W q (y+b)

/-- Ordinary derivative in the Lebesgue integral: right derivatives agree
almost everywhere for the actual monotone scale functions. -/
def derivativeTail (W : ScaleFamily) (q φ b : ℝ) : ℝ :=
  ∫ y in Ioi (0:ℝ), Real.exp (-φ*y)*deriv (W q) (y+b)

/-- Lemma 3.1's scalar coefficient. Its denominator is shown positive for
actual q-scales, positive discount and a nonnegative barrier. -/
def fScale (W : ScaleFamily) (β q φ b : ℝ) : ℝ :=
  (β*Z W q b-1+β*q*scaleTail W q φ b)/(φ*scaleTail W q φ b)

/-- Equation (12), with the source's original sign convention. -/
def gScale (W : ScaleFamily) (β q φ b : ℝ) : ℝ :=
  β*Z W q b-1-W q b*fScale W β q φ b

/-- Lemma 4.3's strictly positive factor. -/
def hScale (W : ScaleFamily) (q φ b : ℝ) : ℝ :=
  1-W q b/(φ*scaleTail W q φ b)

/-- Equation (13). Extended nonnegative real infimum retains the convention
inf ∅ = ∞; the selected real barrier is used only after finite existence. -/
def threshold (W : ScaleFamily) (β q φ : ℝ) : ℝ≥0∞ :=
  sInf {t : ℝ≥0∞ | ∃ b : ℝ, 0≤b ∧ gScale W β q φ b≤0 ∧ t=ENNReal.ofReal b}

/-- The explicit real candidate NPV in Lemma 3.1, at every real x.
Causal scales give the affine initial injection extension for x≤0 without
an artificial clipping or a convention for infinite expected payments. -/
def candidateValue (W WY : ScaleFamily) (δ β b q φ μ x : ℝ) : ℝ :=
  -δ*Wbar (WY q) (x-b)+β*(Zbar W q x+μ/q+
    δ*∫ y in b..x,WY q (x-y)*Z W q y)-
  fScale W β q φ b/q*(Z W q x+q*δ*∫ y in b..x,WY q (x-y)*W q y)

/-- Equation (9). This is a candidate formula, not a derivative hypothesis.
At b it represents the right derivative; at fixed other positive x it is
shown to be the ordinary derivative. Values of scale derivatives at isolated
atoms do not affect the Lebesgue convolution. -/
def candidateSlope (W WY : ScaleFamily) (δ β b q φ x : ℝ) : ℝ :=
  -δ*WY q (x-b)+β*Z W q x+
  β*δ*(Z W q b*WY q (x-b)+q*∫ y in b..x,WY q (x-y)*W q y)-
  fScale W β q φ b*(W q x+δ*(W q b*WY q (x-b)+
    ∫ y in b..x,WY q (x-y)*deriv (W q) y))

end PerezBailout2018
