import Definitions.Def_RefractedLevy2010_Model
import Definitions.Def_PerezYamazaki2018_MixedReflection
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false
namespace PerezRefracted2018
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ}

def Standing (X : SpectrallyNegativeLevy P F) (δ b : ℝ) : Prop :=
  0 < b ∧ 0 ≤ δ ∧ (X.BoundedVariation → δ < X.drift) ∧
  ¬ X.HasMonotonePaths ∧
  F.IsRightContinuous ∧ (∀ A : Set Ω, P A = 0 → MeasurableSet[F 0] A)

structure Policy (Ω : Type*) where
  V : ℝ≥0 → Ω → ℝ
  R : ℝ≥0 → Ω → ℝ
  L : ℝ≥0 → Ω → ℝ

/-- Actual regulation, not a distributional or reward-formula hypothesis. -/
def IsPolicy (X : SpectrallyNegativeLevy P F) (δ b x : ℝ) (D : Policy Ω) : Prop :=
  Adapted F D.V ∧ RefractedLevy2010.Regular D.V ∧
  PerezYamazaki2018.IsRegulator P F D.R ∧
  PerezYamazaki2018.IsRegulator P F D.L ∧
  ∀ᵐ ω ∂P,
    D.R 0 ω = max 0 (-x) ∧
    (∀ t, D.L t ω = δ * ∫ s in (0:ℝ)..(t:ℝ),
      if b < D.V s.toNNReal ω then (1:ℝ) else 0) ∧
    (∀ t, D.V t ω = x + X.X t ω + D.R t ω - D.L t ω ∧ 0 ≤ D.V t ω) ∧
    PerezYamazaki2018.pathMeasure (fun t => D.R t ω)
      {t : ℝ | 0 ≤ t ∧ D.V t.toNNReal ω = 0}ᶜ = 0

abbrev up := @RefractedLevy2010.upper
abbrev down := @RefractedLevy2010.lower
abbrev occupation := @RefractedLevy2010.occupation
abbrev NoOccupationAtom := @RefractedLevy2010.NoOccupationAtom

def injection (P : Measure Ω) (q : ℝ) (D : Policy Ω) (τ : Ω → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ω, ∫⁻ t in {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t ≤ τ ω},
    ENNReal.ofReal (Real.exp (-q*t)) ∂(PerezYamazaki2018.pathMeasure (fun s => D.R s ω)) ∂P

def UniformOnCompacts := @RefractedLevy2010.UniformOnCompacts
/-- The reflection of x+X at zero, including the initial capital injection. -/
def reflected (X : SpectrallyNegativeLevy P F) (x : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  x+X.X t ω+sSup {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = max 0 (-(x+X.X s ω))}

def driftChanged (X : SpectrallyNegativeLevy P F) (δ x : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  x+X.X t ω-δ*(t:ℝ)

def preValue (U : ℝ≥0 → Ω → ℝ) (x : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if t = 0 then x else Function.leftLim (fun s => U s ω) t


/-- Draft support: bounded variation drivers are a.s. compact-uniform approximants. -/
def StrongApprox (X : SpectrallyNegativeLevy P F)
    {Fn : ℕ → Filtration ℝ≥0 mΩ} (Xn : ∀ n, SpectrallyNegativeLevy P (Fn n))
    (δ b : ℝ) : Prop :=
  (∀ n, (Xn n).BoundedVariation ∧ Standing (Xn n) δ b) ∧
  UniformOnCompacts P (fun n => (Xn n).X) X.X


end PerezRefracted2018
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false
namespace PerezRefracted2018
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ}

abbrev ScaleFamily := PerezYamazaki2018.ScaleFamily

/-- The two families of q-scale functions, for the actual source and the
same source shifted by the rate δ. The second is specified by its own
Laplace transform, not by any desired fluctuation identity. -/
def IsScalePair (X : SpectrallyNegativeLevy P F) (δ : ℝ)
    (W WY : ScaleFamily) : Prop :=
  PerezYamazaki2018.IsScales X W ∧
    ∀ q ≥ 0, RefractedLevy2010.IsScale (fun θ => X.ψ θ-δ*θ) q (WY q)

def phiY (X : SpectrallyNegativeLevy P F) (δ q : ℝ) : ℝ :=
  sSup {θ : ℝ | 0 ≤ θ ∧ X.ψ θ-δ*θ=q}

def Wbar (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in (0:ℝ)..x, f y

def Z (W : ScaleFamily) (q x : ℝ) : ℝ := 1+q*Wbar (W q) x

def Zbar (W : ScaleFamily) (q x : ℝ) : ℝ := Wbar (Z W q) x

/-- Right derivative even at bounded-variation atoms; ordinary derivatives
would be undefined there and default to zero in Lean. -/
def rightScaleDeriv (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  derivWithin f (Ici x) x

/-- The r-function from (3.19), not the refracted w-function of 2010. -/
def rScale (W WY : ScaleFamily) (δ b q x : ℝ) : ℝ :=
  Z W q x+q*δ*∫ y in b..x, WY q (x-y)*W q y

/-- Equation (4.1)'s w-kernel, with the below/above-refraction phase split. -/
def wDensity (W WY : ScaleFamily) (δ b q x z : ℝ) : ℝ :=
  (if 0 < z ∧ z < b then W q (x-z)+δ*∫ y in b..x,
      WY q (x-y)*rightScaleDeriv (W q) (y-z) else 0)+
  (if b < z ∧ z < x then WY q (x-z) else 0)

/-- Equation (5.1)'s integrated r-function, with μ=ψ'(0+) in the finite
mean case. -/
def rTilde (W WY : ScaleFamily) (δ b q μ x : ℝ) : ℝ :=
  Zbar W q x+μ/q+δ*∫ y in b..x, WY q (x-y)*Z W q y

/-- Equation (3.18) and the two joint transforms in Proposition 6.1. -/
def RJoint (W WY : ScaleFamily) (δ b p q x : ℝ) : ℝ :=
  Z W (p+q) x-q*Wbar (WY p) (x-b)-
    (p+q)*∫ y in b..x, WY p (x-y)*
      (q*Wbar (W (p+q)) y-δ*W (p+q) y)

def LJoint (W WY : ScaleFamily) (δ b p q x : ℝ) : ℝ :=
  RJoint W WY δ b (p+q) (-q) x

def jumpConvolution (ν : Measure ℝ) (WY : ScaleFamily)
    (p b v x : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ u in Iio (-y), f (y+u+b-v)*WY p (x-b-y) ∂ν

/-- Positive-discount perpetual density, strictly positive rate δ. -/
def perpetualDensity (W WY : ScaleFamily) (δ b q φ x z : ℝ) : ℝ :=
  ((if b < z then Real.exp (-φ*z) else 0)+
    (if 0 < z ∧ z < b then δ*∫ u in Ioi b,
      Real.exp (-φ*u)*rightScaleDeriv (W q) (u-z) else 0))/
    (δ*q*(∫ y in Ioi b, Real.exp (-φ*y)*W q y))*rScale W WY δ b q x-
    wDensity W WY δ b q x z

/-- Corrected numerator in Corollary 4.1(ii): the limit of δ times
δ⁻¹−W(b−z) is 1−δW(b−z), not 1−δ⁻¹W(b−z). -/
def zeroDiscountDensity (W WY : ScaleFamily) (δ b μY x z : ℝ) : ℝ :=
  ((if b < z then 1 else 0)+
    (if 0 < z ∧ z < b then 1-δ*W 0 (b-z) else 0))/μY-
    wDensity W WY δ b 0 x z

def reflectedPerpetualDensity (W : ScaleFamily) (q φ x z : ℝ) : ℝ :=
  Z W q x * (φ/q)*Real.exp (-φ*z)-W q (x-z)

def reflectedZeroDiscountDensity (W : ScaleFamily) (μ x z : ℝ) : ℝ :=
  1/μ-W 0 (x-z)

def perpetualDividendValue (W WY : ScaleFamily) (δ b q φ x : ℝ) : ℝ :=
  Real.exp (-φ*b)*rScale W WY δ b q x/
    (φ*q*(∫ y in Ioi b, Real.exp (-φ*y)*W q y))-
      δ*Wbar (WY q) (x-b)

def perpetualInjectionValue (W WY : ScaleFamily) (δ b q φ μ x : ℝ) : ℝ :=
  -rTilde W WY δ b q μ x+
    (∫ y in Ioi b, Real.exp (-φ*(y-b))*Z W q y)*
      rScale W WY δ b q x/
        (q*(∫ y in Ioi b, Real.exp (-φ*(y-b))*W q y))

/-- Pointwise time spent in a set on the strictly killed path. -/
def pathOccupation (U : ℝ≥0 → Ω → ℝ) (T : Ω → ℝ≥0∞)
    (B : Set ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0:ℝ), if U t.toNNReal ω ∈ B ∧ ENNReal.ofReal t < T ω
    then 1 else 0

/-- Finite strict-passage transform with signed q allowed when p,q+p≥0.
A guard at infinite passage time prevents misuse of ENNReal.toReal at ∞. -/
def jointOccupationTransform (P : Measure Ω) (U : ℝ≥0 → Ω → ℝ)
    (T : Ω → ℝ≥0∞) (p q : ℝ) (B : Set ℝ) : ℝ :=
  ∫ ω, if T ω < ⊤ then
    Real.exp (-p*(T ω).toReal-q*(pathOccupation U T B ω).toReal) else 0 ∂P
end PerezRefracted2018
