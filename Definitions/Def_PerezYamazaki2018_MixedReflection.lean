import Definitions.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.Def_AvramDividend_Classical_ScaleFunction
import Definitions.Def_AvramDividend_Penalty2015_GerberShiu
import Definitions.Def_levy_foundations_isPoissonProcess
import Definitions.Def_AvramDividend_BailOut_BailOutProblem
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace PerezYamazaki2018
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ}

/-- Source risk model; no first moment or jump-density hypothesis is imposed. -/
def Standing (L : SpectrallyNegativeLevy P F) : Prop :=
  ¬ L.HasMonotonePaths ∧ F.IsRightContinuous ∧
    ∀ A : Set Ω, P A = 0 → MeasurableSet[F 0] A

abbrev ScaleFamily := ℝ → ℝ → ℝ

def IsScales (L : SpectrallyNegativeLevy P F) (W : ScaleFamily) : Prop :=
  ∀ q ≥ 0, IsScaleFunction L q (W q)

def phi (L : SpectrallyNegativeLevy P F) (q : ℝ) : ℝ :=
  AvramDividend.Penalty2015.phi L q

def count (T : ℕ → Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℕ :=
  Nat.card {n : ℕ // T n ω ≤ t}

def IsClock (L : SpectrallyNegativeLevy P F) (r : ℝ) (T : ℕ → Ω → ℝ≥0) : Prop :=
  0 < r ∧ (∀ n, Measurable (T n)) ∧
  (∀ ω, 0 < T 0 ω ∧ StrictMono (fun n => T n ω) ∧
    Tendsto (fun n => T n ω) atTop atTop) ∧
  LevyFoundations.IsPoissonProcess (count T) (Real.toNNReal r) P ∧
  Adapted F (count T) ∧
  IndepFun (fun ω n => T n ω) (fun ω t => L.X t ω) P ∧
  ∀ s t : ℝ≥0, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω =>
      (L.X t ω-L.X s ω, count T t ω-count T s ω)) inferInstance) (F s) P

abbrev pathMeasure := AvramDividend.BailOut.pathMeasure

/-- Nonnegative classical regulators are adapted and right-continuous. -/
def IsRegulator (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (A : ℝ≥0 → Ω → ℝ) : Prop :=
  Adapted F A ∧ ∀ᵐ ω ∂P, Monotone (fun t => A t ω) ∧ 0 ≤ A 0 ω ∧
    ∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t

structure Regulators (Ω : Type*) where
  periodic : ℕ → Ω → ℝ
  upper : ℝ≥0 → Ω → ℝ
  lower : ℝ≥0 → Ω → ℝ

def paid (T : ℕ → Ω → ℝ≥0) (D : Regulators Ω) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑' n, if T n ω ≤ t then D.periodic n ω else 0

def paidBefore (T : ℕ → Ω → ℝ≥0) (D : Regulators Ω) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑' n, if T n ω < t then D.periodic n ω else 0

def reserve (L : SpectrallyNegativeLevy P F) (T : ℕ → Ω → ℝ≥0)
    (x : ℝ) (D : Regulators Ω) (t : ℝ≥0) (ω : Ω) : ℝ :=
  x + L.X t ω - paid T D t ω - D.upper t ω + D.lower t ω

/-- A periodic reflection at zero and optional classical barriers a<0<b.
Support of the classical Stieltjes measures and exact observation payments
are imposed on the actual paths, not merely on their distributions. -/
def IsMixed (L : SpectrallyNegativeLevy P F) (T : ℕ → Ω → ℝ≥0)
    (a b : ℝ) (lo hi : Bool) (x : ℝ) (D : Regulators Ω) : Prop :=
  IsRegulator P F D.upper ∧ IsRegulator P F D.lower ∧
  Adapted F (paid T D) ∧ (∀ n, Measurable (D.periodic n)) ∧
  ∀ᵐ ω ∂P,
    (∀ n, D.periodic n ω =
      max 0 (x + L.X (T n ω) ω - paidBefore T D (T n ω) ω -
        D.upper (T n ω) ω + D.lower (T n ω) ω)) ∧
    (if lo then
      (∀ t, a ≤ reserve L T x D t ω) ∧
      pathMeasure (fun t => D.lower t ω)
        {t : ℝ | 0 ≤ t ∧ reserve L T x D t.toNNReal ω = a}ᶜ = 0
    else ∀ t, D.lower t ω = 0) ∧
    (if hi then
      (∀ t, reserve L T x D t ω ≤ b) ∧
      pathMeasure (fun t => D.upper t ω)
        {t : ℝ | 0 ≤ t ∧ reserve L T x D t.toNNReal ω = b}ᶜ = 0
    else ∀ t, D.upper t ω = 0)

/-- Actual classical-only upper reflected process, before any periodic payment. -/
def upperPath (L : SpectrallyNegativeLevy P F) (b x : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  x + L.X t ω - sSup {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = max 0 (x + L.X s ω-b)}

def freePath (L : SpectrallyNegativeLevy P F) (x : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  x + L.X t ω

def up (Y : ℝ≥0 → Ω → ℝ) (b : ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  sInf {t : WithTop ℝ≥0 | ∃ s : ℝ≥0, 0 < s ∧ b < Y s ω ∧ t = (s : WithTop ℝ≥0)}

def down (Y : ℝ≥0 → Ω → ℝ) (a : ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  sInf {t : WithTop ℝ≥0 | ∃ s : ℝ≥0, 0 < s ∧ Y s ω < a ∧ t = (s : WithTop ℝ≥0)}

def disc (q : ℝ) (t : WithTop ℝ≥0) : ℝ :=
  if t = ⊤ then 0 else Real.exp (-q * ((t.untopD 0 : ℝ≥0) : ℝ))

def atTime (Y : ℝ≥0 → Ω → ℝ) (t : WithTop ℝ≥0) (ω : Ω) : ℝ :=
  Y (t.untopD 0) ω

def exitReward (P : Measure Ω) (q : ℝ) (Y : ℝ≥0 → Ω → ℝ)
    (τ η : Ω → WithTop ℝ≥0) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, if τ ω < ⊤ ∧ (η ω = ⊤ ∨ τ ω < η ω) then
    ENNReal.ofReal (disc q (τ ω) * f (atTime Y (τ ω) ω)) else 0 ∂P

def payments (P : Measure Ω) (q : ℝ) (A : ℝ≥0 → Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ ω, ∫⁻ t in {t : ℝ | 0 ≤ t ∧ (t.toNNReal : WithTop ℝ≥0) ≤ τ ω},
    ENNReal.ofReal (Real.exp (-q*t)) ∂(pathMeasure (fun s => A s ω)) ∂P

def forever : Ω → WithTop ℝ≥0 := fun _ => ⊤

def Wbar (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, f y

def Wdouble (f : ℝ → ℝ) := Wbar (Wbar f)

def Z (L : SpectrallyNegativeLevy P F) (W : ScaleFamily)
    (q x θ : ℝ) : ℝ :=
  AvramDividend.Penalty2015.exponentialScale L q (W q) θ x

def M (W : ScaleFamily) (q r a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (x-a) + r * ∫ y in (0 : ℝ)..x, W (q+r) (x-y)*f (y-a)

def I (W : ScaleFamily) (q r a x : ℝ) : ℝ :=
  M W q r a (W q) x / W q (-a) - r*Wbar (W (q+r)) x

def J (L : SpectrallyNegativeLevy P F) (W : ScaleFamily) (q r a x θ : ℝ) : ℝ :=
  M W q r a (fun y => Z L W q y θ) x -
    r*Z L W q (-a) θ*Wbar (W (q+r)) x

def Jhat (L : SpectrallyNegativeLevy P F) (W : ScaleFamily) (q r a x θ : ℝ) : ℝ :=
  J L W q r a x θ - Z L W q (-a) θ * I W q r a x

def Iinf (L : SpectrallyNegativeLevy P F) (W : ScaleFamily) (q r x : ℝ) : ℝ :=
  Z L W (q+r) x (phi L q) - r*Wbar (W (q+r)) x

def slope (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun h => (f (x+h)-f x)/h)

def Zprime (L : SpectrallyNegativeLevy P F) (W : ScaleFamily) (q x θ : ℝ) : ℝ :=
  θ * Z L W q x θ + (q-L.ψ θ)*W q x

def Ztilde (L : SpectrallyNegativeLevy P F) (W : ScaleFamily) (q r x θ : ℝ) : ℝ :=
  if θ = phi L (q+r) then
    limUnder (𝓝[≠] θ) (fun z => (r*Z L W q x z + (q-L.ψ z)*Z L W q x (phi L (q+r)))/(phi L (q+r)-z))
  else (r*Z L W q x θ + (q-L.ψ θ)*Z L W q x (phi L (q+r)))/(phi L (q+r)-θ)

def mean (L : SpectrallyNegativeLevy P F) : ℝ :=
  ∫ ω, L.X 1 ω ∂P

def negativeMean (L : SpectrallyNegativeLevy P F) : Prop :=
  ¬ Integrable (L.X 1) P ∨ mean L < 0

def ell (L : SpectrallyNegativeLevy P F) (W : ScaleFamily) (q x : ℝ) : ℝ :=
  Wbar (fun y => Z L W q y 0) x - mean L * Wbar (W q) x

def K (L : SpectrallyNegativeLevy P F) (W : ScaleFamily) (q r a x : ℝ) : ℝ :=
  M W q r a (ell L W q) x - r*ell L W q (-a)*Wbar (W (q+r)) x

def H (L : SpectrallyNegativeLevy P F) (W : ScaleFamily) (q r a x : ℝ) : ℝ :=
  K L W q r a x - J L W q r a x 0 / Z L W q (-a) 0 * ell L W q (-a)

def C (L : SpectrallyNegativeLevy P F) (W : ScaleFamily) (q r a x : ℝ) : ℝ :=
  if x < a then 0 else if x = a then (if L.BoundedVariation then 0 else 1) else L.σ^2/2 *
    (M W q r a (slope (W q)) x - r*Wbar (W (q+r)) x * slope (W q) (-a))

def lowerPath (L : SpectrallyNegativeLevy P F) (a x : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  x + L.X t ω + sSup {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = max 0 (a-x-L.X s ω)}

def clockReward (P : Measure Ω) (q : ℝ) (T : ℕ → Ω → ℝ≥0)
    (Y : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, if (T 0 ω : WithTop ℝ≥0) < τ ω then
    ENNReal.ofReal (Real.exp (-q*(T 0 ω : ℝ))*f (Y (T 0 ω) ω)) else 0 ∂P

def upReward (P : Measure Ω) (q b : ℝ) (Y : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) : ℝ≥0∞ :=
  exitReward P q Y (up Y b) τ (fun _ => 1)

def downReward (P : Measure Ω) (q a θ : ℝ) (Y : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) : ℝ≥0∞ :=
  exitReward P q Y (down Y a) τ (fun z => Real.exp (-θ*(a-z)))

def deficitReward (P : Measure Ω) (q a : ℝ) (Y : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) : ℝ≥0∞ :=
  exitReward P q Y (down Y a) τ (fun z => a-z)

def creepingReward (P : Measure Ω) (q a : ℝ) (Y : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) : ℝ≥0∞ :=
  exitReward P q Y (down Y a) τ (fun z => if z = a then 1 else 0)

def pdiv (P : Measure Ω) (q : ℝ) (T : ℕ → Ω → ℝ≥0) (D : Regulators Ω) (τ : Ω → WithTop ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ ω, ∑' n, if (T n ω : WithTop ℝ≥0) ≤ τ ω then
    ENNReal.ofReal (Real.exp (-q*(T n ω : ℝ))*D.periodic n ω) else 0 ∂P

/-- Signed excursions are represented on a path subtype rather than asking a
raw uncountable product measure to carry an almost-sure path property. -/
def ValidExcursion (e : WithTop ℝ≥0 × (ℝ≥0 → ℝ)) : Prop :=
  e.2 0 = 0 ∧
  (∀ t, ContinuousWithinAt e.2 (Ici t) t) ∧
  (∀ t > 0, ∃ l : ℝ, Tendsto e.2 (𝓝[<] t) (𝓝 l)) ∧
  ∀ t : ℝ≥0, e.1 ≤ (t : WithTop ℝ≥0) → e.2 t = 0

abbrev Excursion := {e : WithTop ℝ≥0 × (ℝ≥0 → ℝ) // ValidExcursion e}

def excLife (e : Excursion) : WithTop ℝ≥0 := e.1.1
def excPath (e : Excursion) : ℝ≥0 → ℝ := e.1.2

def excUp (e : Excursion) (b : ℝ) : WithTop ℝ≥0 :=
  sInf {t : WithTop ℝ≥0 | ∃ s : ℝ≥0, 0 < s ∧ (s : WithTop ℝ≥0) < excLife e ∧
    b < excPath e s ∧ t = (s : WithTop ℝ≥0)}

def excDown (e : Excursion) (a : ℝ) : WithTop ℝ≥0 :=
  sInf {t : WithTop ℝ≥0 | ∃ s : ℝ≥0, 0 < s ∧ (s : WithTop ℝ≥0) < excLife e ∧
    excPath e s < a ∧ t = (s : WithTop ℝ≥0)}

def intervals (L : SpectrallyNegativeLevy P F) (ω : Ω) :
    Set (ℝ≥0 × WithTop ℝ≥0) :=
  {gd | (gd.1 : WithTop ℝ≥0) < gd.2 ∧ L.X gd.1 ω = 0 ∧
    (∀ t : ℝ≥0, gd.1 < t → (t : WithTop ℝ≥0) < gd.2 → L.X t ω ≠ 0) ∧
    (gd.2 < ⊤ → L.X (gd.2.untopD 0) ω = 0)}

def actualExcursion (L : SpectrallyNegativeLevy P F) (ω : Ω)
    (gd : ℝ≥0 × WithTop ℝ≥0) : Excursion :=
  let life := if gd.2 = ⊤ then ⊤ else ((gd.2.untopD 0-gd.1 : ℝ≥0) : WithTop ℝ≥0)
  let e : WithTop ℝ≥0 × (ℝ≥0 → ℝ) :=
    (life, fun t => if (t : WithTop ℝ≥0) < life then L.X (gd.1+t) ω else 0)
  if h : ValidExcursion e then ⟨e,h⟩ else
    ⟨(0,fun _ => 0), by
      refine ⟨rfl, (fun _ => continuousWithinAt_const), ?_, (fun _ _ => rfl)⟩
      intro t ht
      exact ⟨0, tendsto_const_nhds⟩⟩

/-- The characteristic law of actual zero excursions via the discounted
master formula, with the local time normalised at level one. The formula
ties the measure to the realised signed excursions; none of the explicit
scale evaluations of Section 6 is assumed. -/
def IsExcursionLaw (L : SpectrallyNegativeLevy P F) (W : ScaleFamily)
    (n : Measure Excursion) : Prop :=
  SigmaFinite n ∧
  (∀ᵐ e ∂n, 0 < excLife e ∧ ∀ t : ℝ≥0, 0 < t →
    (t : WithTop ℝ≥0) < excLife e → excPath e t ≠ 0) ∧
  n {e | excUp e 1 < min (excLife e) (excDown e 0)} =
    ENNReal.ofReal (1/W 0 1) ∧
  ∃ A : ℝ≥0 → Ω → ℝ, IsRegulator P F A ∧
    (∀ᵐ ω ∂P, A 0 ω = 0 ∧ Continuous (fun t => A t ω) ∧
      pathMeasure (fun t => A t ω) {t : ℝ | 0 ≤ t ∧ L.X t.toNNReal ω = 0}ᶜ = 0) ∧
    ∀ q > 0, let c := payments P q A forever;
      0 < c ∧ c < ⊤ ∧
      ∀ f : Excursion → ℝ≥0∞, Measurable f →
        (∫⁻ ω, ∑' gd : intervals L ω,
          ENNReal.ofReal (Real.exp (-q*(gd.1.1 : ℝ))) *
            f (actualExcursion L ω gd.1) ∂P) = c * ∫⁻ e, f e ∂n

def excClock (n : Measure Excursion) (q r b : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ e, ∫⁻ t in Ici (0 : ℝ),
    if (t.toNNReal : WithTop ℝ≥0) < min (excLife e) (min (excUp e b) (excDown e 0)) then
      ENNReal.ofReal (r*Real.exp (-(q+r)*t)*f (excPath e t.toNNReal)) else 0 ∂volume ∂n

def excE3 (n : Measure Excursion) (q r a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ e, if excLife e < ⊤ ∧ excLife e ≤ min (excDown e a) (excUp e b) then
    ENNReal.ofReal (disc q (excLife e) *
      (1-disc r (min (excLife e) (excDown e 0)))) else 0 ∂n

def excTerminal (n : Measure Excursion) (q r b : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ e, if excDown e 0 < min (excLife e) (excUp e b) then
    ENNReal.ofReal (disc (q+r) (excDown e 0) * f (excPath e ((excDown e 0).untopD 0)))
    else 0 ∂n

/-- A nonnegative payoff in the free two-sided harmonic class of Appendix A. -/
def InV (L : SpectrallyNegativeLevy P F) (W : ScaleFamily) (α : ℝ)
    (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ (∀ x, 0 ≤ f x) ∧
  ∀ b > 0, ∀ x ≤ b,
    0 ≤ f x-W α x/W α b*f b ∧
    exitReward P α (freePath L x) (down (freePath L x) 0) (up (freePath L x) b) f =
      ENNReal.ofReal (f x-W α x/W α b*f b)

def BVPayoff (L : SpectrallyNegativeLevy P F) (W : ScaleFamily) (α : ℝ)
    (f : ℝ → ℝ) : Prop :=
  L.BoundedVariation ∧ InV L W α f ∧
    ∃ l : ℝ, IntegrableOn (fun z => Real.exp (-l*z)*f z) (Ioi 0)

def InVtilde (L : SpectrallyNegativeLevy P F) (W : ScaleFamily) (α b : ℝ)
    (f : ℝ → ℝ) : Prop :=
  InV L W α f ∧
  (BVPayoff L W α f ∨
    (¬ L.BoundedVariation ∧ ∃ (Ln : ℕ → SpectrallyNegativeLevy P F)
      (Wn : ℕ → ScaleFamily) (fn : ℕ → ℝ → ℝ),
      (∀ n, Standing (Ln n) ∧ IsScales (Ln n) (Wn n) ∧ BVPayoff (Ln n) (Wn n) α (fn n)) ∧
      (∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ≤ T,
        |(Ln n).X t ω-L.X t ω| < ε) ∧
      (∀ R > 0, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ y ∈ Icc (-R) R, |fn n y-f y| < ε) ∧
      Tendsto (fun n => slope (fn n) b) atTop (𝓝 (slope f b))))

/-- Esscher finite-prefix density relating two realised Lévy laws, allowing
the tilted model to live on its own space. -/
def IsTilt {Ω' : Type*} [mΩ' : MeasurableSpace Ω'] {P' : Measure Ω'}
    {F' : Filtration ℝ≥0 mΩ'} (L : SpectrallyNegativeLevy P F)
    (Lt : SpectrallyNegativeLevy P' F') (θ : ℝ) : Prop :=
  (∀ u ≥ 0, Lt.ψ u = L.ψ (u+θ)-L.ψ θ) ∧
  ∀ t : ℝ≥0, ∀ g : (Iic t → ℝ) → ℝ≥0∞, Measurable g →
    (∫⁻ ω', g (fun s => Lt.X s.1 ω') ∂P') =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (θ*L.X t ω-(t : ℝ)*L.ψ θ)) *
        g (fun s => L.X s.1 ω) ∂P

end PerezYamazaki2018
