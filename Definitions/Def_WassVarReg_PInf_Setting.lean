import Mathlib
import Definitions.Def_WassersteinLinOpt_Ball_wassersteinDist
import Definitions.Def_WassersteinDRO_Duality_nominalRisk_v2
import Definitions.Def_MinimaxWass_DataDep_Setting

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace WassVarReg.PInf

/-- The order-infinity Wasserstein distance: the least essential maximal travel distance
among couplings. The infimum is in `ℝ≥0∞`, so an empty coupling set has value `⊤`. -/
noncomputable def winfDist {Z : Type*} [MetricSpace Z] [MeasurableSpace Z]
    (P Q : ProbabilityMeasure Z) : ℝ≥0∞ :=
  ⨅ γ ∈ WassersteinLinOpt.Ball.couplings (P : Measure Z) (Q : Measure Z),
    essSup (fun x : Z × Z => ENNReal.ofReal (dist x.1 x.2)) γ

/-- The robust expected loss over the closed order-infinity Wasserstein ball. -/
noncomputable def worstCaseInf {Z : Type*} [MetricSpace Z] [MeasurableSpace Z]
    (ρ : ℝ) (Q : ProbabilityMeasure Z) (f : Z → ℝ) : EReal :=
  ⨆ (P : ProbabilityMeasure Z) (_ : winfDist P Q ≤ ENNReal.ofReal ρ),
    WassersteinDRO.Duality.nominalRisk (P : Measure Z) f

/-- The order-infinity Wasserstein regularizer. In its uses here the nominal law is
finitely supported, so its expectation is a finite real and the subtraction is defined. -/
noncomputable def regularizerInf {Z : Type*} [MetricSpace Z] [MeasurableSpace Z]
    (ρ : ℝ) (Q : ProbabilityMeasure Z) (f : Z → ℝ) : EReal :=
  worstCaseInf ρ Q f - WassersteinDRO.Duality.nominalRisk (Q : Measure Z) f

/-- A finitely supported probability law with weights `q` summing to one. -/
noncomputable def discreteLaw {Z : Type*} [MeasurableSpace Z] {m : ℕ}
    (q : Fin m → ℝ≥0) (zs : Fin m → Z) (hq : ∑ j, q j = 1) : ProbabilityMeasure Z := by
  have hsum : HasSum q 1 := by simpa [hq] using (hasSum_fintype q)
  exact ⟨Measure.sum (fun j => (q j : ℝ≥0∞) • Measure.dirac (zs j)),
    hsum.isProbabilityMeasure_sum_dirac_nnreal⟩

/-- The one-sided local slope of Definition 2. Puncturing the neighbourhood removes
the zero denominator; `ofReal` takes the positive part of the quotient. -/
noncomputable def localSlope {Z : Type*} [MetricSpace Z] (f : Z → ℝ) (z : Z) : ℝ≥0∞ :=
  Filter.limsup (fun z' => ENNReal.ofReal ((f z' - f z) / dist z' z))
    (nhdsWithin z {z}ᶜ)

/-- Local growth `G_f(δ,z)` of display (4). The extended-real supremum represents an
unbounded loss on a metric ball as `⊤`; for `δ ≥ 0`, `z` is feasible. -/
noncomputable def Gf {Z : Type*} [MetricSpace Z] (f : Z → ℝ) (δ : ℝ) (z : Z) : EReal :=
  ⨆ (z' : Z) (_ : dist z' z ≤ δ), ((f z' - f z : ℝ) : EReal)

/-- `(ρ - d(z,D))₊`, with `d(z,∅)=∞`. In particular, this is zero for the empty set. -/
noncomputable def boundaryGap {Z : Type*} [MetricSpace Z] (ρ : ℝ) (D : Set Z)
    (z : Z) : ℝ :=
  (ENNReal.ofReal ρ - Metric.infEDist z D).toReal

/-- The order-infinity clause of Assumption 5. The finiteness conditions make its
real-valued inequality meaningful even when a loss is unbounded on a metric ball. -/
def Assumption5I {Z : Type*} [MetricSpace Z] (F : Set (Z → ℝ))
    (D : (Z → ℝ) → Set Z) (H : Z → ℝ) (δ0 M : ℝ) : Prop :=
  ∀ f ∈ F, ∀ z, localSlope f z ≠ ⊤ ∧
    ∀ δ : ℝ, 0 ≤ δ → δ < δ0 → Gf f δ z ≠ ⊤ ∧
      |(Gf f δ z).toReal - (localSlope f z).toReal * δ| ≤
        H z * δ ^ 2 + M * boundaryGap δ (D f) z

end WassVarReg.PInf
