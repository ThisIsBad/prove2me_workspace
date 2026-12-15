import Mathlib
import Definitions.Def_MinimaxWass_DataDep_Setting
import Definitions.Def_WassVarReg_PInf_Setting

open MeasureTheory Filter Topology
open scoped ENNReal

namespace WassVarReg.Boundary

/-- The indicator `1{d(z, D) < ρ}` of p. 8, (1), with `d(z, D)` as in `boundaryGap`. -/
noncomputable def nearIndicator {Z : Type*} [MetricSpace Z]
    (ρ : ℝ) (D : Set Z) (z : Z) : ℝ := by
  classical
  exact if Metric.infEDist z D < ENNReal.ofReal ρ then 1 else 0

/-- The class `I_ρ = {z ↦ 1{d(z, D_f) < ρ} : f ∈ F, D_f ≠ ∅}` of p. 8, (1).
`D f` is the set `D_f` of Assumption 1 attached to the loss `f`. -/
def indicatorClass {Z : Type*} [MetricSpace Z]
    (ρ : ℝ) (F : Set (Z → ℝ)) (D : (Z → ℝ) → Set Z) : Set (Z → ℝ) :=
  {h | ∃ f ∈ F, (D f).Nonempty ∧ h = nearIndicator ρ (D f)}

/-- The empirical Rademacher complexity `ℜ_n(H) = E_σ[sup_{h ∈ H} (1/n) Σ_i σ_i h(z_i)]` of p. 8,
at the sample `ω = (z_1, …, z_n)`. `E_σ` over i.i.d. uniform signs is the average over
`σ : Fin n → Bool` (`true ↦ +1`, `false ↦ -1`). The real `⨆` is bounded above for every class with
values in `[0, M]`, the only classes it is used for; for an empty class it is `0`. -/
noncomputable def empRademacher {Z : Type*} {n : ℕ}
    (H : Set (Z → ℝ)) (ω : Fin n → Z) : ℝ :=
  (1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool,
    ⨆ h : H, (1 / (n : ℝ)) * ∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * (h : Z → ℝ) (ω i)

/-- The Rademacher complexity `E_⊗[ℜ_n(H)]` of `H` with respect to `P` for sample size `n` (p. 8):
the expectation of `empRademacher H` under the `n`-fold product `P^{⊗n}` (p. 4). The Bochner integral
is the expectation whenever `empRademacher H` is measurable (`RademacherMeasurable`), since it is
bounded for classes with values in `[0, M]`. -/
noncomputable def rademacher {Z : Type*} [MeasurableSpace Z]
    (n : ℕ) (P : ProbabilityMeasure Z) (H : Set (Z → ℝ)) : ℝ :=
  ∫ ω, empRademacher H ω ∂(MinimaxWass.DataDep.sampleLaw n P)

/-- The uniform deviation `sup_{h ∈ H} {E_{P_n}[h] - E_P[h]}` of the proof of Lemma EC.5, p. ec4. -/
noncomputable def uniformDeviation {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (P : ProbabilityMeasure Z) (H : Set (Z → ℝ)) (ω : Fin n → Z) : ℝ :=
  ⨆ h : H, ((1 / (n : ℝ)) * ∑ i : Fin n, (h : Z → ℝ) (ω i) - ∫ z, (h : Z → ℝ) z ∂(P : Measure Z))

/-- The double-sample deviation `sup_{h ∈ H} (1/n) Σ_i (h(z_i) - h(z'_i))` of the standard
symmetrization argument invoked in the proof of Lemma EC.5, p. ec4, at a sample and a ghost sample. -/
noncomputable def ghostDeviation {Z : Type*} {n : ℕ}
    (H : Set (Z → ℝ)) (ωω' : (Fin n → Z) × (Fin n → Z)) : ℝ :=
  ⨆ h : H, (1 / (n : ℝ)) * ∑ i : Fin n, ((h : Z → ℝ) (ωω'.1 i) - (h : Z → ℝ) (ωω'.2 i))

/-- Measurability guard (added technical hypothesis, implicit in the paper): the uniform deviation,
the empirical Rademacher complexity and the double-sample deviation of `H` at sample size `n` are
measurable. It holds, for instance, for countable `H`. -/
def RademacherMeasurable {Z : Type*} [MeasurableSpace Z]
    (n : ℕ) (P : ProbabilityMeasure Z) (H : Set (Z → ℝ)) : Prop :=
  Measurable (uniformDeviation (n := n) P H) ∧
  Measurable (empRademacher (n := n) H) ∧
  Measurable (ghostDeviation (n := n) H)

/-- Assumption 3 (Bounded density), p. 7:
`limsup_{δ ↓ 0} sup_{f ∈ F : D_f ≠ ∅} P{z : 0 < d(z, D_f) < δ} / δ < ∞`, computed in `ℝ≥0∞`,
with `δ ↓ 0` the filter `𝓝[>] 0`. -/
def Assumption3 {Z : Type*} [MetricSpace Z] [MeasurableSpace Z]
    (P : ProbabilityMeasure Z) (F : Set (Z → ℝ)) (D : (Z → ℝ) → Set Z) : Prop :=
  Filter.limsup (fun δ : ℝ => ⨆ f ∈ F, ⨆ (_ : (D f).Nonempty),
      (P : Measure Z) {z | 0 < Metric.infEDist z (D f) ∧
        Metric.infEDist z (D f) < ENNReal.ofReal δ} / ENNReal.ofReal δ)
    (𝓝[>] (0 : ℝ)) < ⊤

end WassVarReg.Boundary
