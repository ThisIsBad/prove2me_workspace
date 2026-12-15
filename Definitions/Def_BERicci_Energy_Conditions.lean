import Mathlib
import Definitions.Def_BERicci_Gamma_Setting

namespace BERicci.Energy

open MeasureTheory Filter Topology
open scoped ENNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- **Condition (MD)** (p. 21) for the metric `d` of `X`: `supp m = X` (the part of (MD.a) not carried by the
binders `[CompleteSpace X] [SecondCountableTopology X] [BorelSpace X]`) and (MD.b), finite measure of balls. -/
def MD (m : Measure X) : Prop := m.IsOpenPosMeasure ∧ BERicci.Gamma.MDb m

/-- **(ED.a)** (p. 33): every `ψ ∈ L_C` is 1-Lipschitz with respect to the metric of `X`. -/
def EDa (m : Measure X) (E : (X → ℝ) → ℝ≥0∞) : Prop :=
  ∀ ψ : X → ℝ, BERicci.Gamma.IsLC m E ψ → LipschitzWith 1 ψ

/-- **(ED.b)** (p. 33): every Lipschitz `ψ` with `|Dψ| ≤ 1` and bounded support belongs to `L_C`. -/
def EDb (m : Measure X) (E : (X → ℝ) → ℝ≥0∞) : Prop :=
  ∀ ψ : X → ℝ, (∃ K, LipschitzWith K ψ) → (∀ x, BERicci.Gamma.slope ψ x ≤ 1) →
    Bornology.IsBounded (Function.support ψ) → BERicci.Gamma.IsLC m E ψ

/-- `fs n ⇀ f` weakly in `L²(X, m)`, tested against every `h ∈ L²(X, m)`. -/
def L2WeakTendsto (m : Measure X) (fs : ℕ → X → ℝ) (f : X → ℝ) : Prop :=
  (∀ n, MemLp (fs n) 2 m) ∧ MemLp f 2 m ∧
    ∀ h : X → ℝ, MemLp h 2 m →
      Tendsto (fun n => ∫ x, fs n x * h x ∂m) atTop (𝓝 (∫ x, f x * h x ∂m))

/-- **Minimal weak gradient** `|Df|_w` (p. 24): `w ∈ L²(X, m)`, `w ≥ 0`, below every weak `L²` limit `G` of
`|Df_n|` along `Lip_b(X) ∩ L²(X, m) ∋ f_n ⇀ f`, and `Ch(f) = ½ ∫ w² dm`. -/
def IsMinWeakGrad (m : Measure X) (f w : X → ℝ) : Prop :=
  MemLp w 2 m ∧ 0 ≤ᵐ[m] w ∧
    (∀ (fs : ℕ → X → ℝ) (G : X → ℝ), (∀ n, BERicci.Gamma.IsLipB (fs n)) → L2WeakTendsto m fs f →
      L2WeakTendsto m (fun n x => (BERicci.Gamma.slope (fs n) x).toReal) G → w ≤ᵐ[m] G) ∧
    BERicci.Gamma.cheeger m f = (1 / 2 : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (w x ^ 2) ∂m

/-- **Upper gradient** (3.3), p. 22: a bounded Borel `g : X → [0, ∞)` is an upper gradient of `φ ∈ Lip(X)` if
for every absolutely continuous curve `γ ∈ AC([a, b]; X)` — (3.1) holds with some `v ∈ L¹(a, b)` — the map
`φ ∘ γ` satisfies `|d/dt φ(γ(t))| ≤ g(γ(t)) |γ̇|(t)` for a.e. `t ∈ (a, b)`. The metric velocity `|γ̇|` is the
a.e.-smallest admissible `v` and is itself admissible, so the inequality is stated, equivalently, for every
admissible `v` in place of `|γ̇|`. -/
def IsUpperGradient (g φ : X → ℝ) : Prop :=
  Measurable g ∧ (∀ x, 0 ≤ g x) ∧ (∃ C : ℝ, ∀ x, g x ≤ C) ∧
    ∀ (a b : ℝ) (γ : ℝ → X) (v : ℝ → ℝ), a ≤ b → IntegrableOn v (Set.Icc a b) →
      (∀ s t : ℝ, a ≤ s → s ≤ t → t ≤ b → dist (γ s) (γ t) ≤ ∫ r in s..t, v r) →
      ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), |deriv (fun r => φ (γ r)) t| ≤ g (γ t) * v t

end BERicci.Energy
