import Mathlib
import Definitions.Def_JRCurvedQFT_SharpTime_IsHminus1

open scoped Manifold ContDiff ENNReal Topology
open Bundle MeasureTheory

namespace JRCurvedQFT.SharpTime

variable {d : ℕ} {M : Type} [EMetricSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x)]

/-- `Φ` is the **Euclidean free field**: an isonormal Gaussian process on `H₋₁(M)` over the
probability space `(Ω, P)`.

Jaffe, Ritter, *Quantum Field Theory on Curved Backgrounds. I. The Euclidean Functional Integral*, arXiv:hep-th/0609003v1, p. 5: "There is a unique Gaussian measure µ defined on the dual H₋∞ with covariance C. This
means that S(f) ≡ ∫ e^{iΦ(f)} dµ(Φ) = e^{−½⟨f, Cf⟩}".

For every `h ∈ H₋₁(M)`: `Φ(h)` is measurable with law `N(0, ‖h‖²₋₁)`; and `Φ` is linear almost
surely: `Φ(a h + k) = a Φ(h) + Φ(k)` `P`-a.s.

**Formalization Note** Reading 6 (generalization): any isonormal field replaces Minlos' measure on
`H₋∞`; all statements depend only on the joint law, which is the Gaussian with covariance `C`
(characteristic function `e^{−½⟨f,Cf⟩}`). -/
def IsGaussianField [MeasurableSpace M] (μ : Measure M) (m : ℝ) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (Φ : ((M → ℝ) → ℝ) → Ω → ℝ) : Prop :=
  (∀ h, IsHminus1 (d := d) μ m h → Measurable (Φ h) ∧
    P.map (Φ h) = ProbabilityTheory.gaussianReal 0 ((negSobolevNorm (d := d) μ m h).toNNReal ^ 2)) ∧
  ∀ (a : ℝ) (h k : (M → ℝ) → ℝ), IsHminus1 (d := d) μ m h → IsHminus1 (d := d) μ m k →
    Φ (a • h + k) =ᵐ[P] fun w => a * Φ h w + Φ k w

end JRCurvedQFT.SharpTime
