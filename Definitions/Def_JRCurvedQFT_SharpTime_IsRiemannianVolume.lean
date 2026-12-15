import Mathlib
import Definitions.Def_JRCurvedQFT_SharpTime_chartGram

open scoped Manifold ContDiff ENNReal Topology
open Bundle MeasureTheory

namespace JRCurvedQFT.SharpTime

variable {d : ℕ} {M : Type} [EMetricSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x)]

/-- `μ` is the **Riemannian volume measure** `dvol` of `M`.

Jaffe, Ritter, *Quantum Field Theory on Curved Backgrounds. I. The Euclidean Functional Integral*, arXiv:hep-th/0609003v1, p. 3: "The notation L²(M) is used when M is a C^∞ Riemannian manifold, and implicitly refers
to the Riemannian volume measure on M, which we sometimes denote by dvol"; in coordinates the
density is `√𝒢`, `𝒢 = det(g_ab)` ((4.2), p. 21).

The predicate says: for every chart (the chart of `M` at `p`) and every measurable `A` inside its
source, `μ(A) = ∫_{chart(A)} √det g_ab(x) dx` (Lebesgue measure on ℝ^d).

**Formalization Note** Reading 4: the measure is given by this characterization (it determines
`μ`, since countably many charts cover `M`) instead of a construction; theorems quantify over every
`μ` satisfying it. -/
def IsRiemannianVolume [MeasurableSpace M] (μ : Measure M) : Prop :=
  ∀ (p : M) (A : Set M), MeasurableSet A →
    A ⊆ (chartAt (EuclideanSpace ℝ (Fin d)) p).source →
    μ A = ∫⁻ x in extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) p '' A,
      ENNReal.ofReal (Real.sqrt (chartGram p x).det)

end JRCurvedQFT.SharpTime
