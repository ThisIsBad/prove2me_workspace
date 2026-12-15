import Mathlib
import Definitions.Def_JRCurvedQFT_SharpTime_negSobolevNorm

open scoped Manifold ContDiff ENNReal Topology
open Bundle MeasureTheory

namespace JRCurvedQFT.SharpTime

variable {d : ℕ} {M : Type} [EMetricSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x)]

/-- `ℓ` is an element of the **Sobolev space `H₋₁(M)`**: it is linear on test functions and has
finite norm `‖ℓ‖₋₁`.

Jaffe, Ritter, *Quantum Field Theory on Curved Backgrounds. I. The Euclidean Functional Integral*, arXiv:hep-th/0609003v1, §1.3, p. 4: "We work with test functions in H₋₁(M)".

**Formalization Note** Reading 4: an element of `H₋₁(M)` (the dual of `H₁(M)`) is represented by
any functional agreeing with it on `C_c^∞(M)`; two representatives with `‖ℓ − ℓ'‖₋₁ = 0` are the
same element. -/
def IsHminus1 [MeasurableSpace M] (μ : Measure M) (m : ℝ) (ℓ : (M → ℝ) → ℝ) : Prop :=
  (∀ (a : ℝ) (u v : M → ℝ), IsTestFunction (d := d) u → IsTestFunction (d := d) v →
    ℓ (a • u + v) = a * ℓ u + ℓ v) ∧ negSobolevNorm (d := d) μ m ℓ < ⊤

end JRCurvedQFT.SharpTime
