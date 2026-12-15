import Mathlib

open scoped Manifold ContDiff ENNReal Topology
open Bundle MeasureTheory

namespace JRCurvedQFT.SharpTime

/-- The **exponential vector** `e^{iΦ(h)} ∈ ℰ = L²(Ω, P; ℂ)`.

Jaffe, Ritter, *Quantum Field Theory on Curved Backgrounds. I. The Euclidean Functional Integral*, arXiv:hep-th/0609003v1, p. 5 (`ℰ := L²(H₋∞, µ)`, the vectors `e^{iΦ(f)}`), Definition 1.2, p. 5, and Theorem 4.4,
p. 24 (`exp(iΦ(f₀))`).

**Formalization Note** The function `w ↦ exp(iΦ(h)(w))` has modulus 1, so it is in `L²` as soon as it
is (a.e. strongly) measurable, which holds for every `h ∈ H₋₁` under `IsGaussianField`. For a
non-measurable `Φ(h)` the value is the junk `0`; no statement uses it there. -/
noncomputable def expVec {X Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (Φ : X → Ω → ℝ) (h : X) : Lp ℂ 2 P :=
  open Classical in
  if hm : AEStronglyMeasurable (fun w => Complex.exp (↑(Φ h w) * Complex.I)) P then
    (MemLp.of_bound hm 1 (ae_of_all _ fun w => le_of_eq (Complex.norm_exp_ofReal_mul_I _))).toLp _
  else 0

end JRCurvedQFT.SharpTime
