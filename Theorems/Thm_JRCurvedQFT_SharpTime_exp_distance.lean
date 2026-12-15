import Mathlib
import Definitions.Def_JRCurvedQFT_SharpTime_IsRiemannianVolume
import Definitions.Def_JRCurvedQFT_SharpTime_IsGaussianField
import Definitions.Def_JRCurvedQFT_SharpTime_expVec

open scoped Manifold ContDiff ENNReal Topology
open Bundle MeasureTheory

namespace JRCurvedQFT.SharpTime

/-- **Proof of Theorem 4.4, p. 25 (corrected).** The `ℰ`-distance of two exponential vectors:
`∫ |e^{iΦ(f)} − e^{iΦ(g)}|² dµ_C = 2(1 − e^{−½‖f−g‖²₋₁})`.

Jaffe, Ritter, *Quantum Field Theory on Curved Backgrounds. I. The Euclidean Functional Integral*, arXiv:hep-th/0609003v1, proof of Theorem 4.4, p. 25: "The L² norm in ℰ, ∫ |e^{iΦ(f)} − e^{iΦ(g)}|² dµ_C(Φ) =
2(1 − e^{−½‖f−g‖₋₁}), is controlled in terms of the norm ‖ ‖₋₁ on Sobolev space".

Setting (Definition 4.1): `M` is a complete, connected, smooth Riemannian manifold of dimension
`d` (charts in `ℝ^d`, smooth metric, distance = Riemannian distance) with a static structure `S`
(flow `φ_s` of the static Killing field, time function `t`, slice `Σ = {t = 0}`), and `μ` is its
Riemannian volume. `m > 0` and `Φ` is the free field. For `h, k ∈ H₋₁(M)`:
`‖e^{iΦ(h)} − e^{iΦ(k)}‖²_ℰ = 2(1 − e^{−‖h − k‖²₋₁/2})`.

**Formalization Note** Correction: the printed exponent lacks the square of `‖f − g‖₋₁`
(`E|e^{iX} − e^{iY}|² = 2 − 2e^{−½Var(X−Y)}`). -/
theorem exp_distance {d : ℕ} {M : Type} [EMetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ (EuclideanSpace ℝ (Fin d))
      (fun (x : M) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x)]
    [IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) M] [CompleteSpace M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) (hμ : IsRiemannianVolume (d := d) μ)
    (m : ℝ) (hm : 0 < m) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Φ : ((M → ℝ) → ℝ) → Ω → ℝ) (hΦ : IsGaussianField (d := d) μ m P Φ)
    (h k : (M → ℝ) → ℝ) (hh : IsHminus1 (d := d) μ m h) (hk : IsHminus1 (d := d) μ m k) :
    ‖expVec P Φ h - expVec P Φ k‖ ^ 2
      = 2 * (1 - Real.exp (-((negSobolevNorm (d := d) μ m (h - k)).toReal ^ 2 / 2))) := by sorry

end JRCurvedQFT.SharpTime

