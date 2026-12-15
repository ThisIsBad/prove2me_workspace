import Mathlib
import Definitions.Def_ZOGlobalLB_Supplement_adaptiveScore

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

universe u

namespace ZOGlobalLB

namespace Supplement

/-- **Theorem A.4 (Adaptive Gaussian likelihood and score chain rule).** Xia, Yuan,
*On Global Joint Lower Bounds in Zeroth-Order Nonconvex Optimization*, arXiv:2610.19652,
Theorem A.4, pp.34--35.

For a finite adaptive transcript whose next response, conditional on the past, is either a
parameter-independent point mass or a Gaussian with positive history-dependent variance and a
differentiable conditional mean, the log-likelihood score is the sum of the conditional scores.
The scores have conditional mean zero and the displayed conditional second moment, are pairwise
orthogonal in `L²`, and hence their squared `L²` norms add.

**Formalization Note.** A smooth parameter is expressed in a Euclidean coordinate chart `E p`,
which is the tangent-coordinate reading of the paper's manifold notation. A conditional Gaussian
response is realized as `m_i(v,h) + sqrt(s_i²(h)) Z_i`, where `Z_i` has standard normal law and is
independent of the realized past; every such conditional Gaussian kernel has this realization on
an extension. The branch, variance, and deterministic response are functions only of history.
The conditional-moment conclusions use their defining bounded-test-function identities, avoiding
any version choice for conditional expectation. -/
theorem theorem_A_4 {n p : ℕ} (v : E p) {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (branch : (i : Fin n) → (Fin i.val → ℝ) → Bool)
    (variance : (i : Fin n) → (Fin i.val → ℝ) → ℝ)
    (mean : (i : Fin n) → (Fin i.val → ℝ) → E p → ℝ)
    (deterministic : (i : Fin n) → (Fin i.val → ℝ) → ℝ)
    (Y : Ω → Fin n → ℝ) (Z : Fin n → Ω → ℝ)
    (hbranch : ∀ i, Measurable (branch i))
    (hvariance : ∀ i, Measurable (variance i))
    (hdet : ∀ i, Measurable (deterministic i))
    (hYmeas : ∀ i, Measurable fun ω => Y ω i)
    (hmeanMeas : ∀ i w, Measurable fun h => mean i h w)
    (hmean : ∀ i h, DifferentiableAt ℝ (mean i h) v)
    (hpos : ∀ i h, branch i h = true → 0 < variance i h)
    (hY : ∀ ω i, Y ω i =
      if branch i (transcriptPrefix Y i ω) then
        mean i (transcriptPrefix Y i ω) v +
          Real.sqrt (variance i (transcriptPrefix Y i ω)) * Z i ω
      else deterministic i (transcriptPrefix Y i ω))
    (hZmeas : ∀ i, Measurable (Z i))
    (hZlaw : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    (hZpast : ∀ i, IndepFun (Z i) (transcriptPrefix Y i) P)
    (henergy : (∑ i, ∫⁻ ω, ENNReal.ofReal
      (if branch i (transcriptPrefix Y i ω) then
        ‖gradient (mean i (transcriptPrefix Y i ω)) v‖ ^ 2 /
          variance i (transcriptPrefix Y i ω)
       else 0) ∂P) ≠ ⊤) :
    (∀ᵐ ω ∂P,
      gradient (fun w : E p => ∑ i,
        if branch i (transcriptPrefix Y i ω) then
          -(Y ω i - mean i (transcriptPrefix Y i ω) w) ^ 2 /
            (2 * variance i (transcriptPrefix Y i ω))
        else 0) v =
      ∑ i, adaptiveScore v branch variance mean Y i ω) ∧
    (∀ (i : Fin n) (φ : (Fin i.val → ℝ) → ℝ), Measurable φ →
      (∃ M : ℝ, 0 ≤ M ∧ ∀ h, |φ h| ≤ M) →
      Integrable (fun ω => φ (transcriptPrefix Y i ω) •
        adaptiveScore v branch variance mean Y i ω) P ∧
      (∫ ω, φ (transcriptPrefix Y i ω) •
        adaptiveScore v branch variance mean Y i ω ∂P) = 0 ∧
      Integrable (fun ω => φ (transcriptPrefix Y i ω) *
        ‖adaptiveScore v branch variance mean Y i ω‖ ^ 2) P ∧
      (∫ ω, φ (transcriptPrefix Y i ω) *
          ‖adaptiveScore v branch variance mean Y i ω‖ ^ 2 ∂P) =
        ∫ ω, φ (transcriptPrefix Y i ω) *
          (if branch i (transcriptPrefix Y i ω) then
            ‖gradient (mean i (transcriptPrefix Y i ω)) v‖ ^ 2 /
              variance i (transcriptPrefix Y i ω)
           else 0) ∂P) ∧
    (∀ i j : Fin n, i ≠ j →
      Integrable (fun ω =>
        inner ℝ (adaptiveScore v branch variance mean Y i ω)
          (adaptiveScore v branch variance mean Y j ω)) P ∧
      (∫ ω,
        inner ℝ (adaptiveScore v branch variance mean Y i ω)
          (adaptiveScore v branch variance mean Y j ω) ∂P) = 0) ∧
    Integrable (fun ω => ‖∑ i, adaptiveScore v branch variance mean Y i ω‖ ^ 2) P ∧
    (∫ ω, ‖∑ i, adaptiveScore v branch variance mean Y i ω‖ ^ 2 ∂P) =
      ∑ i, ∫ ω, ‖adaptiveScore v branch variance mean Y i ω‖ ^ 2 ∂P := by sorry

end Supplement

end ZOGlobalLB

