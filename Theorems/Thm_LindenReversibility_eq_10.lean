import Mathlib
import Definitions.Def_QAlgorithms_Defs_Information
import Definitions.Def_LindenReversibility_relEntropy

open QAlgorithms (IsDensityMatrix)
open scoped ENNReal

namespace LindenReversibility

/-- Linden, Popescu, Schumacher, Westmoreland, arXiv:quant-ph/9912039v1, eq. (10), pp.2–3
(Donald's identity): if `ρ = ∑_k p_k ρ_k` is a convex combination of states and `σ` is any state,
then `−S(ρ‖σ) = ∑_k p_k (S(ρ_k‖ρ) − S(ρ_k‖σ))`.

**Formalization Note.** The relative entropy takes values in `ℝ≥0∞` (`+∞` off support), where
the printed differences may be `∞ − ∞`; the identity is stated in the additive form
`∑_k p_k S(ρ_k‖σ) = ∑_k p_k S(ρ_k‖ρ) + S(ρ‖σ)`, which is the printed one whenever that is
defined. The states live on an arbitrary finite index type `I` (Bob and Claire's `B × C` in the
paper). The outcomes are `Fin n`. -/
theorem eq_10 {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (p : Fin n → ℝ)
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1) (ρk : Fin n → Matrix I I ℂ)
    (hρk : ∀ k, IsDensityMatrix (ρk k)) (ρ : Matrix I I ℂ) (hρ : ρ = ∑ k, (p k : ℂ) • ρk k)
    (σ : Matrix I I ℂ) (hσ : IsDensityMatrix σ) :
    ∑ k, ENNReal.ofReal (p k) * relEntropy (ρk k) σ =
      ∑ k, ENNReal.ofReal (p k) * relEntropy (ρk k) ρ + relEntropy ρ σ := by sorry

end LindenReversibility

