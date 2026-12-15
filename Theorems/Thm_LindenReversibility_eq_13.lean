import Mathlib
import Definitions.Def_QAlgorithms_Defs_Information
import Definitions.Def_QAlgorithms_Defs_Measurement
import Definitions.Def_QAlgorithms_Papers_Independent_Information100_P56
import Definitions.Def_LindenReversibility_relEntropy
import Definitions.Def_LindenReversibility_liftA
import Definitions.Def_LindenReversibility_IsKrausFamily
import Definitions.Def_LindenReversibility_erBC

open QAlgorithms (act traceLeft traceRight pureDensity)
open QAlgorithms.Papers.Independent.Information100.P56 (entropy)
open scoped Matrix ENNReal

namespace LindenReversibility

/-- Linden, Popescu, Schumacher, Westmoreland, arXiv:quant-ph/9912039v1, eq. (13), p.3: Alice
measures, with outcome probabilities `p_k` and post-measurement pure states `ρ^{ABC}_k`; then
`∑_k p_k E_r(ρ^{BC}_k) − E_r(ρ^{BC}) ≤ ∑_k p_k S(ρ^{BC}_k‖ρ^{BC}) = S(ρ^{BC}) − ∑_k p_k S(ρ^{BC}_k)
= S(ρ^A) − ∑_k p_k S(ρ^A_k)`, "the last step [being] valid since ρ^{ABC} and ρ^{ABC}_k are pure".

The three clauses are the inequality, the first equality, and the pure-state equalities giving
the second equality.

**Formalization Note.** Alice is the first factor `A`; `ρ^{BC} = Tr_A` (`traceLeft`) and
`ρ^A = Tr_{BC}` (`traceRight`). Her measurement is a complete family `K_k`
(`IsKrausFamily`). With `φ_k = (K_k ⊗ 1 ⊗ 1) ψ`, `p_k = ‖φ_k‖²` and the normalized branch is
`ψ_k = φ_k / ‖φ_k‖` (`0` when `p_k = 0`, a term that then drops out). The chain is stated in
`ℝ≥0∞` in additive form (every term is finite); the entropies are natural-log von Neumann
entropies. -/
theorem eq_13 {A B C : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Nonempty B]
    [Fintype C] [DecidableEq C] [Nonempty C]
    (ψ : EuclideanSpace ℂ (A × (B × C))) (hψ : ‖ψ‖ = 1)
    {n : ℕ} (K : Fin n → Matrix A A ℂ) (hK : IsKrausFamily K) :
    let φ : Fin n → EuclideanSpace ℂ (A × (B × C)) := fun k => act (liftA (K k)) ψ
    let p : Fin n → ℝ := fun k => ‖φ k‖ ^ 2
    let ψk : Fin n → EuclideanSpace ℂ (A × (B × C)) := fun k => (‖φ k‖⁻¹ : ℝ) • φ k
    (∑ k, ENNReal.ofReal (p k) * erBC (ψk k) ≤
        erBC ψ + ∑ k, ENNReal.ofReal (p k) *
          relEntropy (traceLeft (pureDensity (ψk k))) (traceLeft (pureDensity ψ))) ∧
    (∑ k, ENNReal.ofReal (p k) *
          relEntropy (traceLeft (pureDensity (ψk k))) (traceLeft (pureDensity ψ)) +
        ∑ k, ENNReal.ofReal (p k) * ENNReal.ofReal (entropy (traceLeft (pureDensity (ψk k)))) =
      ENNReal.ofReal (entropy (traceLeft (pureDensity ψ)))) ∧
    (entropy (traceLeft (pureDensity ψ)) = entropy (traceRight (pureDensity ψ)) ∧
      ∀ k, entropy (traceLeft (pureDensity (ψk k))) =
        entropy (traceRight (pureDensity (ψk k)))) := by sorry

end LindenReversibility

