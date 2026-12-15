import Mathlib
import Definitions.Def_QAlgorithms_Defs_Information
import Definitions.Def_LindenReversibility_liftA
import Definitions.Def_LindenReversibility_liftB
import Definitions.Def_LindenReversibility_liftC
import Definitions.Def_LindenReversibility_IsKrausFamily
import Definitions.Def_LindenReversibility_entA
import Definitions.Def_LindenReversibility_erBC

open QAlgorithms (act)
open scoped Matrix ENNReal

namespace LindenReversibility

/-- Linden, Popescu, Schumacher, Westmoreland, arXiv:quant-ph/9912039v1, eq. (15), p.3: Alice
measures, communicates the outcome `k`, and Bob, Claire and Alice apply unitaries
`U^B_k`, `U^C_k`, `U^A_k` depending on it (14); with `ρ̃_k` the resulting states,
`∑_k p_k E_r(ρ̃^{BC}_k) − E_r(ρ^{BC}) ≤ S(ρ^A) − ∑_k p_k S(ρ̃^A_k)`.

**Formalization Note.** Alice's measurement is a complete family `K_k` on `A`
(`IsKrausFamily`). With `φ_k = (K_k ⊗ 1 ⊗ 1) ψ` and `p_k = ‖φ_k‖²`, the final branch is
`ψ̃_k = (U^A_k ⊗ U^B_k ⊗ U^C_k) φ_k / ‖φ_k‖`. The inequality is stated in `ℝ≥0∞` in the
additive form `∑ p_k E_r(ψ̃_k) + ∑ p_k S_A(ψ̃_k) ≤ E_r(ψ) + S_A(ψ)` (every term is finite). -/
theorem eq_15 {A B C : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Nonempty B]
    [Fintype C] [DecidableEq C] [Nonempty C]
    (ψ : EuclideanSpace ℂ (A × (B × C))) (hψ : ‖ψ‖ = 1)
    {n : ℕ} (K : Fin n → Matrix A A ℂ) (hK : IsKrausFamily K)
    (UA : Fin n → Matrix A A ℂ) (hUA : ∀ k, UA k ∈ Matrix.unitaryGroup A ℂ)
    (UB : Fin n → Matrix B B ℂ) (hUB : ∀ k, UB k ∈ Matrix.unitaryGroup B ℂ)
    (UC : Fin n → Matrix C C ℂ) (hUC : ∀ k, UC k ∈ Matrix.unitaryGroup C ℂ) :
    let φ : Fin n → EuclideanSpace ℂ (A × (B × C)) := fun k => act (liftA (K k)) ψ
    let p : Fin n → ℝ := fun k => ‖φ k‖ ^ 2
    let ψt : Fin n → EuclideanSpace ℂ (A × (B × C)) := fun k =>
      (‖φ k‖⁻¹ : ℝ) • act (liftA (UA k)) (act (liftB (UB k)) (act (liftC (UC k)) (φ k)))
    ∑ k, ENNReal.ofReal (p k) * erBC (ψt k) + ∑ k, ENNReal.ofReal (p k) * entA (ψt k) ≤
      erBC ψ + entA ψ := by sorry

end LindenReversibility

