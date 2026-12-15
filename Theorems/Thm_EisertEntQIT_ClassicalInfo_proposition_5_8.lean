import Mathlib
import Definitions.Def_WildeQIT_IsDensityOperator
import Definitions.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.Def_EisertEntQIT_ClassicalInfo_Basic

namespace EisertEntQIT.ClassicalInfo

open ShadowTomography.QuantumLB

/-- **Proposition 5.8** (Eisert, *Entanglement in Quantum Information Theory*,
arXiv:quant-ph/0610253v1, Proposition 5.8, p. 100, PDF 110).

Let `σ_1, …, σ_n ∈ S(H)` be pure states of `H = H_A ⊗ H_B` with probabilities `p_1, …, p_n`, and let
`ΔE_R = ∑_i p_i E_R(σ_i) − E_R(∑_i p_i σ_i)` (5.81) and `ΔI = S(∑_i p_i σ_i)` (5.82). Then
`ΔE_R/ΔI ≤ 1` (5.83), stated as `∑_i p_i E_R(σ_i) ≤ E_R(∑_i p_i σ_i) + S(∑_i p_i σ_i)`. -/
theorem proposition_5_8 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (n : ℕ) (p : Fin n → ℝ) (σ : Fin n → Matrix (a × b) (a × b) ℂ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (hσ : ∀ i, IsPureState (σ i)) :
    ∑ i, ((p i : ℝ) : EReal) * EisertEntQIT.ModifiedREE.relEntEnt (σ i) ≤
      EisertEntQIT.ModifiedREE.relEntEnt (∑ i, (p i : ℂ) • σ i) + ((vnEntropy (∑ i, (p i : ℂ) • σ i) : ℝ) : EReal) := by sorry

end EisertEntQIT.ClassicalInfo

