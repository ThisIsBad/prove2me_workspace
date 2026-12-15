import Mathlib
import Definitions.Def_WildeQIT_IsDensityOperator
import Definitions.Def_WildeQIT_QMemory_qRelEntropy
import Definitions.Def_EisertEntQIT_ModifiedREE_Basic
import Definitions.Def_EisertEntQIT_ModifiedREE_Measures

namespace EisertEntQIT.ModifiedREE

/-- **Proposition 2.7** (Eisert, *Entanglement in Quantum Information Theory*,
arXiv:quant-ph/0610253v1, Proposition 2.7, p. 30, PDF 40): "`E_μ` is an entanglement monotone for
all `μ ∈ [0, 1]`."

On `H = ℂ^N ⊗ ℂ^N`, `E_μ(σ) = min_{ω ∈ D_σ(H)} min_{ρ ∈ D_σ(H)} S(ρ‖μσ + (1 − μ)ω)` (2.42)
satisfies conditions (i)–(iii) for every `μ ∈ [0, 1]`, with values in `[0, +∞]` (`E_1` is `+∞` on
pure entangled states, p. 33); for `μ < 1` it is real-valued (finite) on every state, as condition
(i)'s `E : S(H) → ℝ` requires (the book relaxes this for `E_1` only, p. 33). -/
theorem proposition_2_7 {N : ℕ} (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    IsEntanglementMonotone (muRelEnt (a := Fin N) (b := Fin N) μ) ∧
      (μ < 1 → ∀ σ : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ, WildeQIT.IsDensityOperator σ →
        muRelEnt μ σ ≠ ⊤) := by sorry

end EisertEntQIT.ModifiedREE

