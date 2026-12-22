import Mathlib
import Definitions.Def_DHRUniq_IsUnitVec
import Definitions.Def_DHRUniq_schmidtCoeffs
import Definitions.Def_DHRUniq_Majorizes
import Definitions.Def_WildeQIT_EntManip_IsLOCC
import Definitions.Def_ObliviousRSP_pureState

namespace KeylQIT.EntMeasures

/-- **Theorem 5.1.1** (Keyl, *Fundamentals of Quantum Information Theory*,
arXiv:quant-ph/0202122v1, Theorem 5.1.1, p. 64; Nielsen). A pure state
`ψ = ∑_j λ_j^{1/2} e_j ⊗ e'_j ∈ H ⊗ K` can be transformed into another pure state
`φ = ∑_j μ_j^{1/2} f_j ⊗ f'_j ∈ H ⊗ K` via a LOCC operation iff the Schmidt coefficients of `ψ`
are majorized by those of `φ`, i.e. `λ ≺ μ` ((5.4): with `λ`, `μ` in decreasing order,
`∑_{j≤k} λ_j ≤ ∑_{j≤k} μ_j` for `k = 1, …, min(M, N)`).

`H = ℂ^a`, `K = ℂ^b`; `ψ`, `φ` are unit vectors (published `DHRUniq.IsUnitVec`), `|ψ⟩⟨ψ|` is the
published `ObliviousRSP.pureState`, LOCC channels are the published `WildeQIT.EntManip.IsLOCC`
(Schrödinger picture). The Schmidt coefficients `λ_j` (the squared Schmidt amplitudes, the
nonzero eigenvalues of the reduced state, in decreasing order) are the published
`DHRUniq.schmidtCoeffs`, and `λ ≺ μ` is the published `DHRUniq.Majorizes μ λ` (`μ` majorizes
`λ`). Both directions are stated. -/
theorem theorem_5_1_1 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψ φ : a × b → ℂ) (hψ : DHRUniq.IsUnitVec ψ) (hφ : DHRUniq.IsUnitVec φ) :
    (∃ T : Matrix (a × b) (a × b) ℂ → Matrix (a × b) (a × b) ℂ,
        WildeQIT.EntManip.IsLOCC T ∧ T (ObliviousRSP.pureState ψ) = ObliviousRSP.pureState φ) ↔
      DHRUniq.Majorizes (DHRUniq.schmidtCoeffs φ) (DHRUniq.schmidtCoeffs ψ) := by sorry

end KeylQIT.EntMeasures

