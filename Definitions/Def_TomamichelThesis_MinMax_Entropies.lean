import Mathlib
import Definitions.Def_WildeQIT_partialTrace
import Definitions.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.Def_TomamichelThesis_MinMax_Operators

open Matrix
open scoped Kronecker ComplexOrder

namespace TomamichelThesis.MinMax

/-!
# The SDP functional Φ and the conditional min-, max- and von Neumann entropies

M. Tomamichel, *A Framework for Non-Asymptotic Quantum Information Theory*, arXiv:1203.2142v2,
Definition 4.1 (p. 58), Definition 4.2 (p. 60), Definition 4.3 (p. 62), Section 4.5 (p. 65).
Logarithms are binary (`Real.logb 2`, Table 3, p. 6). A bipartite operator on `H_A ⊗ H_B` is
indexed by `a × b`; `ρ_B = tr_A ρ_AB` is `WildeQIT.partialTraceLeft`.
-/

variable {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]

/-- Section 4.5 (p. 65): the SDP functional `Φ_{A|B}(K) = min {tr σ_B : σ_B ≥ 0, 1_A ⊗ σ_B ≥ K}`
for Hermitian `K ∈ H(H_AB)`. (The feasible set is nonempty and bounded below by `0` for Hermitian
`K`, and the minimum is attained; on a non-Hermitian `K` the set is empty.) -/
noncomputable def Phi (K : Matrix (a × b) (a × b) ℂ) : ℝ :=
  sInf {t : ℝ | ∃ σ : Matrix b b ℂ, σ.PosSemidef ∧
    ((1 : Matrix a a ℂ) ⊗ₖ σ - K).PosSemidef ∧ t = σ.trace.re}

/-- Definition 4.1 (p. 58): the min-entropy of `A` conditioned on `B` of `ρ_AB ∈ S≤(H_AB)`,
`H_min(A|B)_ρ = max_{σ ∈ S≤(H_B)} sup {λ ∈ ℝ : ρ_AB ≤ 2^{−λ} 1_A ⊗ σ_B}`, written as one
supremum over the pairs `(σ, λ)`. -/
noncomputable def Hmin (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  sSup {lam : ℝ | ∃ σ : Matrix b b ℂ, IsSubnormalized σ ∧
    (((2 : ℝ) ^ (-lam) : ℝ) • ((1 : Matrix a a ℂ) ⊗ₖ σ) - ρ).PosSemidef}

/-- Definition 4.2 (p. 60): the max-entropy of `A` conditioned on `B` of `ρ_AB ∈ S≤(H_AB)`,
`H_max(A|B)_ρ = max_{σ ∈ S≤(H_B)} log ‖√ρ_AB √(1_A ⊗ σ_B)‖₁²`. Since `log` is increasing, this is
`log` of the maximum of `‖√ρ_AB √(1_A ⊗ σ_B)‖₁²`, which is how it is written here (the maximum is
positive for `ρ ≠ 0`, so no `log 0` occurs). -/
noncomputable def Hmax (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  Real.logb 2 (sSup {F : ℝ | ∃ σ : Matrix b b ℂ, IsSubnormalized σ ∧
    F = traceNorm (msqrt ρ * msqrt ((1 : Matrix a a ℂ) ⊗ₖ σ)) ^ 2})

/-- Definition 4.3 (p. 62): the conditional von Neumann entropy of `ρ_AB ∈ S≤(H_AB)`,
`H(A|B)_ρ = H(ρ_AB) − H(ρ_B)` with `H(ρ) = −tr(ρ log ρ)` (binary log), without renormalizing
`ρ`. `H` is the published `ShadowTomography.QuantumLB.vnEntropy` (`−∑ λ log₂ λ` over the
eigenvalues, which is `−tr(ρ log ρ)` for every positive semi-definite `ρ`). -/
noncomputable def condEntropy (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  ShadowTomography.QuantumLB.vnEntropy ρ -
    ShadowTomography.QuantumLB.vnEntropy (WildeQIT.partialTraceLeft ρ)

end TomamichelThesis.MinMax
