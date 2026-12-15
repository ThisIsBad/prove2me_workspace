import Mathlib
import Definitions.Def_WildeQIT_IsDensityOperator
import Definitions.Def_WildeQIT_QMemory_qRelEntropy
import Definitions.Def_EisertEntQIT_ModifiedREE_Basic
import Definitions.Def_EisertEntQIT_ModifiedREE_Distillable
import Definitions.Def_EisertEntQIT_ModifiedREE_Measures
import Definitions.Def_EisertEntQIT_Negativity_Basic

/-!
# Bipartite states, partial trace, pure states, `n` copies, separable states and the relative
# entropy of entanglement (Eisert, *Entanglement in Quantum Information Theory*, Ch. 1–2)

Eisert, *Entanglement in Quantum Information Theory*, arXiv:quant-ph/0610253v1.

A bipartite operator on `H_A ⊗ H_B` is a complex matrix indexed by `a × b`, Alice's index first.
States are the published `WildeQIT.IsDensityOperator` (positive semidefinite, trace one; p. 8,
PDF 18). `S(σ‖ρ)` is the published `WildeQIT.QMemory.qRelEntropy` (base 2, `+∞` when
`supp σ ⊄ supp ρ`; Eq. (7.7), p. III, PDF 135).
-/

namespace EisertEntQIT.ClassicalInfo

open Matrix WildeQIT WildeQIT.QMemory

/-- A **pure state**: a state `σ` with `σ² = σ` (a rank-one projection `|ψ⟩⟨ψ|`). -/
def IsPureState {n : Type} [Fintype n] [DecidableEq n] (σ : Matrix n n ℂ) : Prop :=
  IsDensityOperator σ ∧ σ * σ = σ

end EisertEntQIT.ClassicalInfo
