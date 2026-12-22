import Mathlib
import Definitions.Def_WildeQIT_partialTrace
import Definitions.Def_WildeQIT_QMemory_vonNeumann
import Definitions.Def_ObliviousRSP_pureState

namespace WildeQIT.EntManip

/-- **Entropy of entanglement `H(A)_ψ`** of a bipartite pure state (Wilde, *From Classical to
Quantum Shannon Theory*, arXiv:1106.1445v8, Ch. 19, p. 533 and Theorem 19.4.1, p. 541): the
quantum entropy of the reduced state `ψ_A = Tr_B{|ψ⟩⟨ψ|_{AB}}`.

**Formalization Note** `|ψ⟩_{AB}` is a vector on `a × b`; `Tr_B` is the published
`WildeQIT.partialTraceRight`; `|ψ⟩⟨ψ|` is the published `ObliviousRSP.pureState`;
entropy in bits. -/
noncomputable def entEntropy {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    (ψ : a × b → ℂ) : ℝ :=
  WildeQIT.QMemory.vonNeumann (WildeQIT.partialTraceRight (ObliviousRSP.pureState ψ))

end WildeQIT.EntManip
