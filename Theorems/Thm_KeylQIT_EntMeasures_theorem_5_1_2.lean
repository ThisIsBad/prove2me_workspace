import Mathlib
import Definitions.Def_DHRUniq_BipartiteFunctional
import Definitions.Def_DHRUniq_IsUnitVec
import Definitions.Def_ObliviousRSP_pureState
import Definitions.Def_KeylQIT_EntMeasures_EvN
import Definitions.Def_KeylQIT_EntMeasures_PureAxioms

namespace KeylQIT.EntMeasures

/-- **Theorem 5.1.2** (Keyl, *Fundamentals of Quantum Information Theory*,
arXiv:quant-ph/0202122v1, Theorem 5.1.2, p. 65; corrected: `E_vN` in bits). The reduced von
Neumann entropy `E_vN` is the only entanglement measure on pure states which satisfies Axioms
E0 – E5:

* `E_vN` (5.3), with `log₂`, satisfies Axioms E0 – E5 on pure states; and
* every entanglement measure `E` on pure states satisfying Axioms E0 – E5 coincides with `E_vN`
  on every pure state `|ψ⟩⟨ψ|` of every finite dimensional bipartite system.

An entanglement measure on pure states is a family of functions (published
`DHRUniq.BipartiteFunctional`) read only at pure states `|ψ⟩⟨ψ|`, `ψ` a unit vector; the axioms
on pure states are `PureAxiomsE0toE5`. -/
theorem theorem_5_1_2 :
    PureAxiomsE0toE5 EvNFunctional ∧
      ∀ E : DHRUniq.BipartiteFunctional, PureAxiomsE0toE5 E →
        ∀ ⦃a b : Type⦄ [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (ψ : a × b → ℂ),
          DHRUniq.IsUnitVec ψ → E (ObliviousRSP.pureState ψ) = EvN (ObliviousRSP.pureState ψ) := by sorry

end KeylQIT.EntMeasures

