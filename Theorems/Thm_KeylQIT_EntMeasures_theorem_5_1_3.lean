import Mathlib
import Definitions.Def_DHRUniq_BipartiteFunctional
import Definitions.Def_WildeQIT_IsDensityOperator
import Definitions.Def_KeylQIT_EntMeasures_Axioms
import Definitions.Def_KeylQIT_EntMeasures_EDEC

namespace KeylQIT.EntMeasures

/-- **Theorem 5.1.3** (Keyl, *Fundamentals of Quantum Information Theory*,
arXiv:quant-ph/0202122v1, Theorem 5.1.3, p. 66; corrected: Axiom E4 added). For each
entanglement measure `E` satisfying E0, E1, E2, E4 and E5b and each state `ρ ∈ S(H ⊗ K)` we have
`E_D(ρ) ≤ E(ρ) ≤ E_C(ρ)`.

`E` is a family of functions on the states of all finite dimensional bipartite systems
(published `DHRUniq.BipartiteFunctional`); `H = ℂ^a`, `K = ℂ^b`; `E_D` (5.9) and `E_C` (5.12)
are `EReal`-valued. The continuity Axiom E4 (5.1) is a hypothesis: the book calls it "a crucial
assumption in Theorem 5.1.2 and 5.1.3" (p. 63), and without it the lower bound fails (the
zero-error distillation rate satisfies E0, E1, E2, E5b and is strictly below `E_D` on a
non-maximally entangled pure two-qubit state). -/
theorem theorem_5_1_3 (E : DHRUniq.BipartiteFunctional)
    (hE0 : AxiomE0 E) (hE1 : AxiomE1 E) (hE2 : AxiomE2 E) (hE4 : AxiomE4 E) (hE5b : AxiomE5b E)
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) (hρ : WildeQIT.IsDensityOperator ρ) :
    ED ρ ≤ ((E ρ : ℝ) : EReal) ∧ ((E ρ : ℝ) : EReal) ≤ EC ρ := by sorry

end KeylQIT.EntMeasures

