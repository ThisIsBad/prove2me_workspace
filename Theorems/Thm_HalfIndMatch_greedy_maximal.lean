import Mathlib
import Definitions.Def_HalfIndMatch_IsInducedMatching
import Definitions.Def_HalfIndMatch_greedyOut

namespace HalfIndMatch

/-- §3.1, pp.12–13: for every graph `G` on `Fin n`, every vertex order `σ` and every choice rule
`pick`, the output `M_n` of Greedy is a maximal induced matching of `G`.

Source: Dhawan, Kızıldağ, Maitra, Mao, Wee, *Half-Optimal Induced Matchings in Random Graphs: Online and Low-Degree Algorithms*, arXiv:2610.40369 (held version, sha256 a1b329a1…), §3.1, the claim after Algorithm 3.1, pp.12–13 (PDF pp.14–15).

**Formalization Note** Deterministic, for every graph. The order and the choice rule are
universally quantified (see `greedyOut`). -/
theorem greedy_maximal {n : ℕ} (G : SimpleGraph (Fin n)) (σ : Equiv.Perm (Fin n))
    (pick : ℕ → Finset (Fin n) → Fin n) :
    IsMaximalInducedMatching G (greedyOut G σ pick) := by sorry

end HalfIndMatch

