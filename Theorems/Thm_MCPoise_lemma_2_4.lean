import Mathlib
import Definitions.Def_MCPoise_auxGraph
import Definitions.Def_MCPoise_RouteState
import Definitions.Def_MCPoise_IsSparseCut

namespace MCPoise

/-- **Lemma 2.4 (a failed attempt gives a sparse cut).**
Jain, Niaparast, Ravi, *Polylog Pairwise Poise: Approximating Multicommodity Multicast*, STOC 2027 submission (manuscript sha256 2c6a7cc5…), Lemma 2.4, p.13: "Let C be a component processed by Algorithm 1, and suppose an attempt to send one unit from z_i to z*_C fails. Then, there
exists a breadth-first search algorithm that finds a set S ⊊ V(C) such that 0 < |S ∩ Z_C| ≤ |Z_C|/2 and w_C(S, V(C) \ S) ≤ (2/ρ)|S ∩ Z_C|."

For a piece `C` of the auxiliary graph whose pair vertices have weighted degree at most `1`, and a loop state `(b, cap, Q)` of Algorithm 1 at `b > 0`
where no path of at most `ρ²` edges avoids the exhausted copies: there is a sparse cut `S`, a ball `S_h` of `C ∖ U` for `U` the exhausted copies.

**Formalization Note.** The failing attempt is stated by its invariant `RouteState`, which is what the proof reads. The weighted-degree bound is the
invariant the proof takes from the initial graph (p.14: "Each pair vertex z_a has weighted degree at most 1 in the initial auxiliary graph, and
deletions only decrease this degree"). Any piece `C` is allowed, not only a component reached by a run. -/
theorem lemma_2_4 {k : ℕ} (lam : Fin k → Fin k → ℝ) (C : (auxGraph lam).Subgraph) (i z : Fin k) (ρ : ℕ)
    (b : ℝ) (cap : Copy k → ℝ) (Q : List (List (AVert k) × ℝ))
    (hw : ∀ a ∈ pairsOf C, wdeg C a ≤ 1)
    (hρ : 128 * Real.logb 2 (2 * (k : ℝ)) ≤ (ρ : ℝ))
    (hz : z ∈ pairsOf C) (hi : i ∈ pairsOf C) (hne : i ≠ z)
    (hst : RouteState ρ C i z b cap Q) (hb : 0 < b) (hfail : RouteFails ρ C i z cap) :
    ∃ S, IsSparseCut ρ C i z (zeroCap cap) S := by sorry

end MCPoise

