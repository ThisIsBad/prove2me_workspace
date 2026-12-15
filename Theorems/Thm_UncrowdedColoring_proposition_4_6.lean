import Mathlib
import Definitions.Def_UncrowdedColoring_IsUncrowded
import Definitions.Def_UncrowdedColoring_IsUniform
import Definitions.Def_UncrowdedColoring_SatisfiesP
import Definitions.Def_UncrowdedColoring_fOne

open scoped Classical

namespace UncrowdedColoring

/-- **Proposition 4.6**, p.18: `(L_1, F_1)` satisfies `P(1)`, with `|L_1(v)| = ⌈q_1⌉`.

Dhawan, Methuku, Vo, *List Coloring Uncrowded Hypergraphs at the Shattering Threshold*, STOC 2027
submission (manuscript sha256 2e7243ce…), Proposition 4.6, p.18.

**Formalization Note.** `L_1` is any trimming of `L` to size `⌈q_1⌉` ("removing colors arbitrarily");
lists may be infinite, and (C1) forces `|L(v)| ≥ ⌈q_1⌉`. The statement includes "F_1 is a family of
restriction hypergraphs" from the paragraph above the proposition. `d₀` only ensures `1 ∈ [s]`. -/
theorem proposition_4_6 (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1) :
    ∃ d₀ : ℕ, ∀ d : ℝ, (d₀ : ℝ) ≤ d →
      ∀ (V : Type) (H : Hypergraph V) (U : Finset V), (U : Set V) = H.vertexSet →
        IsUniform H k → IsUncrowded H →
        ∀ L : V → Set ℕ,
          -- (C1)
          (∀ v ∈ H.vertexSet, (L v).Infinite ∨
            (1 + ε) * (((k : ℝ) - 1) * (d / Real.log d)) ^ (1 / ((k : ℝ) - 1)) ≤ ((L v).ncard : ℝ)) →
          -- (C2)
          (∀ v ∈ H.vertexSet, ∀ c ∈ L v,
            (({e | e ∈ H.edgeSet ∧ v ∈ e ∧ ∀ u ∈ e, c ∈ L u} : Set (Set V)).ncard : ℝ) ≤ d) →
          ∀ L₁ : V → Finset ℕ,
            (∀ v ∈ U, (L₁ v : Set ℕ) ⊆ L v ∧ (L₁ v).card = ⌈qSeq k ε d 1⌉₊) →
            IsRestrictionFamily U L₁ (fOne H U L₁) ∧
              SatisfiesP k ε d 1 U L₁ (fOne H U L₁) := by sorry

end UncrowdedColoring

