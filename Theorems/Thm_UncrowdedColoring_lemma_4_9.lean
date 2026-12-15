import Mathlib
import Definitions.Def_UncrowdedColoring_SatisfiesP
import Definitions.Def_UncrowdedColoring_trialLaw

open scoped Classical

namespace UncrowdedColoring

/-- **Lemma 4.9**, p.25: both inequalities for the discard probability.

Dhawan, Methuku, Vo, *List Coloring Uncrowded Hypergraphs at the Shattering Threshold*, STOC 2027
submission (manuscript sha256 2e7243ce…), Lemma 4.9, p.25.

**Formalization Note.** `k ≥ 2`, `0 < ε < 1`, and `d ≥ d₀(k, ε)` are the standing assumptions of §4
(p.16); the input of Algorithm 4.1 satisfies `P(i)` for `i ∈ [s − 1]`. `P(c ∈ D(v))` is `discardProb`,
under the law of the activations and colors. The upper bound shows `P(c ∉ D(v)) ≥ keep_i`, so the clip
in `coin (eqBias …)` is inactive. -/
theorem lemma_4_9 (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1) :
    ∃ d₀ : ℕ, ∀ d : ℝ, (d₀ : ℝ) ≤ d →
      ∀ (V : Type) (U : Finset V) (L : V → Finset ℕ) (F : ℕ → Finset (Finset V)) (i : ℕ),
        i + 1 ≤ numSteps ε d → IsRestrictionFamily U L F → SatisfiesP k ε d i U L F →
        ∀ v ∈ U, ∀ c ∈ L v,
          discardProb U L F ε d v c ≤
              ∑ ℓ ∈ Finset.Icc 2 k,
                (ellDegree (F c) ℓ v : ℝ) * (alpha ε d / qSeq k ε d i) ^ (ℓ - 1) ∧
            ∑ ℓ ∈ Finset.Icc 2 k,
                (ellDegree (F c) ℓ v : ℝ) * (alpha ε d / qSeq k ε d i) ^ (ℓ - 1) ≤
              1 - keep k ε d i := by sorry

end UncrowdedColoring

