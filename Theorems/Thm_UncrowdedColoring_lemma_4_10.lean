import Mathlib
import Definitions.Def_UncrowdedColoring_IsCompatible
import Definitions.Def_UncrowdedColoring_SatisfiesP
import Definitions.Def_UncrowdedColoring_nibblePsi

open scoped Classical

namespace UncrowdedColoring

/-- **Lemma 4.10**, p.25: the deterministic properties of the output of Algorithm 4.1.

Dhawan, Methuku, Vo, *List Coloring Uncrowded Hypergraphs at the Shattering Threshold*, STOC 2027
submission (manuscript sha256 2e7243ce…), Lemma 4.10, p.25.

**Formalization Note.** The lemma holds for every outcome `T` of the trials and every trimming `L̃`
(Step (6) trims "arbitrarily"). `k ≥ 2`, `0 < ε < 1`, and `d ≥ d₀(k, ε)` are the standing assumptions
of §4 (p.16). The trimming target is `⌈q_{i+1}⌉` and the input satisfies the corrected `P(i)` (see
`SatisfiesP`). -/
theorem lemma_4_10 (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1) :
    ∃ d₀ : ℕ, ∀ d : ℝ, (d₀ : ℝ) ≤ d →
      ∀ (V : Type) (U : Finset V) (L : V → Finset ℕ) (F : ℕ → Finset (Finset V)) (i : ℕ),
        i + 1 ≤ numSteps ε d → IsRestrictionFamily U L F → SatisfiesP k ε d i U L F →
        ∀ (T : TrialSpace U L) (Lt : V → Finset ℕ),
          IsTrimming (uTilde F T) (keptColours F T) Lt (qSeq k ε d (i + 1)) →
          -- (1)
          IsCompatible U L F (nibblePsi F T) ∧
          -- (2)
          (∀ ψt : V → Option ℕ, IsPartialAssignment (uTilde F T) ψt →
            IsCompatible (uTilde F T) Lt (fTilde k F T Lt) ψt →
            IsCompatible U L F (unionAssign (nibblePsi F T) ψt)) ∧
          -- (3)
          IsRank (unionHypergraph (uTilde F T) Lt (fTilde k F T Lt)) k ∧
          IsUncrowded (unionHypergraph (uTilde F T) Lt (fTilde k F T Lt)) ∧
          -- (4)
          ∀ c ∈ colours (uTilde F T) Lt, ∀ c' ∈ colours (uTilde F T) Lt, c ≠ c' →
            ∀ f ∈ fTilde k F T Lt c, ∀ f' ∈ fTilde k F T Lt c',
              (f = f' ∧ f.card = k) ∨ (f ∩ f').card ≤ 1 := by sorry

end UncrowdedColoring

