import Mathlib
import Definitions.Def_StructBandit_dusaPolicy

open scoped BigOperators

namespace StructBandit

/-- **Lemma 10.**
Van Parys & Golrezaei, arXiv:2007.07302v3, Lemma 10, p.55 (proof App. G.1, p.71).

If `X_t ∩ {s_t > 2/ε}` occurs, then `min_{x∈X} N_t(x) ≥ ε⌈(s_t/4)/(1 + log(1 + s_t))⌉`.

**Formalization Note.** Under the standing hypotheses of Theorem 3 (`0 < ε < 1/|X|`; the proof uses
`ε < 1/|X|`). Deterministic, for every history DUSA can produce: round `t = |h| + 1` is an exploration
round, `s_t` is DUSA's exploration counter at `h` and `N_t` counts the pulls in `h`. -/
theorem lemma_10 {X : Type*} [Fintype X] [Nonempty X] {R : Finset ℝ} {S : Set (R → X → ℝ)}
    (hS : IsStructureSet S) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / (Fintype.card X : ℝ))
    {V : Type*} (rules : DusaRules S V) (v : V) (h : History R X)
    (hh : IsDusaHistory S ε rules v h) (hX : IsExplorationAt S ε rules v h)
    (hs : 2 / ε < ((dusaState S ε rules v h).s : ℝ)) :
    ε * (⌈((dusaState S ε rules v h).s : ℝ) / 4 /
          (1 + Real.log (1 + ((dusaState S ε rules v h).s : ℝ)))⌉₊ : ℝ)
      ≤ Finset.univ.inf' Finset.univ_nonempty (fun x => (pullCount h x : ℝ)) := by sorry

end StructBandit

