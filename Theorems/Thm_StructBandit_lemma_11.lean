import Mathlib
import Definitions.Def_StructBandit_dusaPolicy

open scoped BigOperators

namespace StructBandit

/-- **Lemma 11.**
Van Parys & Golrezaei, arXiv:2007.07302v3, Lemma 11, p.56 (proof App. G.2, p.72).

During an exploration round `t ≤ T`, `N_t(x_t) ≤ (1+ε)‖η_t‖_∞ log(T)`, where `η_t = SU(P_t, η′_t; µ_t, ε)`
is the shallow-update target of round `t`.

**Formalization Note.** Under the standing hypotheses of Theorem 3 (`0 < ε < 1/|X|`). Deterministic, for
every history DUSA can produce and every `T ≥ t = |h| + 1`. When the shallow update returns `+∞` (`none`)
the right side is `+∞` and there is nothing to prove, so the statement is made for `η_t = some η`, with
`‖η‖_∞ = max_x |η(x)|`, the norm over all arms: `x̄_t` ranges over `X` in Algorithm 1, so the pulled arm
need not be suboptimal for `P_t`. -/
theorem lemma_11 {X : Type*} [Fintype X] [Nonempty X] {R : Finset ℝ} {S : Set (R → X → ℝ)}
    (hS : IsStructureSet S) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / (Fintype.card X : ℝ))
    {V : Type*} (rules : DusaRules S V) (v : V) (h : History R X) (T : ℕ)
    (hh : IsDusaHistory S ε rules v h) (hX : IsExplorationAt S ε rules v h)
    (hT : h.length + 1 ≤ T) (η : X → ℝ) (hη : etaAt S ε rules v h = some η) :
    (pullCount h (dusaPolicy S ε rules v h) : ℝ)
      ≤ (1 + ε) * Finset.univ.sup' Finset.univ_nonempty (fun x => |η x|) * Real.log T := by sorry

end StructBandit

