import Mathlib
import Definitions.Def_NKtLB_Supplement_runV

namespace NKtLB.Supplement

/-- **At most `d` levels of adaptivity** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), §3.3, p.22: "We can consider the case where the
oracle calls are non-adaptive. In this case, we will write `K^{t,∥O}(x)` or `Kt^{∥O}(x)`"; Appendix A,
p.96: "`Kt^{∥d O}` refers to the complexity measure `Kt` wherein the universal machine may make oracle
calls to `O` with up to `d` levels of adaptivity"; p.97: "making queries to a `A` oracle with at
most `d` levels of adaptivity").

`AdaptRounds M O inp t d`: the first `t` steps of `M` on `inp` with oracle `O` split into `d`
consecutive phases `[τ₀, τ₁), …, [τ_{d-1}, τ_d)` (with `τ₀ = 0`), no query is made in `[τ_d, t)`,
and the list of queries made in phase `k` is the same whatever answers are given to the queries of
phase `k` and later (answers to earlier phases are the true answers from `O`): the queries of a
phase are fixed before any answer of that phase is seen. `d = 1` is non-adaptive (parallel)
access.

**Formalization Note.** The paper gives no formal definition of these access modes; this is the
semantic one (queries of a round depend only on the input and on the answers of earlier rounds).
"Whatever answers" is quantified over all oracles `O'` answering the later queries. -/
def AdaptRounds (M : Machine) (O : Set (List Bool)) (inp : Inputs) (t d : ℕ) : Prop :=
  ∃ τ : ℕ → ℕ, τ 0 = 0 ∧ Monotone τ ∧ queriesIn M (fun _ => O) inp (τ d) t = [] ∧
    ∀ k < d, ∀ O' : Set (List Bool),
      queriesIn M (fun j => if j < τ k then O else O') inp (τ k) (τ (k + 1)) =
        queriesIn M (fun _ => O) inp (τ k) (τ (k + 1))

end NKtLB.Supplement
