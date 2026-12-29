import Mathlib
import Definitions.Def_NestedCollisionTS_Basic
import Definitions.Def_NestedCollisionTS_Models
import Definitions.Def_NestedCollisionTS_Compressed
import Definitions.Def_NestedCollisionTS_Advice

set_option autoImplicit false

open NestedCollisionTS

namespace NestedCollisionTS

/-- **Lemma 8.9** (arXiv:2602.23763v3, p. 48; corrected: `(k+1)T` in place of `kT`, and `K ≥ 2`).
Conditioned on the predicate passing and the structure being good, the success probability of
the last round is bounded if `T = Ω(K)`:
`Pr[{PP, Good, A0} ⊆ Str]/Pr[{PP, Good} ⊆ Str] + Pr[{PP, Good, A1} ⊆ Str]/Pr[{PP, Good} ⊆ Str]
 ≤ O(((k+1)T)²((k+1)T + k₀)^{ℓ-1} / (K_sol² N))^{K_sol}`
for any `k₀` and `k₁, …, k_ℓ < K`, where `K_sol` is the non-negative root of
`f(x) = x^ℓ + ∑_{i=0}^{ℓ-1} k_{ℓ-i} x^i − K` (Figure 9 with predicate `Π^{(k)}_{alter}`).

Corrections. The printed bound has `kT` where the proof (p. 49) counts `O((k+1)T)` `StdDecomp`
calls (the second-stage run of `𝒜'` adds `T` outputs) and Theorem 8.11 (p. 50) uses `ST` with
`k = S − 1`; with `kT` the printed bound is `0` at `k = 0` while an algorithm outputting two fixed
tuples is accepted with probability `1/N`. For `k ≥ 1` the two forms differ by a factor `≤ 2`
inside the `O`. The threshold `K = 1` is excluded: an algorithm outputting one fixed tuple `t`
with `y_H = H(t)` passes the predicate with positive probability and is then accepted with
conditional probability `1`, against a bound `O(T^{ℓ+1}/N)` (DISPROOF.md); the paper uses
`K = 2S^{2ℓ} ≥ 2`.

Reading: `ℓ ≥ 1` and `c_T > 0` fixed first; `C > 0` and `N_*` depend only on them; `N = 2^n ≥ N_*`;
`T ≥ c_T K`; `𝒜'` makes at most `T` queries and `T` `Output` operations; every `k`, `K ≥ 2`, `Q`,
`{y_H}`. Quotients with zero denominator are `0`. -/
theorem lemma_8_9 (l : ℕ) (hl : 1 ≤ l) (cT : ℝ) (hcT : 0 < cT) :
    ∃ C : ℝ, 0 < C ∧ ∃ Nstar : ℕ, ∀ {Q : Type} [Fintype Q] [DecidableEq Q] (n M : ℕ) [NeZero M],
      Nstar ≤ 2 ^ n →
      ∀ (A' : AdvAlg Q M l n) (yH : DStd M n → Fin (2 ^ n)) (k K T : ℕ) (kk : ℕ → ℕ)
        (Ksol : ℝ), A'.Bounded T → 2 ≤ K → cT * K ≤ T → (∀ i ∈ Finset.Icc 1 l, kk i < K) →
        0 ≤ Ksol → fSol l K kk Ksol = 0 →
        exptStructured A' (piAlter A' yH k) K kk [.predicatePassed, .goodStructure, .accept0] /
            exptStructured A' (piAlter A' yH k) K kk [.predicatePassed, .goodStructure] +
          exptStructured A' (piAlter A' yH k) K kk [.predicatePassed, .goodStructure, .accept1] /
            exptStructured A' (piAlter A' yH k) K kk [.predicatePassed, .goodStructure] ≤
          (C * (((k : ℝ) + 1) * T) ^ 2 * (((k : ℝ) + 1) * T + kk 0) ^ (l - 1) / (Ksol ^ 2 * 2 ^ n)) ^ Ksol := by sorry

end NestedCollisionTS

