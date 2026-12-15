import Mathlib
import Definitions.Def_LPCommunity_SBMRecovery_Setting
import Definitions.Def_HalfIndMatch_Rset

open LPCommunity.SBMRecovery

namespace HalfIndMatch

/-- Eq. (4), p.13: if `|S| = 2k` then, under `G(n, p)`,
`P[G[S] is a perfect matching] = (2k)!/(2^k k!) · (1 − p)^{C(2k,2) − k} · p^k`.

Source: Dhawan, Kızıldağ, Maitra, Mao, Wee, *Half-Optimal Induced Matchings in Random Graphs: Online and Low-Degree Algorithms*, arXiv:2610.40369 (held version, sha256 a1b329a1…), proof of Proposition 3.1, eq. (4), p.13 (PDF p.15).

**Formalization Note** `Nat.choose (2 * k) 2 - k` is natural-number subtraction; it is exact because
`C(2k, 2) = k(2k − 1) ≥ k`. Stated for every `k ≥ 0` and `p ∈ [0, 1]`. -/
theorem eq_4 {n : ℕ} (k : ℕ) (S : Finset (Fin n)) (hS : S.card = 2 * k) (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    erProb n p (fun G => IsPerfectOn G S) =
      (Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ k * (Nat.factorial k : ℝ)) *
        (1 - p) ^ (Nat.choose (2 * k) 2 - k) * p ^ k := by sorry

end HalfIndMatch

