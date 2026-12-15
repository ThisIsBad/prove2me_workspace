import Mathlib
import Definitions.Def_LPCommunity_SBMRecovery_Setting
import Definitions.Def_HalfIndMatch_Rset

open LPCommunity.SBMRecovery

namespace HalfIndMatch

/-- Eq. (5), p.13: if `|S| = 2k` and `0 < p < 1` then, under `G(n, p)`,
`P[B | A] = E[(1 − p)^{C(|R_S|, 2)}]`, where `A` is the event that `G[S]` is a perfect matching,
`B` the event that `R_S` is independent, and the expectation is over `G ∼ G(n, p)` without
conditioning.

Source: Dhawan, Kızıldağ, Maitra, Mao, Wee, *Half-Optimal Induced Matchings in Random Graphs: Online and Low-Degree Algorithms*, arXiv:2610.40369 (held version, sha256 a1b329a1…), proof of Proposition 3.1, eq. (5), p.13 (PDF p.15).

**Formalization Note** `P[B | A]` is `P[A ∧ B] / P[A]`; `P[A] > 0` because `|S|` is even and
`0 < p < 1`. The expectation is the sum over all graphs weighted by the `G(n, p)` law. -/
theorem eq_5 {n : ℕ} (k : ℕ) (S : Finset (Fin n)) (hS : S.card = 2 * k) (p : ℝ) (hp0 : 0 < p)
    (hp1 : p < 1) :
    erProb n p (fun G => IsPerfectOn G S ∧ IsIndep G (Rset G S)) /
        erProb n p (fun G => IsPerfectOn G S) =
      ∑ G : SimpleGraph (Fin n),
        edgeWeight G (fun _ _ => p) * (1 - p) ^ Nat.choose (Rset G S).card 2 := by sorry

end HalfIndMatch

