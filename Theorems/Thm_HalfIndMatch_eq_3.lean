import Mathlib
import Definitions.Def_LPCommunity_SBMRecovery_Setting
import Definitions.Def_HalfIndMatch_IsInducedMatching
import Definitions.Def_HalfIndMatch_Rset

open LPCommunity.SBMRecovery

namespace HalfIndMatch

/-- Eq. (3), p.13: for a vertex set `S`,
(i) `S` spans a maximal induced matching of `G` if and only if `G[S]` is a perfect matching
(event `A`) and `R_S` is an independent set (event `B`); and
(ii) under `G(n, p)`, `P[S spans a maximal induced matching] = P[A] · P[B | A]`, where
`P[B | A] = P[A ∧ B] / P[A]`.

Source: Dhawan, Kızıldağ, Maitra, Mao, Wee, *Half-Optimal Induced Matchings in Random Graphs: Online and Low-Degree Algorithms*, arXiv:2610.40369 (held version, sha256 a1b329a1…), proof of Proposition 3.1, eq. (3), p.13 (PDF p.15).

**Formalization Note** The probability is the published Erdős–Rényi law `erProb n p`. The
conditional probability is the ratio `P[A ∧ B] / P[A]`. Clause (i) is deterministic and holds for
every graph and every `S` (the paper's `|S| = 2k` is not needed). -/
theorem eq_3 {n : ℕ} (S : Finset (Fin n)) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ G : SimpleGraph (Fin n), SpansMaximal G S ↔ (IsPerfectOn G S ∧ IsIndep G (Rset G S))) ∧
    erProb n p (fun G => SpansMaximal G S) =
      erProb n p (fun G => IsPerfectOn G S) *
        (erProb n p (fun G => IsPerfectOn G S ∧ IsIndep G (Rset G S)) /
          erProb n p (fun G => IsPerfectOn G S)) := by sorry

end HalfIndMatch

