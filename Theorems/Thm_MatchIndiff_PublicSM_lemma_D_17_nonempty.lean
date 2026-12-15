import Mathlib
import Definitions.Def_MatchIndiff_PublicSM_Model
import Definitions.Def_MatchIndiff_PublicSM_Tape

namespace MatchIndiff.PublicSM

/-- Lemma D.17 (p. 99) for a market with at least one student: if all students accept the row bits
and a comparison tape, the mask is the actual mutual-pair graph and the public execution is the
execution on the actual mutual pairs and actual student comparisons; a procedure making at most
`|E|` comparison requests has a student-local transcript certificate of at most `m_Q + 2|E|` bits.
Without a student the hypothesis "all students accept" is empty and the first assertion fails
(board `[true]`, `n = m = 0`). -/
theorem lemma_D_17_nonempty {n m : ℕ} (hn : 0 < n) (Q : Fin m → Fin n → ℕ) (P : Fin n → Fin m → ℕ)
    (hQ : ∀ h, IsRow (Q h)) (hP : ∀ i, IsRow (P i)) (proc : Procedure n m) :
    (∀ board : List Bool, (∀ d, tapeCheck Q proc d (P d) board = true) →
      maskE Q (board.take (pubPairs Q).length) = trueE Q P ∧
        ∃ ans, replay (proc (trueE Q P)) [] (board.drop (pubPairs Q).length) = some ans ∧
          IsTrueRun proc (trueE Q P) P ans) ∧
    (∀ ans : List Ans, IsTrueRun proc (trueE Q P) P ans →
      ans.length ≤ (Finset.univ.filter (fun x : Fin n × Fin m => trueE Q P x.1 x.2 = true)).card →
      ∃ board : List Bool, (∀ d, tapeCheck Q proc d (P d) board = true) ∧
        board.length ≤ mQ Q + 2 * (Finset.univ.filter
          (fun x : Fin n × Fin m => trueE Q P x.1 x.2 = true)).card) := by sorry

end MatchIndiff.PublicSM

