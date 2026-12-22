import Mathlib
import Definitions.Def_HypergraphUnreliability_FPRAS_Machine
import Definitions.Def_IIDMultiItem_TwoPoint_Model
import Definitions.Def_IIDMultiItem_TwoPoint_Counts
import Definitions.Def_IIDMultiItem_TwoPoint_Auction
import Definitions.Def_IIDMultiItem_TwoPoint_Computation

open HypergraphUnreliability.FPRAS

namespace IIDMultiItem.TwoPoint

/-- Theorem 3.3 (Theorem A). For all `n, m ≥ 1`, `0 < a < b`, `0 < p < 1`, the auction of §3.2
with the reserves (3.2) is deterministic, feasible, DSIC and ex-post IR, has nonnegative
payments, and its expected revenue is `OPT(F; n, m) = m b (1 − p^n) + E_S[c [ϕ_{c,e*}]_+]` (3.6),
the greatest expected revenue of any (randomized) mechanism satisfying (2.1) and (2.2). For
rational `a, b, p`, one machine computes the outcome of the auction at any profile and one
machine computes the value (3.6), each within a fixed polynomial in the input length (`n`, `m`
in unary). -/
theorem theorem_3_3 :
    (∀ (n m : ℕ), 1 ≤ n → 1 ≤ m → ∀ (a b p : ℝ), 0 < a → a < b → 0 < p → p < 1 →
      (auction a b (reserveStar a b p) : Mechanism (Finset (Fin m)) n m).Deterministic ∧
      (auction a b (reserveStar a b p) : Mechanism (Finset (Fin m)) n m).Feasible ∧
      (auction a b (reserveStar a b p) : Mechanism (Finset (Fin m)) n m).DSIC_IR
        (twoPoint a b p m) ∧
      (∀ (S : Fin n → Finset (Fin m)) (i : Fin n),
        0 ≤ (auction a b (reserveStar a b p) : Mechanism (Finset (Fin m)) n m).s S i) ∧
      (auction a b (reserveStar a b p) : Mechanism (Finset (Fin m)) n m).Rev (twoPoint a b p m) =
        revFormula a b p n m ∧
      IsGreatest (Mechanism.admissibleRevenues (twoPoint a b p m) n) (revFormula a b p n m)) ∧
    PolyComputesIn OutcomeInput.Valid OutcomeInput.encode OutcomeInput.answer
      (fun x => x.encode.length) ∧
    PolyComputesIn ValueInput.Valid ValueInput.encode ValueInput.answer
      (fun x => x.encode.length) := by sorry

end IIDMultiItem.TwoPoint

