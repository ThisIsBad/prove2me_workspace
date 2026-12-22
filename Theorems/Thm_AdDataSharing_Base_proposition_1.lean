import Mathlib
import Definitions.Def_AdDataSharing_Base_Model

namespace AdDataSharing.Base

/-- Proposition 1 (p. 9): an equilibrium of the whole game exists, and in every equilibrium
(1) if ADX1 allows cross-targeting then (No Leave & Snipe) and (No Leave) both hold;
(2) if (No Leave & Snipe) and (No Leave) both hold, ADX1 allows cross-targeting (corrected: off
    the knife edge where one of them holds with equality);
(3) both advertisers contract with ADX1 on the equilibrium path, and each targets the look-alike
    audience of size `η₂`. Under an open ADX1 this is full cross-targeting, payoff (2). -/
theorem proposition_1 (P : Params) (hP : P.Standing) :
    (∃ x : Outcome, IsEquilibrium P x) ∧
      ∀ x : Outcome, IsEquilibrium P x →
        (x.isOpen = true → NoLeaveSnipe P ∧ NoLeave P) ∧
        (NoLeaveSnipe P ∧ NoLeave P → NoKnifeEdge P → x.isOpen = true) ∧
        x.path.1.ex = .adx1 ∧ x.path.2.ex = .adx1 ∧
        lookAlike P x.path.1 x.path.2 = P.η₂ := by sorry

end AdDataSharing.Base

