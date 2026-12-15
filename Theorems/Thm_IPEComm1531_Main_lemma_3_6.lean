import Mathlib
import Definitions.Def_IPEComm1531_Main_Construction

namespace IPEComm1531.Main

open Classical in
/-- Lemma 3.6 (properties of Check), pp.9–10. -/
theorem lemma_3_6 (S : Spaces) (p : Prescribed) (hS : S.Good) (hp : PrescribedCorrect S p)
    (j : ℕ) (x z : Bits (radius j)) :
    (distance x z ≤ slack j → ∃ c : Bits (certificateLength S j), Check S p j x z c) ∧
    ((∃ c : Bits (certificateLength S j), Check S p j x z c) → distance x z ≤ 8 * slack j) ∧
    (∀ c : Bits (certificateLength S j), p j x * certA S j c - p j z * certB S j c ≠ 0 →
      ((Finset.univ.filter fun i : Fin (2 * radius j) =>
          p j x i * certA S j c i = p j z i * certB S j c i).card : ℝ) /
        (2 * radius j : ℝ) < 3 / 5) := by sorry

end IPEComm1531.Main

