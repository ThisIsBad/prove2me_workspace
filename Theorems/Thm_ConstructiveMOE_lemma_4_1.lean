import Mathlib
import Definitions.Def_ConstructiveMOE_Damping

open Matrix

namespace ConstructiveMOE

/-- **Lemma 4.1**, Shou–Gorshkov, arXiv:2609.23946v2, p. 8. Section 3 parameters: `k = 2^s` (`s ≥ 1`),
an integer `m ≥ 1`, an integer `η > √(k(k − 1))` and `L > 3`. The map `Φ` defined in (1.3) is a
channel: linear, completely positive (`Φ ⊗ id_s` maps positive semidefinite matrices to positive
semidefinite matrices for every `s`) and trace preserving. -/
theorem lemma_4_1 (k m η : ℕ) [NeZero k] (L : ℝ) (hk : ∃ s : ℕ, 1 ≤ s ∧ k = 2 ^ s) (hm : 1 ≤ m)
    (hη : Real.sqrt ((k * (k - 1) : ℕ) : ℝ) < (η : ℝ)) (hL : 3 < L) :
    IsChannel (Phi k m η L) := by sorry

end ConstructiveMOE

