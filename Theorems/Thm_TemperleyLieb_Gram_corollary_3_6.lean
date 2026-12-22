import Mathlib
import Definitions.Def_TemperleyLieb_Gram_Models

namespace TemperleyLieb.Gram
open QAlgorithms.Papers.Independent.Support21.P08

/-- Enyang, Corollary 3.6, p. 15, with the adjacent commuting and fixedness
claims packaged in `JMFamily`. The datum is asserted to exist. -/
theorem corollary_3_6 (n : ℕ) (hn : 1 ≤ n) :
    ∃ D : RDatum n, IsMurphyDatum R Polynomial.X n D ∧
      ∃ J : JMFamily D (n + 1),
        (∀ k : Fin (n + 1), J.L k = JM R Polynomial.X n k) ∧
        (∀ (f : Fin (n / 2 + 1)) (t : Tab n f) (k : Fin (n + 1)),
          J.content ⟨f, t⟩ k = r t k) := by sorry

end TemperleyLieb.Gram

