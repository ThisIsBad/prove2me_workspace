import Mathlib
import Definitions.Def_TemperleyLieb_Gram_Models

namespace TemperleyLieb.Gram
open QAlgorithms.Papers.Independent.Support21.P08
open scoped BigOperators

/-- Enyang, §5, p. 19: the product of squared seminormal norms is the
Gram determinant of the cell module in the Murphy basis. -/
theorem det_identity (n : ℕ) (hn : 1 ≤ n) :
    (∃ D : RDatum n, IsMurphyDatum R Polynomial.X n D) ∧
    (∃ DF : FDatum n, IsMurphyDatum F xF n DF ∧
      ∃ J : JMFamily DF (n + 1), IsPaperJMFamily n DF J) ∧
    ∀ (D : RDatum n) (DF : FDatum n) (J : JMFamily DF (n + 1)),
      IsMurphyDatum R Polynomial.X n D →
      IsMurphyDatum F xF n DF → IsPaperJMFamily n DF J →
      ∀ f : Fin (n / 2 + 1),
        algebraMap R F (gramDet D f) =
          ∏ t : Tab n f,
            cellForm DF f (seminormalVector J f t) (seminormalVector J f t) ∧
        gramDet DF f =
          ∏ t : Tab n f,
            cellForm DF f (seminormalVector J f t) (seminormalVector J f t) := by sorry

end TemperleyLieb.Gram

