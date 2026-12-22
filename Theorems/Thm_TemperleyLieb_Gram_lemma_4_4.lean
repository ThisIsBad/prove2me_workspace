import Mathlib
import Definitions.Def_TemperleyLieb_Gram_Models

namespace TemperleyLieb.Gram
open QAlgorithms.Papers.Independent.Support21.P08
open scoped BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Enyang, Lemma 4.4, p. 17. Part (3) is orthogonality, correcting the
printed Kronecker delta, which contradicts the paper's later norm formula. -/
theorem lemma_4_4 (n : ℕ) (hn : 1 ≤ n) :
    ∃ D : FDatum n, IsMurphyDatum F xF n D ∧
      ∃ J : JMFamily D (n + 1), IsPaperJMFamily n D J ∧
        ∀ f : Fin (n / 2 + 1),
          (∀ t : Tab n f, ∃ a : Tab n f → F,
            seminormalVector J f t = cellVector f t +
              ∑ u ∈ Finset.univ.filter (fun u : Tab n f => t < u),
                a u • cellVector f u) ∧
          (∃ B : Module.Basis (Tab n f) F (Tab n f → F),
            ∀ t, B t = seminormalVector J f t) ∧
          (∀ s t : Tab n f, s ≠ t →
            cellForm D f (seminormalVector J f s) (seminormalVector J f t) = 0) ∧
          (∀ (t : Tab n f) (k : Fin (n + 1)),
            cellAct D f (seminormalVector J f t) (JM F xF n k) =
              rF t k • seminormalVector J f t ∧
            cellAct D f (seminormalVector J f t) (zJM F xF n k) =
              ztF t k • seminormalVector J f t) := by sorry

end TemperleyLieb.Gram

