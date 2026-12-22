import Mathlib
import Definitions.Def_TemperleyLieb_Gram_Models

namespace TemperleyLieb.Gram
open QAlgorithms.Papers.Independent.Support21.P08

/-- Enyang, Lemma 4.7, p. 19: both displayed norm ratios for a nonzero
off-diagonal generator coefficient in the seminormal basis. -/
theorem lemma_4_7 (n : ℕ) (hn : 2 ≤ n) :
    ∃ D : FDatum n, IsMurphyDatum F xF n D ∧
      ∃ J : JMFamily D (n + 1), IsPaperJMFamily n D J ∧
        ∀ f : Fin (n / 2 + 1),
          (∃ B : Module.Basis (Tab n f) F (Tab n f → F),
            ∀ u, B u = seminormalVector J f u) ∧
          ∀ (B : Module.Basis (Tab n f) F (Tab n f → F)),
            (∀ u, B u = seminormalVector J f u) →
            ∀ (k : ℕ) (hk0 : 1 ≤ k) (hkn : k < n)
              (s t : Tab n f) (hst : s < t)
              (hcoeff : B.repr (cellAct D f (seminormalVector J f t)
                (e F xF n k)) s ≠ 0)
              (i : ℕ) (hi : cups t k = i),
              cellForm D f (seminormalVector J f s) (seminormalVector J f s) =
                ((algebraMap R F (p (k - 2 * i + 1)) *
                  (xF * algebraMap R F (p (k - 2 * i + 2)) -
                    algebraMap R F (p (k - 2 * i + 1)))) /
                  (algebraMap R F (p (k - 2 * i + 2))) ^ 2) *
                  cellForm D f (seminormalVector J f t) (seminormalVector J f t) ∧
              cellForm D f (seminormalVector J f s) (seminormalVector J f s) =
                ((algebraMap R F (p (k - 2 * i + 1)) *
                    algebraMap R F (p (k - 2 * i + 3))) /
                  (algebraMap R F (p (k - 2 * i + 2))) ^ 2) *
                  cellForm D f (seminormalVector J f t) (seminormalVector J f t) := by sorry

end TemperleyLieb.Gram

