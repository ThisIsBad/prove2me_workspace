import Mathlib
import Definitions.Def_TemperleyLieb_Gram_Models

namespace TemperleyLieb.Gram
open QAlgorithms.Papers.Independent.Support21.P08

/-- Enyang, Corollary 4.6, p. 18: the two diagonal coefficients of `e_k`
for a neighbouring pair of seminormal tableaux. -/
theorem corollary_4_6 (n : ℕ) (hn : 2 ≤ n) :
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
              B.repr (cellAct D f (seminormalVector J f t) (e F xF n k)) t =
                algebraMap R F (p (k - 2 * i + 1)) /
                  algebraMap R F (p (k - 2 * i + 2)) ∧
              B.repr (cellAct D f (seminormalVector J f s) (e F xF n k)) s =
                algebraMap R F (p (k - 2 * i + 3)) /
                  algebraMap R F (p (k - 2 * i + 2)) := by sorry

end TemperleyLieb.Gram

