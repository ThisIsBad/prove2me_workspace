import Mathlib
import Definitions.Def_TemperleyLieb_Gram_Models

namespace TemperleyLieb.Gram
open QAlgorithms.Papers.Independent.Support21.P08

/-- Enyang, Lemma 5.1, p. 19. The two predecessor shapes are displayed
separately so that the missing predecessor at `n=2f` is not manufactured. -/
theorem lemma_5_1 (n : ℕ) (f : Fin (n / 2 + 1)) (hf : 1 ≤ (f : ℕ)) :
    (∃ D : RDatum n, IsMurphyDatum R Polynomial.X n D) ∧
    (∃ D' : RDatum (n - 1), IsMurphyDatum R Polynomial.X (n - 1) D') ∧
      ∀ (D : RDatum n) (D' : RDatum (n - 1)),
        IsMurphyDatum R Polynomial.X n D →
        IsMurphyDatum R Polynomial.X (n - 1) D' →
        (∀ hgap : 2 * (f : ℕ) < n,
          algebraMap R F (gramDet D f) =
            algebraMap R F (gramDet D' ⟨f, by omega⟩) *
            algebraMap R F (gramDet D' ⟨(f : ℕ) - 1, by omega⟩) *
            (algebraMap R F (p (n - 2 * (f : ℕ) + 2)) /
              algebraMap R F (p (n - 2 * (f : ℕ) + 1))) ^
              dimShape (n - 1) ⟨(f : ℕ) - 1, by omega⟩) ∧
        (n = 2 * (f : ℕ) →
          algebraMap R F (gramDet D f) =
            algebraMap R F (gramDet D' ⟨(f : ℕ) - 1, by omega⟩) *
            (algebraMap R F (p (n - 2 * (f : ℕ) + 2)) /
              algebraMap R F (p (n - 2 * (f : ℕ) + 1))) ^
              dimShape (n - 1) ⟨(f : ℕ) - 1, by omega⟩) := by sorry

end TemperleyLieb.Gram

