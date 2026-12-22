import Mathlib
import Definitions.Def_TemperleyLieb_Gram_Models

namespace TemperleyLieb.Gram
open QAlgorithms.Papers.Independent.Support21.P08
open scoped BigOperators

/-- Enyang, Lemma 5.2, p. 20. The product direction is corrected to
`λ ▷ μ` as in the proof, and the zero-strand algebra is excluded. -/
theorem lemma_5_2 (n : ℕ) (hn : 1 ≤ n) (f : Fin (n / 2 + 1)) :
    (∃ D : RDatum n, IsMurphyDatum R Polynomial.X n D) ∧
    ∀ D : RDatum n, IsMurphyDatum R Polynomial.X n D →
      (2 * (f : ℕ) < n →
        algebraMap R F (gramDet D f) =
          ∏ i ∈ Finset.Icc 1 (f : ℕ),
            (algebraMap R F (p (n - 2 * (f : ℕ) + i + 1)) /
              algebraMap R F (p i)) ^
              dimShape n ⟨(f : ℕ) - i, by omega⟩) ∧
      (n = 2 * (f : ℕ) →
        (∃ D' : RDatum (n - 1), IsMurphyDatum R Polynomial.X (n - 1) D') ∧
        ∀ D' : RDatum (n - 1), IsMurphyDatum R Polynomial.X (n - 1) D' →
          gramDet D f =
            gramDet D' ⟨(f : ℕ) - 1, by omega⟩ *
              Polynomial.X ^ dimShape n f) := by sorry

end TemperleyLieb.Gram

