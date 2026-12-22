import Mathlib
import Definitions.Def_TemperleyLieb_Gram_Models

namespace TemperleyLieb.Gram

/-- Enyang, Lemma 2.3, p. 3: the displayed Murphy elements form a cellular basis,
and its anti-involution fixes the Temperley–Lieb generators. -/
theorem lemma_2_3 (n : ℕ) (hn : 1 ≤ n) :
    ∃ D : RDatum n,
      IsMurphyDatum R Polynomial.X n D ∧
      ∀ i : ℕ, 1 ≤ i → i < n → D.star (e R Polynomial.X n i) = e R Polynomial.X n i := by sorry

end TemperleyLieb.Gram

