import Mathlib
import Definitions.Def_TemperleyLieb_Gram_Models

namespace TemperleyLieb.Gram

/-- Enyang, Corollary 4.2, p. 16: the alternative recursion for the
Jucys–Murphy elements, for the indices `2 ≤ i ≤ n - 1` whose generators exist. -/
theorem corollary_4_2 (n i : ℕ) (hi : 2 ≤ i) (hin : i + 1 ≤ n) :
    JM R Polynomial.X n (i + 1) =
      -(e R Polynomial.X n i * JM R Polynomial.X n i) -
        JM R Polynomial.X n i * e R Polynomial.X n i +
        (algebraMap R (TL R Polynomial.X n) (p i) -
            (Polynomial.X : R) • zJM R Polynomial.X n (i - 1)) * e R Polynomial.X n i -
        zJM R Polynomial.X n (i - 1) := by sorry

end TemperleyLieb.Gram

