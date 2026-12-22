import Mathlib
import Definitions.Def_TemperleyLieb_Gram_Models

namespace TemperleyLieb.Gram
open QAlgorithms.Papers.Independent.Support21.P08

/-- Enyang, Lemma 3.5, p. 14: the central element `z_i` acts on the generator
`m_{t^λ} = m_λ + Ǎ^λ_n` of the cell module by an explicit scalar. `Ǎ^λ_n` is the
span of the Murphy elements of the shapes with more cups. -/
theorem lemma_3_5 (n : ℕ) (f : Fin (n / 2 + 1)) (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n) :
    (2 * (f : ℕ) + 1 ≤ i →
      mLam R Polynomial.X n f * zJM R Polynomial.X n i -
          (p (f : ℕ) * p (i - (f : ℕ) + 1)) • mLam R Polynomial.X n f ∈
        higherSpan (R := R) (murphy R Polynomial.X n) f) ∧
    (∀ k : ℕ, k ≤ (f : ℕ) → (i = 2 * k ∨ i = 2 * k + 1) →
      mLam R Polynomial.X n f * zJM R Polynomial.X n i -
          (p k * p (i - k + 1)) • mLam R Polynomial.X n f ∈
        higherSpan (R := R) (murphy R Polynomial.X n) f) := by sorry

end TemperleyLieb.Gram

