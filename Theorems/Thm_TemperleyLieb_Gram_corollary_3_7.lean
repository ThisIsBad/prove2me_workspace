import Mathlib
import Definitions.Def_TemperleyLieb_Gram_Models

namespace TemperleyLieb.Gram
open QAlgorithms.Papers.Independent.Support21.P08
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Enyang, Corollary 3.7, p. 16: the cumulative content `z_t(k)` equals
`p_i p_{k-i+1}` where `i` is the number of cups of `t` at stage `k`, and `z_k`
acts on `m_t = m_λ v_t + Ǎ^λ_n` triangularly with that diagonal entry. -/
theorem corollary_3_7 (n : ℕ) (f : Fin (n / 2 + 1)) (t : Tab n f) (k : ℕ) (hk : k ≤ n) :
    zt t k = p (cups t k) * p (k - cups t k + 1) ∧
    ∃ a : Tab n f → R,
      mLam R Polynomial.X n f * vElt R Polynomial.X t * zJM R Polynomial.X n k -
          zt t k • (mLam R Polynomial.X n f * vElt R Polynomial.X t) -
          ∑ s ∈ Finset.univ.filter (fun s : Tab n f => t < s),
            a s • (mLam R Polynomial.X n f * vElt R Polynomial.X s) ∈
        higherSpan (R := R) (murphy R Polynomial.X n) f := by sorry

end TemperleyLieb.Gram

