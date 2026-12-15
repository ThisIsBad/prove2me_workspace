import Mathlib
import Definitions.Def_RobustLindbladLearn_Recovery

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

namespace RobustLindbladLearn

open LindbladTolerant.Testing

/-- Lemma 3.7 (Threshold-before-inversion estimate), arXiv:2606.23652v2, p. 18. Let `χ` be any
array on `I°_k` and `y = Zχ`. Suppose `ν > 0` and `‖ŷ − y‖_∞ ≤ ν` on `I°_k`, and set
`ỹ_v = ŷ_v 1{|ŷ_v| > 2ν}`, `χ̂ = Z⁻¹ỹ`. For every `τ > 0`:
(26) `‖χ̂ − χ‖_{loc,1} ≤ 3·4^k r_τ ν + 4^k β_τ`; (27) `deg(χ̂) ≤ 4^k (r_τ + β_τ/ν)`; and if
`Ψχ = (h, G)` has real `h` and Hermitian `G` (as for every generator), the symmetrized physical
estimate `x̂ = (Re ĥ, (Ĝ + Ĝ†)/2)`, `(ĥ, Ĝ) = Ψχ̂`, satisfies
`‖(2(x̂_h − h), x̂_G − G)‖_{loc,1} ≤ 3·4^k r_τ ν + 4^k β_τ` and `deg(x̂) ≤ 2·4^k (r_τ + β_τ/ν)`. -/
theorem lemma_3_7 (n k : ℕ) (χ : Arr n) (ν : ℝ) (hν : 0 < ν) (yh : Arr n)
    (hy : ∀ v ∈ Iok n k, ‖yh v.1 v.2 - Zmap k χ v.1 v.2‖ ≤ ν) (τ : ℝ) (hτ : 0 < τ) :
    locNormChi k (thrInvChi k ν yh - χ) ≤
        3 * 4 ^ k * rT k χ τ * ν + 4 ^ k * betaT k χ τ ∧
    (degChi k (thrInvChi k ν yh) : ℝ) ≤ 4 ^ k * (rT k χ τ + betaT k χ τ / ν) ∧
    ((∀ P ∈ hIdx n k, ((extract χ).1 P).im = 0) →
      (∀ v ∈ GIdx n k, (extract χ).2 v.2 v.1 = star ((extract χ).2 v.1 v.2)) →
      locNorm k (dblH ((thrInvert k ν yh).2 - extract χ)) ≤
          3 * 4 ^ k * rT k χ τ * ν + 4 ^ k * betaT k χ τ ∧
      (cdeg k (thrInvert k ν yh).2 : ℝ) ≤ 2 * 4 ^ k * (rT k χ τ + betaT k χ τ / ν)) := by sorry

end RobustLindbladLearn

