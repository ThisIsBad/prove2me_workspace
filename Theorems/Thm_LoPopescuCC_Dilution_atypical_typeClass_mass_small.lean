import Mathlib
import Definitions.Def_FuchsVdGraaf_entropy
import Definitions.Def_LoPopescuCC_Dilution_typeClassCard

namespace LoPopescuCC.Dilution

/-- **The atypical set is small** (Lo, Popescu, arXiv:quant-ph/9902045v2, Proof of the Theorem,
p. 5: "It is well-known that, compared to the measure of the typical set, the overall measure of
the atypical set is very small"). Let `p` be a probability vector on `k` letters with Shannon
entropy `H(p)` in bits. For every `ε > 0` there is `C > 0` such that, for every `N`, the strings `x`
whose type class size lies outside `2^{N H(p) ± C√N}` have total `p^N`-probability below `ε`.

**Formalization Note** When `p` is the spectrum `(λ_i)` of `ψ`, the sum is the squared norm of the
projection of `ψ^N` on the atypical Schmidt terms, and `H(p) = S(ψ)`. The window constant `C` depends
on `ε`, as the page says. The statement holds for all `N`: small `N` are absorbed into `C`.
`typeClassCard x ≥ 1`, so the logarithm is never at a junk value. -/
theorem atypical_typeClass_mass_small {k : ℕ} (p : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, (∑ x : Fin N → Fin k, if C * Real.sqrt N < |Real.logb 2 (typeClassCard x) - N * FuchsVdGraaf.entropy p| then ∏ j, p (x j) else 0) < ε := by sorry

end LoPopescuCC.Dilution

