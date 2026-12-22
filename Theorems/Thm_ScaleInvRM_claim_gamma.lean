import Mathlib
import Definitions.Def_ScaleInvRM_RegretMatching

namespace ScaleInvRM

/-- Appendix B claim, uniqueness of `γ` (Zhang, Anagnostides and Sandholm, arXiv:2510.04407v3, Appendix B, p. 24 (PDF 26)).
For `v ∈ ℝⁿ` the function `f(γ) = ‖[v − γ1]₊‖₂` is strictly decreasing for `γ < max_i v_i` and is `0` for
`γ ≥ max_i v_i`; therefore `f(γ) = t` has a unique solution for every `t > 0`.

**Formalization Note.** `ℝⁿ` is `ι → ℝ` for a nonempty finite type `ι` (`n ≥ 1`, Section 3's `Δ(n)`,
so that `max_i v_i` exists); `max_i v_i` is `Finset.univ.sup' _ v`; `[·]₊` is `posPart` and `‖·‖₂` is
`l2`. This is the claim that makes `γ` in line 8 of Algorithm 2 well defined. -/
theorem claim_gamma {ι : Type} [Fintype ι] [Nonempty ι] (v : ι → ℝ) :
    StrictAntiOn (fun γ : ℝ => l2 (posPart (v - fun _ => γ)))
        (Set.Iio (Finset.univ.sup' Finset.univ_nonempty v)) ∧
      (∀ γ : ℝ, Finset.univ.sup' Finset.univ_nonempty v ≤ γ → l2 (posPart (v - fun _ => γ)) = 0) ∧
      ∀ t : ℝ, 0 < t → ∃! γ : ℝ, l2 (posPart (v - fun _ => γ)) = t := by sorry

end ScaleInvRM

