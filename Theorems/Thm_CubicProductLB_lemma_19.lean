import Mathlib
import Definitions.Def_CubicProductLB_TriplePartition
import Definitions.Def_CubicProductLB_IsTwoSimple
import Definitions.Def_CubicProductLB_HasObsRep

namespace CubicProductLB

/-- Lemma 19 (Fu–Fu, *Exponential Lower Bounds for Products of Cubic Polynomials over Prime Fields*, arXiv:2611.02385 (held version sha256 183edf14…), Lemma 19, Eqs. (304)–(307), p.35). Fix `r ≥ 1`. There are `γ_r > 1` and `N_0(r)` such
that for `N = 3 · 2^d ≥ N_0(r)`, if `G = ∑_{q ≤ S} f_q` over `F_2` with every `f_q` having an `r`-observation
representation over `F_3` and `S < γ_r^N`, then `G ∘ ι_P` is 2-simple for some triple partition `P` of `[N]`.

**Formalization Note** `γ` and `N₀` depend on `r` only. `N = 3 · 2^d` is written directly, so
`M = N/3 = 2^d` involves no division. -/
theorem lemma_19 (r : ℕ) (hr : 1 ≤ r) :
    ∃ γ : ℝ, 1 < γ ∧ ∃ N₀ : ℕ, ∀ d : ℕ, N₀ ≤ 3 * 2 ^ d →
      ∀ (S : ℕ) (f : Fin S → (Fin (3 * 2 ^ d) → Bool) → ZMod 2),
        (∀ q, HasObsRep r (f q)) → (S : ℝ) < γ ^ (3 * 2 ^ d) →
        ∃ P : TriplePartition (2 ^ d), IsTwoSimple ((fun z => ∑ q, f q z) ∘ P.iota) := by sorry

end CubicProductLB

