import Mathlib

namespace CubicProductLB

/-- `f : {0,1}^N → F_2` has an `r`-observation representation over `F_3`:
`f(z) = h(L_1(z), …, L_r(z))` with `L_a(z) = c_a + ∑_i λ_{a,i} z_i` over `F_3` and an arbitrary
`h : F_3^r → F_2` (Fu–Fu, *Exponential Lower Bounds for Products of Cubic Polynomials over Prime Fields*, arXiv:2611.02385 (held version sha256 183edf14…), Definition 18, Eqs. (301)–(303), p.35).

**Formalization Note** The page's `r ≥ 1` is on the theorems that use it. -/
def HasObsRep {N : ℕ} (r : ℕ) (f : (Fin N → Bool) → ZMod 2) : Prop :=
  ∃ (c : Fin r → ZMod 3) (lam : Fin r → Fin N → ZMod 3) (h : (Fin r → ZMod 3) → ZMod 2),
    ∀ z, f z = h fun a => c a + ∑ i, lam a i * (if z i then 1 else 0)

end CubicProductLB
