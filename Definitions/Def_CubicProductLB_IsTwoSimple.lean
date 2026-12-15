import Mathlib

namespace CubicProductLB

/-- `g : {0,1}^M → F_2` is 2-simple: a finite sum over `F_2` of functions `g_q`, each independent of
one coordinate `y_{j_q}` (Fu–Fu, *Exponential Lower Bounds for Products of Cubic Polynomials over Prime Fields*, arXiv:2611.02385 (held version sha256 183edf14…), Definition 15, Eqs. (258)–(259), p.31). -/
def IsTwoSimple {M : ℕ} (g : (Fin M → Bool) → ZMod 2) : Prop :=
  ∃ (s : ℕ) (gs : Fin s → (Fin M → Bool) → ZMod 2) (js : Fin s → Fin M),
    (∀ y, g y = ∑ q, gs q y) ∧ ∀ q y b, gs q (Function.update y (js q) b) = gs q y

end CubicProductLB
