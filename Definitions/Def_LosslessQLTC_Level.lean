import Mathlib
import Definitions.Def_LosslessQLTC_SquareComplex

namespace LosslessQLTC

variable {k : ℕ}

/-- The `s`-th level `V_s = ⊔_{|I| = s} V_I` (arXiv:2610.00525, held version, sha256 d61f0ed9…,
p.16). -/
def Level (X : SquareComplex k) (s : ℕ) : Type :=
  {v : X.Vtx // (X.type v).card = s}

instance (X : SquareComplex k) (s : ℕ) : Fintype (Level X s) :=
  inferInstanceAs (Fintype {v : X.Vtx // (X.type v).card = s})

instance (X : SquareComplex k) (s : ℕ) : DecidableEq (Level X s) :=
  inferInstanceAs (DecidableEq {v : X.Vtx // (X.type v).card = s})

/-- The coboundary `δ_s : C^s(X) → C^{s+1}(X)`, `(δ_s f)(w) = Σ_{v ⋖ w} f(v)` over `F₂`
(arXiv:2610.00525, p.16). -/
def delta (X : SquareComplex k) (s : ℕ) :
    (Level X s → ZMod 2) →ₗ[ZMod 2] (Level X (s + 1) → ZMod 2) where
  toFun f w := ∑ v : Level X s, if X.up v.1 w.1 then f v else 0
  map_add' f g := by
    funext w
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
  map_smul' a f := by
    funext w
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp

/-- The boundary `∂_{s+1} : C_{s+1}(X) → C_s(X)`, `(∂ f)(u) = Σ_{u ⋖ v} f(v)` over `F₂`; it is the
transpose `δ_s^T` (arXiv:2610.00525, p.16).

**Formalization Note.** The index is the target level: `partialMap X s` is the source's `∂_{s+1}`,
so that no natural-number subtraction appears. In the code of §5, `H_X = δ_1^t` is
`partialMap X 1`. -/
def partialMap (X : SquareComplex k) (s : ℕ) :
    (Level X (s + 1) → ZMod 2) →ₗ[ZMod 2] (Level X s → ZMod 2) where
  toFun f u := ∑ v : Level X (s + 1), if X.up u.1 v.1 then f v else 0
  map_add' f g := by
    funext w
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
  map_smul' a f := by
    funext w
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp

end LosslessQLTC
