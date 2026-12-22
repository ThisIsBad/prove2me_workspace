import Mathlib
import Definitions.Def_SymTensorNet_FewLegs

namespace SymTensorNet

universe u v

open Matrix

/-- **Eq. (13): the two coupled bases are related by a unitary `F`.** For all charges `a, b, c, d`
there is a unitary matrix `F^{abc}_d` with rows the coupled-basis labels `e` of Eq. (11) and
columns the labels `f` of Eq. (12), depending only on `a, b, c, d` and the fusion data (not on the
basis index `p_d`), such that `Q̃^{abcd}_f = Σ_e (F^{abc}_d)^e_f Q^{abcd}_e` entrywise.

arXiv:0907.2994v2, p.3, Eq. (13) ("The two coupled bases are related by a unitary transformation
given by the 6-index tensor F").

**Formalization Note** Beyond multiplicity freeness the labels `e`, `f` are pairs of channels
(footnote [10]); `G` is a bare group. -/
theorem eq_13 {G : Type u} [Group G] (F : FusionData.{u, v} G) (a b c d : F.Charge) : ∃ Fm : Matrix (Lab11 F a b c d) (Lab12 F a b c d) ℂ, Fm * Fmᴴ = 1 ∧ Fmᴴ * Fm = 1 ∧ ∀ (f : Lab12 F a b c d) (m : Fin (F.dim a)) (n : Fin (F.dim b)) (o : Fin (F.dim c)) (p : Fin (F.dim d)), Q12 F f m n o p = ∑ e : Lab11 F a b c d, Fm e f * Q11 F e m n o p := by sorry

end SymTensorNet

