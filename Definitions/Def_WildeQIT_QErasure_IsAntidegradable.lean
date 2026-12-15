import Definitions.Def_WildeQIT_Degradable_complementaryApply
import Definitions.Def_WildeQIT_IsDensityOperator

/-!
Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, Definition 13.5.3 (Antidegradable
Quantum Channel), p. 412.
-/

open Matrix

namespace WildeQIT.QErasure

open Classical in
/-- **Definition 13.5.3 (Antidegradable Quantum Channel)** (Wilde, *From Classical to Quantum Shannon
Theory*, arXiv:1106.1445v8, p. 412, eq. (13.156)): "A quantum channel `N_{A′→B}` is antidegradable if
there exists a degrading channel `D_{E→B}` such that `D_{E→B}(N^c_{A′→E}(ρ_{A′})) = N_{A′→B}(ρ_{A′})`
for any input state `ρ_{A′}` and where `N^c_{A′→E}` is a channel complementary to `N_{A′→B}`."

**Formalization Note.** The complementary channel is the one of the canonical isometric extension
(environment `N.ι`, `complementaryApply`); the degrading channel `D` is any quantum channel from that
environment to `B`, in Kraus form. As for degradability, the property does not depend on the choice of
complementary channel (two complementary channels are related by an isometry on the environment, or
its adjoint followed by a channel). "For any input state" is quantification over density operators.
The environment carries the classical decidable equality, needed only to form a channel out of it. -/
def IsAntidegradable {a b : Type} [Fintype a] [Fintype b] [DecidableEq a]
    (N : QChannel a b) : Prop :=
  ∃ D : QChannel N.ι b, ∀ ρ : Matrix a a ℂ, IsDensityOperator ρ →
    D.apply (WildeQIT.Degradable.complementaryApply N ρ) = N.apply ρ

end WildeQIT.QErasure
