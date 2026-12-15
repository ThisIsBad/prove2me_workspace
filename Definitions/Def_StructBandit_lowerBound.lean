import Mathlib
import Definitions.Def_StructBandit_IsStructureSet
import Definitions.Def_StructBandit_infoDist

open scoped BigOperators

namespace StructBandit

/-- **Deceitful reward distributions** `Deceit(x′,P)` (arXiv:2007.07302v3, Eq. (4), p.11): the
distributions `Q ∈ S` that agree with `P` on the optimal arms of `P`, `Q(x⋆(P)) = P(x⋆(P))`, and under
which arm `x′` earns more than the arms of `x⋆(P)`. -/
def Deceit {R : Finset ℝ} {X : Type*} [Fintype X] [Nonempty X] (S : Set (R → X → ℝ)) (x' : X)
    (P : R → X → ℝ) : Set (R → X → ℝ) :=
  {Q | Q ∈ S ∧ (∀ x ∈ optArms P, ∀ r, Q r x = P r x) ∧ ∀ x ∈ optArms P, mean Q x < mean Q x'}

/-- **The distance function** `Dist(η,x′,P)` (arXiv:2007.07302v3, Eq. (7), p.12): if `Deceit(x′,P)` is
non-empty, `Dist(η,x′,P) := inf_{Q ∈ Deceit(x′,P)} ∑_{x∈X̃(P)} η(x) I(P(x),Q(x))`; otherwise `+∞`.

**Formalization Note.** Computed in `EReal`: the infimum over the empty set is `⊤`, which is the
page's "otherwise `Dist = ∞`". `P(x)` is the column `r ↦ P(r,x)`. A term `η(x) · I` with `η(x) = 0` and
`I = +∞` is `0` (`EReal` has `0 · ⊤ = 0`). -/
noncomputable def distFn {R : Finset ℝ} {X : Type*} [Fintype X] [Nonempty X]
    (S : Set (R → X → ℝ)) (η : X → ℝ) (x' : X) (P : R → X → ℝ) : EReal :=
  ⨅ Q ∈ Deceit S x' P,
    ∑ x ∈ subArms P, ((η x : ℝ) : EReal) * infoDist (fun r => P r x) (fun r => Q r x)

/-- **The regret lower bound function** `C(P)` (arXiv:2007.07302v3, Eq. (6), p.12):
`C(P) := inf_{η ≥ 0} ∑_{x∈X̃(P)} η(x) ∆(x,P)` subject to `1 ≤ Dist(η,x,P)` for all `x ∈ X̃(P)`.

**Formalization Note.** An infimum in `EReal`, `+∞` when the constraints are infeasible; `η` ranges
over all nonnegative functions `X → ℝ`. This is the primal (6), not the dual (16). -/
noncomputable def lowerBound {R : Finset ℝ} {X : Type*} [Fintype X] [Nonempty X]
    (S : Set (R → X → ℝ)) (P : R → X → ℝ) : EReal :=
  ⨅ (η : X → ℝ) (_ : ∀ x, 0 ≤ η x) (_ : ∀ x ∈ subArms P, (1 : EReal) ≤ distFn S η x P),
    ((∑ x ∈ subArms P, η x * gap P x : ℝ) : EReal)

end StructBandit
