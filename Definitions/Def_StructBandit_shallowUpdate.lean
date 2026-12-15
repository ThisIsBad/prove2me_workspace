import Mathlib
import Definitions.Def_StructBandit_PPrime
import Definitions.Def_StructBandit_dualFn

open scoped BigOperators

namespace StructBandit

/-- **The dual-constrained lower bound** `C̄(Q;µ)` (arXiv:2007.07302v3, Eq. (18), p.25):
`C̄(Q;µ) := inf_{η≥0} ∑_{x∈X̃(Q)} η(x)∆(x,Q)` s.t. `1 ≤ Dual‾(η,x,Q;µ(x))` for all `x ∈ X̃d(Q)`; an
infimum in `EReal`, `+∞` if infeasible. Here `µ : X → DualVec` carries one dual vector per arm.

**Formalization Note.** The constraint is the dual-test function `Dual‾` of (17) (`dualSup`, the
supremum over `ρ ≥ 0`), not `Dual` at `ρ = 1`: the bars on `C̄` and `Dual‾` are printed in (18), (19), and
the proof of Lemma 11 (p.72) relies on the homogeneity of `Dual‾` in `η` (Lemma 18). -/
noncomputable def lowerBoundDual {R : Finset ℝ} {X : Type*} [Fintype X] [Nonempty X]
    (S : Set (R → X → ℝ)) (Q : R → X → ℝ) (μs : X → DualVec R X) : EReal :=
  ⨅ (η : X → ℝ) (_ : ∀ x, 0 ≤ η x) (_ : ∀ x ∈ deceitArms S Q, (1 : EReal) ≤ dualSup η x Q (μs x)),
    ((∑ x ∈ subArms Q, η x * gap Q x : ℝ) : EReal)

/-- Feasibility in the shallow update (19): `η ≥ 0`, `1 ≤ Dual‾(η,x,Q;µ(x))` for all `x ∈ X̃d(Q)`, and
`∑_{x∈X̃(Q)} η(x)∆(x,Q) ≤ C̄(Q;µ) + 2ε`. -/
def IsSUFeasible {R : Finset ℝ} {X : Type*} [Fintype X] [Nonempty X] (S : Set (R → X → ℝ))
    (Q : R → X → ℝ) (μs : X → DualVec R X) (ε : ℝ) (η : X → ℝ) : Prop :=
  (∀ x, 0 ≤ η x) ∧ (∀ x ∈ deceitArms S Q, (1 : EReal) ≤ dualSup η x Q (μs x)) ∧
    ((∑ x ∈ subArms Q, η x * gap Q x : ℝ) : EReal) ≤ lowerBoundDual S Q μs + ((2 * ε : ℝ) : EReal)

/-- `η` solves the shallow update problem (19): it is feasible and minimizes `∑_{x∈X}(η(x) − η′(x))²`
over the feasible set. -/
def IsSUSol {R : Finset ℝ} {X : Type*} [Fintype X] [Nonempty X] (S : Set (R → X → ℝ))
    (Q : R → X → ℝ) (η' : X → ℝ) (μs : X → DualVec R X) (ε : ℝ) (η : X → ℝ) : Prop :=
  IsSUFeasible S Q μs ε η ∧
    ∀ η₂, IsSUFeasible S Q μs ε η₂ → ∑ x, (η x - η' x) ^ 2 ≤ ∑ x, (η₂ x - η' x) ^ 2

open Classical in
/-- **The shallow update** `SU(Q,η′;µ,ε)` (arXiv:2007.07302v3, Algorithm 2, Eq. (19), p.26): the
minimizer `η_ε(Q)` of (19); "if no feasible solution exists, we simply set `η_ε(Q) := +∞`".

**Formalization Note.** The output is an `Option`: `some η` is the minimizer, `none` stands for `+∞`
and is returned whenever (19) has no minimizer. The minimizer is unique when it exists (the objective is
strictly convex and the feasible set is convex, `Dual` being concave), so the choice made by
`Classical.choose` is the minimizer. -/
noncomputable def shallowUpdate {R : Finset ℝ} {X : Type*} [Fintype X] [Nonempty X]
    (S : Set (R → X → ℝ)) (Q : R → X → ℝ) (η' : X → ℝ) (μs : X → DualVec R X) (ε : ℝ) :
    Option (X → ℝ) :=
  if h : ∃ η, IsSUSol S Q η' μs ε η then some h.choose else none

end StructBandit
