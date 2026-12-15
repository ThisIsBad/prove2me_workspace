import Mathlib
import Definitions.Def_ZOGlobalLB_Admissible

open MeasureTheory
open scoped ENNReal

namespace ZOGlobalLB

/-- **A randomized adaptive zeroth-order algorithm** with reusable labels.
Xia, Yuan, arXiv:2610.19652, Section 2, p.4: "An algorithm may randomize, adaptively query any
`(ξ, x) ∈ Ξ × ℝᵈ`, reuse labels, and output any point. Each exact scalar evaluation costs one
query."

At round `t` (rounds `0, 1, 2, …`), given its random seed `ω ∈ Ω` and the history of the `t`
previous rounds (label, query point, exact reply `f_ξ(x)`), the rule `next t ω h` either stops and
outputs a point (`Sum.inl x`) or evaluates label `j` at point `x` (`Sum.inr (j, x)`).

**Formalization Note.** The label set is `Fin n`. The seed space `Ω` is an arbitrary measurable
space (the paper notes that seed spaces need not be standard Borel, Lemma C.5, p.52); the rule
is jointly measurable in the seed and the history. Nothing else is imposed: any point, any label,
any reuse, and the rule may never stop. The rule sees the instance only through replies. -/
structure ZOAlg (d n : ℕ) (Ω : Type*) [MeasurableSpace Ω] where
  /-- The query/stopping rule at round `t`. -/
  next : (t : ℕ) → Ω → (Fin t → Fin n × E d × ℝ) → E d ⊕ (Fin n × E d)
  /-- The rule is jointly measurable in the seed and the history. -/
  measurable_next : ∀ t, Measurable (Function.uncurry (next t))

namespace ZOAlg

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The history of the run of `A` on the family `F` at seed `ω` before round `t`:
`some h` with `h : Fin t → (label, point, reply)` if the run has not stopped before round `t`,
`none` once it has stopped. Each paid round appends the exact reply `F j x`. -/
noncomputable def hist (A : ZOAlg d n Ω) (F : Fin n → E d → ℝ) (ω : Ω) :
    (t : ℕ) → Option (Fin t → Fin n × E d × ℝ)
  | 0 => some Fin.elim0
  | t + 1 => (A.hist F ω t).bind fun h =>
      match A.next t ω h with
      | Sum.inl _ => none
      | Sum.inr q => some (Fin.snoc (α := fun _ => Fin n × E d × ℝ) h (q.1, q.2, F q.1 q.2))

/-- The output of the run if it stops exactly at round `t` (after `t` paid queries), else `none`.
The output point is free: it is not evaluated. -/
noncomputable def outputAt (A : ZOAlg d n Ω) (F : Fin n → E d → ℝ) (ω : Ω) (t : ℕ) :
    Option (E d) :=
  (A.hist F ω t).bind fun h =>
    match A.next t ω h with
    | Sum.inl x => some x
    | Sum.inr _ => none

/-- The query cost of the run: the number of paid evaluations before the rule stops, i.e. the
round at which it stops; `⊤` if it never stops. -/
noncomputable def cost (A : ZOAlg d n Ω) (F : Fin n → E d → ℝ) (ω : Ω) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : (A.outputAt F ω t).isSome), (t : ℕ∞)

/-- **Success**: the run stops and its output `x̂` satisfies `‖∇f(x̂)‖ ≤ ε`, where `f` is the
population mean of `F` (Theorem 2.1, p.4: "Finding `‖∇f(x̂)‖ ≤ ϵ`"). A run that never stops
fails. -/
def Succeeds (ε : ℝ) (A : ZOAlg d n Ω) (F : Fin n → E d → ℝ) (ω : Ω) : Prop :=
  ∃ t x, A.outputAt F ω t = some x ∧ ‖gradient (popMean F) x‖ ≤ ε

end ZOAlg

end ZOGlobalLB
