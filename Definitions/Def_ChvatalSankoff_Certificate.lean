import Mathlib
import Definitions.Def_ChvatalSankoff_Automaton

set_option autoImplicit false

namespace ChvatalSankoff

/-- The complement `q̄ = (x̄, ȳ, d_x, d_y)` of a state `q = (x, y, d_x, d_y)` (Tomar,
hexagon:2611.00467v1, equation (3.1), p. 4): the symbols are complemented, the increments kept. -/
def State.compl {h : ℕ} (q : State h) : State h where
  x := fun t => !(q.x t)
  y := fun t => !(q.y t)
  dx := q.dx
  dy := q.dy

/-- A state is reduced if `x[1] = 0` (p. 4).

**Formalization Note.** `x[1]` is the coordinate of `x` with value `0`; it exists since `h ≥ 2`. -/
def State.IsReduced {h : ℕ} (q : State h) : Prop :=
  ∀ t : Fin h, (t : ℕ) = 0 → q.x t = false

instance {h : ℕ} (q : State h) : Decidable q.IsReduced :=
  inferInstanceAs (Decidable (∀ t : Fin h, (t : ℕ) = 0 → q.x t = false))

/-- `rep(q) = q̄` if `x[1] = 1` and `rep(q) = q` otherwise (p. 4). -/
def State.rep {h : ℕ} (q : State h) : State h := if q.IsReduced then q else q.compl

/-- The transition function `δ_red = rep ∘ δ` of the reduced automaton (p. 4). It accepts the same
inputs as `δ`. -/
def deltaRed {h : ℕ} (q : State h) (p : List Bool × List Bool) : Option (State h) :=
  (delta q p).map State.rep

/-- The weight `w_z(T_{c,l})` of an input, equation (3.2) (p. 4): `z^{|l|+2}` if `|l| < h - 1`, and
`Σ_{j ≥ h-1} z^{j+2} = z^{h+1} / (1 - z)` if `|l| = h - 1`. It does not depend on `c`.

**Formalization Note.** The closed form printed in (3.2) is used; it equals the series for
`0 < z < 1`. Only indices with `|l| ≤ h - 1` occur. -/
noncomputable def weight (h : ℕ) (z : ℝ) (l : ℤ) : ℝ :=
  if |l| < (h : ℤ) - 1 then z ^ (l.natAbs + 2) else z ^ (h + 1) / (1 - z)

/-- The left side of (4.1) (p. 6) at the state `q`, for a transition function `d` (`δ` or `δ_red`):
the sum over the inputs `p = T_{c,l}` accepted at `q` of `w_z(p) v(d(q, p))`. A rejected input
contributes `0`. The sum runs over inputs, so two inputs with the same target both count. -/
noncomputable def rowSum {h : ℕ} (d : State h → List Bool × List Bool → Option (State h))
    (z : ℝ) (v : State h → ℝ) (q : State h) : ℝ :=
  ∑ p ∈ inputs h, (d q (matchPair p.1 p.2)).elim 0 (fun q' => weight h z p.2 * v q')

/-- The hypotheses on `S`, `v` and `λ` in Theorem 4.1 (p. 6), for a transition function `d` (`δ` in
Theorem 4.1, `δ_red` in Lemma 4.2 and in the logarithm-free form on p. 9): `S` contains `q_0`; `S`
is closed under the accepted transitions; `v > 0` on `S`; and inequality (4.1) holds at every
`q ∈ S`.

**Formalization Note.** `v` is a function on all states, but only its values on `S` occur, because
`S` is closed. The ranges of `z` and `λ` are not part of this predicate. -/
structure IsCertificate {h : ℕ} (d : State h → List Bool × List Bool → Option (State h))
    (z lam : ℝ) (S : Set (State h)) (v : State h → ℝ) : Prop where
  start_mem : startState h ∈ S
  closed : ∀ q ∈ S, ∀ p ∈ inputs h, ∀ q' : State h, d q (matchPair p.1 p.2) = some q' → q' ∈ S
  pos : ∀ q ∈ S, 0 < v q
  row_le : ∀ q ∈ S, rowSum d z v q ≤ lam * v q

/-- The states reachable from `q_0` under `δ_red`, the set `R` of Section 5.5 (p. 8). -/
inductive Reachable (h : ℕ) : State h → Prop
  | start : Reachable h (startState h)
  | step {q q' : State h} {p : Bool × ℤ} : Reachable h q → p ∈ inputs h →
      deltaRed q (matchPair p.1 p.2) = some q' → Reachable h q'

/-- A row of Table 1 (p. 9): the history length `h`, the parameter `z`, the listed upper bound for
`λ`, and the bound on `γ₂`. The columns with the numbers of states and transitions and with the
truncated value of `2 ln(2z) / ln λ` are left out. -/
structure TableRow where
  h : ℕ
  z : ℝ
  lam : ℝ
  bound : ℝ

/-- The six rows of Table 1 (p. 9). -/
noncomputable def table1 : List TableRow :=
  [⟨8, 0.3209, 0.341832258719, 0.826280⟩,
   ⟨9, 0.3298, 0.364708361170, 0.825101⟩,
   ⟨10, 0.3376, 0.385532597280, 0.824120⟩,
   ⟨11, 0.3445, 0.404566031012, 0.823290⟩,
   ⟨12, 0.3505, 0.421581925965, 0.822579⟩,
   ⟨13, 0.3568, 0.439973329782, 0.821963⟩]

end ChvatalSankoff
