import Mathlib
import Definitions.Def_ChvatalSankoff_Traceback
import Definitions.Def_ChvatalSankoff_MatchPairs

set_option autoImplicit false

namespace ChvatalSankoff

/-!
# Lueker's automaton `M_h`

Tomar, Certified upper bounds for the Chvátal–Sankoff constant, hexagon:2611.00467v1, Section 3,
p. 4. The paper fixes `h ≥ 2`; every theorem that uses these definitions assumes `2 ≤ h`.
-/

/-- A state of `M_h`: a quadruple `q = (x, y, d_x, d_y)` of strings in `Σ^h` (p. 4).

**Formalization Note.** Coordinates are 0-based: `x t` is the paper's `x[t+1]`. -/
@[ext] structure State (h : ℕ) where
  /-- the last `h` symbols of the first string -/
  x : Fin h → Bool
  /-- the last `h` symbols of the second string -/
  y : Fin h → Bool
  /-- the last `h` increments down the last column of the table -/
  dx : Fin h → Bool
  /-- the last `h` increments along the last row of the table -/
  dy : Fin h → Bool
deriving DecidableEq, Fintype

/-- Given increments `d[1], …, d[h] ∈ {0,1}`, the values `V(0), …, V(h)` with `V(h) = 0` and
`V(r) - V(r-1) = d[r]` for `1 ≤ r ≤ h`; that is, `V(r) = -(d[r+1] + ⋯ + d[h])`. With `d = d_x` this
is `W(r, h)` and with `d = d_y` it is `W(h, s)` (p. 4). -/
def border {h : ℕ} (d : Fin h → Bool) (r : ℕ) : ℤ :=
  -∑ t : Fin h, if r ≤ (t : ℕ) ∧ d t = true then 1 else 0

/-- The table `W` of the state `q` after steps (1)–(3) of the transition (p. 4), where `a` and `b`
are the 1-based symbols of the two extended strings. In the order of the tests below:
row `h` and column `h` up to index `h` are given by `d_y` and `d_x`;
step (2) sets `W(0, s) = W(0, h)` for `s > h` and `W(r, 0) = W(h, 0)` for `r > h`;
step (3) fills every other cell with `max {r, s} > h` by recursion (2.1).

**Formalization Note.** The paper leaves the cells with `r < h` and `s < h` undefined and shows
(p. 4) that steps (3)–(5) never read one; here they get the default value `0`. Row-major filling is
expressed by the recursion on the three neighbours, which gives the same values. -/
def fillTable {h : ℕ} (q : State h) (a b : ℕ → Bool) (r s : ℕ) : ℤ :=
  if r = h ∧ s ≤ h then border q.dy s
  else if s = h ∧ r ≤ h then border q.dx r
  else if r < h ∧ s < h then 0
  else if _hr : r = 0 then border q.dx 0
  else if _hs : s = 0 then border q.dy 0
  else if a r = b s then fillTable q a b (r - 1) (s - 1) + 1
  else max (fillTable q a b (r - 1) s) (fillTable q a b r (s - 1))
  termination_by r + s

/-- Step (4) (p. 4): starting at `(i, j)`, the canonical traceback rule is applied to `W` until the
current cell is `(h, h)` or has a coordinate smaller than `h`; the result says whether it stops at
`(h, h)`.

**Formalization Note.** A cell with a coordinate `0` is rejected at once. For `h ≥ 1` such a cell
has a coordinate smaller than `h`, so this only settles termination. -/
def tracebackAccepts (h : ℕ) (W : ℕ → ℕ → ℤ) : ℕ → ℕ → Bool
  | 0, _ => false
  | _ + 1, 0 => false
  | i + 1, j + 1 =>
    if i + 1 = h ∧ j + 1 = h then true
    else if i + 1 < h ∨ j + 1 < h then false
    else
      match move W (i + 1) (j + 1) with
      | Move.up => tracebackAccepts h W i (j + 1)
      | Move.left => tracebackAccepts h W (i + 1) j
      | Move.diag => tracebackAccepts h W i j
  termination_by i j => i + j

/-- The transition function `δ(q, p)` of `M_h` (steps (1)–(5), p. 4) for a pair of strings
`p = (u, w)`: `none` if the input is rejected and `some q'` if it is accepted with new state `q'`.

(1) `a = x u`, `b = y w`, of lengths `α` and `β`. (2)–(3) `W` is the filled table. (4) The input is
accepted if the traceback from `(α, β)` stops at `(h, h)`. (5) The new state consists of
`x' = a[α-h+1..α]`, `y' = b[β-h+1..β]`, `d'_x[t] = W(α-h+t, β) - W(α-h+t-1, β)` and
`d'_y[t] = W(α, β-h+t) - W(α, β-h+t-1)` for `1 ≤ t ≤ h`.

**Formalization Note.** It is applied only to the inputs `T_{c,l}`, `|l| ≤ h - 1`. With the 0-based
`t : Fin h` the paper's index is `t + 1`. The increments in step (5) lie in `{0,1}` (p. 4); a bit
is recorded as `true` when the increment is `1`. -/
def delta {h : ℕ} (q : State h) (p : List Bool × List Bool) : Option (State h) :=
  let a := List.ofFn q.x ++ p.1
  let b := List.ofFn q.y ++ p.2
  let α := a.length
  let β := b.length
  let W := fillTable q (sym a) (sym b)
  if tracebackAccepts h W α β then
    some
      { x := fun t => sym a (α - h + t + 1)
        y := fun t => sym b (β - h + t + 1)
        dx := fun t => decide (W (α - h + t + 1) β - W (α - h + t) β = 1)
        dy := fun t => decide (W α (β - h + t + 1) - W α (β - h + t) = 1) }
  else none

/-- The start state `q_0 = (0^h, 0^h, 1^h, 1^h)` (p. 4). -/
def startState (h : ℕ) : State h where
  x := fun _ => false
  y := fun _ => false
  dx := fun _ => true
  dy := fun _ => true

/-- The index set of the inputs of `M_h`: the pairs `(c, l)` with `c ∈ Σ` and `|l| ≤ h - 1`, standing
for `T_{c,l}` (p. 4). Distinct indices give distinct pairs. -/
noncomputable def inputs (h : ℕ) : Finset (Bool × ℤ) :=
  Finset.univ ×ˢ Finset.Icc (-((h : ℤ) - 1)) ((h : ℤ) - 1)

/-- Feeding a sequence of pairs to `M_h` from the state `q`: `some q'` if every one is accepted when
it is read, with final state `q'`, and `none` as soon as one is rejected. -/
def run {h : ℕ} (q : State h) (ps : List (List Bool × List Bool)) : Option (State h) :=
  ps.foldlM delta q

end ChvatalSankoff
