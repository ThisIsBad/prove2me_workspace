import Mathlib

namespace MultiSelectPandora

/-- **The dynamic program of Table 1, with room for its two discretizations.** Beyhaghi–Han–Luqman manuscript, Table 1, p.7
(PDF p.8); Definition 3.19, p.14 (PDF p.15); Definition 3.23, p.15 (PDF p.16).

**Formalization Note.** One structure covers the three programs `I`, `I^S` and `I^SL`: `w` is the value credited by the reward,
`x` the value inserted into the state, and `b` the closed-claim constant. In `I^SL` the reward and the state see different
values, so `w` and `x` are separate. In `I^S` the constant `b_i` need not be the mean of `w_i` (p.32, PDF p.33), so `b` is
free. Boxes, support sizes, costs and probabilities are shared, so the same policy type runs on all three. -/
structure DPData (n : ℕ) (s : Fin n → ℕ) where
  /-- inspection costs -/
  c : Fin n → ℝ
  /-- probability of each support position -/
  prob : (i : Fin n) → Fin (s i) → ℝ
  /-- the value credited by the reward -/
  w : (i : Fin n) → Fin (s i) → ℝ
  /-- the value inserted into the state -/
  x : (i : Fin n) → Fin (s i) → ℝ
  /-- the closed-claim constant -/
  b : Fin n → ℝ

end MultiSelectPandora
