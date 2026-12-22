import Mathlib

namespace NondualOpt

/-- The prefix `a_{<t} = (a_1, …, a_{t−1})` of a finite sequence `a = (a_1, …, a_n)` before
round `t` (with 0-based rounds: the first `t` entries). Used for sign paths `ε_{<t}`
(Definition 1) and loss histories `ℓ_{1:t−1}` (Proposition 4).
Bullins–Guzmán–Martínez-Rubio–Molina, arXiv:2609.20687, Definition 1, p.8. -/
def histPrefix {α : Type*} {n : ℕ} (a : Fin n → α) (t : Fin n) : Fin t → α :=
  fun i => a (Fin.castLE (Nat.le_of_lt t.isLt) i)

end NondualOpt
