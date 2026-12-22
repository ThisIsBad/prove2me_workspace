import Mathlib

namespace NondualOpt

/-- A depth-`n` predictable tree over `Z`: a sequence `z = (z_t)_{t=1}^n` with
`z_t : {±1}^{t−1} → Z`.
Bullins–Guzmán–Martínez-Rubio–Molina, arXiv:2609.20687, Definition 1, p.8.

**Formalization Note.** Signs `±1` are `Bool` (`true ↦ +1`); rounds are `Fin n` (0-based), and the
node at round `t` reads the `t` signs before it. -/
abbrev Tree (Z : Type*) (n : ℕ) : Type _ :=
  (t : Fin n) → (Fin t → Bool) → Z

end NondualOpt
