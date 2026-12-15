import Mathlib
import Definitions.Def_GarberOLO_Alg3_Setting

namespace GarberOLO.Alg3

/-- **The number N of Ellipsoid iterations "as prescribed in Lemma 5"** (Reading 2).
Garber, *Efficient Online Linear Optimization with Approximation Algorithms*, arXiv:1709.03093v1, Lemma 5, p. 9: "a positive integer N ≥ c d² ln(((α + 1)R + ‖x‖)/ε), where c is a positive
universal constant"; Algorithm 2, line 8, p. 12: "where N is as prescribed in Lemma 5".

`Nprescribed S c ε y = max 1 ⌈c · d² · ln(((α + 1)R + ‖y‖)/ε)⌉`, the least positive integer
`N` with `N ≥ c d² ln(((α + 1)R + ‖y‖)/ε)`.

**Formalization Note.** (Reading 2.) Algorithm 2 runs the procedure at its current point `ỹ`
with this least admissible `N`; the constant `c` is a parameter. `⌈·⌉₊` is `Nat.ceil`, which is
`0` on negative reals; the outer `max 1` makes `N` a positive integer. `Real.log` is only
applied to positive arguments when `0 < ε`. -/
noncomputable def Nprescribed {d : ℕ} (S : Setting d) (c ε : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℕ :=
  max 1 ⌈c * (d : ℝ) ^ 2 * Real.log (((S.α + 1) * S.R + ‖y‖) / ε)⌉₊

end GarberOLO.Alg3
