import Mathlib
import Definitions.Def_BBPSSW_Distill_Axis

namespace BBPSSW.Distill

/-- **The Pauli matrices `σx, σy, σz`.**
Bennett, Brassard, Popescu, Schumacher, Smolin, Wootters, *Purification of Noisy Entanglement
and Faithful Teleportation via Noisy Channels*, arXiv:quant-ph/9511027v2, p. 2 (unnumbered bullet: "Unilateral Pauli rotations (that is, rotations by π radians
about the x, y, or z axis) of one particle"; the operators are written σx, σy, σz).

`pauli .x = [[0, 1], [1, 0]]`, `pauli .y = [[0, −i], [i, 0]]`, `pauli .z = [[1, 0], [0, −1]]`.

**Formalization Note.** Matrices act on one spin in the basis `0` = ↑, `1` = ↓. A rotation by
π about an axis is the corresponding Pauli matrix up to the global phase −i, which the paper
ignores. -/
def pauli : Axis → Matrix (Fin 2) (Fin 2) ℂ
  | .x => !![0, 1; 1, 0]
  | .y => !![0, -Complex.I; Complex.I, 0]
  | .z => !![1, 0; 0, -1]

end BBPSSW.Distill
