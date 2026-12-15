import Mathlib
import Definitions.Def_GarberOLO_Alg3_Setting
import Definitions.Def_GarberOLO_Alg3_sepOrDec
import Definitions.Def_GarberOLO_Alg3_Nprescribed
import Definitions.Def_GarberOLO_Alg3_alg2Iter

namespace GarberOLO.Alg3

/-- **Termination of Algorithm 2.**
Garber, *Efficient Online Linear Optimization with Approximation Algorithms*, arXiv:1709.03093v1, Lemma 7, p. 12: "Algorithm 2 terminates after at most ⌈α²R²/ε²⌉ iterations"; Algorithm 2,
p. 12 (the loop "for t = 1 . . . do" returns when the procedure outputs a decomposition).

`alg2Terminates S OK c ε y` says that for some pass `i` the procedure `sepOrDec`, run at
`alg2Iter S OK c ε y i` with `N = Nprescribed`, returns a decomposition (`isSep = false`), i.e.
that the loop of Algorithm 2 returns. -/
def alg2Terminates {d : ℕ} (S : Setting d)
    (OK : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (c ε : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ i : ℕ, (sepOrDec S OK (alg2Iter S OK c ε y i) ε
    (Nprescribed S c ε (alg2Iter S OK c ε y i))).isSep = false

end GarberOLO.Alg3
