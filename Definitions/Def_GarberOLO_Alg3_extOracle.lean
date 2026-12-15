import Mathlib
import Definitions.Def_GarberOLO_Alg3_Setting
import Definitions.Def_GarberOLO_Alg3_cPlus
import Definitions.Def_GarberOLO_Alg3_cMinus
import Definitions.Def_GarberOLO_Alg3_unitDir

namespace GarberOLO.Alg3

/-- **The extended approximation oracle Ô_K** (Lemma 1, eq. (2)).
Garber, *Efficient Online Linear Optimization with Approximation Algorithms*, arXiv:1709.03093v1, Lemma 1, eq. (2), p. 6:
"Ô_K(c) = (v, s) := (O_K(c⁺) − αR c̄⁻, O_K(c⁺)) if α ≥ 1; (O_K(−c⁻) − R c̄⁺, O_K(−c⁻)) if α < 1".

`extOracle S OK c` is the pair `(v, s)`; `(extOracle S OK c).1 = v` and `(extOracle S OK c).2 = s`.
One call of Ô_K makes exactly one call of the oracle `OK`, always at a vector of ℝᵈ₊
(`cPlus c` or `-cMinus c`).

**Formalization Note.** The oracle `OK` is a parameter (any function); the guarantee
`IsApproxOracle` is a hypothesis of the theorems, not part of this definition. -/
noncomputable def extOracle {d : ℕ} (S : Setting d)
    (OK : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  if 1 ≤ S.α then
    (OK (cPlus c) - (S.α * S.R) • unitDir (cMinus c), OK (cPlus c))
  else
    (OK (-cMinus c) - S.R • unitDir (cPlus c), OK (-cMinus c))

end GarberOLO.Alg3
