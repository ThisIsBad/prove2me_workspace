import Mathlib
import Definitions.Def_Peng1990_SMP_Stochastic
import Definitions.Def_IndefPOMFG_Coeffs
import Definitions.Def_IndefPOMFG_Space
import Definitions.Def_IndefPOMFG_NPlayer
import Definitions.Def_IndefPOMFG_Limiting
import Definitions.Def_IndefPOMFG_Compensator

open MeasureTheory Set Peng1990.SMP
open scoped NNReal ENNReal Matrix

namespace IndefPOMFG

/-- Proposition 4.10 (Chen–Nie–Wu, arXiv:2508.01568v1, p.11): under (H1)–(H2), a function
`P ∈ Υ([0, T]; 𝕊ⁿ)` is a relaxed compensator for Problem (MFD) if and only if `P` satisfies
Condition (RC), (26). -/
theorem proposition_4_10 {n m d : ℕ} (c : Coeffs n m d) (h1 : H1 c) (h2 : H2 c)
    (P : ℝ≥0 → Matrix (Fin n) (Fin n) ℝ) (hP : ∃ Pdot, IsUpsilon c P Pdot) :
    IsRelaxedCompensator c P ↔ CondRC c P := by sorry

end IndefPOMFG

