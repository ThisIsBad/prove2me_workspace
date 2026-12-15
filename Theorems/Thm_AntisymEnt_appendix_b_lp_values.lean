import Mathlib
import Definitions.Def_AntisymEnt_Basic
import Definitions.Def_AntisymEnt_Measures
import Definitions.Def_AntisymEnt_Relaxation

open Matrix
open scoped ENNReal ComplexOrder

namespace AntisymEnt

/-- **Appendix B, LP values** (arXiv:0910.4151v5, p. 22). The optimal values of the LP (18):
`ζ_1 = 1/2`, attained at `p_[1111] = 0`, `p_[22] = 1`; `ζ_2 = 1/2`, attained at
`p = (1/3, 0, 0, 2/3)` on `([1111][1111], [1111][22], [22][1111], [22][22])`; and `ζ_4 = 1/4`,
`ζ_6 = 1/7`, `ζ_8 = 5/66`, `ζ_10 = 12/283`, `ζ_12 = 26/1119`. -/
theorem appendix_b_lp_values :
    zetaN 1 = 1 / 2 ∧
    ZetaNFeasible 1 (fun y => if y 0 = Lab2.a22 then 1 else 0) ∧
    lpObj tVec2 1 (fun y => if y 0 = Lab2.a22 then 1 else 0) = 1 / 2 ∧
    zetaN 2 = 1 / 2 ∧
    ZetaNFeasible 2 (fun y => if y = ![Lab2.a1111, Lab2.a1111] then 1 / 3
      else if y = ![Lab2.a22, Lab2.a22] then 2 / 3 else 0) ∧
    lpObj tVec2 2 (fun y => if y = ![Lab2.a1111, Lab2.a1111] then 1 / 3
      else if y = ![Lab2.a22, Lab2.a22] then 2 / 3 else 0) = 1 / 2 ∧
    zetaN 4 = 1 / 4 ∧ zetaN 6 = 1 / 7 ∧ zetaN 8 = 5 / 66 ∧ zetaN 10 = 12 / 283 ∧
    zetaN 12 = 26 / 1119 := by sorry

end AntisymEnt

