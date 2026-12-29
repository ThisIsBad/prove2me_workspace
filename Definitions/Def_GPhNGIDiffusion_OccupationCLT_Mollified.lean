import Mathlib
import Definitions.Def_GPhNGIDiffusion_OccupationCLT_Model

namespace GPhNGIDiffusion.OccupationCLT

variable {d : ℕ}

/-- The mollifier of `y ↦ y⁺` on p. 13: for `0 < ε < 1`,
`ρ_ε(y) = 0` for `y < −ε`, `ρ_ε(y) = y` for `y > ε`, and
`ρ_ε(y) = 3ε/16 − y⁴/(16ε³) + 3y²/(8ε) + y/2` for `|y| ≤ ε`. -/
noncomputable def rho (ε y : ℝ) : ℝ :=
  if y < -ε then 0
  else if ε < y then y
  else 3 * ε / 16 - y ^ 4 / (16 * ε ^ 3) + 3 * y ^ 2 / (8 * ε) + y / 2

/-- The mollified drift (3.3): `g_ε(x) = −βp − Rx + ρ_ε(e′x)(R − αI)p`. -/
noncomputable def Model.gEps (M : Model d) (ε : ℝ) (x : E d) : E d :=
  -(M.β • M.pE) - mat M.R x + rho ε (eDot x) • mat (M.R - M.α • 1) M.pE

end GPhNGIDiffusion.OccupationCLT
