import Mathlib
import Definitions.Def_AdamDyn_WellPosed_adamField
import Definitions.Def_AdamDyn_ODEConv_AdamField

namespace AdamDyn.WellPosed

variable {d : ℕ}

/-- `U(t, v) = a(1 − e^{−at})(ε + √(v / (1 − e^{−bt})))` of (3.5), one coordinate `v = v_i ≥ 0`,
`t > 0`. -/
noncomputable def lyapU (a b ε t vi : ℝ) : ℝ :=
  a * (1 - Real.exp (-(a * t))) * (ε + Real.sqrt (vi / (1 - Real.exp (-(b * t)))))

/-- The Lyapunov function (3.4): `V(t, z) = F(x) + ½ ‖m‖²_{U(t,v)⁻¹} = F(x) + ½ Σᵢ mᵢ² / U(t, vᵢ)`,
for `t > 0` and `z = (x, m, v) ∈ 𝒵₊`. -/
noncomputable def lyapV (a b ε : ℝ) (F : Vec d → ℝ) (t : ℝ) (z : State d) : ℝ :=
  F z.1 + (1 / 2) * ∑ i, (z.2.1 i) ^ 2 / lyapU a b ε t (z.2.2 i)

/-- `U∞(v) = lim_{t→∞} U(t, v) = a(ε + √v)` (p. 12), one coordinate `v = v_i ≥ 0`. -/
noncomputable def lyapUInf (a ε vi : ℝ) : ℝ := a * (ε + Real.sqrt vi)

/-- `V∞(z) = lim_{t→∞} V(t, z) = F(x) + ½ Σᵢ mᵢ² / U∞(vᵢ)` (p. 12), for `z ∈ 𝒵₊`. -/
noncomputable def lyapVInf (a ε : ℝ) (F : Vec d → ℝ) (z : State d) : ℝ :=
  F z.1 + (1 / 2) * ∑ i, (z.2.1 i) ^ 2 / lyapUInf a ε (z.2.2 i)

end AdamDyn.WellPosed
