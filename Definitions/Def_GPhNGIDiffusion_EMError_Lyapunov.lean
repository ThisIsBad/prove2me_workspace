import Mathlib
import Definitions.Def_EthierKurtz_SDEState
import Definitions.Def_GPhNGIDiffusion_EMError_Model
import Definitions.Def_GPhNGIDiffusion_EMError_Diffusion

open Matrix
open scoped RealInnerProductSpace

namespace GPhNGIDiffusion.EMError

variable {d : ℕ}

/-- The `C²` cutoff `φ` of Appendix A (p. 23):
`φ(z) = z` for `z ≥ 0`, `φ(z) = −1/2` for `z ≤ −1`, `φ(z) = −z⁴/2 − z³ + z` for `−1 < z < 0`. -/
noncomputable def cutoff (z : ℝ) : ℝ :=
  if 0 ≤ z then z else if z ≤ -1 then -1 / 2 else -(1 / 2) * z ^ 4 - z ^ 3 + z

/-- The function of (A.4), p. 23, built from a matrix `Q̃`, a constant `κ` and a shift `ĉ₂`:
`V(y) = (e′y)² + κ [y − pφ(e′y)]′ Q̃ [y − pφ(e′y)] + ĉ₂`, with `e = (1, …, 1)′`. -/
noncomputable def lyapunovA4 (M : Model d) (Q : Matrix (Fin d) (Fin d) ℝ) (κ c2 : ℝ)
    (y : EthierKurtz.SDEState d) : ℝ :=
  (∑ i, y i) ^ 2 +
    κ * ((WithLp.ofLp y - cutoff (∑ i, y i) • M.p) ⬝ᵥ
      (Q *ᵥ (WithLp.ofLp y - cutoff (∑ i, y i) • M.p))) + c2

/-- `V` is a Lyapunov function of the model with constants `c₁, c̆₁`: the properties (A.5)–(A.7)
(pp. 23–24) that the paper uses of the function `V` of (A.4):
* `V ∈ C²(ℝ^d, ℝ₊)`;
* (A.5) `ĉ₁|y|² ≤ V(y) ≤ Ĉ|y|² + Ĉ′` for some positive constants `ĉ₁, Ĉ, Ĉ′`;
* (A.6) `|∇V(y)| ≤ C(1 + |y|)` for some constant `C > 0`;
* (A.7) `AV(y) ≤ −c₁V(y) + c̆₁` with `c₁, c̆₁ > 0`, `A` the generator (1.4) of the model. -/
def IsLyapunovFn (M : Model d) (V : EthierKurtz.SDEState d → ℝ) (c₁ c₁' : ℝ) : Prop :=
  ContDiff ℝ 2 V ∧ (∀ y, 0 ≤ V y) ∧
    (∃ a A B : ℝ, 0 < a ∧ 0 < A ∧ 0 < B ∧ ∀ y, a * ‖y‖ ^ 2 ≤ V y ∧ V y ≤ A * ‖y‖ ^ 2 + B) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ y, ‖gradient V y‖ ≤ C * (1 + ‖y‖)) ∧
    0 < c₁ ∧ 0 < c₁' ∧
    ∀ y, generator M.drift M.σ V y ≤ -c₁ * V y + c₁'

end GPhNGIDiffusion.EMError
