import Mathlib
import Definitions.Def_AdamDyn_WellPosed_adamField
import Definitions.Def_AdamDyn_WellPosed_lyapunov

open Filter Topology
open scoped ENNReal

namespace AdamDyn.ConstStep

/-- The Euclidean space `ℝ^d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The space `𝒵 = ℝ^d × ℝ^d × ℝ^d`; a point is `z = (x, m, v)`. -/
abbrev Z (d : ℕ) := E d × E d × E d

/-- `z = (x, m, v) ∈ 𝒵₊ = ℝ^d × ℝ^d × [0, +∞)^d`. -/
def InZplus {d : ℕ} (z : Z d) : Prop := ∀ i, 0 ≤ z.2.2 i

/-- The Euclidean norm of `𝒵` viewed as `ℝ^{3d}` (Mathlib's norm on a product is the max norm,
so the paper's `‖z‖` is written out explicitly). -/
noncomputable def zNorm {d : ℕ} (z : Z d) : ℝ :=
  Real.sqrt (‖z.1‖ ^ 2 + ‖z.2.1‖ ^ 2 + ‖z.2.2‖ ^ 2)

/-- The interval `[0, T)` for `T ∈ (0, +∞]` (with `T = ⊤` it is `[0, +∞)`). -/
def Ico0 (T : ℝ≥0∞) : Set ℝ := {t | 0 ≤ t ∧ ENNReal.ofReal t < T}

/-- `z` is a solution to `(ODE_η)  ż(t) = h(t + η, z(t))` on `[0, T)` with initial condition
`z0`, p. 12: `z` is continuous on `[0, T)`, continuously differentiable on `(0, T)`, the equation
holds at every `t ∈ (0, T)`, and `z(0) = z0`. The set of such maps is `Z^η_T(z0)`. Values of `z`
outside `[0, T)` are irrelevant. -/
def IsSolutionOn {d : ℕ} (a b ε : ℝ) (F : E d → ℝ) (S : E d → E d) (η : ℝ) (T : ℝ≥0∞)
    (z0 : Z d) (z : ℝ → Z d) : Prop :=
  ContinuousOn z (Ico0 T) ∧
  ContDiffOn ℝ 1 z {t | 0 < t ∧ ENNReal.ofReal t < T} ∧
  (∀ t : ℝ, 0 < t → ENNReal.ofReal t < T → HasDerivAt z (AdamDyn.WellPosed.adamField a b ε F S (t + η) (z t)) t) ∧
  z 0 = z0

/-- A global solution to `(ODE)` with initial condition `(x0, 0, 0)`, p. 5: a continuous map
`z : [0, +∞) → 𝒵₊`, continuously differentiable on `(0, +∞)`, with `ż(t) = h(t, z(t))` for all
`t > 0` and `z(0) = (x0, 0, 0)`. -/
def IsGlobalSolution {d : ℕ} (a b ε : ℝ) (F : E d → ℝ) (S : E d → E d) (x0 : E d)
    (z : ℝ → Z d) : Prop :=
  IsSolutionOn a b ε F S 0 ⊤ (x0, 0, 0) z ∧ ∀ t : ℝ, 0 ≤ t → InZplus (z t)

end AdamDyn.ConstStep
