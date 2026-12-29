import Mathlib
import Definitions.Def_GPhNGIDiffusion_OccupationCLT_Mollified

open scoped NNReal

namespace GPhNGIDiffusion.OccupationCLT

variable {d : ℕ}

/-- `∇g_ε(x)`, the derivative of the mollified drift (equal to `−R + ρ̇_ε(e′x)(R − αI)pe′`,
(3.4)). -/
noncomputable def Model.gradEps (M : Model d) (ε : ℝ) (x : E d) : E d →L[ℝ] E d :=
  fderiv ℝ (M.gEps ε) x

/-- `∇g̃(x) = −R + 1{e′x > 0}(R − αI)pe′` (p. 14). -/
noncomputable def Model.gradTilde (M : Model d) (x : E d) : E d →L[ℝ] E d :=
  -mat M.R + (if 0 < eDot x then (1 : ℝ) else 0) • mat M.Q

/-- `J` is the propagator (fundamental solution) of the linear equation
`∂ₜ J_{s,t} = A(t) J_{s,t}`, `J_{s,s} = I`, on `0 ≤ s ≤ t`: for every `s`, the map
`t ↦ J_{s,t}` is continuous on `[s, ∞)` and `J_{s,t} = I + ∫ₛᵗ A(r) J_{s,r} dr`. -/
def IsPropagator (A : ℝ≥0 → E d →L[ℝ] E d) (J : ℝ≥0 → ℝ≥0 → E d →L[ℝ] E d) : Prop :=
  ∀ s : ℝ≥0,
    ContinuousOn (fun t : ℝ => J s t.toNNReal) (Set.Ici (s : ℝ)) ∧
    ∀ t : ℝ≥0, s ≤ t →
      J s t = 1 + ∫ r in (s : ℝ)..(t : ℝ), (A r.toNNReal).comp (J s r.toNNReal)

end GPhNGIDiffusion.OccupationCLT
