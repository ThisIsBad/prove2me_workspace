import Mathlib
import Definitions.Def_PGLandscape_Closure_MDP

namespace PGLandscape.Closure

open MeasureTheory ProbabilityTheory

theorem average_bellman_equation {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MDP S A) (πstar : MPolicy S A) (hopt : IsOptimal M πstar)
    (hA1 : Assumption1 M πstar) (hA2 : Assumption2 M) (π : MPolicy S A) (hπ : IsFeasible M π) :
    loss M π = loss M πstar ↔
      ∫ s, (costToGo M π s - bellmanOpt M (costToGo M π) s) ∂M.ρ = 0 := by sorry

end PGLandscape.Closure

