-- Generated from openai/math @ adc7f1241b42e322a6451854ab7e4b4c146bf78a
-- Source: lean/ComparatorChallenges/SurfaceImmersion.lean; bytes 1055..1294
-- Kind: theorem; original declaration names and bodies preserved.
-- Source groups are independent. Target: Lean 4.33.1; see compilation.json.

import Mathlib
import Definitions.Def_SurfaceImmersion

namespace OAI

noncomputable section

open Bundle Manifold

open scoped ContDiff

namespace ClosedSurfaceR4

namespace FiniteOrderSmoothing

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M] [SecondCountableTopology M]



/-- Every compact smooth Riemannian surface admits a smooth isometric immersion into Euclidean four-space. -/
theorem smooth_isometric_immersion (g : SmoothMetric M) :
    ∃ F : M → Space, IsSmoothIsometricImmersion M g F := by
  sorry

end FiniteOrderSmoothing
end ClosedSurfaceR4
end
end OAI

