import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Basic
import Definitions.Def_Moise_EuclideanComplex

namespace Moise

theorem exists_subdivision_mesh_lt {n : ℕ} (K : EuclideanComplex n) (hfin : K.IsFinite)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K' : EuclideanComplex n, K'.IsFinite ∧ K'.IsSubdivision K ∧
      ∀ σ ∈ K'.simplices, Metric.diam σ.carrier < ε := by sorry

end Moise

