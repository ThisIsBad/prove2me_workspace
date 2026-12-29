import Mathlib
import Definitions.Def_RenegingLD_MM1_Variational

namespace RenegingLD.MM1

open MeasureTheory Filter Topology
open scoped ENNReal

theorem proposition_6_4 (lam mu θ : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (hθ : 0 < θ) (hlm : mu ≤ lam) (x0 : ℝ) (hx0 : 0 ≤ x0) :
    ENNReal.ofReal (C lam mu 0) ≤
      Filter.liminf (fun T => Istar lam mu θ x0 0 T / ENNReal.ofReal T) atTop := by sorry

end RenegingLD.MM1

