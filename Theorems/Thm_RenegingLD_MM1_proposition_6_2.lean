import Mathlib
import Definitions.Def_RenegingLD_MM1_Variational

namespace RenegingLD.MM1

open MeasureTheory Filter Topology
open scoped ENNReal

theorem proposition_6_2 (lam mu θ : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (hθ : 0 < θ) (hlm : mu ≤ lam) (x0 γ : ℝ) (hx0 : 0 ≤ x0) (hγ : 0 ≤ γ) :
    Filter.limsup (fun T => Istar lam mu θ x0 γ T / ENNReal.ofReal T) atTop ≤
      ENNReal.ofReal (C lam mu γ) := by sorry

end RenegingLD.MM1

