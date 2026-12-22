import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.Def_Moise_EuclideanComplex
import Definitions.Def_Moise_Ch0_Ch1_Extra
import Definitions.Def_Moise_Surfaces
set_option autoImplicit false
open Moise


theorem Moise.subdivision_isFinite {n : ℕ} (K' K : EuclideanComplex n) (hK : K.IsFinite)
    (h : K'.IsSubdivision K) : K'.IsFinite := by sorry

