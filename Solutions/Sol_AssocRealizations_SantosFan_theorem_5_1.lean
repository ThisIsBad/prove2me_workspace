import Mathlib
import Definitions.Def_AssocRealizations_SantosFan_Setting
import Theorems.Thm_AssocRealizations_SantosFan_theorem_5_2

open ChvatalArtGallery.FanPartition AssocRealizations.SantosFan

theorem solution (n : ℕ) (T₀ : Finset (Sym2 (Fin (n + 3))))
    (h₀ : IsTriangulation (n + 3) T₀) :
    IsCompleteSimplicialFan (AssocRealizations.TypesMeet.santosVec T₀) :=
  (AssocRealizations.SantosFan.theorem_5_2 n T₀ h₀).1
