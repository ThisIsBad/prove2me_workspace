import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P58

noncomputable section

namespace QAlgorithms.Papers.Independent.Intakethird100.P58

open Set Filter MeasureTheory

open scoped Topology

/-- PDF pp.19--20, (4.19)--(4.23): the regular coefficient hierarchy gives f=0
and the unique g on [0,1], with integration constant c=-1. The Taylor display
is only a finite local asymptotic statement, not a series equality at z=1. -/
theorem d4_profile_coefficient :
    (∃ f : ℝ → ℝ, FirstD4Coefficient f) ∧
    (∀ f : ℝ → ℝ, FirstD4Coefficient f → ∀ z ∈ Icc (0 : ℝ) 1, f z = 0) ∧
    (∃ g : ℝ → ℝ, SecondD4Coefficient g ∧
      (∀ z ∈ Icc (0 : ℝ) 1, g z = d4G z ∧ deriv g z = d4GPrime z) ∧
      (∀ c : ℝ, (∀ z ∈ Ioo (0 : ℝ) 1,
        deriv g z = -(1 + c * z ^ 2) / (1 - z ^ 3)) ↔ c = -1)) ∧
    (∀ g : ℝ → ℝ, SecondD4Coefficient g → ∀ z ∈ Icc (0 : ℝ) 1, g z = d4G z) ∧
    Asymptotics.IsBigO (nhds (0 : ℝ))
      (fun z => d4G z - (-z + z ^ 3 / 3 - z ^ 4 / 4 + z ^ 6 / 6 - z ^ 7 / 7 + z ^ 9 / 9))
      (fun z => z ^ 10) := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P58

end

