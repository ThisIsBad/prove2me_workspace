import Definitions.Def_QAlgorithms_Papers_Independent_Intakenext100_P82

noncomputable section

namespace QAlgorithms.Papers.Independent.Intakenext100.P82

open scoped BigOperators

local notation "Mat" => Matrix Bool Bool ℂ

/-- Unnumbered §II, PDF p.2. S4 means permutations of four letters
(order 24), equivalently the classical Coxeter group of type A3. -/
theorem projective_clifford_structure :
    Nat.card cliffordSubgroup = 24 ∧
      Nonempty (cliffordSubgroup ≃* Equiv.Perm (Fin 4)) := by sorry

end QAlgorithms.Papers.Independent.Intakenext100.P82

end

