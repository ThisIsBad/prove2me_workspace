import Definitions.Def_MonotoneSat34_NPC_Languages
import Definitions.Def_MonotoneSat34_NPC_GadgetCz

namespace MonotoneSat34.NPC

theorem gadget_Cz :
    (∀ c ∈ gadgetCz, IsKClause 3 c ∧ IsMonotoneClause c) ∧
    occurrences gadgetCz CzVar.z = 3 ∧
    (∀ x : Nat, x ≠ CzVar.z → occurrences gadgetCz x ≤ 4) ∧
    (∃ α : CookLevin.Assignment, CookLevin.Satisfies α gadgetCz ∧ α CzVar.z = true) ∧
    (∀ α : CookLevin.Assignment, CookLevin.Satisfies α gadgetCz → α CzVar.z = true) ∧
    (∃ α : CookLevin.Assignment,
      CookLevin.Satisfies α (negateFormula gadgetCz) ∧ α CzVar.z = false) ∧
    (∀ α : CookLevin.Assignment,
      CookLevin.Satisfies α (negateFormula gadgetCz) → α CzVar.z = false) := by sorry

end MonotoneSat34.NPC

