import Mathlib
import Definitions.Def_CondConvexRisk_Representation_EssSup

open MeasureTheory

namespace ScalarMultiRisk

open Classical in
/-- **The essential supremum as a function.** A version of the essential supremum of `F`.

**Formalization Note.** `IsEssSup` is a predicate; to write `π^S_t(X)` and `β_t(ℚ,S)` as
functions one version is chosen. Essential suprema of a.e.-measurable families exist and are
a.e. unique, and every family below is a.e. measurable, so the junk branch `⊤` is never used
and every statement, being up to a.e. equality, is independent of the chosen version. -/
noncomputable def essSupE {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : ι → Ω → EReal) : Ω → EReal :=
  if h : ∃ Z : Ω → EReal, CondConvexRisk.Representation.IsEssSup P F Z then h.choose
  else fun _ => ⊤

end ScalarMultiRisk
