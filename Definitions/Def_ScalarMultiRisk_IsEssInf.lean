import Mathlib
import Definitions.Def_CondConvexRisk_Representation_EssSup

open MeasureTheory

namespace ScalarMultiRisk

/-- **Essential infimum of a family of extended random variables.** `Z` is the essential
infimum of `F` when `-Z` is the essential supremum of `-F`.

**Formalization Note.** The essential infima of the paper (Definition 3.1, p.7; Corollary 4.10,
p.22) are stated through the published `CondConvexRisk.Representation.IsEssSup`, which also
requires `Z` to be `P`-a.e. measurable: that is the paper's `L⁰` setting. -/
def IsEssInf {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) (F : ι → Ω → EReal)
    (Z : Ω → EReal) : Prop :=
  CondConvexRisk.Representation.IsEssSup P (fun i ω => -F i ω) fun ω => -Z ω

end ScalarMultiRisk
