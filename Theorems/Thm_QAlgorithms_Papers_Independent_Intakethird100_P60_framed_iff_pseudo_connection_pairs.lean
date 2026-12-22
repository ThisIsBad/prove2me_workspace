import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P60

namespace QAlgorithms.Papers.Independent.Intakethird100.P60

open CategoryTheory

universe u v w x

/-- Appendix A pseudo connection-pair characterization (PDF p. 72).
These are arbitrary choices in a pseudo double category, not strict connections. -/
theorem framed_iff_pseudo_connection_pairs {V : Type u} [Category.{v} V]
    (D : DoubleData.{u,v,w,x} V) (hD : DoubleCoherence D) :
    IsFramed D ↔ Nonempty (PseudoConnectionPair D) ∧ Nonempty (PseudoOpConnectionPair D) := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P60

