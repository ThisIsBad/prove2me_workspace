import Definitions.Def_QAlgorithms_Papers_Independent_Claimed50_P06

noncomputable section

open MeasureTheory

namespace QAlgorithms.Papers.Independent.Claimed50.P06

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Lemma 2, PDF p.8; proof pp.32–33. A nonempty norm-closed convex set of
normal states on a sigma-finite von Neumann algebra contains a state whose
support contains every member's support. Nonemptiness is implicit in the proof
and necessary (the empty closed convex set otherwise contradicts the claim). -/
theorem supportDominatingState
    (A : StarSubalgebra ℂ (H →L[ℂ] H)) (_form : StandardForm A)
    (hSigmaFinite : IsSigmaFinite A)
    (S : Set (A →L[ℂ] ℂ)) (hNonempty : S.Nonempty)
    (hClosed : IsClosed S) (hConvex : Convex ℝ S)
    (hStates : ∀ rho ∈ S, IsNormalState A rho) :
    ∃ sigma ∈ S, ∀ rho ∈ S, SupportContained A rho sigma := by sorry

end QAlgorithms.Papers.Independent.Claimed50.P06

end

