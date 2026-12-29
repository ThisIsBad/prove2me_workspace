import Definitions.Def_QAlgorithms_Papers_Independent_Intake100_P87

noncomputable section

open scoped ContDiff Manifold

namespace QAlgorithms.Papers.Independent.Intake100.P87

universe u v

/-- Smooth degree-zero transport identification, Section 7.1, PDF pp. 48–49.
Both specified comparison maps are bijections, for every smooth surjective submersion;
i is injective, G need not be a group, and T is merely a set. -/
theorem zeroTransport_bijections {Y M G : SmoothManifold.{u}} {T : Type v}
    (pi : SmoothSurjectiveSubmersion Y M) (i : G.carrier → T)
    (hi : Function.Injective i) :
    Function.Bijective (zeroSmoothPullback pi i) ∧
    Function.Bijective (zeroTransportOfSmooth (M := M) i) := by sorry

end QAlgorithms.Papers.Independent.Intake100.P87

end

