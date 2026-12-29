import Definitions.Def_ColemanMandula_Scattering

open Matrix
open scoped Kronecker

namespace ColemanMandula

theorem lemma5_traceless_vanishes_on_hyperboloid (D : ScatteringData)
    (hfin : D.ParticleFinite) (hana : D.ElasticAnalytic) (hscat : D.ScatteringOccurs)
    (k : D.Shell) (p q : FourVec) (hpq : D.GoodPair k k p q)
    (B : D.Multiplier) (hB : D.IsSymMultiplier B)
    (h0 : ScatteringData.tracelessPart (ScatteringData.twoPart (B k p) (B k q)) = 0) :
    ∀ p' ∈ massShell (D.mass k), ScatteringData.tracelessPart (B k p') = 0 := by
  sorry

end ColemanMandula

