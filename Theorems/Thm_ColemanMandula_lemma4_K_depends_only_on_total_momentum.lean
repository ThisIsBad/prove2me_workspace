import Definitions.Def_ColemanMandula_Scattering

open Matrix
open scoped Kronecker

namespace ColemanMandula

theorem lemma4_K_depends_only_on_total_momentum (D : ScatteringData)
    (hana : D.ElasticAnalytic) (hscat : D.ScatteringOccurs) (k l : D.Shell)
    (p q p' q' : FourVec) (hpq : D.GoodPair k l p q)
    (hp' : p' ∈ massShell (D.mass k)) (hq' : q' ∈ massShell (D.mass l))
    (hsum : p + q = p' + q') :
    D.Kset k l p q = D.Kset k l p' q' := by
  sorry

end ColemanMandula

