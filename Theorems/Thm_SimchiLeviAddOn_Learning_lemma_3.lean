import Definitions.Def_SimchiLeviAddOn_Learning_Offline

namespace SimchiLeviAddOn.Learning

theorem lemma_3 (X : Market) (d : Tables X) (hd : IsDemand X d)
    (hX : Operational X) (K : ℕ) (hK : 1 ≤ K) (p : Policy X)
    (hp : IsOfflineOutput X d K p) :
    optimum X d - revenue X d p ≤ priceScale X * X.M * X.N / K := by sorry

end SimchiLeviAddOn.Learning

