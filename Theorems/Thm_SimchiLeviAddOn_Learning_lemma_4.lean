import Definitions.Def_SimchiLeviAddOn_Learning_Online

open scoped ENNReal

namespace SimchiLeviAddOn.Learning

theorem lemma_4 (X : Market) (d : Tables X) (hd : IsDemand X d)
    (hX : Operational X) (ε : ℝ) (hε : 0 < ε) (A : Controller X)
    (hA : IsAlgorithm X d ε A) (h : History X)
    (hh : 0 < extensionMass X d A [] h) (hstart : lastStop h = h.length) :
    expectedLength X d A h ≤ (h.length + 1 : ℝ≥0∞) := by sorry

end SimchiLeviAddOn.Learning

