import Mathlib
import Definitions.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.Def_WildeQIT_binaryEntropy
import Definitions.Def_CoherenceUncertainty_Qubit_Model

namespace CoherenceUncertainty.Qubit
theorem min_g (p c a b : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc0 : 1 / 2 ≤ c) (hc1 : c ≤ 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hlo : 1 - Real.sqrt c ≤ a + b) (hhi : a + b ≤ 1 + Real.sqrt c)
    (hdiff : |a - b| ≤ Real.sqrt (1 - c)) :
    fp p 0 + fp p (Real.sqrt c) ≤ fp p a + fp p b := by sorry
end CoherenceUncertainty.Qubit

