import Mathlib
import Definitions.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.Def_WildeQIT_binaryEntropy
import Definitions.Def_CoherenceUncertainty_Qubit_Model

namespace CoherenceUncertainty.Qubit
theorem theorem_2 (ρ : Mat2) (hρ : IsDensity ρ) (U V : MBasis) :
    WildeQIT.binaryEntropy
          ((Real.sqrt (2 * purity ρ - 1) * (2 * Real.sqrt (cmax U V) - 1) + 1) / 2)
        - ShadowTomography.QuantumLB.vnEntropy ρ
      ≤ relEntCoh U ρ + relEntCoh V ρ := by sorry
end CoherenceUncertainty.Qubit

