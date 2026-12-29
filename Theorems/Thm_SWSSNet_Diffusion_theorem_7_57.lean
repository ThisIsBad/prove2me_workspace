import Mathlib
import Definitions.Def_EthierKurtz_SDEState
import Definitions.Def_EthierKurtz_IsStandardBrownian
import Definitions.Def_GPhNGIDiffusion_EMError_Diffusion
import Definitions.Def_GPhNGIDiffusion_EMError_Distances
import Definitions.Def_UnifErgHW_Diffusion_Lyapunov
import Definitions.Def_SWSSNet_Diffusion_Network
import Definitions.Def_SWSSNet_Diffusion_Process

open Matrix MeasureTheory
open scoped NNReal ENNReal BigOperators

namespace SWSSNet.Diffusion

/-- Theorem 7, (57), p. 25: let `ϑ_p > 0`, `(î, ĵ)` an edge, `S` and `κ∘` as in the display before
Theorem 7, and `η = ϑ_p⟨p, Se_î⟩ > 0`. Under the constant control `v̄ = (e_î, e_ĵ)` of (56), the
recentred drift (`h = −ϑ_p p`) satisfies `A_v̄ V_{ε,S} ≤ κ₀ − κ₁ V_{ε,S}` for some `ε, κ₀, κ₁ > 0`. -/
theorem theorem_7_57 {I J : ℕ} (N : TreeNetwork I J) (p : Fin I → ℝ) (hp : IsPosProb p)
    (hϑ : 0 < swss N p) (î : Fin I) (ĵ : Fin J) (hedge : N.adj î ĵ)
    (S : Matrix (Fin I) (Fin I) ℝ) (κ : ℝ) (hS : S.PosDef) (hκ : 0 < κ)
    (hSB : (S * B1 N ĵ + (B1 N ĵ)ᵀ * S - (2 * κ) • (1 : Matrix (Fin I) (Fin I) ℝ)).PosDef)
    (hΦ : (S * B1 N ĵ * (1 - vecMulVec (Pi.single î 1) (fun _ => (1 : ℝ)))
        + (1 - vecMulVec (fun _ => (1 : ℝ)) (Pi.single î 1)) * (B1 N ĵ)ᵀ * S).PosSemidef)
    (hη : 0 < swss N p * (p ⬝ᵥ (S *ᵥ Pi.single î 1))) :
    ∃ ε κ₀ κ₁ : ℝ, 0 < ε ∧ 0 < κ₀ ∧ 0 < κ₁ ∧ ContDiff ℝ 2 (lyapVS ε S) ∧
      ∀ x : EthierKurtz.SDEState I,
        GPhNGIDiffusion.EMError.generator (markovDrift N (-(swss N p) • p) (fun _ => constCtrl î ĵ)) (Sigma N) (lyapVS ε S) x
          ≤ κ₀ - κ₁ * lyapVS ε S x := by sorry

end SWSSNet.Diffusion

