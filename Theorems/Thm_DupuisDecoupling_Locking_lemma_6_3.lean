import Mathlib
import Definitions.Def_DupuisDecoupling_Locking_Basic
import Definitions.Def_QAdvFew_PoQOracle_Supplement_haarU

open Matrix MeasureTheory
open scoped ComplexOrder Kronecker ENNReal

set_option autoImplicit false

namespace DupuisDecoupling.Locking

/-- **Lemma 6.3** (p. 92), corrected: `r ⩾ 0`. Let `ρ^{MCK} = (1/N) Σ_m |m⟩⟨m| ⊗ ψ_m` for
orthonormal `|ψ_m⟩ ∈ CK` and let `M` be the `(n, k)`-quasi-measurement given by
`(|φ_x⟩)_{x=1}^n` (Definition 6.3). Then, for `U` Haar distributed on the unitary group of `CK`,
`Pr_U{‖M(Tr_K[U · ρ^{MCK}]) − M(π^C) ⊗ ρ^M‖₁ ⩾ 2^{½ log k − ½ log |K|} + r} ⩽ 2 e^{−N²r²/16k²}`. -/
theorem lemma_6_3 {μ C K : Type} [Fintype μ] [DecidableEq μ] [Fintype C] [DecidableEq C]
    [Fintype K] [DecidableEq K] (ψ : μ → C × K → ℂ) (hψ : IsOrthonormalFamily ψ)
    {n : ℕ} (k : ℝ) (φ : Fin n → C → ℂ) (hφ : IsQuasiMeasurement k φ) (r : ℝ) (hr : 0 ≤ r) :
    QAdvFew.PoQOracle.Supplement.haarU (C × K)
        {U | (2 : ℝ) ^ ((1 / 2 : ℝ) * Real.logb 2 k - (1 / 2 : ℝ) * Real.logb 2 (Fintype.card K))
              + r ≤ lockingDeviation ψ (U : Matrix (C × K) (C × K) ℂ) (quasiWeights φ)}
      ≤ ENNReal.ofReal (2 * Real.exp (-((Fintype.card μ : ℝ) ^ 2 * r ^ 2) / (16 * k ^ 2))) := by sorry

end DupuisDecoupling.Locking

