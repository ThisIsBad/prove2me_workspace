import Mathlib
import Definitions.Def_DupuisDecoupling_Locking_Basic
import Definitions.Def_QAdvFew_PoQOracle_Supplement_haarU

open Matrix MeasureTheory
open scoped ComplexOrder Kronecker ENNReal

set_option autoImplicit false

namespace DupuisDecoupling.Locking

/-- **Lemma 6.4** (p. 94), corrected: `r ⩾ 0`. Let `𝔑` be an `ε`-net of pure states of `C`
(Definition I.1) with `|𝔑| ⩽ (5/ε)^{2|C|}` (p. 94), and let `𝔔 ⊆ 𝔑ⁿ` be the set of all sequences
`q` of `n` elements of `𝔑` that are `ε`-close to an `(n, k)`-quasi-measurement, with
`M_q(σ) = (|C|/n) Σ_x |x⟩⟨ψ_x|σ|ψ_x⟩⟨x|`. Then, for `U` Haar distributed on the unitary group of
`CK`,
`Pr_U{∃ q ∈ 𝔔 : ‖M_q(Tr_K[U · ρ^{MCK}]) − M_q(π^C) ⊗ ρ^M‖₁ ⩾ 2^{½ log k − ½ log |K|} + 2ε + r}
  ⩽ 2 e^{2n ln(5/ε)|C| − N²r²/16k²}`,
and, if `2n ln(5/ε)|C| − N²r²/16k² < −ln 2`, there is a unitary `U` for which every `q ∈ 𝔔` has
`‖M_q(Tr_K[U · ρ^{MCK}]) − M_q(π^C) ⊗ ρ^M‖₁ < 2^{½ log k − ½ log |K|} + 2ε + r`. -/
theorem lemma_6_4 {μ C K : Type} [Fintype μ] [DecidableEq μ] [Fintype C] [DecidableEq C]
    [Fintype K] [DecidableEq K] (ψ : μ → C × K → ℂ) (hψ : IsOrthonormalFamily ψ)
    (n : ℕ) (k ε r : ℝ) (hε : 0 < ε) (hr : 0 ≤ r)
    (𝔑 : Finset (C → ℂ)) (h𝔑 : IsEpsNet ε (𝔑 : Set (C → ℂ)))
    (h𝔑card : (𝔑.card : ℝ) ≤ (5 / ε) ^ (2 * Fintype.card C)) :
    QAdvFew.PoQOracle.Supplement.haarU (C × K)
        {U | ∃ q : Fin n → C → ℂ, (∀ x, q x ∈ 𝔑) ∧ IsEpsCloseToQuasi ε k q ∧
          (2 : ℝ) ^ ((1 / 2 : ℝ) * Real.logb 2 k - (1 / 2 : ℝ) * Real.logb 2 (Fintype.card K))
              + 2 * ε + r ≤ lockingDeviation ψ (U : Matrix (C × K) (C × K) ℂ) (quasiWeights q)}
      ≤ ENNReal.ofReal (2 * Real.exp (2 * n * Real.log (5 / ε) * Fintype.card C -
          (Fintype.card μ : ℝ) ^ 2 * r ^ 2 / (16 * k ^ 2))) ∧
    (2 * n * Real.log (5 / ε) * Fintype.card C - (Fintype.card μ : ℝ) ^ 2 * r ^ 2 / (16 * k ^ 2)
        < -Real.log 2 →
      ∃ U : Matrix.unitaryGroup (C × K) ℂ, ∀ q : Fin n → C → ℂ, (∀ x, q x ∈ 𝔑) →
        IsEpsCloseToQuasi ε k q →
          lockingDeviation ψ (U : Matrix (C × K) (C × K) ℂ) (quasiWeights q) <
            (2 : ℝ) ^ ((1 / 2 : ℝ) * Real.logb 2 k - (1 / 2 : ℝ) * Real.logb 2 (Fintype.card K))
              + 2 * ε + r) := by sorry

end DupuisDecoupling.Locking

