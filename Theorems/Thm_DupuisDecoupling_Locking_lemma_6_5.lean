import Mathlib
import Definitions.Def_DupuisDecoupling_Locking_Basic

open Matrix
open scoped ComplexOrder

set_option autoImplicit false

namespace DupuisDecoupling.Locking

open Classical in
/-- **Lemma 6.5** (p. 95), corrected: rate `k ln k − k + 1` in place of `(k − 1)²/(2 ln 2)`, and
`k ⩾ 1`. Let `M^{C→X}(σ) = Σ_x α_x |x⟩⟨ψ_x|σ|ψ_x⟩⟨x|` be a complete measurement, and let `Y` take
the value `|ψ_x⟩⟨ψ_x|` with probability `α_x/|C|`. For `k ⩾ 1`, the probability that `n` i.i.d.
copies `Y_1 = ψ_{x_1}, …, Y_n = ψ_{x_n}` fail to be an `(n, k)`-quasi-measurement is at most
`2|C| e^{−n(k ln k − k + 1)/|C|}`. The probability is the sum, over the outcome sequences
`(x_1, …, x_n)` that fail, of `∏_j α_{x_j}/|C|`. -/
theorem lemma_6_5 {C X : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X]
    (α : X → ℝ) (ψ : X → C → ℂ) (hM : IsCompleteMeasurement α ψ) (n : ℕ) (k : ℝ)
    (hk : 1 ≤ k) :
    ∑ xs ∈ Finset.univ.filter
        (fun xs : Fin n → X => ¬ IsQuasiMeasurement k (fun j => ψ (xs j))),
      ∏ j, α (xs j) / (Fintype.card C : ℝ)
      ≤ 2 * (Fintype.card C : ℝ) *
          Real.exp (-((n : ℝ) * (k * Real.log k - k + 1)) / (Fintype.card C : ℝ)) := by sorry

end DupuisDecoupling.Locking

