import Mathlib
import Definitions.Def_ZORiem_RSGD_zoGradBatch

namespace ZORiem.RSGD

open MeasureTheory ProbabilityTheory

/-- Algorithm 2 (ZO-RSGD), p. 17, with constant step `η`, run without a stopping time: `ω k` is
the `k`-th batch of draws `(u₀ᵢᵏ, ξᵢᵏ)_{i ≤ m}`, `x_0 = x₀` and
`x_{k+1} = R_{x_k}(−η ḡ_{µ,ξ}(x_k))`, where `ḡ_{µ,ξ}(x_k)` is computed from the batch `ω k` and
the directions are projected onto `T_{x_k}M`. -/
noncomputable def iterate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Ξ : Type*} (M : Set E) (R : E → E → E) (F : E → Ξ → ℝ)
    (mu η : ℝ) (m : ℕ) (x₀ : E) : ℕ → (ℕ → Fin m → E × Ξ) → E
  | 0, _ => x₀
  | k + 1, ω => R (iterate M R F mu η m x₀ k ω)
      (-η • zoGradBatch M R F mu m (iterate M R F mu η m x₀ k ω) (ω k))

/-- The probability space of Algorithm 2: an i.i.d. sequence of batches, each with law
`batchLaw E Pξ m`. -/
noncomputable def pathLaw (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ξ : Type*} [MeasurableSpace Ξ]
    (Pξ : Measure Ξ) [IsProbabilityMeasure Pξ] (m : ℕ) : Measure (ℕ → Fin m → E × Ξ) :=
  Measure.infinitePi (fun _ : ℕ => batchLaw E Pξ m)

end ZORiem.RSGD
