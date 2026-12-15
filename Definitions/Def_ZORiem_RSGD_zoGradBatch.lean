import Mathlib
import Definitions.Def_ZORiem_RGD_zoGrad

namespace ZORiem.RSGD

open MeasureTheory ProbabilityTheory

/-- (3.6), p. 16: the mini-batch zeroth-order Riemannian stochastic gradient
`ḡ_{µ,ξ}(x) = (1/m) Σ_{i=1}^m g_{µ,ξ_i}(x)`, with
`g_{µ,ξ_i}(x) = ((F(R_x(µ u_i), ξ_i) − F(x, ξ_i)) / µ) u_i` and `u_i = P u₀ᵢ`. The batch
`s : Fin m → E × Ξ` holds the pairs `(u₀ᵢ, ξᵢ)`; both evaluations of `F` in the `i`-th term use the
same `ξᵢ`. -/
noncomputable def zoGradBatch {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Ξ : Type*} (M : Set E) (R : E → E → E) (F : E → Ξ → ℝ) (mu : ℝ)
    (m : ℕ) (x : E) (s : Fin m → E × Ξ) : E :=
  (1 / (m : ℝ)) • ∑ i, ZORiem.RGD.zoGrad M R (fun y => F y (s i).2) mu x (s i).1

/-- Algorithm 2, step 3, p. 17: the law of one batch, `m` independent pairs `(u₀ᵢ, ξᵢ)`, each with
`u₀ᵢ ∼ N(0, I)` on `E` independent of `ξᵢ ∼ P`. -/
noncomputable def batchLaw (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ξ : Type*} [MeasurableSpace Ξ]
    (Pξ : Measure Ξ) [IsProbabilityMeasure Pξ] (m : ℕ) : Measure (Fin m → E × Ξ) :=
  Measure.pi (fun _ => (stdGaussian E).prod Pξ)

instance batchLaw.instIsProbabilityMeasure (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ξ : Type*} [MeasurableSpace Ξ] (Pξ : Measure Ξ) [IsProbabilityMeasure Pξ] (m : ℕ) :
    IsProbabilityMeasure (batchLaw E Pξ m) := by
  unfold batchLaw; infer_instance

end ZORiem.RSGD
