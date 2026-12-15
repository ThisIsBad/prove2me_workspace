import Mathlib
import Definitions.Def_ZORiem_RGD_zoGrad

namespace ZORiem.RGD

open MeasureTheory ProbabilityTheory

/-- Algorithm 1 (ZO-RGD), p. 14, run without a stopping time: `x_0 = x₀` and
`x_{k+1} = R_{x_k}(-η g_µ(x_k))`, where the estimator at step `k` uses the `k`-th Gaussian draw
`ω k ∈ E` (so `u_k = P_{x_k}(ω k)`, projected at the current iterate). -/
noncomputable def iterate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Set E) (R : E → E → E) (f : E → ℝ) (mu η : ℝ) (x₀ : E) :
    ℕ → (ℕ → E) → E
  | 0, _ => x₀
  | k + 1, ω =>
      R (iterate M R f mu η x₀ k ω) (-η • zoGrad M R f mu (iterate M R f mu η x₀ k ω) (ω k))

/-- The law of the Gaussian draws of Algorithm 1: an i.i.d. sequence `(u₀^k)_{k ∈ ℕ}` of standard
Gaussian vectors of `E` (`N(0, I_n)`), i.e. the infinite product of `stdGaussian E`. -/
noncomputable def gaussSeq (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Measure (ℕ → E) :=
  Measure.infinitePi (fun _ : ℕ => stdGaussian E)

/-- The constant `C(µ)` of Theorem 3.1, p. 15, in the form the proof derives with the `L²` of
Proposition 2.1(b) (the printed middle term `µ²(d+6)³/(16(d+4))` lacks the factor `L`):
`C(µ) = µ²L(d+3)³/(16(d+4)) + µ²L(d+6)³/(16(d+4)) + µ²L(d+6)³/(16(d+4)²)`. -/
noncomputable def Cmu (L mu : ℝ) (d : ℕ) : ℝ :=
  mu ^ 2 * L * ((d : ℝ) + 3) ^ 3 / (16 * ((d : ℝ) + 4)) +
    mu ^ 2 * L * ((d : ℝ) + 6) ^ 3 / (16 * ((d : ℝ) + 4)) +
    mu ^ 2 * L * ((d : ℝ) + 6) ^ 3 / (16 * ((d : ℝ) + 4) ^ 2)

end ZORiem.RGD
