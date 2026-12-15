import Mathlib
open MeasureTheory

namespace StochAutoreg

/-- **Lemma 6.2** (sign testing). Let `D ≥ 1`, and let `ω^{(j)}` be `ω ∈ {-1,1}^D` with its `j`th sign flipped. If the law `P_ω` of
the training sample satisfies `KL(P_ω‖P_{ω^{(j)}}) ≤ 1/50` for every `ω` and `j`, then any estimator `ω̂ ∈ {-1,1}^D` makes at least
`D/16` coordinate errors with probability greater than `1/3` for some `ω`. Doron-Arad–Mehalel–Mossel, *Stochastic Autoregressive Learning*, arXiv:2608.07224, Lemma 6.2, p.12.

**Formalization Note.** The sample lies in any measurable space, and the estimator may use independent randomness from any
probability space `(Ω, ν)`, as the proof's "the learner's independent random bits". "At least `D/16`" is the real comparison
`D ≤ 16 · #errors`. The KL is Mathlib's `InformationTheory.klDiv`. -/
theorem lemma_6_2 {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] (D : ℕ) (hD : 1 ≤ D)
    (Pw : (Fin D → ℤˣ) → Measure S) [∀ ω, IsProbabilityMeasure (Pw ω)]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (hKL : ∀ (ω : Fin D → ℤˣ) (j : Fin D),
      InformationTheory.klDiv (Pw ω) (Pw (Function.update ω j (-ω j))) ≤ ENNReal.ofReal (1 / 50))
    (est : S × Ω → Fin D → ℤˣ) (hest : ∀ ω', MeasurableSet (est ⁻¹' {ω'})) :
    ∃ ω : Fin D → ℤˣ,
      ENNReal.ofReal (1 / 3) < ((Pw ω).prod ν)
        {w | (D : ℝ) ≤ 16 * (((Finset.univ.filter fun j => est w j ≠ ω j).card : ℕ) : ℝ)} := by sorry

end StochAutoreg

