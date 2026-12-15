import Mathlib
open MeasureTheory InformationTheory
open scoped ENNReal

namespace ThompsonTutorial.InfoRatio

/-- **Mutual information `I(U; V)` of two random elements.**
Russo, Van Roy, Kazerouni, Osband, Wen, *A Tutorial on Thompson Sampling*, Found. Trends Mach.
Learn. 11(1) (2018), §8.1.2, p. 75 (PDF p. 78), the quantity `I(·;·)` used in (8.7) and on p. 76
(PDF p. 79); the tutorial uses the standard information-theoretic notion without restating it.

`mutualInfo P U V` is the Kullback–Leibler divergence of the joint law of `(U, V)` under `P` from
the product of the marginal laws:
`I(U; V) = D(P_{(U,V)} ‖ P_U ⊗ P_V)`.

**Formalization Note.** The value is in `ℝ≥0∞` and in nats (natural logarithm, Mathlib's
`InformationTheory.klDiv`); it is `⊤` when the joint law is not absolutely continuous with respect
to the product of the marginals or the log-likelihood ratio is not integrable. It is meant for a
probability measure `P` and measurable `U`, `V` (for a non-measurable map, `Measure.map` is `0`);
every theorem using it carries those hypotheses. -/
noncomputable def mutualInfo {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace B] (P : Measure Ω) (U : Ω → A) (V : Ω → B) : ℝ≥0∞ :=
  klDiv (P.map (fun ω => (U ω, V ω))) ((P.map U).prod (P.map V))

end ThompsonTutorial.InfoRatio
