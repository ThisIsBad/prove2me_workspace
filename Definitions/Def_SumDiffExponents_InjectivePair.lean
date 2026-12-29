import Mathlib
open MeasureTheory

namespace SumDiffExponents

/-- A pair `(X, Y)` of random variables in an abelian group is injective if `(x, y) ↦ x − y` is injective on the
support of `(X, Y)` (Tomar, *Certified upper bounds for two sum-difference exponents*, hexagon:2611.00469v1, Section 3.1, p. 5).

**Formalization Note.** The support is the set of `(x, y)` with `P(X = x, Y = y) ≠ 0`. The variables need not be
independent. -/
def IsInjectivePair {Ω G : Type*} [MeasurableSpace Ω] [AddCommGroup G] (μ : Measure Ω) (X Y : Ω → G) : Prop :=
  Set.InjOn (fun z : G × G => z.1 - z.2) {z | μ ((fun ω => (X ω, Y ω)) ⁻¹' {z}) ≠ 0}

end SumDiffExponents
