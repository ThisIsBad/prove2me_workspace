import Mathlib
import Definitions.Def_WassersteinDRO_StrongDuality_wasserstein

open MeasureTheory

namespace WassersteinDRO.StrongDuality

/-- **The Wasserstein ambiguity set `B_{ε,p}(P)`.**
Kuhn, Mohajerin Esfahani, Nguyen, Shafieezadeh-Abadeh, *Wasserstein Distributionally Robust Optimization: Theory and Applications in Machine Learning*, arXiv:1908.08729v2, §1, p. 6: "we let Ξ ⊆ R^m be a closed set that is known to contain the support of P. …
Moreover, we denote by P(Ξ) the family of all probability distributions supported on Ξ, and we
define the ambiguity set B_{ε,p}(P̂N) = {Q ∈ P(Ξ) : W_p(Q, P̂N) ≤ ε} as the ball of radius ε ≥ 0 in
P(Ξ) centered at the nominal distribution P̂N with respect to the type-p Wasserstein distance."

`ambiguityBall ε p P Ξ` is the set of Borel probability measures `Q` on `E` with `Q(E ∖ Ξ) = 0`
and `W_p(Q, P) ≤ ε`.

**Formalization Note.** "Supported on Ξ" is read as `Q(Ξᶜ) = 0`; for `Ξ = ℝ^m` this is no
condition. The centre `P` is any measure (the paper's nominal distribution `P̂_N`); the radius is
compared in `[0, ∞]` through `ENNReal.ofReal ε`. Closedness of `Ξ` and `ε ≥ 0` are hypotheses of
the statements that use the ball, not part of the definition. -/
def ambiguityBall {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (ε p : ℝ)
    (P : Measure E) (Ξ : Set E) : Set (Measure E) :=
  {Q | IsProbabilityMeasure Q ∧ Q Ξᶜ = 0 ∧ wasserstein p Q P ≤ ENNReal.ofReal ε}

end WassersteinDRO.StrongDuality
