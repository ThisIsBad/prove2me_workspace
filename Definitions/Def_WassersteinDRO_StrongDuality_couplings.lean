import Mathlib

open MeasureTheory

namespace WassersteinDRO.StrongDuality

/-- **The set `Π(Q, Q')` of couplings.**
Kuhn, Mohajerin Esfahani, Nguyen, Shafieezadeh-Abadeh, *Wasserstein Distributionally Robust Optimization: Theory and Applications in Machine Learning*, arXiv:1908.08729v2, Definition 1, p. 3: "Π(Q, Q′) denotes the set of all joint probability distributions of
ξ ∈ R^m and ξ′ ∈ R^m with marginals Q and Q′, respectively."

`couplings Q Q'` is the set of probability measures `π` on `E × E` whose first marginal is `Q` and
whose second marginal is `Q'`.

**Formalization Note.** The marginals are the push-forwards under the (measurable) projections
`Prod.fst` and `Prod.snd`. The set is nonempty whenever `Q` and `Q'` are probability measures
(the product measure belongs to it). -/
def couplings {E : Type*} [MeasurableSpace E] (Q Q' : Measure E) : Set (Measure (E × E)) :=
  {π | IsProbabilityMeasure π ∧ π.map Prod.fst = Q ∧ π.map Prod.snd = Q'}

end WassersteinDRO.StrongDuality
