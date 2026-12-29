import Mathlib
import Definitions.Def_WassersteinDRO_StrongDuality_couplings

open MeasureTheory

namespace WassersteinDRO.StrongDuality

/-- **The type-`p` Wasserstein distance `W_p(Q, Q')`.**
Kuhn, Mohajerin Esfahani, Nguyen, Shafieezadeh-Abadeh, *Wasserstein Distributionally Robust Optimization: Theory and Applications in Machine Learning*, arXiv:1908.08729v2, Definition 1, eq. (5), p. 3: "For any p ∈ [1, ∞), the type-p Wasserstein distance between two
probability distributions Q and Q′ on R^m is defined as
W_p(Q, Q′) = ( inf_{π∈Π(Q,Q′)} ∫_{R^m×R^m} ‖ξ − ξ′‖^p π(dξ, dξ′) )^{1/p}, where ‖·‖ is a norm on
R^m".

`wasserstein p Q Q'` is `(⨅_{π ∈ Π(Q, Q')} ∫⁻ ‖ξ − ξ'‖^p dπ)^{1/p}`, with values in `[0, ∞]`.

**Formalization Note.** The value `+∞` is a genuine value: the paper notes (p. 3) that `W_p` is
finite whenever both distributions have finite `p`-th moments, and it may be infinite otherwise.
The norm is the space's own norm, an arbitrary norm on `ℝ^m` as in the paper. The cost is
integrated as a nonnegative extended real (`lintegral`), so no integrability condition enters.
The statements use `1 ≤ p`; for probability measures the coupling set is nonempty, so the
infimum is not the empty-set value `⊤`. -/
noncomputable def wasserstein {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (p : ℝ)
    (Q Q' : Measure E) : ENNReal :=
  (⨅ π ∈ couplings Q Q', ∫⁻ x, ENNReal.ofReal (‖x.1 - x.2‖ ^ p) ∂π) ^ (1 / p)

end WassersteinDRO.StrongDuality
