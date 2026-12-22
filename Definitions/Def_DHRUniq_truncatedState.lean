import Mathlib

namespace DHRUniq

/-- **The truncation `|φ_n⟩ = p^{-1/2} ∑_{i ∈ TYP} √p_i |e_i⟩ ⊗ |f_i⟩`** of a Schmidt decomposition
to an index set `TYP`, with `p = ∑_{i ∈ TYP} p_i` (Donald, Horodecki, Rudolph, *The uniqueness theorem for entanglement measures*, arXiv:quant-ph/0105017v2, §8, p. 18, the display after (34-c)).

**Formalization Note** When `p = 0`, `(Real.sqrt 0)⁻¹ = 0` and the vector is `0`; the mission uses
it only with `p ≥ 1 - ε > 0`. -/
noncomputable def truncatedState {ι a b : Type} (TYP : Finset ι) (p : ι → ℝ) (e : ι → a → ℂ)
    (f : ι → b → ℂ) : a × b → ℂ :=
  fun z => ((Real.sqrt (∑ i ∈ TYP, p i))⁻¹ : ℝ) *
    ∑ i ∈ TYP, (Real.sqrt (p i) : ℂ) * e i z.1 * f i z.2

end DHRUniq
