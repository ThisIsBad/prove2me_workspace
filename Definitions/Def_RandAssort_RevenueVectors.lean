import Mathlib
import Definitions.Def_RandAssort_Model

namespace RandAssort

variable {n : ℕ} {E : Type*}

/-- The set of expected revenue vectors
`ℛ = {R ∈ ℝ^{|𝒮|} : [R_S = R(S, u) ∀ S ∈ 𝒮] for some u ∈ 𝒰}`, proof of Theorem 1, e-companion
p.ec8 of Z. Wang, H. Peura, W. Wiesemann, *Randomized Assortment Optimization*, Operations
Research (2024), doi:10.1287/opre.2022.0129: for each realization `u ∈ 𝒰`, the vector of expected
revenues of all admissible assortments.

**Formalization Note** `ℝ^{|𝒮|}` is the space of functions on the members of `𝒮`, and `ℛ` is the
range of `u ↦ (R(S, u))_{S ∈ 𝒮}` over `u ∈ 𝒰`. This set is used only in the steps of the proof of
Theorem 1; the values `R⋆_det(𝒰)` and `R⋆_rand(𝒰)` are not defined through it. -/
def Instance.revSet (I : Instance n E) : Set (I.S → ℝ) :=
  Set.range fun u : I.U => fun S : I.S => I.R S u

end RandAssort
