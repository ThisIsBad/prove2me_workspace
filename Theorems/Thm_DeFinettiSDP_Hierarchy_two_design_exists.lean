import Mathlib
import Definitions.Def_DeFinettiSDP_Hierarchy_Distortion
open Matrix
open scoped Kronecker ComplexOrder

namespace DeFinettiSDP.Hierarchy

/-- **Existence of state two-designs** (arXiv:1810.12197v3, App. D, p. 29, the sentence after
Lemma D.1). In every dimension `d ≥ 1` there is a finite family of `t ≥ 1` rank-one projectors
`P_z` with `(1/t) ∑_z P_z ⊗ P_z = 2 P^sym / (d (d+1))` (equal weights). -/
theorem two_design_exists :
    ∀ d : ℕ, 1 ≤ d → ∃ (t : ℕ) (P : Fin t → Matrix (Fin d) (Fin d) ℂ),
      0 < t ∧ IsStateTwoDesign P := by sorry

end DeFinettiSDP.Hierarchy

