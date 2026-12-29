import Mathlib
import Definitions.Def_ChvatalSankoff_Constant
import Definitions.Def_ChvatalSankoff_Certificate

set_option autoImplicit false

namespace ChvatalSankoff

/-- **Logarithm-free form of Theorem 4.1 with Lemma 4.2** (Tomar, Certified upper bounds for the Chvátal–Sankoff constant, hexagon:2611.00467v1, Section 6, p. 9). If `h ≥ 2`,
`0 < z < 1/2`, `λ > 0`, `θ > 0`, `S` is a set of states that contains `q_0` and is closed under
`δ_red`, `v > 0` on `S`, inequality (4.1) with `δ_red` in place of `δ` holds at every `q ∈ S`, and
`λ^θ < (2z)²`, then `γ₂ ≤ θ`.

**Formalization Note.** As in the paper, `S` is not assumed to consist of reduced states. `λ^θ` is
the real power. -/
theorem logfree_criterion (h : ℕ) (hh : 2 ≤ h) (z lam θ : ℝ) (hz0 : 0 < z) (hz1 : z < 1 / 2)
    (hlam : 0 < lam) (hθ : 0 < θ) (S : Set (State h)) (v : State h → ℝ)
    (hS : IsCertificate deltaRed z lam S v) (hpow : lam ^ θ < (2 * z) ^ 2) :
    gamma2 ≤ θ := by sorry

end ChvatalSankoff

