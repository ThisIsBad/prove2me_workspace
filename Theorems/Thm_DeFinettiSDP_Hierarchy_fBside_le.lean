import Mathlib
import Definitions.Def_DeFinettiSDP_Hierarchy_Distortion
open Matrix

namespace DeFinettiSDP.Hierarchy

/-- **f(B|·) ≤ d_B²(d_B + 1)** (arXiv:1810.12197v3, §2.4, p. 6, last display): the minimal
distortion with side information (10) of a positive-dimensional system is at most
`d_B² (d_B + 1)`. -/
theorem fBside_le : ∀ dB : ℕ, 1 ≤ dB →
    fBside dB ≤ (dB : ENNReal) ^ 2 * ((dB : ENNReal) + 1) := by sorry

end DeFinettiSDP.Hierarchy

