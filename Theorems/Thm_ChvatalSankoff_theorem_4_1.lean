import Mathlib
import Definitions.Def_ChvatalSankoff_Constant
import Definitions.Def_ChvatalSankoff_Certificate

set_option autoImplicit false

namespace ChvatalSankoff

/-- **Theorem 4.1 (Dančík–Paterson)** (Tomar, Certified upper bounds for the Chvátal–Sankoff constant, hexagon:2611.00467v1, p. 6). Let `h ≥ 2`, `0 < z < 1/2`, and let `S` be a set of
states of `M_h` that contains `q_0` and is closed under the transitions of `M_h`. If
`v : S → (0, ∞)` and `0 < λ < 1` satisfy
`∑_{p accepted at q} w_z(p) v(δ(q, p)) ≤ λ v(q)` for all `q ∈ S` (4.1), then
`γ₂ ≤ 2 ln(2z) / ln λ`.

**Formalization Note.** `IsCertificate delta z lam S v` collects: `q_0 ∈ S`, closure of `S`, `v > 0`
on `S`, and (4.1) on `S`. `v` is a function on all states of which only the values on `S` matter. -/
theorem theorem_4_1 (h : ℕ) (hh : 2 ≤ h) (z lam : ℝ) (hz0 : 0 < z) (hz1 : z < 1 / 2)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (S : Set (State h)) (v : State h → ℝ)
    (hS : IsCertificate delta z lam S v) :
    gamma2 ≤ 2 * Real.log (2 * z) / Real.log lam := by sorry

end ChvatalSankoff

