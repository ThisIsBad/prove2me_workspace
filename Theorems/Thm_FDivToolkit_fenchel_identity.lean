import Definitions.Def_FDivToolkit_IsRefModel
import Definitions.Def_FDivToolkit_Cond5
import Definitions.Def_FDivToolkit_gwc
import Definitions.Def_FDivToolkit_Fstar

namespace FDivToolkit

/-- The identity closing the proof of Proposition 1, Kruse, Schneider & Schweizer, SSRN 3680475
(Aug 25, 2020), p.32: under (5), for every `(α₁, α₂) ∈ ℝ × (0, ∞)` for which `g^wc` integrates to `1`,
`α₁ + α₂ ∫_𝓢 x g^wc(x) dx − K(α₁, α₂) = D_F(η^wc|ν)`.

**Formalization Note.** The paper writes `κ` for the left-hand side, by (28); that first equality is
the multiplier condition taken from Breuer and Csiszár (2016) and is not part of this statement. The
left-hand side is nonnegative, so `ENNReal.ofReal` loses nothing. Integrability of `x g^wc(x)` and of
the integrand of `K` follows from (5) and is not assumed. -/
theorem fenchel_identity {H f : ℝ → ℝ} (hH : IsAdmissibleH H) (hf : IsRefModel f) (h5 : Cond5 H f)
    (α : ℝ × ℝ) (hα : 0 < α.2) (h1 : ∫ x, gwc H f α x = 1) :
    fDiv (Fbar H) f (gwc H f α) =
      ENNReal.ofReal (α.1 + α.2 * (∫ x, x * gwc H f α x) - K H f α) := by sorry

end FDivToolkit

