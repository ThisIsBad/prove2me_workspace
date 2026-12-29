import Mathlib
import Definitions.Def_WassChanceCvx_safeSet

namespace WassChanceCvx

/-- **Distance to the unsafe set, `d(ζ, 𝒮ᶜ(x))`.**
Shen, Jiang, arXiv:2111.02486v2, p.6: "`d(ζ, 𝒮ᶜ(x))` represents the distance from `ζ` to the
"unsafe" set `𝒮ᶜ(x)` [CKW18], `d(ζ, 𝒮ᶜ(x)) := inf_{ξ∈Ξ}{‖ζ − ξ‖ : A(x)ξ ≰ b(x)}`, and `Ξ` is the
support of `ξ`."

`unsafeDist a β ζ = inf{‖ζ − ξ‖ : ξ ∈ E, ξ ∉ safeSet a β}` in `[0, ∞]`.

**Formalization Note.** The infimum ranges over all of `E` (`Ξ = ℝ^q`). It is
`Metric.infEDist`, valued in `[0, ∞]`, so the distance to an empty unsafe set is `+∞` (and not
the junk `0` of `Metric.infDist`). -/
noncomputable def unsafeDist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (a : Fin k → StrongDual ℝ E) (β : Fin k → ℝ) (ζ : E) : ENNReal :=
  Metric.infEDist ζ (safeSet a β)ᶜ

end WassChanceCvx
