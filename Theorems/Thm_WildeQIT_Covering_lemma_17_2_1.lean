import Definitions.Def_WildeQIT_IsDensityOperator
import Definitions.Def_WildeQIT_FinDist
import Definitions.Def_WildeQIT_iid
import Definitions.Def_WildeQIT_Covering_obfuscationError
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Matrix
open scoped ComplexOrder
open Classical

namespace WildeQIT.Covering

/-- **Lemma 17.2.1 (Covering Lemma)** (Wilde, *From Classical to Quantum Shannon Theory*,
arXiv:1106.1445v8, eq. (17.15), p. 507). Let `{p_X(x), σ_x}_{x ∈ 𝒳}` be an ensemble of states
on `H`. Let `Π` (total subspace projector) and `Π_x`, `x ∈ 𝒳` (codeword subspace projectors) be
projectors onto subspaces of `H` with, for every `x`,
`Tr{σ_x Π} ≥ 1 − ε` (17.11), `Tr{σ_x Π_x} ≥ 1 − ε` (17.12), `Tr{Π} ≤ D` (17.13),
`Π_x σ_x Π_x ≤ (1/d) Π_x` (17.14), where `ε ∈ (0, 1)`, `D > 0`, `d ∈ (0, D)`. Let a random
covering code `C = {C_m}_{m ∈ M}` consist of `|M|` codewords chosen independently according to
`p_X`, with fake ensemble `{1/|M|, σ_{C_m}}`. Then
`Pr_C{oe(C) ≤ ε + 4√ε + 24 ε^{1/4}} ≥ 1 − 2D exp(−(ε³/4) |M| d / D)`.

**Formalization Note.** Finite dimensions and a finite alphabet, as throughout the book: `H = ℂⁿ`
for a finite index type `n`, `𝒳` a finite type, `p_X` the published `WildeQIT.FinDist`. Projectors
are `IsStarProjection` (`P² = P = P†`). Traces `Tr{σ_x Π}`, `Tr{Π}`, real here, are real parts of
complex traces; `≤` between operators is the Loewner order (`PosSemidef` difference). The message
set `M` is `Fin K` with `K = |M|`; a code is a map `c : Fin K → 𝒳`, and its probability under
i.i.d. choice is the published product distribution `p.iid K`; `Pr_C{·}` is `probOf` of the set of
good codes. `oe(C)` is `obfuscationError p σ c = ‖σ(C) − σ‖₁` with the unhalved trace norm.
`ε^{1/4}` is `ε ^ (1/4 : ℝ)`. The page's closing words "when ε is small and |M| ≫ ε³d/D" are
commentary on when the bound is useful; no such hypothesis is added. At `K = 0` the right side is
`1 − 2D < 0` (the hypotheses force `D ≥ Tr Π ≥ 1`), so that case is trivially true. -/
theorem lemma_17_2_1 {𝒳 n : Type} [Fintype 𝒳] [Fintype n] [DecidableEq n]
    (p : FinDist 𝒳) (σ : 𝒳 → Matrix n n ℂ) (hσ : ∀ x, IsDensityOperator (σ x))
    (P : Matrix n n ℂ) (Px : 𝒳 → Matrix n n ℂ)
    (hP : IsStarProjection P) (hPx : ∀ x, IsStarProjection (Px x))
    (ε D d : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hD : 0 < D) (hd0 : 0 < d) (hdD : d < D)
    (h11 : ∀ x, 1 - ε ≤ (σ x * P).trace.re)
    (h12 : ∀ x, 1 - ε ≤ (σ x * Px x).trace.re)
    (h13 : P.trace.re ≤ D)
    (h14 : ∀ x, (((1 / d : ℝ) : ℂ) • Px x - Px x * σ x * Px x).PosSemidef)
    (K : ℕ) :
    1 - 2 * D * Real.exp (-(ε ^ 3 / 4) * (K * d / D)) ≤
      (p.iid K).probOf (Finset.univ.filter fun c : Fin K → 𝒳 =>
        obfuscationError p σ c ≤ ε + 4 * Real.sqrt ε + 24 * ε ^ ((1 : ℝ) / 4)) := by sorry

end WildeQIT.Covering

