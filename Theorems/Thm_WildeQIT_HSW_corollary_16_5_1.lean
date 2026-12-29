import Mathlib
import Definitions.Def_WildeQIT_FinDist
import Definitions.Def_WildeQIT_IsDensityOperator
import Definitions.Def_WildeQIT_QMemory_IsPOVM
import Definitions.Def_WildeQIT_HSW_IsProjector

open scoped ComplexOrder

namespace WildeQIT.HSW

/-- Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, Corollary 16.5.1,
p. 496 (derandomized packing lemma), for the ensemble of Definition 16.2.1, p. 487
(`{p_X(x), σ_x}_{x∈𝒳}`, `σ_x ∈ D(H)`, expected density operator `σ ≡ Σ_x p_X(x) σ_x` (16.2)):
"Suppose that a code subspace projector Π and codeword subspace projectors {Π_x}_{x∈𝒳} exist,
they project onto subspaces of H, and these projectors and the ensemble have the following
properties: Tr{Πσ_x} ≥ 1 − ε, (16.70) Tr{Π_xσ_x} ≥ 1 − ε, (16.71) Tr{Π_x} ≤ d, (16.72)
ΠσΠ ≤ (1/D)Π, (16.73) where ε ∈ (0, 1) and d ∈ (0, D). Suppose that M is a set of size |M| with
elements m. Then there exists a code C₀ = {c_m}_{m∈M} with codewords c_m depending on the message
m and taking values in 𝒳, and there exists a corresponding POVM {Λ_m}_{m∈M} that reliably
distinguishes the states {σ_{c_m}}_{m∈M} in the sense that the probability of detecting the
correct state is high: ∀m ∈ M Tr{Λ_mσ_{c_m}} ≥ 1 − 4(ε + 2√ε) − 16|M| d/D, (16.74)".

**Formalization Note.** `H` is a finite index type, `𝒳` a finite type `X`, `p_X` a published
`WildeQIT.FinDist X`. Conditions (16.70)–(16.72) hold for every `x ∈ 𝒳`. Projectors are
`WildeQIT.HSW.IsProjector`; the operator inequality (16.73) is positive semidefiniteness of
`(1/D)Π − ΠσΠ`. The message set `M` is a nonempty finite type (on an empty set there is no
POVM, since an empty sum is not `I`). Traces are real here; real parts are taken. The book's
closing phrase "if ε is small and |M| ≪ D/d" is commentary on when the bound is useful, not a
hypothesis. -/
theorem corollary_16_5_1 {H X : Type} [Fintype H] [DecidableEq H] [Fintype X]
    (p : WildeQIT.FinDist X) (σ : X → Matrix H H ℂ) (hσ : ∀ x, WildeQIT.IsDensityOperator (σ x))
    (P : Matrix H H ℂ) (Px : X → Matrix H H ℂ) (hP : IsProjector P)
    (hPx : ∀ x, IsProjector (Px x))
    (ε d D : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hd : 0 < d) (hdD : d < D)
    (h70 : ∀ x, 1 - ε ≤ (Matrix.trace (P * σ x)).re)
    (h71 : ∀ x, 1 - ε ≤ (Matrix.trace (Px x * σ x)).re)
    (h72 : ∀ x, (Matrix.trace (Px x)).re ≤ d)
    (h73 : (((1 / D : ℝ) : ℂ) • P - P * (∑ x, ((p.prob x : ℝ) : ℂ) • σ x) * P).PosSemidef)
    (M : Type) [Fintype M] [Nonempty M] :
    ∃ (c : M → X) (Λ : M → Matrix H H ℂ), WildeQIT.QMemory.IsPOVM Λ ∧
      ∀ m, 1 - 4 * (ε + 2 * Real.sqrt ε) - 16 * (Fintype.card M : ℝ) * d / D ≤
        (Matrix.trace (Λ m * σ (c m))).re := by sorry

end WildeQIT.HSW

