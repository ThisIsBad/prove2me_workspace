import Mathlib.Analysis.Complex.Basic
import Definitions.Def_WildeQIT_IsDensityOperator
import Definitions.Def_WildeQIT_FinDist
import Definitions.Def_WildeQIT_Packing_expectedState
import Definitions.Def_WildeQIT_Packing_IsPOVM
import Definitions.Def_WildeQIT_Packing_codeProb
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, §16.3, Lemma 16.3.1
(Packing Lemma), eqs. (16.11)–(16.15), pp. 488–489.
-/

open Matrix
open scoped ComplexOrder

namespace WildeQIT.Packing

/-- **Lemma 16.3.1 (Packing Lemma)** (Wilde, arXiv:1106.1445v8, pp. 488–489). Let
`{p_X(x), σ_x}_{x ∈ 𝒳}` be an ensemble of density operators on `H` with expected density operator
`σ = ∑_x p_X(x) σ_x` (Definition 16.2.1). Let `Π` and `{Π_x}_{x ∈ 𝒳}` be projectors on `H` with
`Tr{Π σ_x} ≥ 1 − ε` (16.11), `Tr{Π_x σ_x} ≥ 1 − ε` (16.12), `Tr{Π_x} ≤ d` (16.13) and
`Π σ Π ≤ (1/D) Π` (16.14), where `ε ∈ (0, 1)`, `D > 0` and `d ∈ (0, D)`. Let `ℳ` be a finite message
set and let the codewords `C_m`, `m ∈ ℳ`, be drawn independently according to `p_X`. Then there is,
for every code, a POVM `{Λ_m}_{m ∈ ℳ}` such that
`E_C{(1/|ℳ|) ∑_{m ∈ ℳ} Tr{Λ_m σ_{C_m}}} ≥ 1 − 2(ε + 2√ε) − 4 |ℳ| d / D` (16.15).

**Formalization Note.** Finite-dimensional Hilbert space (basis indexed by `n`), finite alphabet
`X` and finite, nonempty message set `ι` (the book divides by `|ℳ|`). `P` stands for the book's `Π`
and `Px x` for `Π_x` (`Π` is reserved Lean syntax); a projector is a Hermitian idempotent
(`IsStarProjection`). The operator inequality (16.14) is positive semi-definiteness of
`(1/D) Π − Π σ Π`. The POVM may depend on the code: `Λ c` is a POVM for every code `c : ι → X`,
and the expectation over the random code is the finite sum weighted by
`codeProb p c = ∏_m p_X(c_m)` (16.17). Traces are real parts of complex traces. -/
theorem lemma_16_3_1 {X n ι : Type} [Fintype X] [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] [Nonempty ι] (p : FinDist X) (σ : X → Matrix n n ℂ) (hσ : ∀ x, IsDensityOperator (σ x)) (P : Matrix n n ℂ) (Px : X → Matrix n n ℂ) (hP : IsStarProjection P) (hPx : ∀ x, IsStarProjection (Px x)) (ε D d : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hD : 0 < D) (hd0 : 0 < d) (hdD : d < D) (h11 : ∀ x, 1 - ε ≤ (P * σ x).trace.re) (h12 : ∀ x, 1 - ε ≤ (Px x * σ x).trace.re) (h13 : ∀ x, (Px x).trace.re ≤ d) (h14 : (((1 / D : ℝ) : ℂ) • P - P * expectedState p σ * P).PosSemidef) : ∃ Λ : (ι → X) → ι → Matrix n n ℂ, (∀ c, IsPOVM (Λ c)) ∧ 1 - 2 * (ε + 2 * Real.sqrt ε) - 4 * (Fintype.card ι : ℝ) * d / D ≤ ∑ c : ι → X, codeProb p c * ((Fintype.card ι : ℝ)⁻¹ * ∑ m, (Λ c m * σ (c m)).trace.re) := by sorry

end WildeQIT.Packing

