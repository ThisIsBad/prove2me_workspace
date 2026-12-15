import Mathlib.Analysis.Complex.Basic
import Definitions.Def_WildeQIT_IsDensityOperator
import Definitions.Def_WildeQIT_FinDist
import Definitions.Def_WildeQIT_Packing_expectedState
import Definitions.Def_WildeQIT_Packing_codeProb
import Definitions.Def_WildeQIT_Packing_seqDecodeSuccess
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, §16.6 (Sequential
Decoding), eq. (16.109), p. 502, under the premises of Lemma 16.3.1 (p. 498).
-/

open Matrix
open scoped ComplexOrder

namespace WildeQIT.Packing

/-- **Sequential decoding bound, eq. (16.109)** (Wilde, arXiv:1106.1445v8, §16.6, pp. 498–502).
Under all the premises of the packing lemma (Lemma 16.3.1: (16.11)–(16.14) with `ε ∈ (0, 1)`,
`D > 0`, `d ∈ (0, D)`) and with the codewords `C_1, …, C_{|ℳ|}` drawn independently according to
`p_X`, the sequential decoder (16.82) satisfies
`1 − E_C{(1/|ℳ|) ∑_m Tr{Π_{C_m} Π̂_{C_{m−1}} ⋯ Π̂_{C_1} Π σ_{C_m} Π Π̂_{C_1} ⋯ Π̂_{C_{m−1}} Π_{C_m}}}
≤ 2 √(ε + 2√ε + |ℳ| d / D) + ε`.

**Formalization Note.** Messages are `Fin M` with `0 < M` (the decoder tests the messages in
order); the success probability is `WildeQIT.Packing.seqDecodeSuccess`. Other conventions as in
`WildeQIT.Packing.lemma_16_3_1`. -/
theorem eq_16_109 {X n : Type} [Fintype X] [Fintype n] [DecidableEq n] {M : ℕ} (hM : 0 < M) (p : FinDist X) (σ : X → Matrix n n ℂ) (hσ : ∀ x, IsDensityOperator (σ x)) (P : Matrix n n ℂ) (Px : X → Matrix n n ℂ) (hP : IsStarProjection P) (hPx : ∀ x, IsStarProjection (Px x)) (ε D d : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hD : 0 < D) (hd0 : 0 < d) (hdD : d < D) (h11 : ∀ x, 1 - ε ≤ (P * σ x).trace.re) (h12 : ∀ x, 1 - ε ≤ (Px x * σ x).trace.re) (h13 : ∀ x, (Px x).trace.re ≤ d) (h14 : (((1 / D : ℝ) : ℂ) • P - P * expectedState p σ * P).PosSemidef) : 1 - ∑ c : Fin M → X, codeProb p c * ((M : ℝ)⁻¹ * ∑ m, seqDecodeSuccess P Px c m (σ (c m))) ≤ 2 * Real.sqrt (ε + 2 * Real.sqrt ε + (M : ℝ) * d / D) + ε := by sorry

end WildeQIT.Packing

