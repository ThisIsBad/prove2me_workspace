import Mathlib
import Definitions.Def_AdvFTQC_AlphabetReduction_Concatenation

open scoped BigOperators Matrix

namespace AdvFTQC.AlphabetReduction

/-- **Lemma 7.14** (well known; arXiv:2608.16857v2, p. 98; corrected: distance `≥ dd'`). Let `q` be a
prime power, `κ ∈ ℕ`, `q' = q^κ` (`F = F_q ⊆ F' = F_{q'}`), `ϕ_{q,q'} : F_q^K ≅ F_{q'}` with `|K| = κ`.
Let `C` be a `[[n, κ, d]]_q` CSS non-subsystem code with CSS encoding map `Enc : F_q^K → C_Z/C_X^⊥`
and `C'` an `[[n', k', d']]_{q'}` CSS non-subsystem code with CSS encoding map `Enc'`. Then the
concatenated code `C̃` of Definition 7.13 has distance `≥ d d'` (distances in `ℕ∞`, `∞` for a code
without nontrivial logical operators). The source prints "has distance `dd'`"; equality fails in
general (the 9-qudit Shor code is the concatenation of two repetition codes of distance `1`; see
`DISPROOF.md`), and its proof sketch and every use (Lemma 7.15, Corollary 7.18) give and need `≥`. -/
theorem lemma_7_14 {F F' : Type} [Field F] [Fintype F] [DecidableEq F] [Field F'] [Fintype F']
    [DecidableEq F'] [Algebra F F'] {V K V' K' : Type} [Fintype V] [DecidableEq V] [Fintype K]
    [DecidableEq K] [Fintype V'] [DecidableEq V'] [Fintype K'] [DecidableEq K']
    (κ : ℕ) (hF' : Fintype.card F' = Fintype.card F ^ κ) (hK : Fintype.card K = κ)
    (φ : (K → F) ≃ₗ[F] F')
    (C : EncodedCode F V K Empty) (hC : C.toCSSCode.IsNonSubsystem) (hCenc : C.IsCSSEncoding)
    (C' : EncodedCode F' V' K' Empty) (hC' : C'.toCSSCode.IsNonSubsystem)
    (hC'enc : C'.IsCSSEncoding) :
    C.dist * C'.dist ≤ (concatCode C C' φ).dist := by sorry

end AdvFTQC.AlphabetReduction

