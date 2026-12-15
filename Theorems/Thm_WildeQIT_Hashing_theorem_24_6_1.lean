import Definitions.Def_QAlgorithms_Defs_QECC

/-!
Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, Theorem 24.6.1, p. 674.
-/

namespace WildeQIT.Hashing

open QAlgorithms

/-- **Theorem 24.6.1 (error-correcting conditions for stabilizer codes)** (Wilde, *From Classical
to Quantum Shannon Theory*, arXiv:1106.1445v8, p. 674, (24.103)). Let `S` be an abelian subgroup
of the Pauli group `Gₙ` and `E ⊆ Gₙ` a set of errors. If every pair `E₁, E₂ ∈ E` satisfies
`E₁†E₂ ∉ N(S) \ S`, then the stabilizer code of `S` corrects `E`: one recovery channel `R` maps
`E|ψ⟩⟨ψ|E†` back to `|ψ⟩⟨ψ|` for every `E ∈ E` and every normalized codeword `|ψ⟩`.

**Formalization Note.** Operators live in Mathlib's unitary group `U(2ⁿ)` on `Qubits n`;
`Gₙ` is the published `pauliGroup n`, the codespace (24.96) the published `stabilizedSpace S`,
and `N(S) = {U ∈ U(2ⁿ) : USU† = S}` (24.97) is Mathlib's `Subgroup.normalizer` taken in
`U(2ⁿ)`. "Correct" is the published `Corrects` (one channel `R` in Kraus form, the same for all
errors; for a unitary error the weight `‖Eψ‖²` is `1`). The set removed from `N(S)` is `S` up to
the phases `±1, ±i` (published `phaseMultiples S`), because the theory works in `Gₙ/{±1, ±i}`
(p. 673); this weakens the hypothesis, and the book's literal condition implies it. -/
theorem theorem_24_6_1 {n : ℕ} (S : Subgroup (Matrix.unitaryGroup (Qubits n) ℂ))
    (hSP : S ≤ pauliGroup n) (hSab : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a)
    (E : Set (Matrix.unitaryGroup (Qubits n) ℂ)) (hE : E ⊆ (pauliGroup n : Set _))
    (hcond : ∀ E₁ ∈ E, ∀ E₂ ∈ E,
      star E₁ * E₂ ∉ (Subgroup.normalizer (S : Set (Matrix.unitaryGroup (Qubits n) ℂ)) : Set _)
        \ phaseMultiples S) :
    Corrects (stabilizedSpace S) (Subtype.val '' E) := by sorry

end WildeQIT.Hashing

