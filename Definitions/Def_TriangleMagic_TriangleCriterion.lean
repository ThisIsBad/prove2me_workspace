import Mathlib
import Definitions.Def_TriangleMagic_Basic

set_option autoImplicit false

/-!
# Nearest-neighbour stabilizer triples, the Triangle Criterion and the witnesses `W_U`

arXiv:2512.16777v2, Theorem 1 and Eq. (1), p. 2; Eq. (3), p. 3; Lemma 3 and Eq. (B1), p. 10.
-/

namespace TriangleMagic

open QThermalClassical QThermalClassical.Supplement

/-- Three nearest-neighbour stabilizer pure states (Theorem 1, p. 2): pure stabilizer states
`ψ₁, ψ₂, ψ₃` with `Tr(ψᵢψⱼ) = 1/2` for all `i ≠ j` (`ψ = |ψ⟩⟨ψ|`). -/
def IsNNTriple {n : ℕ} (ψ₁ ψ₂ ψ₃ : Ket n) : Prop :=
  IsStabilizerState ψ₁ ∧ IsStabilizerState ψ₂ ∧ IsStabilizerState ψ₃ ∧
    ovl (proj ψ₁) (proj ψ₂) = 1 / 2 ∧ ovl (proj ψ₂) (proj ψ₃) = 1 / 2 ∧
    ovl (proj ψ₁) (proj ψ₃) = 1 / 2

/-- `ρ` is detected by the Triangle Criterion (Theorem 1, Eq. (1), p. 2): there are three
nearest-neighbour stabilizer pure states with `Tr(ρψ₁) > Tr(ρψ₂) + Tr(ρψ₃)`. -/
def TriangleDetected {n : ℕ} (ρ : Mat n) : Prop :=
  ∃ ψ₁ ψ₂ ψ₃ : Ket n, IsNNTriple ψ₁ ψ₂ ψ₃ ∧
    ovl ρ (proj ψ₁) > ovl ρ (proj ψ₂) + ovl ρ (proj ψ₃)

/-- The set of nearest-neighbour stabilizer sets (Appendix A 2, p. 10): three-element sets
`{ψᵢ, ψⱼ, ψₖ}` of pure stabilizer states, counted as projectors `|ψ⟩⟨ψ|` (so global phases are
identified), with `Tr(ψψ') = 1/2` for any two distinct members. -/
def nnTriples (n : ℕ) : Set (Finset (Mat n)) :=
  {T | T.card = 3 ∧ (↑T : Set (Mat n)) ⊆ stabProj n ∧
    ∀ A ∈ T, ∀ B ∈ T, A ≠ B → ovl A B = 1 / 2}

/-- The single-qubit witness `|+⟩⟨+| + |+i⟩⟨+i| − |0⟩⟨0|` (Eq. (3), p. 3). -/
noncomputable def baseWitness1 : Matrix Bool Bool ℂ :=
  proj ketPlus + proj ketPlusI - proj ket0

/-- `W_U = U ((|+⟩⟨+| + |+i⟩⟨+i| − |0⟩⟨0|) ⊗ |0^{n−1}⟩⟨0^{n−1}|) U†` (Eqs. (3), (B1)); the
single-qubit factor acts on the first qubit. -/
noncomputable def witnessU {n : ℕ} [NeZero n] (U : Mat n) : Mat n :=
  U * embedFirst baseWitness1 * star U

end TriangleMagic
