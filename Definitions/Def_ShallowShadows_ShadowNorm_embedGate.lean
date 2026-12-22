import Mathlib
import Definitions.Def_ClassicalShadow_Linear_Setting

open ClassicalShadow.Linear
open scoped Kronecker

namespace ShallowShadows.ShadowNorm

/-- Bertoni, Haferkamp, Hinsche, Ioannou, Eisert, Pashayan, *Shallow shadows: Expectation
estimation using low-depth random Clifford circuits*, arXiv:2209.12924v3, §V, p. 4 and Fig. 1:
an `r`-qubit gate `G` acting on the qubits `e 0, …, e (r−1)` of an `n`-qubit register (in this
order) and as the identity on the other qubits. Its `(a, b)` entry is
`G_{(a ∘ e), (b ∘ e)} · ∏_{i ∉ range e} δ_{a_i b_i}`.

**Formalization Note.** The matrix is built as `G ⊗ 𝕀` after reindexing `{0,1}ⁿ` as
`{0,1}^{range e} × {0,1}^{(range e)ᶜ}` (`Equiv.piEquivPiSubtypeProd`) and `{0,1}^{range e}` as
`{0,1}^r` along `e`; unitarity follows from `Matrix.kronecker_mem_unitary` and invariance of
unitarity under reindexing. Single-qubit gates are the case `r = 1`, the two-qubit gates of the
brickwork the case `r = 2`. -/
noncomputable def embedGate {r n : ℕ} (e : Fin r ↪ Fin n) (G : Matrix.unitaryGroup (Bits r) ℂ) :
    Matrix.unitaryGroup (Bits n) ℂ := by
  classical
  let eBits : Bits n ≃ (({i // i ∈ Set.range e}) → Fin 2) × (({i // i ∉ Set.range e}) → Fin 2) :=
    Equiv.piEquivPiSubtypeProd (fun i => i ∈ Set.range e) (fun _ => Fin 2)
  let φ : Bits r ≃ (({i // i ∈ Set.range e}) → Fin 2) :=
    Equiv.arrowCongr (Equiv.ofInjective e e.injective) (Equiv.refl (Fin 2))
  have hsub : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      (f : α ≃ β) (A : Matrix β β ℂ), A ∈ Matrix.unitaryGroup β ℂ →
      A.submatrix f f ∈ Matrix.unitaryGroup α ℂ := by
    intro α β _ _ _ _ f A hA
    rw [Matrix.mem_unitaryGroup_iff] at hA ⊢
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      ← Matrix.star_eq_conjTranspose, hA, Matrix.submatrix_one_equiv]
  exact ⟨((G : Op r).submatrix φ.symm φ.symm ⊗ₖ
      (1 : Matrix (({i // i ∉ Set.range e}) → Fin 2) (({i // i ∉ Set.range e}) → Fin 2) ℂ)).submatrix
      eBits eBits,
    hsub eBits _ (Matrix.kronecker_mem_unitary (hsub φ.symm _ G.2) (one_mem _))⟩

end ShallowShadows.ShadowNorm
