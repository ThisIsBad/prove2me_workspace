import Mathlib
import Definitions.Def_WildeQIT_traceNorm
import Definitions.Def_QFairEx_kronMap
import Definitions.Def_DupuisDecoupling_Locking_Basic

open Matrix
open scoped ComplexOrder Kronecker

set_option autoImplicit false

namespace DupuisDecoupling.Locking

/-!
# The protocols `P` and `P′` of §6.2.1

Dupuis, *The decoupling approach to quantum information theory*, arXiv:1004.1641v1, §6.2.1,
pp. 98–99, and the proof of Theorem 6.7, p. 100.

* `P` is a QKD protocol after which Alice and Bob share an `n`-bit string `s` and Eve holds a
  register `E`; it is **truly secure** with parameter `ε` when the joint state `σ^{SE}` satisfies
  `‖σ^{SE} − π^S ⊗ σ^E‖₁ ⩽ ε` (p. 99).
* `P′` runs `P`, splits `s` into a key part `s_k` and the rest `s_c`, and sends Eve a register `C`
  holding `s_c` locked with key `s_k`. With the locking scheme of §6.1 the split is a bijection
  `e : {0,1}^n ≃ C × K`, `e(s) = (s_c, s_k)`, and the locked version of `s_c` under key `s_k` is
  `λ_s = Tr_K[U · |s_c, s_k⟩⟨s_c, s_k|]` (the state `Tr_K[U · ψ_m]` of p. 92 with
  `ψ_s = |e(s)⟩`).
* The map `𝒞^{S→CS}` of p. 100 reads the classical string in `S`, prepares `λ_s` in `C` and
  leaves `S` unchanged: `𝒞(X) = Σ_s ⟨s|X|s⟩ λ_s ⊗ |s⟩⟨s|`. The state at the end of `P′` is
  `ρ^{CES} = (𝒞 ⊗ I^E)(σ^{SE}) = Σ_s λ_s ⊗ ⟨s|σ^{SE}|s⟩ ⊗ |s⟩⟨s|`, an operator on
  `(C ⊗ E) ⊗ S`.
-/

/-- The `n`-bit strings, the classical register `S` of §6.2. -/
abbrev BitString (n : ℕ) := Fin n → Bool

/-- The computational basis vector `|j⟩` of `ℂ^A`. -/
def basisVec {A : Type} [DecidableEq A] (j : A) : A → ℂ :=
  Pi.single j 1

/-- The locked version of `s_c` under the key `s_k`, `(s_c, s_k) = e(s)`:
`λ_s = Tr_K[U · |e(s)⟩⟨e(s)|]` (§6.1, p. 92; §6.2.1, p. 99). -/
def lockedState {S C K : Type} [Fintype C] [Fintype K] [DecidableEq C] [DecidableEq K]
    (U : Matrix (C × K) (C × K) ℂ) (e : S ≃ C × K) (s : S) : Matrix C C ℂ :=
  QFairEx.ptraceRight (U * DupuisDecoupling.Decoupling.proj (basisVec (e s)) * Uᴴ)

/-- The block `⟨s|σ^{SE}|s⟩`, an operator on `E`. -/
def sBlock {S E : Type} (σ : Matrix (S × E) (S × E) ℂ) (s : S) : Matrix E E ℂ :=
  Matrix.of fun a b => σ (s, a) (s, b)

/-- The state at the end of `P′` (Theorem 6.7, p. 99; proof, p. 100):
`ρ^{CES} = (𝒞^{S→CS} ⊗ I^E)(σ^{SE}) = Σ_s λ_s ⊗ ⟨s|σ^{SE}|s⟩ ⊗ |s⟩⟨s|`, on `(C ⊗ E) ⊗ S`. -/
def endStateP' {S C K E : Type} [Fintype S] [DecidableEq S] [Fintype C] [Fintype K]
    [DecidableEq C] [DecidableEq K] (U : Matrix (C × K) (C × K) ℂ) (e : S ≃ C × K)
    (σ : Matrix (S × E) (S × E) ℂ) : Matrix ((C × E) × S) ((C × E) × S) ℂ :=
  ∑ s, (lockedState U e s ⊗ₖ sBlock σ s) ⊗ₖ Matrix.single s s (1 : ℂ)

/-- `P` is **truly secure** with parameter `ε` (p. 99): the final state `σ^{SE}` of the string and
Eve's register is a density operator with `‖σ^{SE} − π^S ⊗ σ^E‖₁ ⩽ ε`, `σ^E = Tr_S σ^{SE}`. -/
def IsTrulySecure {S E : Type} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]
    (ε : ℝ) (σ : Matrix (S × E) (S × E) ℂ) : Prop :=
  IsDensity σ ∧ WildeQIT.traceNorm (σ - DupuisDecoupling.Decoupling.maxMixed S ⊗ₖ QFairEx.ptraceLeft σ) ≤ ε

end DupuisDecoupling.Locking
