import Mathlib
import Definitions.Def_SelfTestG5_Game
import Definitions.Def_WildeQIT_QChannel
import Definitions.Def_WildeQIT_partialTrace

/-!
# Extraction fidelity, purifications, local isometries and the extracted vector

R. Chen, arXiv:2609.24349v1, Section 2, Eq. (2.4) and Theorems 2.2–2.3 (pp. 3–4).

* `Ξ(ρ, ψ⋆) = max_{Λ_A, Λ_B} ⟨ψ⋆|(Λ_A ⊗ Λ_B)(ρ)|ψ⋆⟩` over local quantum channels from the two device
  spaces to `ℂ⁵`, and `d_ext(ρ, ψ⋆) = √(1 − Ξ(ρ, ψ⋆))` (2.4). A channel is the published
  `WildeQIT.QChannel` (a finite Kraus family with `Σ K†K = I`; by the Choi–Kraus theorem these are
  exactly the completely positive trace-preserving maps, including those that add and discard
  auxiliary systems). `Λ_A ⊗ Λ_B` has Kraus operators `K_k ⊗ L_l`. The maximum is encoded as a
  supremum (the paper notes it is attained).
* A purification of `ρ` on `H_A ⊗ H_B` is a vector `Ω ∈ (H_A ⊗ H_B) ⊗ H_E` with
  `Tr_E |Ω⟩⟨Ω| = ρ` (published `WildeQIT.partialTraceRight`).
* Operators on `(H_A ⊗ H_B) ⊗ H_E`: `aliceOp X = X ⊗ I ⊗ I`, `bobOp Y = I ⊗ Y ⊗ I`,
  `jointOp X Y = X ⊗ Y ⊗ I`.
* A local isometry is a matrix `W` with `W† W = I`; `W = W_A ⊗ W_B ⊗ I_E`.
* `Φ = |ψ⋆⟩ ⊗ χ` lives on `(ℂ⁵ ⊗ K_A) ⊗ (ℂ⁵ ⊗ K_B) ⊗ H_E` with the registers of `ψ⋆` placed in
  the `ℂ⁵` factors: `Φ((i, a), (j, b), e) = ψ⋆(i, j) χ((a, b), e)` (the reindexing of
  `|ψ⋆⟩ ⊗ χ ∈ ℂ⁵ ⊗ ℂ⁵ ⊗ K_A ⊗ K_B ⊗ H_E`).
* `vnorm` is the Euclidean norm of a finite complex vector.
-/

open Matrix
open scoped Kronecker

namespace SelfTestG5

noncomputable section

/-- Euclidean norm `‖v‖ = (Σ_i |v_i|²)^{1/2}` of a finite complex vector. -/
def vnorm {n : Type} [Fintype n] (w : n → ℂ) : ℝ := Real.sqrt (∑ i, ‖w i‖ ^ 2)

/-- `(Λ_A ⊗ Λ_B)(ρ) = Σ_{k,l} (K_k ⊗ L_l) ρ (K_k ⊗ L_l)†` for channels into `ℂ⁵`. -/
def tensorChannel {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (ΛA : WildeQIT.QChannel ιA (Fin 5)) (ΛB : WildeQIT.QChannel ιB (Fin 5))
    (ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ) : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℂ :=
  ∑ k, ∑ l, (ΛA.K k ⊗ₖ ΛB.K l) * ρ * (ΛA.K k ⊗ₖ ΛB.K l)ᴴ

/-- `Ξ(ρ, ψ⋆) = sup_{Λ_A, Λ_B} ⟨ψ⋆|(Λ_A ⊗ Λ_B)(ρ)|ψ⋆⟩` (2.4), over local quantum channels from the
device spaces to `ℂ⁵`. -/
def Xi {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ) : ℝ :=
  sSup {t : ℝ | ∃ (ΛA : WildeQIT.QChannel ιA (Fin 5)) (ΛB : WildeQIT.QChannel ιB (Fin 5)),
    t = (star psiStar ⬝ᵥ (tensorChannel ΛA ΛB ρ *ᵥ psiStar)).re}

/-- The extraction distance `d_ext(ρ, ψ⋆) = √(1 − Ξ(ρ, ψ⋆))` (2.4). -/
def dExt {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ) : ℝ :=
  Real.sqrt (1 - Xi ρ)

/-- `Ω ∈ (H_A ⊗ H_B) ⊗ H_E` purifies `ρ`: `Tr_E |Ω⟩⟨Ω| = ρ`. -/
def IsPurification {ιA ιB ιE : Type} [Fintype ιE]
    (ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ) (Ω : (ιA × ιB) × ιE → ℂ) : Prop :=
  WildeQIT.partialTraceRight (Matrix.vecMulVec Ω (star Ω)) = ρ

/-- Alice's operator `X ⊗ I_B ⊗ I_E` on `(H_A ⊗ H_B) ⊗ H_E`. -/
def aliceOp {ιA ιB ιE : Type} [DecidableEq ιB] [DecidableEq ιE] (X : Matrix ιA ιA ℂ) :
    Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ :=
  (X ⊗ₖ (1 : Matrix ιB ιB ℂ)) ⊗ₖ (1 : Matrix ιE ιE ℂ)

/-- Bob's operator `I_A ⊗ Y ⊗ I_E` on `(H_A ⊗ H_B) ⊗ H_E`. -/
def bobOp {ιA ιB ιE : Type} [DecidableEq ιA] [DecidableEq ιE] (Y : Matrix ιB ιB ℂ) :
    Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ :=
  ((1 : Matrix ιA ιA ℂ) ⊗ₖ Y) ⊗ₖ (1 : Matrix ιE ιE ℂ)

/-- The joint operator `X ⊗ Y ⊗ I_E` on `(H_A ⊗ H_B) ⊗ H_E`. -/
def jointOp {ιA ιB ιE : Type} [DecidableEq ιE] (X : Matrix ιA ιA ℂ) (Y : Matrix ιB ιB ℂ) :
    Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ :=
  (X ⊗ₖ Y) ⊗ₖ (1 : Matrix ιE ιE ℂ)

/-- A (local) isometry: `W† W = I`. -/
def IsIsometry {m n : Type} [Fintype m] [DecidableEq n] (W : Matrix m n ℂ) : Prop :=
  Wᴴ * W = 1

/-- `W = W_A ⊗ W_B ⊗ I_E : (H_A ⊗ H_B) ⊗ H_E → ((ℂ⁵ ⊗ K_A) ⊗ (ℂ⁵ ⊗ K_B)) ⊗ H_E`. -/
def extractionMap {ιA ιB κA κB : Type} (ιE : Type) [DecidableEq ιE]
    (WA : Matrix (Fin 5 × κA) ιA ℂ) (WB : Matrix (Fin 5 × κB) ιB ℂ) :
    Matrix (((Fin 5 × κA) × (Fin 5 × κB)) × ιE) ((ιA × ιB) × ιE) ℂ :=
  (WA ⊗ₖ WB) ⊗ₖ (1 : Matrix ιE ιE ℂ)

/-- `Φ = |ψ⋆⟩ ⊗ χ` for a residual vector `χ ∈ (K_A ⊗ K_B) ⊗ H_E`, as a vector on
`((ℂ⁵ ⊗ K_A) ⊗ (ℂ⁵ ⊗ K_B)) ⊗ H_E`: `Φ(((i, a), (j, b)), e) = ψ⋆(i, j) · χ((a, b), e)`. -/
def tensorPsi {κA κB ιE : Type} (χ : (κA × κB) × ιE → ℂ) :
    ((Fin 5 × κA) × (Fin 5 × κB)) × ιE → ℂ :=
  fun p => psiStar (p.1.1.1, p.1.2.1) * χ ((p.1.1.2, p.1.2.2), p.2)

end

end SelfTestG5
