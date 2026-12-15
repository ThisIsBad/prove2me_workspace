import Mathlib
import Definitions.Def_AdvFTQC_AlphabetReduction_Circuits

open scoped BigOperators Matrix

namespace AdvFTQC.AlphabetReduction

/-!
# Fault-tolerant gadgets and mending gadgets

Mission VI copy: this module repeats `AdvFTQC.LargeAlphabet` (`Definitions.Def_AdvFTQC_LargeAlphabet_FaultTolerance`,
mission V) declaration for declaration, under the same short names: mission V is a draft and
drafts cannot import drafts.

This module repeats `AdvFTQC.Gadgets` (`Definitions.Def_AdvFTQC_Gadgets_FaultTolerance`, mission I) declaration
for declaration, under the same short names: mission I is a draft and drafts cannot import drafts.

N. P. Breuckmann, L. Golowich, U. Vazirani, *Fault-Tolerant Quantum Computation with Adversarial
Errors*, arXiv:2608.16857v2, Definition 3.27 (pp. 28-29).

**Formalization Note.**
* The external system `[ℓ]` is the qudit type `Fin ℓ`; `ρ` is an operator on the logical register
  `K_in` together with `[ℓ]` (`K_in ⊕ Fin ℓ`), `σ` an operator on `N_in ⊔ [ℓ]` (`I ⊕ Fin ℓ`).
* `E ⊔ [ℓ]` is `extBad E (Fin ℓ)`: no bad sets on the external system; an `[ℓ]`-deviation is an
  `extBad ∅ (Fin ℓ)`-deviation (no bad sets at all).
* `(Enc_out ∘ Ō) ⊗ I_ℓ(ρ ⊗ Γ_out)` is the set `{(Enc_out ⊗ I_ℓ)(((O ⊗ I_ℓ)ρ) ⊗ γ) : O ∈ Ō,
  γ ∈ Γ_out}` (Definition 3.23 for a set of superoperators).
* Being a fault-tolerant gadget includes the standing assumptions of Definition 3.27: `Q` is a
  (well-formed) quantum circuit and `Enc_in`, `Enc_out` are CSS encoding maps. Mending
  ("furthermore") includes being a fault-tolerant gadget; it quantifies over every `ℓ ∈ ℕ`.
* In the mending condition the page writes `Q[F] ⊗ I_ℓ(σ) = Σ σ_i` after introducing
  `Q[F, ζ] ⊗ I_ℓ(σ)`; it is read as `Q[F, ζ] ⊗ I_ℓ(σ)`, as in Lemmas 3.28 and 3.30.
-/

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {Kin K'in Kout K'out : Type} [Fintype Kin] [DecidableEq Kin] [Fintype K'in]
  [DecidableEq K'in] [Fintype Kout] [DecidableEq Kout] [Fintype K'out] [DecidableEq K'out]

/-- The set `{(O ⊗ I_L)(ρ) : O ∈ Ō}` of logical outputs of a set `Ō` of superoperators on an
operator `ρ` of the logical register and the external system `L`. -/
noncomputable def logicalImage (Ob : Set (AdvFTQC.Gadgets.SupOp F Kin Kout)) (L : Type) [Fintype L] [DecidableEq L]
    (ρ : AdvFTQC.Gadgets.Op F (Kin ⊕ L)) : Set (AdvFTQC.Gadgets.Op F (Kout ⊕ L)) :=
  {τ | ∃ O ∈ Ob, τ = AdvFTQC.Gadgets.tensorId O L ρ}

/-- `Ō ∘ L' = {O ∘ L' : O ∈ Ō}`. -/
def compRight (Ob : Set (AdvFTQC.Gadgets.SupOp F Kin Kout)) (L' : AdvFTQC.Gadgets.SupOp F Kin Kin) : Set (AdvFTQC.Gadgets.SupOp F Kin Kout) :=
  {O | ∃ O₀ ∈ Ob, O = O₀ ∘ₗ L'}

variable {N I O M : Type} {T : ℕ} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]
  [Fintype O] [DecidableEq O]

/-- **Fault-tolerant gadget** (Definition 3.27, pp. 28-29). The data `(Q, E_run, D_in, D_out)`
provides a fault-tolerant gadget for the set `Ō` of superoperators if (`Q` is a quantum circuit and
`Enc_in`, `Enc_out` are CSS encoding maps, and) for every `ℓ ∈ ℕ`, every operator `ρ` on
`K_in ⊔ [ℓ]`, every `E_in ⊔ [ℓ]`-deviation `σ` of `Enc_in ⊗ I_ℓ(ρ ⊗ Γ_in)`, every
`E_run`-avoiding fault `F` and every postselection `ζ`, `Q[F, ζ] ⊗ I_ℓ(σ)` is an
`E_out ⊔ [ℓ]`-deviation of `(Enc_out ∘ Ō) ⊗ I_ℓ(ρ ⊗ Γ_out)`. -/
def IsFTGadget (Q : Circuit F N I O M T) (Erun : Set (Finset (N × Fin T)))
    (Din : DecoratedCode F I Kin K'in) (Dout : DecoratedCode F O Kout K'out)
    (Ob : Set (AdvFTQC.Gadgets.SupOp F Kin Kout)) : Prop :=
  Q.IsWellFormed ∧ Din.IsValid ∧ Dout.IsValid ∧
  ∀ (ℓ : ℕ) (ρ : AdvFTQC.Gadgets.Op F (Kin ⊕ Fin ℓ)) (σ : AdvFTQC.Gadgets.Op F (I ⊕ Fin ℓ)),
    IsDev (extBad Din.E (Fin ℓ)) (Din.encSet (Fin ℓ) {ρ}) σ →
    ∀ Fa : Fin T → AdvFTQC.Gadgets.SupOp F N N, IsAvoidingFault Erun Fa → ∀ ζ : M → ℂ,
      IsDev (extBad Dout.E (Fin ℓ)) (Dout.encSet (Fin ℓ) (logicalImage Ob (Fin ℓ) ρ))
        (Q.corruptedRun Fa ζ (Fin ℓ) σ)

/-- **Mending gadget** (Definition 3.27, p. 29). A fault-tolerant gadget is mending if for every
`ℓ`, every `ρ`, every `[ℓ]`-deviation `σ` of `Enc_in ⊗ I_ℓ(ρ ⊗ Γ_in)` (no bad sets), every
`E_run`-avoiding fault `F` and every postselection `ζ`, `Q[F, ζ] ⊗ I_ℓ(σ) = Σ_i σ_i` where each
`σ_i` is an `E_out ⊔ [ℓ]`-deviation of `(Enc_out ∘ Ō ∘ L_i) ⊗ I_ℓ(ρ ⊗ Γ_out)` for some
superoperator `L_i` on `K_in`. -/
def IsMending (Q : Circuit F N I O M T) (Erun : Set (Finset (N × Fin T)))
    (Din : DecoratedCode F I Kin K'in) (Dout : DecoratedCode F O Kout K'out)
    (Ob : Set (AdvFTQC.Gadgets.SupOp F Kin Kout)) : Prop :=
  IsFTGadget Q Erun Din Dout Ob ∧
  ∀ (ℓ : ℕ) (ρ : AdvFTQC.Gadgets.Op F (Kin ⊕ Fin ℓ)) (σ : AdvFTQC.Gadgets.Op F (I ⊕ Fin ℓ)),
    IsDev (extBad (∅ : Set (Finset I)) (Fin ℓ)) (Din.encSet (Fin ℓ) {ρ}) σ →
    ∀ Fa : Fin T → AdvFTQC.Gadgets.SupOp F N N, IsAvoidingFault Erun Fa → ∀ ζ : M → ℂ,
      ∃ (r : ℕ) (σs : Fin r → AdvFTQC.Gadgets.Op F (O ⊕ Fin ℓ)) (Ls : Fin r → AdvFTQC.Gadgets.SupOp F Kin Kin),
        Q.corruptedRun Fa ζ (Fin ℓ) σ = ∑ j, σs j ∧
        ∀ j, IsDev (extBad Dout.E (Fin ℓ))
          (Dout.encSet (Fin ℓ) (logicalImage (compRight Ob (Ls j)) (Fin ℓ) ρ)) (σs j)

end AdvFTQC.AlphabetReduction
