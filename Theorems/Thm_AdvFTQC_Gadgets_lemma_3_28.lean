import Mathlib
import Definitions.Def_AdvFTQC_Gadgets_FaultTolerance

open scoped BigOperators Matrix

namespace AdvFTQC.Gadgets

/-- **Lemma 3.28** (Breuckmann–Golowich–Vazirani, arXiv:2608.16857v2, p. 29). Let `Q` be a quantum
circuit and `D_in`, `D_out` decorated codes with CSS encoding maps. (1) If for every `ℓ`, every `ρ`,
every *Pauli* `E_in ⊔ [ℓ]`-deviation `σ` of `Enc_in ⊗ I_ℓ(ρ ⊗ Γ_in)` and every `E_run`-avoiding
*Pauli* fault `F` and postselection `ζ`, `Q[F, ζ] ⊗ I_ℓ(σ)` is an `E_out ⊔ [ℓ]`-deviation of
`(Enc_out ∘ Ō) ⊗ I_ℓ(ρ ⊗ Γ_out)`, then `(Q, E_run, D_in, D_out)` is a fault-tolerant gadget for `Ō`.
(2) The gadget is mending if for every `ℓ`, `ρ`, every Pauli `[ℓ]`-deviation `σ` of
`Enc_in ⊗ I_ℓ(ρ ⊗ Γ_in)`, and every `E_run`-avoiding Pauli fault `F` and postselection `ζ`,
`Q[F, ζ] ⊗ I_ℓ(σ) = Σ_i σ_i` with each `σ_i` an `E_out ⊔ [ℓ]`-deviation of
`(Enc_out ∘ Ō ∘ L_i) ⊗ I_ℓ(ρ ⊗ Γ_out)` for some superoperator `L_i`. -/
theorem lemma_3_28 {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {N I O M : Type} {T : ℕ} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O]
    {Kin K'in Kout K'out : Type} [Fintype Kin] [DecidableEq Kin] [Fintype K'in]
    [DecidableEq K'in] [Fintype Kout] [DecidableEq Kout] [Fintype K'out] [DecidableEq K'out]
    (Q : Circuit F N I O M T) (Erun : Set (Finset (N × Fin T)))
    (Din : DecoratedCode F I Kin K'in) (Dout : DecoratedCode F O Kout K'out)
    (Ob : Set (SupOp F Kin Kout))
    (hQ : Q.IsWellFormed) (hDin : Din.IsValid) (hDout : Dout.IsValid) :
    ((∀ (ℓ : ℕ) (ρ : Op F (Kin ⊕ Fin ℓ)) (σ : Op F (I ⊕ Fin ℓ)),
        IsPauliDev (extBad Din.E (Fin ℓ)) (Din.encSet (Fin ℓ) {ρ}) σ →
        ∀ Fa : Fin T → SupOp F N N, IsPauliFault Fa → IsAvoiding Erun (faultSupp Fa) →
        ∀ ζ : M → ℂ,
          IsDev (extBad Dout.E (Fin ℓ)) (Dout.encSet (Fin ℓ) (logicalImage Ob (Fin ℓ) ρ))
            (Q.corruptedRun Fa ζ (Fin ℓ) σ)) →
      IsFTGadget Q Erun Din Dout Ob) ∧
    (IsFTGadget Q Erun Din Dout Ob →
      (∀ (ℓ : ℕ) (ρ : Op F (Kin ⊕ Fin ℓ)) (σ : Op F (I ⊕ Fin ℓ)),
        IsPauliDev (extBad (∅ : Set (Finset I)) (Fin ℓ)) (Din.encSet (Fin ℓ) {ρ}) σ →
        ∀ Fa : Fin T → SupOp F N N, IsPauliFault Fa → IsAvoiding Erun (faultSupp Fa) →
        ∀ ζ : M → ℂ,
          ∃ (r : ℕ) (σs : Fin r → Op F (O ⊕ Fin ℓ)) (Ls : Fin r → SupOp F Kin Kin),
            Q.corruptedRun Fa ζ (Fin ℓ) σ = ∑ j, σs j ∧
            ∀ j, IsDev (extBad Dout.E (Fin ℓ))
              (Dout.encSet (Fin ℓ) (logicalImage (compRight Ob (Ls j)) (Fin ℓ) ρ)) (σs j)) →
      IsMending Q Erun Din Dout Ob) := by sorry

end AdvFTQC.Gadgets

