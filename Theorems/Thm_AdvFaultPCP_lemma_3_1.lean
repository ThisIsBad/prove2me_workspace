import Definitions.Def_AdvFaultPCP_Codes
import Definitions.Def_AdvFaultPCP_Circuits
import Definitions.Def_AdvFaultPCP_Gadgets

set_option autoImplicit false

namespace AdvFaultPCP

/-- Lemma 3.1 (error-detection gadget for tensor codes; arXiv:2608.16860v1, p. 23). Let `η > 1`
satisfy Lemma 2.5 (`TensorTestable η`) and `ρ = ρ(u, n, d)`. For `[n, k_i, d_i ≥ d]_q` codes `C^i`
with encoding maps `Enc^i`, `C = ⊗ C^i` with `Enc = ⊗ Enc^i`, `N = [n]^u`, `K = ∏[k_i]`, `D = d^u`,
and `λ_in, λ_run, λ_out, λ_det > 0` with `λ_in ≤ D/2`, `λ_out ≥ 8u²n⁴/ρ · λ_run`,
`λ_det = ρ/8 · λ_out`, there are a circuit `R` using gate set `{Init, Term, CX^*}`, space
`|N'| ≤ (u+1)n^u` and time `T ≤ un² + 2`, with input and output dits `N`, and a set
`E_det ⊆ N'`, such that `(R, (2^{N'}|_{≥λ_run})^{⊔T}, D_in, D_out, 2^{E_det × {T-1}}|_{≥λ_det})`
is a mending fault-detecting gadget for the identity `I_K`, where
`D_α = (C, Enc, 2^N|_{≥λ_α})`. -/
theorem lemma_3_1 (η : ℝ) (hη : 1 < η) (hTT : TensorTestable η)
    {F : Type} [Field F] [Fintype F] (u n d : ℕ) (hu : 1 ≤ u) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (k : Fin u → ℕ) (C : Fin u → Submodule F (Fin n → F))
    (Enc : ∀ i, (Fin (k i) → F) ≃ₗ[F] C i) (hC : ∀ i, DistAtLeast (C i) (d : ℝ))
    (lamIn lamRun lamOut lamDet : ℝ) (hin : 0 < lamIn) (hrun : 0 < lamRun) (hout : 0 < lamOut)
    (hdet : 0 < lamDet) (h1 : lamIn ≤ (d : ℝ) ^ u / 2)
    (h2 : 8 * (u : ℝ) ^ 2 * (n : ℝ) ^ 4 / rho η u n d * lamRun ≤ lamOut)
    (h3 : lamDet = rho η u n d / 8 * lamOut) :
    ∃ (N' : Type) (_ : Fintype N') (R : Circuit F N') (e : (Fin u → Fin n) → N') (Edet : Finset N'),
      UsesGateSet R (initTermCXGates F) ∧ Fintype.card N' ≤ (u + 1) * n ^ u ∧
      R.T ≤ u * n ^ 2 + 2 ∧
      IsFDGadget R e e (perStep (atLeast lamRun) R.T)
        ⟨tensorEnc k (fun _ => n) (fun i x => (Enc i x : Fin n → F)), atLeast lamIn⟩
        ⟨tensorEnc k (fun _ => n) (fun i x => (Enc i x : Fin n → F)), atLeast lamOut⟩
        (detFamily R.T (fun t => if t = R.T - 1 then Edet else ∅) lamDet) {fun x => x} ∧
      IsMending R e e (perStep (atLeast lamRun) R.T)
        ⟨tensorEnc k (fun _ => n) (fun i x => (Enc i x : Fin n → F)), atLeast lamOut⟩
        (detFamily R.T (fun t => if t = R.T - 1 then Edet else ∅) lamDet) {fun x => x} := by sorry

end AdvFaultPCP

