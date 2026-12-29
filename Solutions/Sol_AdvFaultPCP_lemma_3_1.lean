import Definitions.Def_AdvFaultPCP_Codes
import Definitions.Def_AdvFaultPCP_Circuits
import Definitions.Def_AdvFaultPCP_Gadgets

set_option autoImplicit false

open AdvFaultPCP

/-- `TensorTestable η` fails for every `η > 0`: take `u = n = 1`, `d = 2`, `H = (1)`.
The kernel is `{0}`, so the distance condition holds for every `d`, but `ρ(1,1,2) = 2^η > 1`
while `|H y| ≤ 1` and `|y - c| ≥ 1` for `y = 1` and the only codeword `c = 0`. -/
theorem AdvFaultPCP_not_tensorTestable_aux (η : ℝ) (hη : 0 < η) : ¬ TensorTestable η := by
  intro h
  let M : Matrix (Fin 1) (Fin 1) (ZMod 2) := Matrix.of (fun _ _ => 1)
  have hM1 : M = 1 := by
    ext a b
    rw [Subsingleton.elim a b]
    simp [M]
  have hrank : ∀ i : Fin 1, M.rank = 1 - (fun _ : Fin 1 => 0) i := by
    intro i
    rw [hM1, Matrix.rank_one]
    simp
  have hdist : ∀ i : Fin 1, DistAtLeast (LinearMap.ker M.mulVecLin) ((2 : ℕ) : ℝ) := by
    intro i c hc hc0
    exfalso
    apply hc0
    rw [LinearMap.mem_ker, hM1, Matrix.mulVecLin_one] at hc
    simpa using hc
  have key : ∃ c : (Fin 1 → Fin 1) → ZMod 2, syndromeWt (fun _ : Fin 1 => M) c = 0 ∧
      rho η 1 1 2 * (wt ((fun _ => (1 : ZMod 2)) - c) : ℝ) ≤
        (syndromeWt (fun _ : Fin 1 => M) (fun _ => (1 : ZMod 2)) : ℝ) :=
    h (ZMod 2) 1 1 2 le_rfl le_rfl (by norm_num) (fun _ => 0) (fun _ => Nat.zero_le _)
      (fun _ => M) hrank hdist (fun _ => 1)
  obtain ⟨c, hc, hle⟩ := key
  have hS1 : syndromeWt (fun _ : Fin 1 => M) (fun _ => (1 : ZMod 2)) ≤ 1 := by
    unfold syndromeWt
    rw [Fin.sum_univ_one]
    apply Finset.card_le_one.mpr
    intro a _ b _
    refine Prod.ext (Fin.ext ?_) (funext fun j => Subsingleton.elim _ _)
    have h1 : (a.1 : ℕ) < 1 := a.1.isLt
    have h2 : (b.1 : ℕ) < 1 := b.1.isLt
    omega
  have hcz : ∀ z : Fin 1 → Fin 1, c z = c (fun _ => 0) := fun z => by
    rw [Subsingleton.elim z (fun _ => 0)]
  have hc0 : c (fun _ => 0) = 0 := by
    by_contra hne
    have hpos : 0 < syndromeWt (fun _ : Fin 1 => M) c := by
      unfold syndromeWt
      rw [Fin.sum_univ_one]
      apply Finset.card_pos.mpr
      refine ⟨(⟨0, Nat.one_pos⟩, fun _ => 0), ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Fin.sum_univ_one, hcz]
      simpa [M] using hne
    omega
  have hW : 1 ≤ wt ((fun _ => (1 : ZMod 2)) - c) := by
    unfold wt
    show 0 < _
    apply Finset.card_pos.mpr
    refine ⟨fun _ => 0, ?_⟩
    simp [hc0]
  have hr : 1 < rho η 1 1 2 := by
    have e1 : ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) ^ (1 : ℕ) =
        1 / 2 := by norm_num
    unfold rho
    rw [e1]
    have h2 : ((1 : ℝ) / 2) ^ η < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hη
    have h3 : 0 < ((1 : ℝ) / 2) ^ η := Real.rpow_pos_of_pos (by norm_num) η
    rw [lt_div_iff₀ h3]
    linarith
  have hWr : (1 : ℝ) ≤ (wt ((fun _ => (1 : ZMod 2)) - c) : ℝ) := by exact_mod_cast hW
  have hSr : (syndromeWt (fun _ : Fin 1 => M) (fun _ => (1 : ZMod 2)) : ℝ) ≤ 1 := by
    exact_mod_cast hS1
  nlinarith

theorem solution (η : ℝ) (hη : 1 < η) (hTT : TensorTestable η)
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
        (detFamily R.T (fun t => if t = R.T - 1 then Edet else ∅) lamDet) {fun x => x} :=
  absurd hTT (AdvFaultPCP_not_tensorTestable_aux η (by linarith))
