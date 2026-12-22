import Mathlib
import Definitions.Def_DHRUniq_BipartiteFunctional
import Definitions.Def_DHRUniq_IsUnitVec
import Definitions.Def_ObliviousRSP_pureState
import Definitions.Def_KeylQIT_EntMeasures_EvN
import Definitions.Def_KeylQIT_EntMeasures_PureAxioms
import Definitions.Def_DHRUniq_tensorPowMat
import Definitions.Def_DHRUniq_IsSchmidtDecomp
import Definitions.Def_DHRUniq_IsLQCC
import Definitions.Def_DHRUniq_Majorizes
import Definitions.Def_DHRUniq_IsMaxEntRep
import Definitions.Def_WildeQIT_IsDensityOperator
import Definitions.Def_DHRUniq_schmidtCoeffs
import Definitions.Def_DHRUniq_P2
import Definitions.Def_DHRUniq_P2prime
import Definitions.Def_DHRUniq_truncatedState
import Definitions.Def_WildeQIT_EntManip_entEntropy
import Definitions.Def_WildeQIT_EntManip_tensorPowVec
import Definitions.Def_DHRUniq_LocallyInvariant
import Definitions.Def_DHRUniq_E4
import Definitions.Def_DHRUniq_E4prime
import Definitions.Def_DHRUniq_P4
import Definitions.Def_DHRUniq_P4prime
import Definitions.Def_DHRUniq_P0
import Definitions.Def_DHRUniq_P1
import Definitions.Def_DHRUniq_P1prime
import Definitions.Def_DHRUniq_E0
import Definitions.Def_DHRUniq_E2
import Definitions.Def_DHRUniq_E6prime
import Definitions.Def_WildeQIT_traceNorm
import Definitions.Def_WildeQIT_QMemory_vonNeumann
import Definitions.Def_WildeQIT_partialTrace
import Definitions.Def_DHRUniq_P3
import Definitions.Def_DHRUniq_P5dprime

/-! ### DHRUniq.nielsen_theorem (proof of the published theorem, reproduced) -/
namespace KEpf.Nielsen

open Matrix Kronecker
open scoped MatrixOrder ComplexOrder
open DHRUniq
open ObliviousRSP (pureState)
private lemma ofReal_nonneg_complex {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) :=
  Complex.le_def.mpr ⟨by simpa using hr, by simp⟩
private lemma conj_mul_self_eq_norm_sq (z : ℂ) : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
private lemma unitary_conjTranspose_mul {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.mp U.2
private lemma unitary_mul_conjTranspose {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff.mp U.2
private lemma spectral_decomp {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    RCLike.ofReal_eq_complex_ofReal, Function.comp_def] using hA.spectral_theorem
private lemma posSemidef_eq_sqrt_conjTranspose_mul {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    A = (CFC.sqrt A)ᴴ * CFC.sqrt A := by
  rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq,
    CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.mpr hA)]
private lemma posSemidef_diagonal_ofReal {n : Type} [Fintype n] [DecidableEq n]
    (d : n → ℝ) (hd : ∀ i, 0 ≤ d i) :
    (Matrix.diagonal (fun i => (d i : ℂ))).PosSemidef := by
  have h : Matrix.diagonal (fun i => (d i : ℂ)) =
      (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))ᴴ *
        Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (hd i)]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _
private lemma posSemidef_conj_unitary {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) {D : Matrix n n ℂ} (hD : D.PosSemidef) :
    ((U : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ).PosSemidef := by
  have h1 := posSemidef_eq_sqrt_conjTranspose_mul hD
  have h2 : (U : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ =
      (CFC.sqrt D * (U : Matrix n n ℂ)ᴴ)ᴴ * (CFC.sqrt D * (U : Matrix n n ℂ)ᴴ) := by
    conv_lhs => rw [h1]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [h2]
  exact Matrix.posSemidef_conjTranspose_mul_self _
private lemma posSemidef_conjTranspose_unitary {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) {D : Matrix n n ℂ} (hD : D.PosSemidef) :
    ((U : Matrix n n ℂ)ᴴ * D * (U : Matrix n n ℂ)).PosSemidef := by
  have h1 := posSemidef_eq_sqrt_conjTranspose_mul hD
  have h2 : (U : Matrix n n ℂ)ᴴ * D * (U : Matrix n n ℂ) =
      (CFC.sqrt D * (U : Matrix n n ℂ))ᴴ * (CFC.sqrt D * (U : Matrix n n ℂ)) := by
    conv_lhs => rw [h1]
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [h2]
  exact Matrix.posSemidef_conjTranspose_mul_self _
private lemma posSemidef_diag_re_nonneg {n : Type} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) (i : n) : 0 ≤ (M i i).re := by
  have h := hM.2 (Finsupp.single i 1)
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)] at h
  simp only [star_one, one_mul, mul_one] at h
  exact (Complex.le_def.mp h).1
private lemma posSemidef_sum {ι n : Type} [Fintype n] [DecidableEq n]
    (s : Finset ι) (f : ι → Matrix n n ℂ) (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
private lemma posSemidef_pureState {n : Type} [Fintype n] [DecidableEq n] (v : n → ℂ) :
    (pureState v).PosSemidef := by
  let R : Matrix (Fin 1) n ℂ := Matrix.of fun _ j => star (v j)
  have h : pureState v = Rᴴ * R := by
    ext i j
    simp [R, pureState, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self R
private lemma posSemidef_transpose {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) : Aᵀ.PosSemidef := by
  have h1 := posSemidef_eq_sqrt_conjTranspose_mul hA
  let S := (CFC.sqrt A).map star
  have h2 : Aᵀ = Sᴴ * S := by
    conv_lhs => rw [h1]
    ext i j
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      S, Matrix.map_apply, star_star, mul_comm]
  rw [h2]
  exact Matrix.posSemidef_conjTranspose_mul_self S
private lemma trace_conj_unitary {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    ((U : Matrix n n ℂ) * A * (U : Matrix n n ℂ)ᴴ).trace = A.trace := by
  rw [Matrix.trace_mul_cycle, unitary_conjTranspose_mul, Matrix.one_mul]
private lemma trace_conjTranspose_unitary {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    ((U : Matrix n n ℂ)ᴴ * A * (U : Matrix n n ℂ)).trace = A.trace := by
  rw [Matrix.trace_mul_cycle, unitary_mul_conjTranspose, Matrix.one_mul]
private lemma exists_antitone_equiv {n : Type} [Fintype n] (f : n → ℝ) :
    ∃ e : Fin (Fintype.card n) ≃ n, Antitone (f ∘ e) := by
  let e0 := (Fintype.equivFin n).symm
  let g : Fin (Fintype.card n) → ℝ := f ∘ e0
  let σ : Equiv.Perm (Fin (Fintype.card n)) :=
    Tuple.sort (fun i => OrderDual.toDual (g i))
  refine ⟨σ.trans e0, ?_⟩
  intro i j hij
  exact Tuple.monotone_sort (fun k => OrderDual.toDual (g k)) hij
private lemma filter_lt_card_le (m k : ℕ) :
    (Finset.univ.filter (fun j : Fin m => j.val < k)).card ≤ k := by
  have h1 : (Finset.univ.filter (fun j : Fin m => j.val < k)).card =
      ((Finset.univ.filter (fun j : Fin m => j.val < k)).image Fin.val).card :=
    (Finset.card_image_of_injective _ Fin.val_injective).symm
  rw [h1]
  have hsub : (Finset.univ.filter (fun j : Fin m => j.val < k)).image Fin.val ⊆ Finset.range k := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
  exact (Finset.card_le_card hsub).trans (by simp)
private lemma kyFan_1d_bound {m : ℕ} (d α : Fin m → ℝ) (hd_anti : Antitone d)
    (hd_nonneg : ∀ i, 0 ≤ d i) (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∀ i, α i ≤ 1)
    (k : ℕ) (hα_sum : ∑ i, α i ≤ k) :
    ∑ i, α i * d i ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), d i := by
  by_cases hkm : m ≤ k
  · have hfilt : Finset.univ.filter (fun i : Fin m => i.val < k) = Finset.univ := by
      ext i; simp [Nat.lt_of_lt_of_le i.isLt hkm]
    rw [hfilt]
    exact Finset.sum_le_sum fun i _ => by nlinarith [hd_nonneg i, hα1 i]
  · push_neg at hkm
    let kFin : Fin m := ⟨k, hkm⟩
    let c : ℝ := d kFin
    have hc : 0 ≤ c := hd_nonneg kFin
    let S := Finset.univ.filter (fun i : Fin m => i.val < k)
    have hScard : (S.card : ℝ) = k := by
      have hcard : S.card = k := by
        have hbij : S.card = (Finset.univ : Finset (Fin k)).card := by
          refine Finset.card_bij (fun (i : Fin m) hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => Fin.ext (by simpa using congr_arg Fin.val h))
            (fun j _ => ⟨⟨j.val, lt_trans j.isLt hkm⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
        simpa using hbij
      exact_mod_cast hcard
    have hsplit : ∑ i : Fin m, α i * d i - ∑ i ∈ S, d i =
        ∑ i ∈ S, (α i - 1) * d i + ∑ i ∈ Sᶜ, α i * d i := by
      have h1 : ∑ i : Fin m, α i * d i = ∑ i ∈ S, α i * d i + ∑ i ∈ Sᶜ, α i * d i :=
        (Finset.sum_add_sum_compl S _).symm
      rw [h1, add_sub_right_comm, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    have hpart1 : ∑ i ∈ S, (α i - 1) * d i ≤ ∑ i ∈ S, (α i - 1) * c := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hik : i ≤ kFin := le_of_lt (Fin.mk_lt_mk.mpr (Finset.mem_filter.mp hi).2)
      have hdc : c ≤ d i := hd_anti hik
      nlinarith [hα1 i]
    have hpart2 : ∑ i ∈ Sᶜ, α i * d i ≤ ∑ i ∈ Sᶜ, α i * c := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hnot : ¬(i.val < k) := by simpa [S] using hi
      have hki : kFin ≤ i := Fin.mk_le_mk.mpr (not_lt.mp hnot)
      have hdc : d i ≤ c := hd_anti hki
      nlinarith [hα0 i]
    have hsum_c : ∑ i ∈ S, (α i - 1) * c + ∑ i ∈ Sᶜ, α i * c = ((∑ i : Fin m, α i) - k) * c := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_one, hScard, ← add_mul]
      have : (∑ i ∈ S, α i) - (k : ℝ) + ∑ i ∈ Sᶜ, α i = (∑ i : Fin m, α i) - k := by
        rw [← Finset.sum_add_sum_compl S α]; ring
      rw [this]
    have hle0 : ((∑ i : Fin m, α i) - k) * c ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hα_sum) hc
    linarith
private noncomputable def kyFan {n : Type} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (k : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ P : Matrix n n ℂ, P.PosSemidef ∧ (1 - P).PosSemidef ∧
    (P.trace).re ≤ k ∧ r = (Matrix.trace (P * ρ)).re }
private lemma kyFan_eq_sum_top_eigenvalues {n : Type} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (k : ℕ)
    (e : Fin (Fintype.card n) ≃ n) (he : Antitone (hρ.isHermitian.eigenvalues ∘ e)) :
    kyFan ρ k = ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card n) => j.val < k),
      hρ.isHermitian.eigenvalues (e j) := by
  let U := hρ.isHermitian.eigenvectorUnitary
  let lam := hρ.isHermitian.eigenvalues
  have hspec : ρ = (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (lam i : ℂ)) * (U : Matrix n n ℂ)ᴴ :=
    spectral_decomp hρ.isHermitian
  have htr_P : ∀ P : Matrix n n ℂ,
      (Matrix.trace (P * ρ)).re =
      ∑ j : Fin (Fintype.card n),
        (((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)) (e j) (e j)).re * lam (e j) := by
    intro P
    have h1 : Matrix.trace (P * ρ) =
        Matrix.trace (((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)) *
          Matrix.diagonal (fun i => (lam i : ℂ))) := by
      conv_lhs => rw [hspec]
      calc Matrix.trace (P * ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (lam i : ℂ)) * (U : Matrix n n ℂ)ᴴ))
          = Matrix.trace ((P * ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (lam i : ℂ)))) * (U : Matrix n n ℂ)ᴴ) := by
            rw [← Matrix.mul_assoc]
        _ = Matrix.trace ((U : Matrix n n ℂ)ᴴ * (P * ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (lam i : ℂ))))) :=
            Matrix.trace_mul_comm _ _
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact (Equiv.sum_comp e _).symm
  let d₁ : n → ℝ := fun i => if (e.symm i).val < k then 1 else 0
  let d₀ : n → ℝ := fun i => if (e.symm i).val < k then 0 else 1
  let P₀ : Matrix n n ℂ := (U : Matrix n n ℂ) *
    Matrix.diagonal (fun i => (d₁ i : ℂ)) * (U : Matrix n n ℂ)ᴴ
  have hP₀_psd : P₀.PosSemidef :=
    posSemidef_conj_unitary U (posSemidef_diagonal_ofReal d₁ fun i => by dsimp [d₁]; split_ifs <;> norm_num)
  have h1P₀_psd : (1 - P₀).PosSemidef := by
    have heq : 1 - P₀ = (U : Matrix n n ℂ) *
        Matrix.diagonal (fun i => (d₀ i : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
      have h1 : (1 : Matrix n n ℂ) = (U : Matrix n n ℂ) * Matrix.diagonal (fun _ : n => (1 : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
        rw [Matrix.diagonal_one, Matrix.mul_one, unitary_mul_conjTranspose]
      conv_lhs => rw [h1]
      dsimp only [P₀]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, d₁, d₀]
        split_ifs <;> simp
      · simp [hij]
    rw [heq]
    exact posSemidef_conj_unitary U (posSemidef_diagonal_ofReal d₀ fun i => by dsimp [d₀]; split_ifs <;> norm_num)
  have hP₀_tr : (P₀.trace).re ≤ k := by
    dsimp only [P₀]
    rw [trace_conj_unitary, Matrix.trace_diagonal]
    simp only [Complex.re_sum, Complex.ofReal_re, d₁]
    rw [← Equiv.sum_comp e]
    simp only [Equiv.symm_apply_apply, Finset.sum_boole]
    exact_mod_cast filter_lt_card_le (Fintype.card n) k
  have hP₀_val : (Matrix.trace (P₀ * ρ)).re =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card n) => j.val < k), lam (e j) := by
    rw [htr_P P₀]
    have hdiag : (U : Matrix n n ℂ)ᴴ * P₀ * (U : Matrix n n ℂ) =
        Matrix.diagonal (fun i => (d₁ i : ℂ)) := by
      dsimp only [P₀]
      calc _ = ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
            Matrix.diagonal (fun i => (d₁ i : ℂ)) *
            ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [unitary_conjTranspose_mul, Matrix.one_mul, Matrix.mul_one]
    rw [hdiag]
    simp only [Matrix.diagonal_apply_eq, Complex.ofReal_re, d₁, Equiv.symm_apply_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hub : ∀ r ∈ { r : ℝ | ∃ P : Matrix n n ℂ, P.PosSemidef ∧ (1 - P).PosSemidef ∧
      (P.trace).re ≤ k ∧ r = (Matrix.trace (P * ρ)).re },
      r ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card n) => j.val < k), lam (e j) := by
    rintro r ⟨P, hP, h1P, hPtr, rfl⟩
    rw [htr_P P]
    let α : Fin (Fintype.card n) → ℝ := fun j =>
      (((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)) (e j) (e j)).re
    have hα0 : ∀ j, 0 ≤ α j := fun j =>
      posSemidef_diag_re_nonneg (posSemidef_conjTranspose_unitary U hP) (e j)
    have hα1 : ∀ j, α j ≤ 1 := by
      intro j
      have h := posSemidef_diag_re_nonneg (posSemidef_conjTranspose_unitary U h1P) (e j)
      have heq : (U : Matrix n n ℂ)ᴴ * (1 - P) * (U : Matrix n n ℂ) =
          1 - (U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, unitary_conjTranspose_mul]
      rw [heq, Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at h
      linarith
    have hαsum : ∑ j, α j ≤ k := by
      have heq : ∑ j, α j = (P.trace).re := by
        dsimp only [α]
        rw [Equiv.sum_comp e (fun i => (((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)) i i).re),
          ← Complex.re_sum]
        change (((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)).trace).re = (P.trace).re
        rw [trace_conjTranspose_unitary]
      linarith
    exact kyFan_1d_bound (lam ∘ e) α he (fun j => hρ.eigenvalues_nonneg (e j)) hα0 hα1 k hαsum
  unfold kyFan
  refine le_antisymm ?_ ?_
  · exact csSup_le ⟨_, P₀, hP₀_psd, h1P₀_psd, hP₀_tr, rfl⟩ hub
  · rw [← hP₀_val]
    exact le_csSup ⟨_, hub⟩ ⟨P₀, hP₀_psd, h1P₀_psd, hP₀_tr, rfl⟩
private lemma kyFan_bddAbove {n : Type} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (k : ℕ) :
    BddAbove { r : ℝ | ∃ P : Matrix n n ℂ, P.PosSemidef ∧ (1 - P).PosSemidef ∧
      (P.trace).re ≤ k ∧ r = (Matrix.trace (P * ρ)).re } := by
  obtain ⟨e, he⟩ := exists_antitone_equiv hρ.isHermitian.eigenvalues
  refine ⟨kyFan ρ k, ?_⟩
  rw [kyFan_eq_sum_top_eigenvalues hρ k e he]
  rintro r ⟨P, hP, h1P, hPtr, rfl⟩
  let U := hρ.isHermitian.eigenvectorUnitary
  let lam := hρ.isHermitian.eigenvalues
  have hspec : ρ = (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (lam i : ℂ)) * (U : Matrix n n ℂ)ᴴ :=
    spectral_decomp hρ.isHermitian
  have htr : (Matrix.trace (P * ρ)).re =
      ∑ j : Fin (Fintype.card n),
        (((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)) (e j) (e j)).re * lam (e j) := by
    have h1 : Matrix.trace (P * ρ) =
        Matrix.trace (((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)) *
          Matrix.diagonal (fun i => (lam i : ℂ))) := by
      conv_lhs => rw [hspec]
      calc Matrix.trace (P * ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (lam i : ℂ)) * (U : Matrix n n ℂ)ᴴ))
          = Matrix.trace ((P * ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (lam i : ℂ)))) * (U : Matrix n n ℂ)ᴴ) := by
            rw [← Matrix.mul_assoc]
        _ = Matrix.trace ((U : Matrix n n ℂ)ᴴ * (P * ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (lam i : ℂ))))) :=
            Matrix.trace_mul_comm _ _
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact (Equiv.sum_comp e _).symm
  rw [htr]
  let α : Fin (Fintype.card n) → ℝ := fun j =>
    (((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)) (e j) (e j)).re
  have hα0 : ∀ j, 0 ≤ α j := fun j =>
    posSemidef_diag_re_nonneg (posSemidef_conjTranspose_unitary U hP) (e j)
  have hα1 : ∀ j, α j ≤ 1 := by
    intro j
    have h := posSemidef_diag_re_nonneg (posSemidef_conjTranspose_unitary U h1P) (e j)
    have heq : (U : Matrix n n ℂ)ᴴ * (1 - P) * (U : Matrix n n ℂ) =
        1 - (U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, unitary_conjTranspose_mul]
    rw [heq, Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at h
    linarith
  have hαsum : ∑ j, α j ≤ k := by
    have heq : ∑ j, α j = (P.trace).re := by
      dsimp only [α]
      rw [Equiv.sum_comp e (fun i => (((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)) i i).re),
        ← Complex.re_sum]
      change (((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)).trace).re = (P.trace).re
      rw [trace_conjTranspose_unitary]
    linarith
  exact kyFan_1d_bound (lam ∘ e) α he (fun j => hρ.eigenvalues_nonneg (e j)) hα0 hα1 k hαsum
private lemma trace_mul_le_kyFan {n : Type} [Fintype n] [DecidableEq n]
    {ρ P : Matrix n n ℂ} (hρ : ρ.PosSemidef) (k : ℕ)
    (hP : P.PosSemidef) (h1P : (1 - P).PosSemidef) (hPtr : (P.trace).re ≤ k) :
    (Matrix.trace (P * ρ)).re ≤ kyFan ρ k :=
  le_csSup (kyFan_bddAbove hρ k) ⟨P, hP, h1P, hPtr, rfl⟩
private lemma kyFan_subadditive {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n]
    (ρ : ι → Matrix n n ℂ) (hρ : ∀ i, (ρ i).PosSemidef) (k : ℕ) :
    kyFan (∑ i, ρ i) k ≤ ∑ i, kyFan (ρ i) k := by
  have hsum_psd : (∑ i, ρ i).PosSemidef := posSemidef_sum Finset.univ ρ (fun i _ => hρ i)
  unfold kyFan
  refine csSup_le ⟨0, 0, Matrix.PosSemidef.zero, by simpa using Matrix.PosSemidef.one,
    by simp, by simp⟩ ?_
  rintro r ⟨P, hP, h1P, hPtr, rfl⟩
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  exact Finset.sum_le_sum fun i _ => trace_mul_le_kyFan (hρ i) k hP h1P hPtr
private lemma kyFan_smul_nonneg {n : Type} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) {c : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    kyFan ((c : ℂ) • ρ) k = c * kyFan ρ k := by
  have hcρ : ((c : ℂ) • ρ).PosSemidef := hρ.smul (ofReal_nonneg_complex hc)
  refine le_antisymm ?_ ?_
  · unfold kyFan
    refine csSup_le ⟨0, 0, Matrix.PosSemidef.zero, by simpa using Matrix.PosSemidef.one,
      by simp, by simp⟩ ?_
    rintro r ⟨P, hP, h1P, hPtr, rfl⟩
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_left (trace_mul_le_kyFan hρ k hP h1P hPtr) hc
  · by_cases hc0 : c = 0
    · subst hc0
      rw [zero_mul]
      simpa using trace_mul_le_kyFan hcρ k Matrix.PosSemidef.zero
        (by simpa using Matrix.PosSemidef.one) (by simp)
    · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      rw [← le_div_iff₀' hcpos]
      unfold kyFan
      refine csSup_le ⟨0, 0, Matrix.PosSemidef.zero, by simpa using Matrix.PosSemidef.one,
        by simp, by simp⟩ ?_
      rintro r ⟨P, hP, h1P, hPtr, rfl⟩
      rw [le_div_iff₀' hcpos]
      have hle := trace_mul_le_kyFan hcρ k hP h1P hPtr
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hle
      exact hle
private lemma kyFan_transpose {n : Type} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (k : ℕ) :
    kyFan ρᵀ k = kyFan ρ k := by
  have hle : ∀ (A : Matrix n n ℂ), A.PosSemidef → kyFan Aᵀ k ≤ kyFan A k := by
    intro A hA
    unfold kyFan
    refine csSup_le ⟨0, 0, Matrix.PosSemidef.zero, by simpa using Matrix.PosSemidef.one,
      by simp, by simp⟩ ?_
    rintro r ⟨P, hP, h1P, hPtr, rfl⟩
    have hPt : Pᵀ.PosSemidef := posSemidef_transpose hP
    have h1Pt : (1 - Pᵀ).PosSemidef := by
      have : 1 - Pᵀ = (1 - P)ᵀ := by rw [Matrix.transpose_sub, Matrix.transpose_one]
      rw [this]; exact posSemidef_transpose h1P
    have hPt_tr : (Pᵀ.trace).re ≤ k := by rwa [Matrix.trace_transpose]
    have htr : (Matrix.trace (P * Aᵀ)).re = (Matrix.trace (Pᵀ * A)).re := by
      rw [← Matrix.trace_transpose (P * Aᵀ), Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.trace_mul_comm]
    rw [htr]
    exact trace_mul_le_kyFan hA k hPt h1Pt hPt_tr
  exact le_antisymm (hle ρ hρ) (by simpa using hle ρᵀ (posSemidef_transpose hρ))
private lemma kyFan_mul_conjTranspose_le {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (M : Matrix a b ℂ) (k : ℕ) :
    kyFan (M * Mᴴ) k ≤ kyFan (Mᴴ * M) k := by
  have hA : (M * Mᴴ).PosSemidef := by
    have : M * Mᴴ = (Mᴴ)ᴴ * Mᴴ := by rw [Matrix.conjTranspose_conjTranspose]
    rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self Mᴴ
  have hB : (Mᴴ * M).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  obtain ⟨e, he⟩ := exists_antitone_equiv hA.isHermitian.eigenvalues
  rw [kyFan_eq_sum_top_eigenvalues hA k e he]
  let U := hA.isHermitian.eigenvectorUnitary
  let lam := hA.isHermitian.eigenvalues
  have hspec : M * Mᴴ = (U : Matrix a a ℂ) * Matrix.diagonal (fun i => (lam i : ℂ)) * (U : Matrix a a ℂ)ᴴ :=
    spectral_decomp hA.isHermitian
  let S := (Finset.univ.filter (fun j : Fin (Fintype.card a) => j.val < k)).filter (fun j => 0 < lam (e j))
  have hsum_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card a) => j.val < k), lam (e j) =
      ∑ j ∈ S, lam (e j) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hjS => ?_
    have hnot : ¬(0 < lam (e j)) := by simpa [S, hj] using hjS
    exact le_antisymm (not_lt.mp hnot) (hA.eigenvalues_nonneg (e j))
  rw [hsum_eq]
  let u : Fin (Fintype.card a) → a → ℂ := fun j x => (U : Matrix a a ℂ) x (e j)
  have hu_ortho : ∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0 := by
    intro i j
    have h := congr_fun (congr_fun (unitary_conjTranspose_mul U) (e i)) (e j)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      e.injective.eq_iff] at h
    exact h
  have hu_eig : ∀ j, (M * Mᴴ) *ᵥ u j = (lam (e j) : ℂ) • u j := by
    intro j
    ext x
    have h1 : (M * Mᴴ) * (U : Matrix a a ℂ) = (U : Matrix a a ℂ) * Matrix.diagonal (fun i => (lam i : ℂ)) := by
      rw [hspec, Matrix.mul_assoc, Matrix.mul_assoc, unitary_conjTranspose_mul, Matrix.mul_one]
    have h2 := congr_fun (congr_fun h1 x) (e j)
    rw [Matrix.mul_diagonal] at h2
    simpa [u, Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm] using h2
  let v : Fin (Fintype.card a) → b → ℂ := fun j =>
    (((Real.sqrt (lam (e j)))⁻¹ : ℝ) : ℂ) • (Mᴴ *ᵥ u j)
  have hv_ortho : ∀ i ∈ S, ∀ j ∈ S, star (v i) ⬝ᵥ v j = if i = j then 1 else 0 := by
    intro i hi j hj
    have hi_pos : 0 < lam (e i) := (Finset.mem_filter.mp hi).2
    have hj_pos : 0 < lam (e j) := (Finset.mem_filter.mp hj).2
    have hdot : star (Mᴴ *ᵥ u i) ⬝ᵥ (Mᴴ *ᵥ u j) = star (u i) ⬝ᵥ ((M * Mᴴ) *ᵥ u j) := by
      rw [← Matrix.mulVec_mulVec]
      let w := Mᴴ *ᵥ u j
      change star (Mᴴ *ᵥ u i) ⬝ᵥ w = star (u i) ⬝ᵥ (M *ᵥ w)
      simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
        Finset.mul_sum, Finset.sum_mul, star_sum, star_mul', star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    dsimp only [v]
    simp only [Pi.smul_apply, smul_eq_mul, dotProduct, Pi.star_apply, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    have hpull : ∑ y : b, (((Real.sqrt (lam (e i)))⁻¹ : ℝ) : ℂ) * starRingEnd ℂ ((Mᴴ *ᵥ u i) y) *
        ((((Real.sqrt (lam (e j)))⁻¹ : ℝ) : ℂ) * (Mᴴ *ᵥ u j) y) =
        (((Real.sqrt (lam (e i)))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (lam (e j)))⁻¹ : ℝ) : ℂ) *
          (star (Mᴴ *ᵥ u i) ⬝ᵥ (Mᴴ *ᵥ u j)) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hpull, hdot, hu_eig j, dotProduct_smul, hu_ortho i j]
    split_ifs with hij
    · subst hij
      simp only [smul_eq_mul, mul_one, ← Complex.ofReal_mul]
      have hsq : (Real.sqrt (lam (e i)))⁻¹ * (Real.sqrt (lam (e i)))⁻¹ * lam (e i) = 1 := by
        rw [← mul_inv, Real.mul_self_sqrt hi_pos.le, inv_mul_cancel₀ hi_pos.ne']
      rw [hsq, Complex.ofReal_one]
    · simp
  let Q : Matrix b b ℂ := ∑ j ∈ S, pureState (v j)
  have hQ_psd : Q.PosSemidef := posSemidef_sum S (fun j => pureState (v j)) (fun j _ => posSemidef_pureState _)
  have hQ_herm : Qᴴ = Q := hQ_psd.isHermitian.eq
  have hQ_idem : Q * Q = Q := by
    dsimp only [Q]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum]
    rw [Finset.sum_eq_single i]
    · ext x y
      simp only [Matrix.mul_apply, pureState, Matrix.vecMulVec_apply, Pi.star_apply]
      have hpull : ∑ z : b, v i x * star (v i z) * (v i z * star (v i y)) =
          v i x * (star (v i) ⬝ᵥ v i) * star (v i y) := by
        simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ => by ring
      rw [hpull, hv_ortho i hi i hi, if_pos rfl, mul_one]
    · intro j hj hji
      ext x y
      simp only [Matrix.mul_apply, pureState, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.zero_apply]
      have hpull : ∑ z : b, v i x * star (v i z) * (v j z * star (v j y)) =
          v i x * (star (v i) ⬝ᵥ v j) * star (v j y) := by
        simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ => by ring
      rw [hpull, hv_ortho i hi j hj, if_neg (Ne.symm hji), mul_zero, zero_mul]
    · intro hnot; exact absurd hi hnot
  have h1Q_psd : (1 - Q).PosSemidef := by
    have heq : 1 - Q = (1 - Q)ᴴ * (1 - Q) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQ_herm, Matrix.sub_mul,
        Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hQ_idem]
      abel
    rw [heq]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hQ_tr : (Q.trace).re ≤ k := by
    dsimp only [Q]
    rw [Matrix.trace_sum, Complex.re_sum]
    have hterm : ∀ j ∈ S, ((pureState (v j)).trace).re = 1 := by
      intro j hj
      have h1 : (pureState (v j)).trace = star (v j) ⬝ᵥ v j := by
        simp [Matrix.trace, Matrix.diag_apply, pureState, Matrix.vecMulVec_apply, dotProduct, mul_comm]
      rw [h1, hv_ortho j hj j hj, if_pos rfl, Complex.one_re]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hScard : S.card ≤ k :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (filter_lt_card_le (Fintype.card a) k)
    exact_mod_cast hScard
  have hQ_val : (Matrix.trace (Q * (Mᴴ * M))).re = ∑ j ∈ S, lam (e j) := by
    dsimp only [Q]
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_pos : 0 < lam (e j) := (Finset.mem_filter.mp hj).2
    have htr1 : Matrix.trace (pureState (v j) * (Mᴴ * M)) = star (v j) ⬝ᵥ ((Mᴴ * M) *ᵥ v j) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState, Matrix.vecMulVec_apply,
        dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [htr1]
    have hMv : (Mᴴ * M) *ᵥ v j = (lam (e j) : ℂ) • v j := by
      dsimp only [v]
      rw [Matrix.mulVec_smul]
      have h1 : (Mᴴ * M) *ᵥ (Mᴴ *ᵥ u j) = Mᴴ *ᵥ ((M * Mᴴ) *ᵥ u j) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [h1, hu_eig j, Matrix.mulVec_smul, smul_comm]
    rw [hMv, dotProduct_smul, hv_ortho j hj j hj, if_pos rfl, smul_eq_mul, mul_one, Complex.ofReal_re]
  rw [← hQ_val]
  exact trace_mul_le_kyFan hB k hQ_psd h1Q_psd hQ_tr
private lemma kyFan_mul_conjTranspose_eq {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (M : Matrix a b ℂ) (k : ℕ) :
    kyFan (M * Mᴴ) k = kyFan (Mᴴ * M) k :=
  le_antisymm (kyFan_mul_conjTranspose_le M k)
    (by simpa [Matrix.conjTranspose_conjTranspose] using kyFan_mul_conjTranspose_le Mᴴ k)
private def redA {a b : Type} [Fintype b] (ψ : a × b → ℂ) : Matrix a a ℂ :=
  Matrix.of fun i j => ∑ k, ψ (i, k) * star (ψ (j, k))
private def redB {a b : Type} [Fintype a] (ψ : a × b → ℂ) : Matrix b b ℂ :=
  Matrix.of fun k l => ∑ i, ψ (i, k) * star (ψ (i, l))
private lemma redA_eq_mul_conjTranspose {a b : Type} [Fintype b] (ψ : a × b → ℂ) :
    redA ψ = (Matrix.of fun i k => ψ (i, k)) * (Matrix.of fun i k => ψ (i, k))ᴴ := by
  ext i j; simp [redA, Matrix.mul_apply, Matrix.conjTranspose_apply]
private lemma redB_eq_conjTranspose_mul_transpose {a b : Type} [Fintype a] (ψ : a × b → ℂ) :
    redB ψ = ((Matrix.of fun i k => ψ (i, k))ᴴ * (Matrix.of fun i k => ψ (i, k)))ᵀ := by
  ext k l; simp [redB, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]
private lemma redA_posSemidef {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    (ψ : a × b → ℂ) : (redA ψ).PosSemidef := by
  rw [redA_eq_mul_conjTranspose]
  have h : (Matrix.of fun i k => ψ (i, k)) * (Matrix.of fun i k => ψ (i, k))ᴴ =
      ((Matrix.of fun i k => ψ (i, k))ᴴ)ᴴ * (Matrix.of fun i k => ψ (i, k))ᴴ := by
    rw [Matrix.conjTranspose_conjTranspose]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _
private lemma redB_posSemidef {a b : Type} [Fintype a] [Fintype b] [DecidableEq b]
    (ψ : a × b → ℂ) : (redB ψ).PosSemidef := by
  rw [redB_eq_conjTranspose_mul_transpose]
  exact posSemidef_transpose (Matrix.posSemidef_conjTranspose_mul_self _)
private lemma kyFan_redA_eq_redB {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ψ : a × b → ℂ) (k : ℕ) :
    kyFan (redA ψ) k = kyFan (redB ψ) k := by
  rw [redA_eq_mul_conjTranspose, redB_eq_conjTranspose_mul_transpose,
    kyFan_transpose (Matrix.posSemidef_conjTranspose_mul_self _),
    kyFan_mul_conjTranspose_eq]
private lemma sum_redB_alice_meas {x y x' : Type} [Fintype x] [DecidableEq x]
    [Fintype y] [DecidableEq y] [Fintype x'] [DecidableEq x']
    (KA : ℕ) (V : Fin KA → Matrix x' x ℂ) (hV : ∑ i, (V i)ᴴ * V i = 1) (ψ : x × y → ℂ) :
    ∑ i, redB ((V i ⊗ₖ (1 : Matrix y y ℂ)) *ᵥ ψ) = redB ψ := by
  ext y₁ y₂
  simp only [Matrix.sum_apply, redB, Matrix.of_apply, Matrix.mulVec, dotProduct,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hsimp : ∀ (i : Fin KA) (x'₀ : x') (y₀ : y),
      (∑ z : x × y, (V i x'₀ z.1 * if y₀ = z.2 then (1 : ℂ) else 0) * ψ z) =
      ∑ x₀ : x, V i x'₀ x₀ * ψ (x₀, y₀) := by
    intro i x'₀ y₀
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₀ _ => ?_
    simp [mul_ite, ite_mul]
  simp_rw [hsimp]
  calc ∑ i : Fin KA, ∑ x'₀ : x',
        (∑ x₁ : x, V i x'₀ x₁ * ψ (x₁, y₁)) * star (∑ x₂ : x, V i x'₀ x₂ * ψ (x₂, y₂))
      = ∑ i : Fin KA, ∑ x'₀ : x', ∑ x₁ : x, ∑ x₂ : x,
          (star (V i x'₀ x₂) * V i x'₀ x₁) * (ψ (x₁, y₁) * star (ψ (x₂, y₂))) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x'₀ _ => ?_
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₂ _ => ?_
        rw [star_mul]; ring
    _ = ∑ x₁ : x, ∑ x₂ : x,
          (∑ i : Fin KA, ((V i)ᴴ * V i) x₂ x₁) * (ψ (x₁, y₁) * star (ψ (x₂, y₂))) := by
        simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        trans ∑ x'₀ : x', ∑ x₁ : x, ∑ x₂ : x, ∑ i : Fin KA,
            star (V i x'₀ x₂) * V i x'₀ x₁ * (ψ (x₁, y₁) * star (ψ (x₂, y₂)))
        · refine Finset.sum_congr rfl fun x'₀ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₂ _ => Finset.sum_comm
    _ = ∑ x₁ : x, ∑ x₂ : x, (1 : Matrix x x ℂ) x₂ x₁ * (ψ (x₁, y₁) * star (ψ (x₂, y₂))) := by
        refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
        have h := congr_fun (congr_fun hV x₂) x₁
        simp only [Matrix.sum_apply] at h
        rw [h]
    _ = ∑ x₁ : x, ψ (x₁, y₁) * star (ψ (x₁, y₂)) := by
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        simp [Matrix.one_apply]
private lemma sum_redA_bob_meas {x y y' : Type} [Fintype x] [DecidableEq x]
    [Fintype y] [DecidableEq y] [Fintype y'] [DecidableEq y']
    (KB : ℕ) (W : Fin KB → Matrix y' y ℂ) (hW : ∑ j, (W j)ᴴ * W j = 1) (ψ : x × y → ℂ) :
    ∑ j, redA (((1 : Matrix x x ℂ) ⊗ₖ W j) *ᵥ ψ) = redA ψ := by
  ext x₁ x₂
  simp only [Matrix.sum_apply, redA, Matrix.of_apply, Matrix.mulVec, dotProduct,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hsimp : ∀ (j : Fin KB) (x₀ : x) (y'₀ : y'),
      (∑ z : x × y, ((if x₀ = z.1 then (1 : ℂ) else 0) * W j y'₀ z.2) * ψ z) =
      ∑ y₀ : y, W j y'₀ y₀ * ψ (x₀, y₀) := by
    intro j x₀ y'₀
    rw [Fintype.sum_prod_type]
    simp [ite_mul, Finset.sum_ite_eq']
  simp_rw [hsimp]
  calc ∑ j : Fin KB, ∑ y'₀ : y',
        (∑ y₁ : y, W j y'₀ y₁ * ψ (x₁, y₁)) * star (∑ y₂ : y, W j y'₀ y₂ * ψ (x₂, y₂))
      = ∑ j : Fin KB, ∑ y'₀ : y', ∑ y₁ : y, ∑ y₂ : y,
          (star (W j y'₀ y₂) * W j y'₀ y₁) * (ψ (x₁, y₁) * star (ψ (x₂, y₂))) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y'₀ _ => ?_
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y₂ _ => ?_
        rw [star_mul]; ring
    _ = ∑ y₁ : y, ∑ y₂ : y,
          (∑ j : Fin KB, ((W j)ᴴ * W j) y₂ y₁) * (ψ (x₁, y₁) * star (ψ (x₂, y₂))) := by
        simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        trans ∑ y'₀ : y', ∑ y₁ : y, ∑ y₂ : y, ∑ j : Fin KB,
            star (W j y'₀ y₂) * W j y'₀ y₁ * (ψ (x₁, y₁) * star (ψ (x₂, y₂)))
        · refine Finset.sum_congr rfl fun y'₀ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y₂ _ => Finset.sum_comm
    _ = ∑ y₁ : y, ∑ y₂ : y, (1 : Matrix y y ℂ) y₂ y₁ * (ψ (x₁, y₁) * star (ψ (x₂, y₂))) := by
        refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
        have h := congr_fun (congr_fun hW y₂) y₁
        simp only [Matrix.sum_apply] at h
        rw [h]
    _ = ∑ y₁ : y, ψ (x₁, y₁) * star (ψ (x₂, y₁)) := by
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        simp [Matrix.one_apply]
private lemma exists_convex_perm_of_majorizes {M : ℕ} (p q : Fin M → ℝ)
    (hpa : Antitone p) (hqa : Antitone q)
    (hsum : ∑ i, p i = ∑ i, q i)
    (hmaj : ∀ k : ℕ, k ≤ M →
      (∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < k), p i) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < k), q i) :
    ∃ (R : ℕ) (t : Fin R → ℝ) (π : Fin R → Equiv.Perm (Fin M)),
      (∀ r, 0 ≤ t r) ∧ (∑ r, t r = 1) ∧ ∀ m, p m = ∑ r, t r * q (π r m) := by
  suffices h : ∀ N : ℕ, ∀ (q : Fin M → ℝ),
      Antitone q → (∑ i, p i = ∑ i, q i) →
      (∀ k : ℕ, k ≤ M →
        (∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < k), p i) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < k), q i) →
      (Finset.univ.filter (fun i : Fin M => p i ≠ q i)).card ≤ N →
      ∃ (R : ℕ) (t : Fin R → ℝ) (π : Fin R → Equiv.Perm (Fin M)),
        (∀ r, 0 ≤ t r) ∧ (∑ r, t r = 1) ∧ ∀ m, p m = ∑ r, t r * q (π r m) by
    exact h M q hqa hsum hmaj (Finset.card_le_univ _ |>.trans (by simp))
  intro N
  induction N with
  | zero =>
    intro q _ _ _ hcard
    have hempty : Finset.univ.filter (fun i : Fin M => p i ≠ q i) = ∅ :=
      Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    have hpq : ∀ m, p m = q m := by
      intro m
      by_contra hne
      have : m ∈ Finset.univ.filter (fun i : Fin M => p i ≠ q i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ m, hne⟩
      rw [hempty] at this
      exact Finset.notMem_empty m this
    exact ⟨1, fun _ => 1, fun _ => Equiv.refl _, fun _ => by norm_num, by simp, fun m => by simp [hpq m]⟩
  | succ N ih =>
    intro q hqa hsum hmaj hcard
    by_cases hpq : p = q
    · subst hpq
      exact ⟨1, fun _ => 1, fun _ => Equiv.refl _, fun _ => by norm_num, by simp, fun m => by simp⟩
    · 
      have hgt_ne : (Finset.univ.filter (fun m : Fin M => q m < p m)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hle : ∀ m, p m ≤ q m := by
          intro m
          by_contra hlt
          have : m ∈ Finset.univ.filter (fun m : Fin M => q m < p m) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ m, not_le.mp hlt⟩
          rw [hempty] at this
          exact Finset.notMem_empty m this
        have heq := (Finset.sum_eq_sum_iff_of_le (fun m _ => hle m)).mp hsum
        exact hpq (funext fun m => heq m (Finset.mem_univ m))
      let k := (Finset.univ.filter (fun m : Fin M => q m < p m)).min' hgt_ne
      have hk_gt : q k < p k := (Finset.mem_filter.mp (Finset.min'_mem _ hgt_ne)).2
      have hk_min : ∀ m : Fin M, m < k → p m ≤ q m := by
        intro m hm
        by_contra hlt
        have hmem : m ∈ Finset.univ.filter (fun m : Fin M => q m < p m) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ m, not_le.mp hlt⟩
        exact absurd (Finset.min'_le _ m hmem) (not_le.mpr hm)

      have hlt_ne : (Finset.univ.filter (fun m : Fin M => m < k ∧ p m < q m)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have heq_lt : ∀ m : Fin M, m.val < k.val → p m = q m := by
          intro m hm
          have hmk : m < k := hm
          have hle := hk_min m hmk
          by_contra hne
          have hmem : m ∈ Finset.univ.filter (fun m : Fin M => m < k ∧ p m < q m) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmk, lt_of_le_of_ne hle hne⟩
          rw [hempty] at hmem
          exact Finset.notMem_empty m hmem
        have hsplit : ∀ f : Fin M → ℝ,
            ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < k.val + 1), f i =
            (∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < k.val), f i) + f k := by
          intro f
          have hins : Finset.univ.filter (fun i : Fin M => i.val < k.val + 1) =
              insert k (Finset.univ.filter (fun i : Fin M => i.val < k.val)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]
            omega
          rw [hins, Finset.sum_insert (by simp), add_comm]
        have hmaj_k := hmaj (k.val + 1) k.isLt
        rw [hsplit p, hsplit q] at hmaj_k
        have hsum_lt : ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < k.val), p i =
            ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < k.val), q i :=
          Finset.sum_congr rfl fun i hi => heq_lt i (Finset.mem_filter.mp hi).2
        linarith
      let j := (Finset.univ.filter (fun m : Fin M => m < k ∧ p m < q m)).max' hlt_ne
      have hj_mem := Finset.mem_filter.mp (Finset.max'_mem _ hlt_ne)
      have hjk : j < k := hj_mem.2.1
      have hj_lt : p j < q j := hj_mem.2.2
      have hmid : ∀ m : Fin M, j < m → m < k → p m = q m := by
        intro m hjm hmk
        have hle := hk_min m hmk
        by_contra hne
        have hmem : m ∈ Finset.univ.filter (fun m : Fin M => m < k ∧ p m < q m) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmk, lt_of_le_of_ne hle hne⟩
        exact absurd (Finset.le_max' _ m hmem) (not_le.mpr hjm)
      let δ := min (q j - p j) (p k - q k)
      have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hj_lt) (sub_pos.mpr hk_gt)
      have hδ_j : δ ≤ q j - p j := min_le_left _ _
      have hδ_k : δ ≤ p k - q k := min_le_right _ _
      have hpjk : p k ≤ p j := hpa hjk.le
      have hqjk : 0 < q j - q k := by linarith
      let lam := δ / (q j - q k)
      have hlam0 : 0 ≤ lam := div_nonneg hδ_pos.le hqjk.le
      have hlam1 : lam ≤ 1 := by
        dsimp only [lam]
        rw [div_le_one hqjk]
        linarith
      let q' : Fin M → ℝ := fun m => (1 - lam) * q m + lam * q (Equiv.swap j k m)
      have hq'_j : q' j = q j - δ := by
        dsimp only [q', lam]
        rw [Equiv.swap_apply_left]
        field_simp [hqjk.ne']
        ring
      have hq'_k : q' k = q k + δ := by
        dsimp only [q', lam]
        rw [Equiv.swap_apply_right]
        field_simp [hqjk.ne']
        ring
      have hq'_other : ∀ m : Fin M, m ≠ j → m ≠ k → q' m = q m := by
        intro m hmj hmk
        dsimp only [q']
        rw [Equiv.swap_apply_of_ne_of_ne hmj hmk]
        ring
      have hq'_anti : Antitone q' := by
        intro x y hxy
        by_cases heq : x = y
        · subst heq; exact le_rfl
        have hlt : x < y := lt_of_le_of_ne hxy heq
        by_cases hxj : x = j
        · subst hxj
          by_cases hyk : y = k
          · subst hyk; linarith
          · rw [hq'_other y (ne_of_gt hlt) hyk]
            rcases lt_or_gt_of_ne hyk with hlt_yk | hgt_yk
            · have := hmid y hlt hlt_yk
              have := hpa hlt.le
              linarith
            · have := hqa hgt_yk.le
              linarith
        · by_cases hxk : x = k
          · subst hxk
            have hyj : y ≠ j := ne_of_gt (lt_trans hjk hlt)
            rw [hq'_other y hyj (ne_of_gt hlt)]
            have := hqa hlt.le
            linarith
          · rw [hq'_other x hxj hxk]
            by_cases hyj : y = j
            · subst hyj
              have := hqa hlt.le
              linarith
            · by_cases hyk : y = k
              · subst hyk
                rcases lt_or_gt_of_ne hxj with hlt_xj | hgt_xj
                · have := hqa hlt_xj.le
                  linarith
                · have := hmid x hgt_xj hlt
                  have := hpa hlt.le
                  linarith
              · rw [hq'_other y hyj hyk]
                exact hqa hlt.le
      have hq'_sum : ∑ i, p i = ∑ i, q' i := by
        rw [hsum]
        dsimp only [q']
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Equiv.sum_comp (Equiv.swap j k) q]
        ring
      have hq'_maj : ∀ r : ℕ, r ≤ M →
          (∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < r), p i) ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < r), q' i := by
        intro r hr
        by_cases hrj : r ≤ j.val
        · have heq : ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < r), q' i =
              ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < r), q i := by
            refine Finset.sum_congr rfl fun m hm => ?_
            have hmr : m.val < r := (Finset.mem_filter.mp hm).2
            have hmj : m ≠ j := fun h => by subst h; omega
            have hmk : m ≠ k := fun h => by subst h; have : j.val < k.val := hjk; omega
            exact hq'_other m hmj hmk
          rw [heq]; exact hmaj r hr
        · push_neg at hrj
          by_cases hrk : k.val < r
          · have hj_in : j ∈ Finset.univ.filter (fun i : Fin M => i.val < r) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ j, hrj⟩
            have hk_in : k ∈ Finset.univ.filter (fun i : Fin M => i.val < r) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ k, hrk⟩
            have heq : ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < r), q' i =
                ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < r), q i := by
              have hdiff : ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < r), (q' i - q i) = 0 := by
                have hsupp : ∀ m ∈ Finset.univ.filter (fun i : Fin M => i.val < r),
                    m ∉ ({j, k} : Finset (Fin M)) → q' m - q m = 0 := by
                  intro m _ hm
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
                  rw [hq'_other m hm.1 hm.2, sub_self]
                rw [← Finset.sum_subset (by
                  intro m hm
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                  rcases hm with rfl | rfl <;> assumption) hsupp,
                  Finset.sum_pair (ne_of_lt hjk), hq'_j, hq'_k]
                ring
              rw [Finset.sum_sub_distrib] at hdiff
              linarith
            rw [heq]; exact hmaj r hr
          · push_neg at hrk

            have hj_in : j ∈ Finset.univ.filter (fun i : Fin M => i.val < r) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ j, hrj⟩
            have hq'_diff : ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < r), q' i =
                (∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < r), q i) - δ := by
              have hdiff : ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < r), (q' i - q i) = -δ := by
                rw [Finset.sum_eq_single j]
                · rw [hq'_j]; ring
                · intro m hm hmj
                  have hmk : m ≠ k := fun h => by
                    subst h
                    have := (Finset.mem_filter.mp hm).2
                    omega
                  rw [hq'_other m hmj hmk, sub_self]
                · intro hnot; exact absurd hj_in hnot
              rw [Finset.sum_sub_distrib] at hdiff
              linarith
            rw [hq'_diff]

            have hmaj_j := hmaj j.val (le_of_lt j.isLt)
            have hdecomp : ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < r), (q i - p i) =
                (∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < j.val), (q i - p i)) + (q j - p j) := by
              have hsub : insert j (Finset.univ.filter (fun i : Fin M => i.val < j.val)) ⊆
                  Finset.univ.filter (fun i : Fin M => i.val < r) := by
                intro m hm
                simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
                rcases hm with rfl | hmj
                · exact hrj
                · omega
              rw [← Finset.sum_subset hsub]
              · rw [Finset.sum_insert (by simp), add_comm]
              · intro m hm hnot
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
                simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
                  not_or, not_lt] at hnot
                have hjm : j < m := lt_of_le_of_ne (Fin.mk_le_mk.mpr hnot.2) (Ne.symm hnot.1)
                have hmk : m < k := Fin.mk_lt_mk.mpr (lt_of_lt_of_le hm hrk)
                rw [hmid m hjm hmk, sub_self]
            rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hdecomp
            linarith
      have hcard' : (Finset.univ.filter (fun i : Fin M => p i ≠ q' i)).card ≤ N := by
        have hss : Finset.univ.filter (fun i : Fin M => p i ≠ q' i) ⊂
            Finset.univ.filter (fun i : Fin M => p i ≠ q i) := by
          rw [Finset.ssubset_iff_subset_ne]
          constructor
          · intro m hm
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
            intro hpqm
            apply hm
            by_cases hmj : m = j
            · subst hmj; linarith
            · by_cases hmk : m = k
              · subst hmk; linarith
              · rw [hq'_other m hmj hmk, hpqm]
          · intro heq
            rcases le_total (q j - p j) (p k - q k) with hjk_min | hkj_min
            · have hδeq : δ = q j - p j := min_eq_left hjk_min
              have hq'j_eq : p j = q' j := by linarith
              have hj_in_q : j ∈ Finset.univ.filter (fun i : Fin M => p i ≠ q i) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ j, ne_of_lt hj_lt⟩
              rw [← heq] at hj_in_q
              exact (Finset.mem_filter.mp hj_in_q).2 hq'j_eq
            · have hδeq : δ = p k - q k := min_eq_right hkj_min
              have hq'k_eq : p k = q' k := by linarith
              have hk_in_q : k ∈ Finset.univ.filter (fun i : Fin M => p i ≠ q i) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ k, ne_of_gt hk_gt⟩
              rw [← heq] at hk_in_q
              exact (Finset.mem_filter.mp hk_in_q).2 hq'k_eq
        have hlt_card := Finset.card_lt_card hss
        omega
      obtain ⟨R, t, π, ht0, htsum, hp_eq⟩ := ih q' hq'_anti hq'_sum hq'_maj hcard'
      let e := (finSumFinEquiv (m := R) (n := R)).symm
      let t' : Fin (R + R) → ℝ := fun idx =>
        match e idx with
        | Sum.inl r => (1 - lam) * t r
        | Sum.inr r => lam * t r
      let π' : Fin (R + R) → Equiv.Perm (Fin M) := fun idx =>
        match e idx with
        | Sum.inl r => π r
        | Sum.inr r => (π r).trans (Equiv.swap j k)
      refine ⟨R + R, t', π', ?_, ?_, ?_⟩
      · intro idx
        dsimp only [t']
        cases e idx with
        | inl r => exact mul_nonneg (sub_nonneg.mpr hlam1) (ht0 r)
        | inr r => exact mul_nonneg hlam0 (ht0 r)
      · rw [← Equiv.sum_comp finSumFinEquiv t', Fintype.sum_sum_type]
        simp only [t', e, Equiv.symm_apply_apply, ← Finset.mul_sum, htsum]
        ring
      · intro m
        rw [hp_eq m, ← Equiv.sum_comp finSumFinEquiv (fun idx => t' idx * q (π' idx m)),
          Fintype.sum_sum_type]
        simp only [t', π', e, Equiv.symm_apply_apply, Equiv.trans_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        dsimp only [q']
        ring
private lemma schmidt_sum_eq_one {a b : Type} [Fintype a] [Fintype b] {M : ℕ}
    {ψ : a × b → ℂ} {p : Fin M → ℝ} {χ : Fin M → a → ℂ} {κ : Fin M → b → ℂ}
    (hψ : IsUnitVec ψ) (hp : IsSchmidtDecomp ψ p χ κ) :
    ∑ m, p m = 1 := by
  obtain ⟨hp0, hχ, hκ, hdecomp⟩ := hp
  have hnorm : ((∑ z : a × b, ‖ψ z‖ ^ 2 : ℝ) : ℂ) = ∑ m, (p m : ℂ) := by
    rw [Complex.ofReal_sum, Fintype.sum_prod_type]
    have h1 : ∀ x y, ((‖ψ (x, y)‖ ^ 2 : ℝ) : ℂ) = star (ψ (x, y)) * ψ (x, y) := fun x y => by
      rw [Complex.star_def, conj_mul_self_eq_norm_sq]
    simp_rw [h1, hdecomp, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]
    calc ∑ x : a, ∑ y : b,
          (∑ i : Fin M, (Real.sqrt (p i) : ℂ) * starRingEnd ℂ (χ i x) * starRingEnd ℂ (κ i y)) *
          (∑ j : Fin M, (Real.sqrt (p j) : ℂ) * χ j x * κ j y)
        = ∑ x : a, ∑ y : b, ∑ i : Fin M, ∑ j : Fin M,
            ((Real.sqrt (p i) : ℂ) * (Real.sqrt (p j) : ℂ)) *
            (star (χ i x) * χ j x) * (star (κ i y) * κ j y) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by simp only [Complex.star_def]; ring
      _ = ∑ i : Fin M, ∑ j : Fin M,
            ((Real.sqrt (p i) : ℂ) * (Real.sqrt (p j) : ℂ)) *
            (∑ x : a, star (χ i x) * χ j x) * (∑ y : b, star (κ i y) * κ j y) := by
          trans ∑ y : b, ∑ x : a, ∑ i : Fin M, ∑ j : Fin M,
              ((Real.sqrt (p i) : ℂ) * (Real.sqrt (p j) : ℂ)) *
              (star (χ i x) * χ j x) * (star (κ i y) * κ j y)
          · exact Finset.sum_comm
          trans ∑ y : b, ∑ i : Fin M, ∑ j : Fin M, ∑ x : a,
              ((Real.sqrt (p i) : ℂ) * (Real.sqrt (p j) : ℂ)) *
              (star (χ i x) * χ j x) * (star (κ i y) * κ j y)
          · refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ i : Fin M, ∑ j : Fin M,
            ((Real.sqrt (p i) : ℂ) * (Real.sqrt (p j) : ℂ)) *
            (if i = j then (1 : ℂ) else 0) * (if i = j then (1 : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hχ i j, hκ i j]
      _ = ∑ m : Fin M, (p m : ℂ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hp0 i)]
          · intro j _ hji; simp [Ne.symm hji]
          · intro h; exact absurd (Finset.mem_univ i) h
  rw [hψ, Complex.ofReal_one, ← Complex.ofReal_sum] at hnorm
  exact (Complex.ofReal_injective hnorm).symm
private lemma orthonormal_basis_completeness {a : Type} [Fintype a] [DecidableEq a] {M : ℕ}
    (hcard : Fintype.card a = M) (u : Fin M → a → ℂ) (hu : IsOrthonormalFamily u) :
    (Matrix.of fun x m => u m x) * (Matrix.of fun x m => u m x)ᴴ = 1 := by
  let U : Matrix a (Fin M) ℂ := Matrix.of fun x m => u m x
  have hUhU : Uᴴ * U = 1 := by
    ext i j
    simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    exact hu i j
  let e : a ≃ Fin M := (Fintype.equivFin a).trans (finCongr hcard)
  let V : Matrix (Fin M) (Fin M) ℂ := U.submatrix e.symm id
  have hVhV : Vᴴ * V = 1 := by
    ext i j
    simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
    rw [Equiv.sum_comp e.symm (fun x => star (U x i) * U x j)]
    have h := congr_fun (congr_fun hUhU i) j
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  have hVVh : V * Vᴴ = 1 := by
    have hdet : IsUnit V.det := by
      have h1 : Vᴴ.det * V.det = 1 := by rw [← Matrix.det_mul, hVhV, Matrix.det_one]
      exact isUnit_iff_exists_inv.mpr ⟨Vᴴ.det, by rw [mul_comm]; exact h1⟩
    have hinv : V⁻¹ = Vᴴ := Matrix.inv_eq_left_inv hVhV
    rw [← hinv, Matrix.mul_nonsing_inv V hdet]
  ext x y
  have h := congr_fun (congr_fun hVVh (e x)) (e y)
  simpa [U, V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
    Matrix.one_apply, e.injective.eq_iff] using h
private lemma list_ofFn_take_sum {M : ℕ} (f : Fin M → ℝ) (k : ℕ) :
    ((List.ofFn f).take k).sum =
      ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < k), f i := by
  induction M generalizing k with
  | zero => simp
  | succ M ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [List.ofFn_succ, List.take_succ_cons, List.sum_cons, ih (fun i => f i.succ) k]
      have hins : Finset.univ.filter (fun i : Fin (M + 1) => i.val < k + 1) =
          insert 0 ((Finset.univ.filter (fun i : Fin M => i.val < k)).map
            ⟨Fin.succ, Fin.succ_injective M⟩) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_map, Function.Embedding.coeFn_mk]
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · simp only [Fin.succ_ne_zero, false_or, Fin.val_succ, Nat.add_lt_add_iff_right]
          exact ⟨fun h => ⟨j, h, rfl⟩, fun ⟨j', hj', h⟩ => by cases Fin.succ_injective M h; exact hj'⟩
      rw [hins, Finset.sum_insert (by simp), Finset.sum_map]
      rfl
private lemma kyFan_schmidt {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {M : ℕ} (hcardA : Fintype.card a = M) (χ : Fin M → a → ℂ) (κ : Fin M → b → ℂ)
    (p : Fin M → ℝ) (Ψ : a × b → ℂ) (hp : IsSchmidtDecomp Ψ p χ κ) (hpa : Antitone p) (k : ℕ) :
    kyFan (redA Ψ) k = ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < k), p i := by
  obtain ⟨hp0, hχ, hκ, hdecomp⟩ := hp
  let U : Matrix a (Fin M) ℂ := Matrix.of fun x m => χ m x
  have hUhU : Uᴴ * U = 1 := by
    ext i j; simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]; exact hχ i j
  have hUUh : U * Uᴴ = 1 := orthonormal_basis_completeness hcardA χ hχ
  have hredA : redA Ψ = U * Matrix.diagonal (fun m => (p m : ℂ)) * Uᴴ := by
    ext x y
    simp only [redA, Matrix.of_apply, hdecomp, star_sum, star_mul', Complex.star_def,
      Complex.conj_ofReal, Matrix.mul_apply, Matrix.conjTranspose_apply, U]
    have hstep1 : ∑ z : b, (∑ i : Fin M, (Real.sqrt (p i) : ℂ) * χ i x * κ i z) *
          (∑ j : Fin M, (Real.sqrt (p j) : ℂ) * starRingEnd ℂ (χ j y) * starRingEnd ℂ (κ j z)) =
        ∑ i : Fin M, ∑ j : Fin M,
          ((Real.sqrt (p i) : ℂ) * (Real.sqrt (p j) : ℂ) * χ i x * starRingEnd ℂ (χ j y)) *
          (∑ z : b, star (κ j z) * κ i z) := by
      trans ∑ z : b, ∑ i : Fin M, ∑ j : Fin M,
          ((Real.sqrt (p i) : ℂ) * (Real.sqrt (p j) : ℂ) * χ i x * starRingEnd ℂ (χ j y)) *
          (star (κ j z) * κ i z)
      · refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by simp only [Complex.star_def]; ring
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    rw [hstep1]
    have hstep2 : ∑ i : Fin M, ∑ j : Fin M,
          ((Real.sqrt (p i) : ℂ) * (Real.sqrt (p j) : ℂ) * χ i x * starRingEnd ℂ (χ j y)) *
          (∑ z : b, star (κ j z) * κ i z) =
        ∑ m : Fin M, χ m x * (p m : ℂ) * starRingEnd ℂ (χ m y) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hinner : ∀ j : Fin M, ∑ z : b, star (κ j z) * κ i z = if j = i then 1 else 0 := fun j => hκ j i
      simp_rw [hinner]
      rw [Finset.sum_eq_single i]
      · simp only [ite_true, mul_one]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp0 i)]; ring
      · intro j _ hji; simp [hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hstep2]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Matrix.diagonal_apply]

  have htr_P : ∀ P : Matrix a a ℂ,
      (Matrix.trace (P * redA Ψ)).re = ∑ m : Fin M, ((Uᴴ * P * U) m m).re * p m := by
    intro P
    rw [hredA]
    have h1 : Matrix.trace (P * (U * Matrix.diagonal (fun m => (p m : ℂ)) * Uᴴ)) =
        Matrix.trace ((Uᴴ * P * U) * Matrix.diagonal (fun m => (p m : ℂ))) := by
      calc Matrix.trace (P * (U * Matrix.diagonal (fun m => (p m : ℂ)) * Uᴴ))
          = Matrix.trace ((P * (U * Matrix.diagonal (fun m => (p m : ℂ)))) * Uᴴ) := by
            rw [← Matrix.mul_assoc]
        _ = Matrix.trace (Uᴴ * (P * (U * Matrix.diagonal (fun m => (p m : ℂ))))) :=
            Matrix.trace_mul_comm _ _
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  let P₀ : Matrix a a ℂ := U * Matrix.diagonal (fun m : Fin M => if m.val < k then (1 : ℂ) else 0) * Uᴴ
  have hP₀_psd : P₀.PosSemidef := by
    let D := Matrix.diagonal (fun m : Fin M => if m.val < k then (1 : ℂ) else 0)
    have hD : Dᴴ * D = D := by
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      congr 1; ext m; by_cases hmk : m.val < k <;> simp [hmk]
    have heq : P₀ = (D * Uᴴ)ᴴ * (D * Uᴴ) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc P₀ = U * (Dᴴ * D) * Uᴴ := by rw [hD]
        _ = (U * Dᴴ) * (D * Uᴴ) := by simp only [Matrix.mul_assoc]
    rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have h1P₀_psd : (1 - P₀).PosSemidef := by
    let D := Matrix.diagonal (fun m : Fin M => if m.val < k then (0 : ℂ) else 1)
    have hD : Dᴴ * D = D := by
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      congr 1; ext m; by_cases hmk : m.val < k <;> simp [hmk]
    have h1 : 1 - P₀ = U * D * Uᴴ := by
      conv_lhs => rw [← hUUh]
      have h1U : U * Uᴴ = U * (1 : Matrix (Fin M) (Fin M) ℂ) * Uᴴ := by rw [Matrix.mul_one]
      rw [h1U]
      dsimp only [P₀, D]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
        by_cases hmk : i.val < k <;> simp [hmk]
      · simp [hij]
    have heq : 1 - P₀ = (D * Uᴴ)ᴴ * (D * Uᴴ) := by
      rw [h1, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc U * D * Uᴴ = U * (Dᴴ * D) * Uᴴ := by rw [hD]
        _ = (U * Dᴴ) * (D * Uᴴ) := by simp only [Matrix.mul_assoc]
    rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have hP₀_tr : (P₀.trace).re ≤ k := by
    have htr : P₀.trace = (Matrix.diagonal (fun m : Fin M => if m.val < k then (1 : ℂ) else 0)).trace := by
      dsimp only [P₀]; rw [Matrix.trace_mul_cycle, hUhU, Matrix.one_mul]
    rw [htr, Matrix.trace_diagonal]
    simp only [Complex.re_sum, apply_ite Complex.re, Complex.one_re, Complex.zero_re, Finset.sum_boole]
    exact_mod_cast filter_lt_card_le M k
  have hP₀_val : (Matrix.trace (P₀ * redA Ψ)).re =
      ∑ m ∈ Finset.univ.filter (fun m : Fin M => m.val < k), p m := by
    rw [htr_P P₀]
    have hdiag : Uᴴ * P₀ * U = Matrix.diagonal (fun m : Fin M => if m.val < k then (1 : ℂ) else 0) := by
      dsimp only [P₀]
      calc _ = (Uᴴ * U) * Matrix.diagonal (fun m : Fin M => if m.val < k then (1 : ℂ) else 0) * (Uᴴ * U) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hUhU, Matrix.one_mul, Matrix.mul_one]
    rw [hdiag]
    simp only [Matrix.diagonal_apply_eq, apply_ite Complex.re, Complex.one_re, Complex.zero_re,
      ite_mul, one_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hub : ∀ r ∈ { r : ℝ | ∃ P : Matrix a a ℂ, P.PosSemidef ∧ (1 - P).PosSemidef ∧
      (P.trace).re ≤ k ∧ r = (Matrix.trace (P * redA Ψ)).re },
      r ≤ ∑ m ∈ Finset.univ.filter (fun m : Fin M => m.val < k), p m := by
    rintro r ⟨P, hP, h1P, hPtr, rfl⟩
    rw [htr_P P]
    let α : Fin M → ℝ := fun m => ((Uᴴ * P * U) m m).re
    have hconj_psd : ∀ (X : Matrix a a ℂ), X.PosSemidef → (Uᴴ * X * U).PosSemidef := by
      intro X hX
      have h1 := posSemidef_eq_sqrt_conjTranspose_mul hX
      have h2 : Uᴴ * X * U = (CFC.sqrt X * U)ᴴ * (CFC.sqrt X * U) := by
        symm
        rw [Matrix.conjTranspose_mul]
        calc Uᴴ * (CFC.sqrt X)ᴴ * (CFC.sqrt X * U)
            = Uᴴ * ((CFC.sqrt X)ᴴ * CFC.sqrt X) * U := by simp only [Matrix.mul_assoc]
          _ = Uᴴ * X * U := by rw [← h1]
      rw [h2]; exact Matrix.posSemidef_conjTranspose_mul_self _
    have hα0 : ∀ m, 0 ≤ α m := fun m => posSemidef_diag_re_nonneg (hconj_psd P hP) m
    have hα1 : ∀ m, α m ≤ 1 := by
      intro m
      have h := posSemidef_diag_re_nonneg (hconj_psd (1 - P) h1P) m
      have heq : Uᴴ * (1 - P) * U = 1 - Uᴴ * P * U := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUhU]
      rw [heq, Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at h
      linarith
    have hαsum : ∑ m, α m ≤ k := by
      have heq : ∑ m, α m = (P.trace).re := by
        have htr : (Uᴴ * P * U).trace = P.trace := by
          rw [Matrix.trace_mul_cycle, hUUh, Matrix.one_mul]
        rw [← htr]
        simp [Matrix.trace, Matrix.diag_apply, α]
      linarith
    exact kyFan_1d_bound p α hpa hp0 hα0 hα1 k hαsum
  unfold kyFan
  refine le_antisymm ?_ ?_
  · exact csSup_le ⟨_, P₀, hP₀_psd, h1P₀_psd, hP₀_tr, rfl⟩ hub
  · rw [← hP₀_val]
    exact le_csSup ⟨_, hub⟩ ⟨P₀, hP₀_psd, h1P₀_psd, hP₀_tr, rfl⟩
private lemma pureState_mul_eq_pureState_mulVec {m n : Type} [Fintype n]
    (K : Matrix m n ℂ) (ψ : n → ℂ) :
    K * pureState ψ * Kᴴ = pureState (K *ᵥ ψ) := by
  ext x y
  simp only [Matrix.mul_apply, pureState, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
private lemma sum_pureState_eq_pureState {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n]
    (u : ι → n → ℂ) (φ : n → ℂ) (hφ : IsUnitVec φ)
    (hsum : ∑ t, pureState (u t) = pureState φ) :
    ∃ α : ι → ℂ, (∑ t, ‖α t‖ ^ 2 = 1) ∧ ∀ t, u t = α t • φ := by
  let α : ι → ℂ := fun t => star φ ⬝ᵥ u t
  have hφ_dot : star φ ⬝ᵥ φ = 1 := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def]
    have h1 : ∀ z, starRingEnd ℂ (φ z) * φ z = ((‖φ z‖ ^ 2 : ℝ) : ℂ) := fun z => conj_mul_self_eq_norm_sq (φ z)
    simp_rw [h1, ← Complex.ofReal_sum]
    rw [hφ, Complex.ofReal_one]
  have hu_eq : ∀ t, u t = α t • φ := by
    intro t
    let v : n → ℂ := u t - α t • φ
    have hφv : star φ ⬝ᵥ v = 0 := by
      simp only [v, dotProduct_sub, dotProduct_smul, hφ_dot, smul_eq_mul, mul_one, α, sub_self]
    have hquad_zero : star v ⬝ᵥ (pureState φ *ᵥ v) = 0 := by
      have h1 : pureState φ *ᵥ v = (star φ ⬝ᵥ v) • φ := by
        ext x; simp [pureState, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
          Finset.mul_sum, mul_comm, mul_assoc]
      rw [h1, hφv, zero_smul, dotProduct_zero]
    have hquad_sum : star v ⬝ᵥ ((∑ s, pureState (u s)) *ᵥ v) =
        ∑ s, ((‖star (u s) ⬝ᵥ v‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have h1 : pureState (u s) *ᵥ v = (star (u s) ⬝ᵥ v) • u s := by
        ext x; simp [pureState, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
          Finset.mul_sum, mul_comm, mul_assoc]
      rw [h1, dotProduct_smul, smul_eq_mul]
      have hconj : star v ⬝ᵥ u s = starRingEnd ℂ (star (u s) ⬝ᵥ v) := by
        simp [dotProduct, Pi.star_apply, star_sum, star_mul', mul_comm]
      rw [hconj, mul_comm, conj_mul_self_eq_norm_sq]
    rw [hsum] at hquad_sum
    rw [hquad_zero, ← Complex.ofReal_sum] at hquad_sum
    have hreal : ∑ s, ‖star (u s) ⬝ᵥ v‖ ^ 2 = 0 := (Complex.ofReal_injective hquad_sum).symm
    have ht0 : ‖star (u t) ⬝ᵥ v‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => sq_nonneg _)).mp hreal t (Finset.mem_univ t)
    have hdot0 : star (u t) ⬝ᵥ v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp ht0)
    have hv_norm : star v ⬝ᵥ v = 0 := by
      calc star v ⬝ᵥ v = (star (u t) - star (α t • φ)) ⬝ᵥ v := by simp [v]
        _ = star (u t) ⬝ᵥ v - star (α t) * (star φ ⬝ᵥ v) := by
            rw [sub_dotProduct, Pi.star_def]
            congr 1
            simp [dotProduct, Pi.star_apply, Finset.mul_sum, mul_assoc]
        _ = 0 := by rw [hdot0, hφv, mul_zero, sub_zero]
    have hv_sum : ∑ z, ‖v z‖ ^ 2 = 0 := by
      have h1 : star v ⬝ᵥ v = ((∑ z, ‖v z‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun z _ => conj_mul_self_eq_norm_sq (v z)
      rw [h1] at hv_norm
      exact Complex.ofReal_injective (by simpa using hv_norm)
    have hv0 : v = 0 := by
      ext z
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => sq_nonneg _)).mp hv_sum z (Finset.mem_univ z)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
    exact sub_eq_zero.mp hv0
  refine ⟨α, ?_, hu_eq⟩
  have htr := congr_arg Matrix.trace hsum
  have htr_φ : (pureState φ).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, pureState, Matrix.vecMulVec_apply, Pi.star_apply,
      Complex.star_def]
    have h1 : ∀ z, φ z * starRingEnd ℂ (φ z) = ((‖φ z‖ ^ 2 : ℝ) : ℂ) := fun z => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [h1, ← Complex.ofReal_sum]
    rw [hφ, Complex.ofReal_one]
  rw [Matrix.trace_sum, htr_φ] at htr
  have htr_t : ∀ t, (pureState (u t)).trace = ((‖α t‖ ^ 2 : ℝ) : ℂ) := by
    intro t
    rw [hu_eq t]
    have hps : pureState (α t • φ) = ((‖α t‖ ^ 2 : ℝ) : ℂ) • pureState φ := by
      ext x y
      simp only [pureState, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply,
        star_mul', Matrix.smul_apply]
      have h1 : α t * φ x * (star (α t) * star (φ y)) = (starRingEnd ℂ (α t) * α t) * (φ x * star (φ y)) := by
        simp only [Complex.star_def]; ring
      rw [h1, conj_mul_self_eq_norm_sq]
    rw [hps, Matrix.trace_smul, htr_φ, smul_eq_mul, mul_one]
  simp_rw [htr_t, ← Complex.ofReal_sum] at htr
  exact Complex.ofReal_injective (by simpa using htr)
private lemma kyFan_LQCCFamily_le' {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {n : ℕ} {x y ι : Type}
    [Fintype x] [DecidableEq x] [Fintype y] [DecidableEq y]
    {K : ι → Matrix (x × y) (a × b) ℂ} (hK : LQCCFamily a b n x y ι K) :
    ∃ _ : Fintype ι, ∀ (ψ : a × b → ℂ) (k : ℕ),
      kyFan (redA ψ) k ≤ ∑ t : ι, kyFan (redA (K t *ᵥ ψ)) k := by
  induction hK with
  | start =>
    exact ⟨inferInstance, fun ψ k => by simp [Matrix.one_mulVec]⟩
  | @round n x y ι x' y' _ _ _ _ _ _ _ _ K hK KA KB V W hV hW ih =>
    obtain ⟨hF, hih⟩ := ih
    letI : Fintype ι := hF
    refine ⟨inferInstance, fun ψ k => ?_⟩
    have hstep1 : ∀ h : ι,
        kyFan (redA (K h *ᵥ ψ)) k ≤
          ∑ i : Fin KA, kyFan (redA ((V h i ⊗ₖ (1 : Matrix y y ℂ)) *ᵥ (K h *ᵥ ψ))) k := by
      intro h
      rw [kyFan_redA_eq_redB, ← sum_redB_alice_meas KA (V h) (hV h) (K h *ᵥ ψ)]
      calc kyFan (∑ i : Fin KA, redB ((V h i ⊗ₖ (1 : Matrix y y ℂ)) *ᵥ (K h *ᵥ ψ))) k
          ≤ ∑ i : Fin KA, kyFan (redB ((V h i ⊗ₖ (1 : Matrix y y ℂ)) *ᵥ (K h *ᵥ ψ))) k :=
            kyFan_subadditive _ (fun i => redB_posSemidef _) k
        _ = ∑ i : Fin KA, kyFan (redA ((V h i ⊗ₖ (1 : Matrix y y ℂ)) *ᵥ (K h *ᵥ ψ))) k :=
            Finset.sum_congr rfl fun i _ => (kyFan_redA_eq_redB _ k).symm
    have hstep2 : ∀ (h : ι) (i : Fin KA),
        kyFan (redA ((V h i ⊗ₖ (1 : Matrix y y ℂ)) *ᵥ (K h *ᵥ ψ))) k ≤
          ∑ j : Fin KB, kyFan (redA (((1 : Matrix x' x' ℂ) ⊗ₖ W (h, i) j) *ᵥ
            ((V h i ⊗ₖ (1 : Matrix y y ℂ)) *ᵥ (K h *ᵥ ψ)))) k := by
      intro h i
      rw [← sum_redA_bob_meas KB (W (h, i)) (hW (h, i))]
      exact kyFan_subadditive _ (fun j => redA_posSemidef _) k
    calc kyFan (redA ψ) k
        ≤ ∑ h : ι, kyFan (redA (K h *ᵥ ψ)) k := hih ψ k
      _ ≤ ∑ h : ι, ∑ i : Fin KA, kyFan (redA ((V h i ⊗ₖ (1 : Matrix y y ℂ)) *ᵥ (K h *ᵥ ψ))) k :=
          Finset.sum_le_sum fun h _ => hstep1 h
      _ ≤ ∑ h : ι, ∑ i : Fin KA, ∑ j : Fin KB,
            kyFan (redA (((1 : Matrix x' x' ℂ) ⊗ₖ W (h, i) j) *ᵥ
              ((V h i ⊗ₖ (1 : Matrix y y ℂ)) *ᵥ (K h *ᵥ ψ)))) k :=
          Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun i _ => hstep2 h i
      _ = ∑ t : (ι × Fin KA) × Fin KB,
            kyFan (redA ((((1 : Matrix x' x' ℂ) ⊗ₖ W t.1 t.2) *
              ((V t.1.1 t.1.2 ⊗ₖ (1 : Matrix y y ℂ)) * K t.1.1)) *ᵥ ψ)) k := by
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => ?_
          simp only [Matrix.mulVec_mulVec]
theorem solution {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (M : ℕ) (hcardA : Fintype.card a = M) (hcardB : Fintype.card b = M)
    (χ : Fin M → a → ℂ) (κ : Fin M → b → ℂ) (p q : Fin M → ℝ) (Ψ Φ : a × b → ℂ)
    (hΨ : IsUnitVec Ψ) (hΦ : IsUnitVec Φ)
    (hp : IsSchmidtDecomp Ψ p χ κ) (hq : IsSchmidtDecomp Φ q χ κ)
    (hpa : Antitone p) (hqa : Antitone q) :
    (∃ Λ : Matrix (a × b) (a × b) ℂ → Matrix (a × b) (a × b) ℂ,
        IsLQCC Λ ∧ Λ (pureState Ψ) = pureState Φ) ↔
      Majorizes (List.ofFn q) (List.ofFn p) := by
  constructor
  · 
    rintro ⟨Λ, ⟨n, ι, hF, K, _, hK_fam, hΛ_eq⟩, hconv⟩
    intro k hk
    rw [list_ofFn_take_sum, list_ofFn_take_sum, ← kyFan_schmidt hcardA χ κ p Ψ hp hpa k,
      ← kyFan_schmidt hcardA χ κ q Φ hq hqa k]
    obtain ⟨hF', hmono⟩ := kyFan_LQCCFamily_le' hK_fam
    have hF_eq : hF' = hF := Subsingleton.elim hF' hF
    subst hF_eq
    have hsum_pure : ∑ t : ι, pureState (K t *ᵥ Ψ) = pureState Φ := by
      have h1 := hΛ_eq (pureState Ψ)
      rw [hconv] at h1
      rw [h1]
      exact Finset.sum_congr rfl fun t _ => (pureState_mul_eq_pureState_mulVec (K t) Ψ).symm
    obtain ⟨α, hα_sum, hα_eq⟩ := sum_pureState_eq_pureState (fun t => K t *ᵥ Ψ) Φ hΦ hsum_pure
    have hredA_smul : ∀ t : ι, redA (K t *ᵥ Ψ) = ((‖α t‖ ^ 2 : ℝ) : ℂ) • redA Φ := by
      intro t
      rw [hα_eq t]
      ext x y
      simp only [redA, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, star_mul', Matrix.smul_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      have h1 : α t * Φ (x, z) * (star (α t) * star (Φ (y, z))) =
          (starRingEnd ℂ (α t) * α t) * (Φ (x, z) * star (Φ (y, z))) := by
        simp only [Complex.star_def]; ring
      rw [h1, conj_mul_self_eq_norm_sq]
    calc kyFan (redA Ψ) k
        ≤ ∑ t : ι, kyFan (redA (K t *ᵥ Ψ)) k := hmono Ψ k
      _ = ∑ t : ι, ‖α t‖ ^ 2 * kyFan (redA Φ) k := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [hredA_smul t, kyFan_smul_nonneg (redA_posSemidef Φ) (sq_nonneg _) k]
      _ = kyFan (redA Φ) k := by rw [← Finset.sum_mul, hα_sum, one_mul]
  · 
    intro hmaj
    have hp_sum : ∑ m, p m = 1 := schmidt_sum_eq_one hΨ hp
    have hq_sum : ∑ m, q m = 1 := schmidt_sum_eq_one hΦ hq
    have hmaj_fin : ∀ k : ℕ, k ≤ M →
        (∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < k), p i) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < k), q i := by
      intro k hk
      rw [← list_ofFn_take_sum, ← list_ofFn_take_sum]
      exact hmaj k (by simp [hk])
    obtain ⟨R, t, π, ht0, htsum, hp_conv⟩ :=
      exists_convex_perm_of_majorizes p q hpa hqa (hp_sum.trans hq_sum.symm) hmaj_fin
    obtain ⟨hp0, hχ, hκ, hΨ_decomp⟩ := hp
    obtain ⟨hq0, _, _, hΦ_decomp⟩ := hq
    let Uχ : Matrix a (Fin M) ℂ := Matrix.of fun x m => χ m x
    let Uκ : Matrix b (Fin M) ℂ := Matrix.of fun y m => κ m y
    have hUχ_l : Uχᴴ * Uχ = 1 := by
      ext i j; simp only [Uχ, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.one_apply]; exact hχ i j
    have hUχ_r : Uχ * Uχᴴ = 1 := orthonormal_basis_completeness hcardA χ hχ
    have hUκ_l : Uκᴴ * Uκ = 1 := by
      ext i j; simp only [Uκ, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.one_apply]; exact hκ i j
    have hUκ_r : Uκ * Uκᴴ = 1 := orthonormal_basis_completeness hcardB κ hκ
    let c : Fin R → Fin M → ℝ := fun r m =>
      if p m = 0 then Real.sqrt (t r) else Real.sqrt (t r * q (π r m) / p m)
    have hc_sq : ∀ m : Fin M, ∑ r : Fin R, c r m ^ 2 = 1 := by
      intro m
      by_cases hpm : p m = 0
      · simp only [c, if_pos hpm]
        have : ∀ r, Real.sqrt (t r) ^ 2 = t r := fun r => Real.sq_sqrt (ht0 r)
        simp_rw [this]; exact htsum
      · have hpm_pos : 0 < p m := lt_of_le_of_ne (hp0 m) (Ne.symm hpm)
        simp only [c, if_neg hpm]
        have : ∀ r, Real.sqrt (t r * q (π r m) / p m) ^ 2 = t r * q (π r m) / p m := fun r =>
          Real.sq_sqrt (div_nonneg (mul_nonneg (ht0 r) (hq0 (π r m))) hpm_pos.le)
        simp_rw [this, ← Finset.sum_div, ← hp_conv m, div_self hpm]
    have hc_mul : ∀ (r : Fin R) (m : Fin M),
        Real.sqrt (p m) * c r m = Real.sqrt (t r) * Real.sqrt (q (π r m)) := by
      intro r m
      by_cases hpm : p m = 0
      · rw [hpm, Real.sqrt_zero, zero_mul]
        have hzero : t r * q (π r m) = 0 := by
          have hsum0 : ∑ r' : Fin R, t r' * q (π r' m) = 0 := (hp_conv m).symm.trans hpm
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun r' _ => mul_nonneg (ht0 r') (hq0 (π r' m)))).mp
            hsum0 r (Finset.mem_univ r)
        rw [← Real.sqrt_mul (ht0 r), hzero, Real.sqrt_zero]
      · have hpm_pos : 0 < p m := lt_of_le_of_ne (hp0 m) (Ne.symm hpm)
        simp only [c, if_neg hpm]
        rw [← Real.sqrt_mul hpm_pos.le, mul_div_cancel₀ _ hpm, Real.sqrt_mul (ht0 r)]
    let Pmat : Fin R → Matrix (Fin M) (Fin M) ℂ := fun r =>
      Matrix.of fun i j => if i = π r j then 1 else 0
    have hPmat_unit : ∀ r, (Pmat r)ᴴ * Pmat r = 1 := by
      intro r; ext i j
      simp only [Pmat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.one_apply, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, (π r).injective.eq_iff]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    let V : Unit → Fin R → Matrix a a ℂ := fun _ r =>
      Uχ * Pmat r * Matrix.diagonal (fun m => (c r m : ℂ)) * Uχᴴ
    let W : Unit × Fin R → Fin 1 → Matrix b b ℂ := fun hr _ =>
      Uκ * Pmat hr.2 * Uκᴴ
    have hV : ∀ h : Unit, ∑ r : Fin R, (V h r)ᴴ * V h r = 1 := by
      intro _
      have hterm : ∀ r : Fin R, (V () r)ᴴ * V () r =
          Uχ * Matrix.diagonal (fun m => ((c r m ^ 2 : ℝ) : ℂ)) * Uχᴴ := by
        intro r
        dsimp only [V]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose]
        calc _ = Uχ * (Matrix.diagonal (star fun m => (c r m : ℂ)) *
                ((Pmat r)ᴴ * (Uχᴴ * Uχ) * Pmat r) * Matrix.diagonal (fun m => (c r m : ℂ))) * Uχᴴ := by
              simp only [Matrix.mul_assoc]
          _ = Uχ * Matrix.diagonal (fun m => ((c r m ^ 2 : ℝ) : ℂ)) * Uχᴴ := by
              rw [hUχ_l, Matrix.mul_one, hPmat_unit r, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
              congr 2; ext i j
              by_cases hij : i = j
              · subst hij; simp [sq, Complex.ofReal_mul]
              · simp [hij]
      simp_rw [hterm]
      rw [← Matrix.sum_mul, ← Matrix.mul_sum]
      have hdiag1 : (∑ r : Fin R, Matrix.diagonal (fun m => ((c r m ^ 2 : ℝ) : ℂ))) = 1 := by
        ext i j
        simp only [Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij
          simp only [ite_true, ← Complex.ofReal_sum, hc_sq i, Complex.ofReal_one]
        · simp [hij]
      rw [hdiag1, Matrix.mul_one, hUχ_r]
    have hW : ∀ hr : Unit × Fin R, ∑ j : Fin 1, (W hr j)ᴴ * W hr j = 1 := by
      intro hr
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, W]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc _ = Uκ * ((Pmat hr.2)ᴴ * (Uκᴴ * Uκ) * Pmat hr.2) * Uκᴴ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hUκ_l, Matrix.mul_one, hPmat_unit hr.2, Matrix.mul_one, hUκ_r]
    have hfam : LQCCFamily a b 1 a b ((Unit × Fin R) × Fin 1)
        (fun s => ((1 : Matrix a a ℂ) ⊗ₖ W s.1 s.2) *
          ((V s.1.1 s.1.2 ⊗ₖ (1 : Matrix b b ℂ)) * (1 : Matrix (a × b) (a × b) ℂ))) :=
      LQCCFamily.round LQCCFamily.start R 1 V W hV hW
    let K : (Unit × Fin R) × Fin 1 → Matrix (a × b) (a × b) ℂ :=
      fun s => ((1 : Matrix a a ℂ) ⊗ₖ W s.1 s.2) *
        ((V s.1.1 s.1.2 ⊗ₖ (1 : Matrix b b ℂ)) * (1 : Matrix (a × b) (a × b) ℂ))
    refine ⟨fun σ => ∑ s, K s * σ * (K s)ᴴ, ⟨1, _, inferInstance, K, Nat.one_pos, hfam, fun _ => rfl⟩, ?_⟩

    have hK_vec : ∀ s : (Unit × Fin R) × Fin 1, K s *ᵥ Ψ = (Real.sqrt (t s.1.2) : ℂ) • Φ := by
      intro ⟨⟨⟨⟩, r⟩, j⟩
      have hj0 : j = 0 := Subsingleton.elim j 0
      subst hj0
      have hK_kron : K (((), r), 0) = V () r ⊗ₖ W ((), r) 0 := by
        dsimp only [K]
        rw [Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      rw [hK_kron]
      have hV_χ : ∀ m : Fin M, V () r *ᵥ χ m = (c r m : ℂ) • χ (π r m) := by
        intro m; ext x
        dsimp only [V]
        have h1 : Uχᴴ *ᵥ χ m = Pi.single m 1 := by
          ext i
          have := hχ i m
          simpa [Uχ, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.single_apply, eq_comm] using this
        have h2 : Matrix.diagonal (fun k => (c r k : ℂ)) *ᵥ Pi.single m 1 = Pi.single m (c r m : ℂ) := by
          ext i; by_cases him : i = m <;> simp [him]
        have h3 : Pmat r *ᵥ Pi.single m (c r m : ℂ) = Pi.single (π r m) (c r m : ℂ) := by
          ext i; simp [Pmat, Matrix.mulVec, dotProduct, Pi.single_apply]
        have h4 : (Uχ * Pmat r * Matrix.diagonal (fun k => (c r k : ℂ)) * Uχᴴ) *ᵥ χ m =
            Uχ *ᵥ (Pmat r *ᵥ (Matrix.diagonal (fun k => (c r k : ℂ)) *ᵥ (Uχᴴ *ᵥ χ m))) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [h4, h1, h2, h3]
        simp [Uχ, Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]
      have hW_κ : ∀ m : Fin M, W ((), r) 0 *ᵥ κ m = κ (π r m) := by
        intro m; ext y
        dsimp only [W]
        have h1 : Uκᴴ *ᵥ κ m = Pi.single m 1 := by
          ext i
          have := hκ i m
          simpa [Uκ, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.single_apply, eq_comm] using this
        have h2 : Pmat r *ᵥ Pi.single m 1 = Pi.single (π r m) 1 := by
          ext i; simp [Pmat, Matrix.mulVec, dotProduct, Pi.single_apply]
        have h3 : (Uκ * Pmat r * Uκᴴ) *ᵥ κ m = Uκ *ᵥ (Pmat r *ᵥ (Uκᴴ *ᵥ κ m)) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [h3, h1, h2]
        simp [Uκ, Matrix.mulVec, dotProduct, Pi.single_apply]
      ext ⟨x, y⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Pi.smul_apply, smul_eq_mul]
      rw [Fintype.sum_prod_type]
      simp_rw [hΨ_decomp]
      calc ∑ x' : a, ∑ y' : b,
            V () r x x' * W ((), r) 0 y y' * ∑ m : Fin M, (Real.sqrt (p m) : ℂ) * χ m x' * κ m y'
          = ∑ x' : a, ∑ y' : b, ∑ m : Fin M,
              (Real.sqrt (p m) : ℂ) * (V () r x x' * χ m x') * (W ((), r) 0 y y' * κ m y') := by
            refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by ring
        _ = ∑ m : Fin M, (Real.sqrt (p m) : ℂ) *
              (∑ x' : a, V () r x x' * χ m x') * (∑ y' : b, W ((), r) 0 y y' * κ m y') := by
            trans ∑ y' : b, ∑ x' : a, ∑ m : Fin M,
                (Real.sqrt (p m) : ℂ) * (V () r x x' * χ m x') * (W ((), r) 0 y y' * κ m y')
            · exact Finset.sum_comm
            trans ∑ y' : b, ∑ m : Fin M, ∑ x' : a,
                (Real.sqrt (p m) : ℂ) * (V () r x x' * χ m x') * (W ((), r) 0 y y' * κ m y')
            · refine Finset.sum_congr rfl fun y' _ => Finset.sum_comm
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y' _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
        _ = ∑ m : Fin M, (Real.sqrt (p m) : ℂ) * ((c r m : ℂ) * χ (π r m) x) * κ (π r m) y := by
            refine Finset.sum_congr rfl fun m _ => ?_
            have h1 := congr_fun (hV_χ m) x
            have h2 := congr_fun (hW_κ m) y
            simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1 h2
            rw [h1, h2]
        _ = (Real.sqrt (t r) : ℂ) * ∑ m : Fin M, (Real.sqrt (q (π r m)) : ℂ) * χ (π r m) x * κ (π r m) y := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            have hm := congr_arg (fun z : ℝ => (z : ℂ)) (hc_mul r m)
            simp only [Complex.ofReal_mul] at hm
            calc (Real.sqrt (p m) : ℂ) * ((c r m : ℂ) * χ (π r m) x) * κ (π r m) y
                = ((Real.sqrt (p m) : ℂ) * (c r m : ℂ)) * χ (π r m) x * κ (π r m) y := by ring
              _ = ((Real.sqrt (t r) : ℂ) * (Real.sqrt (q (π r m)) : ℂ)) * χ (π r m) x * κ (π r m) y := by rw [hm]
              _ = (Real.sqrt (t r) : ℂ) * ((Real.sqrt (q (π r m)) : ℂ) * χ (π r m) x * κ (π r m) y) := by ring
        _ = (Real.sqrt (t r) : ℂ) * Φ (x, y) := by
            rw [Equiv.sum_comp (π r) (fun m => (Real.sqrt (q m) : ℂ) * χ m x * κ m y), hΦ_decomp x y]
    calc ∑ s, K s * pureState Ψ * (K s)ᴴ
        = ∑ s, pureState (K s *ᵥ Ψ) :=
          Finset.sum_congr rfl fun s _ => pureState_mul_eq_pureState_mulVec (K s) Ψ
      _ = ∑ s : (Unit × Fin R) × Fin 1, ((t s.1.2 : ℝ) : ℂ) • pureState Φ := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [hK_vec s]
          ext x y
          simp only [pureState, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply,
            star_mul', Matrix.smul_apply, Complex.star_def, Complex.conj_ofReal]
          calc (Real.sqrt (t s.1.2) : ℂ) * Φ x * ((Real.sqrt (t s.1.2) : ℂ) * starRingEnd ℂ (Φ y))
              = ((Real.sqrt (t s.1.2) : ℂ) * (Real.sqrt (t s.1.2) : ℂ)) * (Φ x * starRingEnd ℂ (Φ y)) := by ring
            _ = (t s.1.2 : ℂ) * (Φ x * starRingEnd ℂ (Φ y)) := by
                rw [← Complex.ofReal_mul, Real.mul_self_sqrt (ht0 s.1.2)]
      _ = (∑ r : Fin R, (t r : ℂ)) • pureState Φ := by
          rw [← Finset.sum_smul]
          congr 1
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          simp
      _ = pureState Φ := by
          rw [← Complex.ofReal_sum, htsum, Complex.ofReal_one, one_smul]
end KEpf.Nielsen

/-! ### DHRUniq.lemma_15 (proof of the published theorem, reproduced) -/
namespace KEpf.L15

open Matrix Kronecker
open scoped ComplexOrder
open ObliviousRSP (pureState)
open WildeQIT (IsDensityOperator)
open DHRUniq
private lemma isUnitVec_sum_star_mul {ι : Type} [Fintype ι] {v : ι → ℂ} (hv : IsUnitVec v) :
    ∑ x, star (v x) * v x = 1 := by
  have h1 : ∀ x : ι, star (v x) * v x = ((‖v x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [h1, ← Complex.ofReal_sum]
  rw [hv, Complex.ofReal_one]
private lemma orthonormal_complete {H : Type} [Fintype H] [DecidableEq H] {d : ℕ}
    (hd : Fintype.card H = d) {e : Fin d → H → ℂ} (he : IsOrthonormalFamily e) :
    ∀ y₁ y₂ : H, ∑ j : Fin d, e j y₁ * star (e j y₂) = if y₁ = y₂ then 1 else 0 := by
  let eqv : H ≃ Fin d := Fintype.equivFinOfCardEq hd
  let U : Matrix (Fin d) (Fin d) ℂ := Matrix.of (fun i j => e j (eqv.symm i))
  have hU : Uᴴ * U = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, U]
    have hsum := eqv.symm.sum_comp (fun y => star (e i y) * e j y)
    rw [hsum, he i j]
  have hU' : U * Uᴴ = 1 := by
    have hdet : IsUnit U.det := isUnit_iff_exists_inv'.mpr ⟨Uᴴ.det, by
      rw [← Matrix.det_mul, hU, Matrix.det_one]⟩
    have hinv : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U hdet
    have hUh : Uᴴ = U⁻¹ := by
      calc Uᴴ = Uᴴ * (U * U⁻¹) := by rw [hinv, Matrix.mul_one]
        _ = (Uᴴ * U) * U⁻¹ := by rw [Matrix.mul_assoc]
        _ = U⁻¹ := by rw [hU, Matrix.one_mul]
    rw [hUh, hinv]
  intro y₁ y₂
  have h := congr_fun (congr_fun hU' (eqv y₁)) (eqv y₂)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq, U] at h
  exact h
private noncomputable def fourierPhase (d : ℕ) (s m : Fin d) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((s.val * m.val : ℕ) : ℂ) / (d : ℂ))
private lemma fourierPhase_star (d : ℕ) (s m : Fin d) :
    star (fourierPhase d s m) =
      Complex.exp (-(2 * Real.pi * Complex.I * ((s.val * m.val : ℕ) : ℂ) / (d : ℂ))) := by
  unfold fourierPhase
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring
private lemma fourierPhase_mul_star (d : ℕ) (s m : Fin d) :
    fourierPhase d s m * star (fourierPhase d s m) = 1 := by
  rw [fourierPhase_star, fourierPhase, ← Complex.exp_add]
  simp
private lemma fourierPhase_star_mul (d : ℕ) (s m : Fin d) :
    star (fourierPhase d s m) * fourierPhase d s m = 1 := by
  rw [mul_comm, fourierPhase_mul_star]
private lemma sum_fourierPhase_star_mul {d : ℕ} (hd : 0 < d) (m₁ m₂ : Fin d) :
    ∑ s : Fin d, star (fourierPhase d s m₁) * fourierPhase d s m₂ =
      if m₁ = m₂ then (d : ℂ) else 0 := by
  by_cases hEq : m₁ = m₂
  · subst hEq
    simp_rw [fourierPhase_star_mul]
    simp
  · rw [if_neg hEq]
    let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((m₂.val : ℤ) - (m₁.val : ℤ) : ℤ) : ℂ) / (d : ℂ))
    have hterm : ∀ s : Fin d, star (fourierPhase d s m₁) * fourierPhase d s m₂ = z ^ s.val := by
      intro s
      rw [fourierPhase_star, fourierPhase, ← Complex.exp_add, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun k => z ^ k)]
    have hz_ne : z ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
      have hmul : (((m₂.val : ℤ) - (m₁.val : ℤ) : ℤ) : ℂ) = (d : ℂ) * (n : ℂ) := by
        have := congr_arg (· * (d : ℂ)) hn
        field_simp [hd_ne, h2piI] at this
        exact this
      have hint : (m₂.val : ℤ) - (m₁.val : ℤ) = n * (d : ℤ) := by
        have h1 : (m₂.val : ℤ) - (m₁.val : ℤ) = (d : ℤ) * n := by exact_mod_cast hmul
        linarith
      have hm1 : (m₁.val : ℤ) < d := Int.ofNat_lt.mpr m₁.isLt
      have hm2 : (m₂.val : ℤ) < d := Int.ofNat_lt.mpr m₂.isLt
      have hne_diff : (m₂.val : ℤ) - (m₁.val : ℤ) ≠ 0 := by
        intro h0
        apply hEq
        exact Fin.ext (by omega)
      have hlt_abs : |(m₂.val : ℤ) - (m₁.val : ℤ)| < d := by
        rw [abs_lt]; omega
      have hge : (d : ℤ) ≤ |n * (d : ℤ)| := by
        have hn0 : n ≠ 0 := by
          intro h0; subst h0; simp at hint; exact hne_diff hint
        have hn1 : 1 ≤ |n| := Int.one_le_abs hn0
        have hd_int : (0 : ℤ) < d := Int.natCast_pos.mpr hd
        rw [abs_mul, abs_of_pos hd_int]
        nlinarith
      rw [← hint] at hge
      omega
    rw [geom_sum_eq hz_ne]
    have hzd : z ^ d = 1 := by
      rw [← Complex.exp_nat_mul]
      have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
      have hexp : (d : ℂ) * (2 * Real.pi * Complex.I * (((m₂.val : ℤ) - (m₁.val : ℤ) : ℤ) : ℂ) / (d : ℂ)) =
          (((m₂.val : ℤ) - (m₁.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hd_ne]
      rw [hexp]
      exact Complex.exp_int_mul_two_pi_mul_I _
    rw [hzd, sub_self, zero_div]
private lemma exists_LQCC_const_prod {H : Type} [Fintype H] [DecidableEq H] (d : ℕ)
    (hd : Fintype.card H = d) (ρ : Matrix (H × H) (H × H) ℂ) (hρ : IsDensityOperator ρ)
    (φA φB : H → ℂ) (hφA : IsUnitVec φA) (hφB : IsUnitVec φB) :
    ∃ Λ₁ : Matrix (H × H) (H × H) ℂ → Matrix (H × H) (H × H) ℂ,
      IsLQCC Λ₁ ∧ Λ₁ ρ = pureState (fun z => φA z.1 * φB z.2) := by
  let eqv : Fin d ≃ H := (Fintype.equivFinOfCardEq hd).symm
  let V : Unit → Fin d → Matrix H H ℂ := fun _ i =>
    Matrix.of (fun x y => if y = eqv i then φA x else 0)
  let W : Unit × Fin d → Fin d → Matrix H H ℂ := fun _ j =>
    Matrix.of (fun x y => if y = eqv j then φB x else 0)
  have hV : ∀ h : Unit, ∑ i : Fin d, (V h i)ᴴ * V h i = 1 := by
    intro _
    ext y₁ y₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply, V]
    have hterm : ∀ i : Fin d,
        ∑ x : H, star (if y₁ = eqv i then φA x else 0) * (if y₂ = eqv i then φA x else 0) =
          if y₁ = eqv i ∧ y₂ = eqv i then 1 else 0 := by
      intro i
      by_cases h1 : y₁ = eqv i <;> by_cases h2 : y₂ = eqv i
      · simp only [h1, h2, ↓reduceIte, and_self]; exact isUnitVec_sum_star_mul hφA
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    simp_rw [hterm]
    rw [eqv.sum_comp (fun z => if y₁ = z ∧ y₂ = z then (1 : ℂ) else 0)]
    by_cases h12 : y₁ = y₂
    · subst h12; simp
    · simp [h12, Ne.symm h12]
  have hW : ∀ h : Unit × Fin d, ∑ j : Fin d, (W h j)ᴴ * W h j = 1 := by
    intro _
    ext y₁ y₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply, W]
    have hterm : ∀ j : Fin d,
        ∑ x : H, star (if y₁ = eqv j then φB x else 0) * (if y₂ = eqv j then φB x else 0) =
          if y₁ = eqv j ∧ y₂ = eqv j then 1 else 0 := by
      intro j
      by_cases h1 : y₁ = eqv j <;> by_cases h2 : y₂ = eqv j
      · simp only [h1, h2, ↓reduceIte, and_self]; exact isUnitVec_sum_star_mul hφB
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    simp_rw [hterm]
    rw [eqv.sum_comp (fun z => if y₁ = z ∧ y₂ = z then (1 : ℂ) else 0)]
    by_cases h12 : y₁ = y₂
    · subst h12; simp
    · simp [h12, Ne.symm h12]
  let K : (Unit × Fin d) × Fin d → Matrix (H × H) (H × H) ℂ :=
    fun t => ((1 : Matrix H H ℂ) ⊗ₖ W t.1 t.2) *
      ((V t.1.1 t.1.2 ⊗ₖ (1 : Matrix H H ℂ)) * (1 : Matrix (H × H) (H × H) ℂ))
  have hFam : LQCCFamily H H 1 H H ((Unit × Fin d) × Fin d) K :=
    LQCCFamily.round LQCCFamily.start d d V W hV hW
  refine ⟨fun σ => ∑ t, K t * σ * (K t)ᴴ,
    ⟨1, (Unit × Fin d) × Fin d, inferInstance, K, Nat.zero_lt_one, hFam, fun _ => rfl⟩, ?_⟩
  have hK_entry : ∀ (t : (Unit × Fin d) × Fin d) (x y : H × H),
      K t x y = if y = (eqv t.1.2, eqv t.2) then φA x.1 * φB x.2 else 0 := by
    intro t x y
    simp only [K, Matrix.mul_one, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, V, W, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']
    by_cases h1 : y.1 = eqv t.1.2 <;> by_cases h2 : y.2 = eqv t.2 <;>
      simp [Prod.ext_iff, h1, h2, mul_comm]
  ext x y
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    pureState, Matrix.vecMulVec_apply, Pi.star_apply, hK_entry]
  have hterm : ∀ t : (Unit × Fin d) × Fin d,
      ∑ z₂ : H × H,
        (∑ z₁ : H × H, (if z₁ = (eqv t.1.2, eqv t.2) then φA x.1 * φB x.2 else 0) * ρ z₁ z₂) *
          star (if z₂ = (eqv t.1.2, eqv t.2) then φA y.1 * φB y.2 else 0) =
        ρ (eqv t.1.2, eqv t.2) (eqv t.1.2, eqv t.2) *
          ((φA x.1 * φB x.2) * star (φA y.1 * φB y.2)) := by
    intro t
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hstar : ∀ z₂ : H × H,
        star (if z₂ = (eqv t.1.2, eqv t.2) then φA y.1 * φB y.2 else 0) =
          if z₂ = (eqv t.1.2, eqv t.2) then star (φA y.1 * φB y.2) else 0 := by
      intro z₂; split_ifs <;> simp
    simp_rw [hstar]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  simp_rw [hterm, ← Finset.sum_mul]
  have htr : ∑ t : (Unit × Fin d) × Fin d, ρ (eqv t.1.2, eqv t.2) (eqv t.1.2, eqv t.2) = 1 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Fintype.sum_unique]
    have h1 : ∀ i : Fin d,
        ∑ j : Fin d, ρ (eqv i, eqv j) (eqv i, eqv j) = ∑ b : H, ρ (eqv i, b) (eqv i, b) :=
      fun i => eqv.sum_comp (fun b => ρ (eqv i, b) (eqv i, b))
    simp_rw [h1]
    rw [eqv.sum_comp (fun a => ∑ b : H, ρ (a, b) (a, b))]
    have hprod : ∑ a : H, ∑ b : H, ρ (a, b) (a, b) = ∑ z : H × H, ρ z z :=
      (Fintype.sum_prod_type (fun z : H × H => ρ z z)).symm
    rw [hprod]
    simpa [Matrix.trace, Matrix.diag] using hρ.2
  rw [htr, one_mul]
private lemma spectral_decomp_density {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityOperator ρ) :
    ∃ (lam : ι → ℝ) (ψ : ι → ι → ℂ),
      (∀ k, 0 ≤ lam k) ∧ (∑ k, lam k = 1) ∧ (∀ k, IsUnitVec (ψ k)) ∧
        ρ = ∑ k, (lam k : ℂ) • pureState (ψ k) := by
  have hH : ρ.IsHermitian := hρ.1.isHermitian
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  refine ⟨hH.eigenvalues, fun k x => U x k, ?_, ?_, ?_, ?_⟩
  · exact hρ.1.eigenvalues_nonneg
  · have htr := hH.trace_eq_sum_eigenvalues
    rw [hρ.2] at htr
    have hre := congr_arg Complex.re htr
    simp only [Complex.one_re, Complex.re_sum] at hre
    exact hre.symm
  · intro k
    have hU : Uᴴ * U = 1 := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    have hkk := congr_fun (congr_fun hU k) k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hkk
    have h1 : ∀ x : ι, star (U x k) * U x k = ((‖U x k‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [h1, ← Complex.ofReal_sum] at hkk
    exact_mod_cast hkk
  · have hspec : ρ = U * Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ)) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        RCLike.ofReal_eq_complex_ofReal, Function.comp_def] using hH.spectral_theorem
    ext x y
    conv_lhs => rw [hspec]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pureState, Matrix.vecMulVec_apply,
      Pi.star_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
private lemma exists_LQCC_from_maxEnt {H : Type} [Fintype H] [DecidableEq H] (d : ℕ)
    (hd : Fintype.card H = d) (ρ : Matrix (H × H) (H × H) ℂ) (hρ : IsDensityOperator ρ)
    (P : H × H → ℂ) (hP : IsMaxEntRep d P) :
    ∃ Λ₂ : Matrix (H × H) (H × H) ℂ → Matrix (H × H) (H × H) ℂ,
      IsLQCC Λ₂ ∧ Λ₂ (pureState P) = ρ := by
  rcases hP with ⟨hd_pos, e, f, _, he_orth, hf_orth, hP_eq⟩
  have : NeZero d := ⟨Nat.ne_of_gt hd_pos⟩
  have he_comp := orthonormal_complete hd he_orth
  have hf_comp := orthonormal_complete hd hf_orth
  rcases spectral_decomp_density hρ with ⟨lam, ψ, hlam_nn, hlam_sum, hψ_unit, hρ_eq⟩
  let g : Fin d ≃ H := (Fintype.equivFinOfCardEq hd).symm
  let Idx := (H × H) × Fin d × Fin d
  let KA := Fintype.card Idx
  let eA : Fin KA ≃ Idx := (Fintype.equivFin Idx).symm
  let V0 : (H × H) → Fin d → Fin d → Matrix H H ℂ := fun k r s =>
    Matrix.of fun x y =>
      (Real.sqrt (lam k / (d : ℝ)) : ℂ) *
        ∑ m : Fin d, fourierPhase d s m * ψ k (x, g m) * star (e (m + r) y)
  let W0 : Fin d → Fin d → Matrix H H ℂ := fun r s =>
    Matrix.of fun x y =>
      star (fourierPhase d s (g.symm x)) * star (f (g.symm x + r) y)
  let V : Unit → Fin KA → Matrix H H ℂ := fun _ idx =>
    V0 (eA idx).1 (eA idx).2.1 (eA idx).2.2
  let W : Unit × Fin KA → Fin 1 → Matrix H H ℂ := fun h _ =>
    W0 (eA h.2).2.1 (eA h.2).2.2
  have hV : ∀ h : Unit, ∑ idx : Fin KA, (V h idx)ᴴ * V h idx = 1 := by
    intro _
    ext y₁ y₂
    simp only [Matrix.sum_apply, V]
    rw [eA.sum_comp (fun t => ((V0 t.1 t.2.1 t.2.2)ᴴ * V0 t.1 t.2.1 t.2.2) y₁ y₂)]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ k : H × H,
        ∑ rs : Fin d × Fin d, ((V0 k rs.1 rs.2)ᴴ * V0 k rs.1 rs.2) y₁ y₂ =
          (lam k : ℂ) * (1 : Matrix H H ℂ) y₁ y₂ := by
      intro k
      rw [Fintype.sum_prod_type]
      have hterm : ∀ r s : Fin d,
          ((V0 k r s)ᴴ * V0 k r s) y₁ y₂ =
            ((lam k / (d : ℝ) : ℝ) : ℂ) *
              ∑ x : H, ∑ m₁ : Fin d, ∑ m₂ : Fin d,
                (star (fourierPhase d s m₁) * fourierPhase d s m₂) *
                  (star (ψ k (x, g m₁)) * ψ k (x, g m₂) * e (m₁ + r) y₁ * star (e (m₂ + r) y₂)) := by
        intro r s
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V0, Matrix.of_apply]
        have hsq : star (Real.sqrt (lam k / (d : ℝ)) : ℂ) * (Real.sqrt (lam k / (d : ℝ)) : ℂ) =
            ((lam k / (d : ℝ) : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
            Real.mul_self_sqrt (div_nonneg (hlam_nn k) (Nat.cast_nonneg d))]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [star_mul', star_sum]
        calc
          (star (Real.sqrt (lam k / (d : ℝ)) : ℂ) *
              ∑ m₁ : Fin d, star (fourierPhase d s m₁ * ψ k (x, g m₁) * star (e (m₁ + r) y₁))) *
            ((Real.sqrt (lam k / (d : ℝ)) : ℂ) *
              ∑ m₂ : Fin d, fourierPhase d s m₂ * ψ k (x, g m₂) * star (e (m₂ + r) y₂))
            = (star (Real.sqrt (lam k / (d : ℝ)) : ℂ) * (Real.sqrt (lam k / (d : ℝ)) : ℂ)) *
              ((∑ m₁ : Fin d, star (fourierPhase d s m₁ * ψ k (x, g m₁) * star (e (m₁ + r) y₁))) *
                (∑ m₂ : Fin d, fourierPhase d s m₂ * ψ k (x, g m₂) * star (e (m₂ + r) y₂))) := by
                ring
          _ = ((lam k / (d : ℝ) : ℝ) : ℂ) *
              ∑ m₁ : Fin d, ∑ m₂ : Fin d,
                (star (fourierPhase d s m₁) * fourierPhase d s m₂) *
                  (star (ψ k (x, g m₁)) * ψ k (x, g m₂) * e (m₁ + r) y₁ * star (e (m₂ + r) y₂)) := by
                rw [hsq]
                congr 1
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun m₁ _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun m₂ _ => ?_
                simp only [star_mul', star_star]
                ring
      simp_rw [hterm, ← Finset.mul_sum]
      have hsum_s : ∀ r : Fin d,
          ∑ s : Fin d, ∑ x : H, ∑ m₁ : Fin d, ∑ m₂ : Fin d,
            (star (fourierPhase d s m₁) * fourierPhase d s m₂) *
              (star (ψ k (x, g m₁)) * ψ k (x, g m₂) * e (m₁ + r) y₁ * star (e (m₂ + r) y₂)) =
            (d : ℂ) * ∑ x : H, ∑ m : Fin d,
              (star (ψ k (x, g m)) * ψ k (x, g m)) * (e (m + r) y₁ * star (e (m + r) y₂)) := by
        intro r
        rw [Finset.sum_comm]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        rw [Finset.sum_comm]
        have hinner2 : ∀ m₂ : Fin d,
            ∑ s : Fin d, (star (fourierPhase d s m₁) * fourierPhase d s m₂) *
              (star (ψ k (x, g m₁)) * ψ k (x, g m₂) * e (m₁ + r) y₁ * star (e (m₂ + r) y₂)) =
            (if m₁ = m₂ then (d : ℂ) else 0) *
              (star (ψ k (x, g m₁)) * ψ k (x, g m₂) * e (m₁ + r) y₁ * star (e (m₂ + r) y₂)) := by
          intro m₂
          rw [← Finset.sum_mul, sum_fourierPhase_star_mul hd_pos]
        simp_rw [hinner2]
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        ring
      simp_rw [hsum_s]
      have hsum_r : ((lam k / (d : ℝ) : ℝ) : ℂ) * ∑ r : Fin d,
          ((d : ℂ) * ∑ x : H, ∑ m : Fin d,
            (star (ψ k (x, g m)) * ψ k (x, g m)) * (e (m + r) y₁ * star (e (m + r) y₂))) =
          (lam k : ℂ) * ∑ x : H, ∑ m : Fin d,
            (star (ψ k (x, g m)) * ψ k (x, g m)) *
              ∑ r : Fin d, e (m + r) y₁ * star (e (m + r) y₂) := by
        have hcancel : ((lam k / (d : ℝ) : ℝ) : ℂ) * (d : ℂ) = (lam k : ℂ) := by
          push_cast
          have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
          field_simp [hd0]
        rw [← Finset.mul_sum, ← mul_assoc, hcancel]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
      rw [hsum_r]
      have hshift : ∀ m : Fin d,
          ∑ r : Fin d, e (m + r) y₁ * star (e (m + r) y₂) = (1 : Matrix H H ℂ) y₁ y₂ := by
        intro m
        rw [Fintype.sum_equiv (Equiv.addLeft m) (fun r => e (m + r) y₁ * star (e (m + r) y₂))
          (fun j => e j y₁ * star (e j y₂)) (fun _ => rfl)]
        simpa [Matrix.one_apply] using he_comp y₁ y₂
      simp_rw [hshift, ← Finset.sum_mul]
      have hnorm : ∑ x : H, ∑ m : Fin d, star (ψ k (x, g m)) * ψ k (x, g m) = 1 := by
        have h1 : ∀ x : H, ∑ m : Fin d, star (ψ k (x, g m)) * ψ k (x, g m) =
            ∑ b : H, star (ψ k (x, b)) * ψ k (x, b) :=
          fun x => g.sum_comp (fun b => star (ψ k (x, b)) * ψ k (x, b))
        simp_rw [h1]
        have hprod : ∑ x : H, ∑ b : H, star (ψ k (x, b)) * ψ k (x, b) =
            ∑ z : H × H, star (ψ k z) * ψ k z :=
          (Fintype.sum_prod_type (fun z : H × H => star (ψ k z) * ψ k z)).symm
        rw [hprod]
        exact isUnitVec_sum_star_mul (hψ_unit k)
      rw [hnorm, one_mul]
    simp_rw [hinner, ← Finset.sum_mul, ← Complex.ofReal_sum, hlam_sum, Complex.ofReal_one, one_mul]
  have hW : ∀ h : Unit × Fin KA, ∑ j : Fin 1, (W h j)ᴴ * W h j = 1 := by
    intro h
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, W]
    ext y₁ y₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W0, Matrix.of_apply, Matrix.one_apply]
    rw [← g.sum_comp (fun x =>
      star (star (fourierPhase d (eA h.2).2.2 (g.symm x)) * star (f (g.symm x + (eA h.2).2.1) y₁)) *
        (star (fourierPhase d (eA h.2).2.2 (g.symm x)) * star (f (g.symm x + (eA h.2).2.1) y₂)))]
    have hsimp : ∀ m : Fin d,
        star (star (fourierPhase d (eA h.2).2.2 (g.symm (g m))) *
            star (f (g.symm (g m) + (eA h.2).2.1) y₁)) *
          (star (fourierPhase d (eA h.2).2.2 (g.symm (g m))) *
            star (f (g.symm (g m) + (eA h.2).2.1) y₂)) =
        f (m + (eA h.2).2.1) y₁ * star (f (m + (eA h.2).2.1) y₂) := by
      intro m
      simp only [Equiv.symm_apply_apply, star_mul', star_star]
      have hmul := fourierPhase_mul_star d (eA h.2).2.2 m
      calc
        fourierPhase d (eA h.2).2.2 m * f (m + (eA h.2).2.1) y₁ *
            (star (fourierPhase d (eA h.2).2.2 m) * star (f (m + (eA h.2).2.1) y₂))
          = f (m + (eA h.2).2.1) y₁ *
              (fourierPhase d (eA h.2).2.2 m * star (fourierPhase d (eA h.2).2.2 m)) *
              star (f (m + (eA h.2).2.1) y₂) := by ring
        _ = f (m + (eA h.2).2.1) y₁ * star (f (m + (eA h.2).2.1) y₂) := by rw [hmul, mul_one]
    simp_rw [hsimp]
    rw [Fintype.sum_equiv (Equiv.addRight (eA h.2).2.1)
      (fun x => f (x + (eA h.2).2.1) y₁ * star (f (x + (eA h.2).2.1) y₂))
      (fun j => f j y₁ * star (f j y₂)) (fun _ => rfl)]
    exact hf_comp y₁ y₂
  let K : (Unit × Fin KA) × Fin 1 → Matrix (H × H) (H × H) ℂ :=
    fun t => ((1 : Matrix H H ℂ) ⊗ₖ W t.1 t.2) *
      ((V t.1.1 t.1.2 ⊗ₖ (1 : Matrix H H ℂ)) * (1 : Matrix (H × H) (H × H) ℂ))
  have hFam : LQCCFamily H H 1 H H ((Unit × Fin KA) × Fin 1) K :=
    LQCCFamily.round LQCCFamily.start KA 1 V W hV hW
  refine ⟨fun σ => ∑ t, K t * σ * (K t)ᴴ,
    ⟨1, (Unit × Fin KA) × Fin 1, inferInstance, K, Nat.zero_lt_one, hFam, fun _ => rfl⟩, ?_⟩
  have hK_mul_P : ∀ (idx : Fin KA) (x : H × H),
      (K (((), idx), 0) *ᵥ P) x =
        ((Real.sqrt (lam (eA idx).1) / (d : ℝ) : ℝ) : ℂ) * ψ (eA idx).1 x := by
    intro idx x
    set k := (eA idx).1
    set r := (eA idx).2.1
    set s := (eA idx).2.2
    have hK_entry : ∀ y : H × H,
        K (((), idx), 0) x y = V0 k r s x.1 y.1 * W0 r s x.2 y.2 := by
      intro y
      simp only [K, Matrix.mul_one, Matrix.mul_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, V, W]
      rw [Fintype.sum_prod_type]
      simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']
      ring
    simp only [Matrix.mulVec, dotProduct, hK_entry]
    rw [Fintype.sum_prod_type]
    have hP_rw : ∀ y₁ y₂ : H, P (y₁, y₂) =
        ((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ) * ∑ j : Fin d, e j y₁ * f j y₂ := by
      intro y₁ y₂
      rw [hP_eq y₁ y₂, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hP_rw]
    set m₂ := g.symm x.2
    have hsum_y2 : ∀ y₁ : H,
        ∑ y₂ : H, V0 k r s x.1 y₁ * W0 r s x.2 y₂ *
            (((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ) * ∑ j : Fin d, e j y₁ * f j y₂) =
          V0 k r s x.1 y₁ * ((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ) *
            star (fourierPhase d s m₂) * e (m₂ + r) y₁ := by
      intro y₁
      have h1 : ∀ y₂ : H,
          V0 k r s x.1 y₁ * W0 r s x.2 y₂ *
              (((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ) * ∑ j : Fin d, e j y₁ * f j y₂) =
            V0 k r s x.1 y₁ * ((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ) *
              star (fourierPhase d s m₂) *
              ∑ j : Fin d, e j y₁ * (star (f (m₂ + r) y₂) * f j y₂) := by
        intro y₂
        simp only [W0, Matrix.of_apply, m₂, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [h1, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      have h2 : ∀ j : Fin d,
          ∑ y₂ : H, e j y₁ * (star (f (m₂ + r) y₂) * f j y₂) =
            e j y₁ * (if m₂ + r = j then 1 else 0) := by
        intro j
        rw [← Finset.mul_sum, hf_orth (m₂ + r) j]
      simp_rw [h2]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp_rw [hsum_y2]
    have hsum_y1 :
        ∑ y₁ : H, V0 k r s x.1 y₁ * ((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ) *
            star (fourierPhase d s m₂) * e (m₂ + r) y₁ =
          ((Real.sqrt (lam k / (d : ℝ)) : ℝ) : ℂ) * ((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ) *
            star (fourierPhase d s m₂) *
            ∑ m₁ : Fin d, fourierPhase d s m₁ * ψ k (x.1, g m₁) *
              ∑ y₁ : H, star (e (m₁ + r) y₁) * e (m₂ + r) y₁ := by
      have h1 : ∀ y₁ : H,
          V0 k r s x.1 y₁ * ((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ) *
              star (fourierPhase d s m₂) * e (m₂ + r) y₁ =
            ((Real.sqrt (lam k / (d : ℝ)) : ℝ) : ℂ) * ((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ) *
              star (fourierPhase d s m₂) *
              ∑ m₁ : Fin d, fourierPhase d s m₁ * ψ k (x.1, g m₁) *
                (star (e (m₁ + r) y₁) * e (m₂ + r) y₁) := by
        intro y₁
        simp only [V0, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m₁ _ => by ring
      simp_rw [h1, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m₁ _ => by rw [Finset.mul_sum]
    rw [hsum_y1]
    have horth : ∀ m₁ : Fin d,
        ∑ y₁ : H, star (e (m₁ + r) y₁) * e (m₂ + r) y₁ = if m₁ = m₂ then 1 else 0 := by
      intro m₁
      rw [he_orth (m₁ + r) (m₂ + r)]
      simp
    simp_rw [horth]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hgm2 : g m₂ = x.2 := g.apply_symm_apply x.2
    rw [hgm2]
    have hphase : star (fourierPhase d s m₂) * (fourierPhase d s m₂ * ψ k (x.1, x.2)) =
        ψ k x := by
      rw [← mul_assoc, fourierPhase_star_mul, one_mul]
    have hsqrt : ((Real.sqrt (lam k / (d : ℝ)) : ℝ) : ℂ) * ((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ) =
        ((Real.sqrt (lam k) / (d : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      rw [← Real.sqrt_mul (div_nonneg (hlam_nn k) (Nat.cast_nonneg d))]
      have : lam k / (d : ℝ) * (1 / (d : ℝ)) = lam k / ((d : ℝ) ^ 2) := by ring
      rw [this, Real.sqrt_div (hlam_nn k), Real.sqrt_sq (Nat.cast_nonneg d)]
    calc
      ((Real.sqrt (lam k / (d : ℝ)) : ℝ) : ℂ) * ((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ) *
          star (fourierPhase d s m₂) * (fourierPhase d s m₂ * ψ k (x.1, x.2))
        = (((Real.sqrt (lam k / (d : ℝ)) : ℝ) : ℂ) * ((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ)) *
            (star (fourierPhase d s m₂) * (fourierPhase d s m₂ * ψ k (x.1, x.2))) := by ring
      _ = ((Real.sqrt (lam k) / (d : ℝ) : ℝ) : ℂ) * ψ k x := by rw [hsqrt, hphase]
  have hK_pure : ∀ idx : Fin KA,
      K (((), idx), 0) * pureState P * (K (((), idx), 0))ᴴ =
        ((lam (eA idx).1 / ((d : ℝ) ^ 2) : ℝ) : ℂ) • pureState (ψ (eA idx).1) := by
    intro idx
    ext x y
    have hmul : (K (((), idx), 0) * pureState P * (K (((), idx), 0))ᴴ) x y =
        (K (((), idx), 0) *ᵥ P) x * star ((K (((), idx), 0) *ᵥ P) y) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pureState, Matrix.vecMulVec_apply,
        Pi.star_apply, Matrix.mulVec, dotProduct]
      calc ∑ j, (∑ j₁, K (((), idx), 0) x j₁ * (P j₁ * star (P j))) * star (K (((), idx), 0) y j)
        _ = ∑ j, ∑ j₁, (K (((), idx), 0) x j₁ * P j₁) * star (K (((), idx), 0) y j * P j) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j₁ _ => by simp only [star_mul']; ring
        _ = ∑ j₁, ∑ j, (K (((), idx), 0) x j₁ * P j₁) * star (K (((), idx), 0) y j * P j) :=
              Finset.sum_comm
        _ = (∑ j₁, K (((), idx), 0) x j₁ * P j₁) * star (∑ j, K (((), idx), 0) y j * P j) := by
              rw [star_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j₁ _ => (Finset.mul_sum _ _ _).symm
    rw [hmul, hK_mul_P idx x, hK_mul_P idx y]
    simp only [Matrix.smul_apply, smul_eq_mul, pureState, Matrix.vecMulVec_apply, Pi.star_apply,
      star_mul', Complex.star_def, Complex.conj_ofReal]
    have hsq : ((Real.sqrt (lam (eA idx).1) / (d : ℝ) : ℝ) : ℂ) *
        ((Real.sqrt (lam (eA idx).1) / (d : ℝ) : ℝ) : ℂ) =
        ((lam (eA idx).1 / ((d : ℝ) ^ 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      have := Real.mul_self_sqrt (hlam_nn (eA idx).1)
      field_simp
      nlinarith
    calc
      ((Real.sqrt (lam (eA idx).1) / (d : ℝ) : ℝ) : ℂ) * ψ (eA idx).1 x *
          (((Real.sqrt (lam (eA idx).1) / (d : ℝ) : ℝ) : ℂ) * star (ψ (eA idx).1 y))
        = (((Real.sqrt (lam (eA idx).1) / (d : ℝ) : ℝ) : ℂ) *
            ((Real.sqrt (lam (eA idx).1) / (d : ℝ) : ℝ) : ℂ)) *
            (ψ (eA idx).1 x * star (ψ (eA idx).1 y)) := by ring
      _ = ((lam (eA idx).1 / ((d : ℝ) ^ 2) : ℝ) : ℂ) *
            (ψ (eA idx).1 x * star (ψ (eA idx).1 y)) := by rw [hsq]
  dsimp only
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_unique, Fin.default_eq_zero]
  simp_rw [hK_pure]
  rw [eA.sum_comp (fun t => ((lam t.1 / ((d : ℝ) ^ 2) : ℝ) : ℂ) • pureState (ψ t.1))]
  rw [Fintype.sum_prod_type, hρ_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  push_cast
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
  field_simp [hd0]
theorem solution {H : Type} [Fintype H] [DecidableEq H] (d : ℕ) (hd : Fintype.card H = d)
    (ρ : Matrix (H × H) (H × H) ℂ) (hρ : IsDensityOperator ρ) (φA φB : H → ℂ)
    (hφA : IsUnitVec φA) (hφB : IsUnitVec φB) (P : H × H → ℂ) (hP : IsMaxEntRep d P) :
    ∃ Λ₁ Λ₂ : Matrix (H × H) (H × H) ℂ → Matrix (H × H) (H × H) ℂ,
      IsLQCC Λ₁ ∧ IsLQCC Λ₂ ∧ Λ₁ ρ = pureState (fun z => φA z.1 * φB z.2) ∧
        Λ₂ (pureState P) = ρ := by
  rcases exists_LQCC_const_prod d hd ρ hρ φA φB hφA hφB with ⟨Λ₁, hΛ₁, h1⟩
  rcases exists_LQCC_from_maxEnt d hd ρ hρ P hP with ⟨Λ₂, hΛ₂, h2⟩
  exact ⟨Λ₁, Λ₂, hΛ₁, hΛ₂, h1, h2⟩
end KEpf.L15

/-! ### DHRUniq.P2_iff_P2prime_and_majorization (proof of the published theorem, reproduced) -/
namespace KEpf.P2iff

open Matrix Kronecker
open scoped MatrixOrder ComplexOrder
open DHRUniq
open ObliviousRSP (pureState)
open WildeQIT (partialTraceRight)
private lemma ofReal_nonneg_complex {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) :=
  Complex.le_def.mpr ⟨by simpa using hr, by simp⟩
private lemma conj_mul_self_eq_norm_sq (z : ℂ) : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
private lemma unitary_conjTranspose_mul {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.mp U.2
private lemma unitary_mul_conjTranspose {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff.mp U.2
private lemma spectral_decomp {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    RCLike.ofReal_eq_complex_ofReal, Function.comp_def] using hA.spectral_theorem
private lemma posSemidef_eq_sqrt_conjTranspose_mul {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    A = (CFC.sqrt A)ᴴ * CFC.sqrt A := by
  rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq,
    CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.mpr hA)]
private lemma posSemidef_diagonal_ofReal {n : Type} [Fintype n] [DecidableEq n]
    (d : n → ℝ) (hd : ∀ i, 0 ≤ d i) :
    (Matrix.diagonal (fun i => (d i : ℂ))).PosSemidef := by
  have h : Matrix.diagonal (fun i => (d i : ℂ)) =
      (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))ᴴ *
        Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (hd i)]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _
private lemma posSemidef_conj_unitary {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) {D : Matrix n n ℂ} (hD : D.PosSemidef) :
    ((U : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ).PosSemidef := by
  have h1 := posSemidef_eq_sqrt_conjTranspose_mul hD
  have h2 : (U : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ =
      (CFC.sqrt D * (U : Matrix n n ℂ)ᴴ)ᴴ * (CFC.sqrt D * (U : Matrix n n ℂ)ᴴ) := by
    conv_lhs => rw [h1]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [h2]
  exact Matrix.posSemidef_conjTranspose_mul_self _
private lemma posSemidef_conjTranspose_unitary {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) {D : Matrix n n ℂ} (hD : D.PosSemidef) :
    ((U : Matrix n n ℂ)ᴴ * D * (U : Matrix n n ℂ)).PosSemidef := by
  have h1 := posSemidef_eq_sqrt_conjTranspose_mul hD
  have h2 : (U : Matrix n n ℂ)ᴴ * D * (U : Matrix n n ℂ) =
      (CFC.sqrt D * (U : Matrix n n ℂ))ᴴ * (CFC.sqrt D * (U : Matrix n n ℂ)) := by
    conv_lhs => rw [h1]
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [h2]
  exact Matrix.posSemidef_conjTranspose_mul_self _
private lemma posSemidef_diag_re_nonneg {n : Type} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) (i : n) : 0 ≤ (M i i).re := by
  have h := hM.2 (Finsupp.single i 1)
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)] at h
  simp only [star_one, one_mul, mul_one] at h
  exact (Complex.le_def.mp h).1
private lemma posSemidef_sum {ι n : Type} [Fintype n] [DecidableEq n]
    (s : Finset ι) (f : ι → Matrix n n ℂ) (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
private lemma posSemidef_pureState {n : Type} [Fintype n] [DecidableEq n] (v : n → ℂ) :
    (pureState v).PosSemidef := by
  let R : Matrix (Fin 1) n ℂ := Matrix.of fun _ j => star (v j)
  have h : pureState v = Rᴴ * R := by
    ext i j
    simp [R, pureState, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self R
private lemma posSemidef_transpose {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) : Aᵀ.PosSemidef := by
  have h1 := posSemidef_eq_sqrt_conjTranspose_mul hA
  let S := (CFC.sqrt A).map star
  have h2 : Aᵀ = Sᴴ * S := by
    conv_lhs => rw [h1]
    ext i j
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      S, Matrix.map_apply, star_star, mul_comm]
  rw [h2]
  exact Matrix.posSemidef_conjTranspose_mul_self S
private lemma trace_conj_unitary {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    ((U : Matrix n n ℂ) * A * (U : Matrix n n ℂ)ᴴ).trace = A.trace := by
  rw [Matrix.trace_mul_cycle, unitary_conjTranspose_mul, Matrix.one_mul]
private lemma trace_conjTranspose_unitary {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    ((U : Matrix n n ℂ)ᴴ * A * (U : Matrix n n ℂ)).trace = A.trace := by
  rw [Matrix.trace_mul_cycle, unitary_mul_conjTranspose, Matrix.one_mul]
private lemma exists_antitone_equiv {n : Type} [Fintype n] (f : n → ℝ) :
    ∃ e : Fin (Fintype.card n) ≃ n, Antitone (f ∘ e) := by
  let e0 := (Fintype.equivFin n).symm
  let g : Fin (Fintype.card n) → ℝ := f ∘ e0
  let σ : Equiv.Perm (Fin (Fintype.card n)) :=
    Tuple.sort (fun i => OrderDual.toDual (g i))
  refine ⟨σ.trans e0, ?_⟩
  intro i j hij
  exact Tuple.monotone_sort (fun k => OrderDual.toDual (g k)) hij
private lemma filter_lt_card_le (m k : ℕ) :
    (Finset.univ.filter (fun j : Fin m => j.val < k)).card ≤ k := by
  have h1 : (Finset.univ.filter (fun j : Fin m => j.val < k)).card =
      ((Finset.univ.filter (fun j : Fin m => j.val < k)).image Fin.val).card :=
    (Finset.card_image_of_injective _ Fin.val_injective).symm
  rw [h1]
  have hsub : (Finset.univ.filter (fun j : Fin m => j.val < k)).image Fin.val ⊆ Finset.range k := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
  exact (Finset.card_le_card hsub).trans (by simp)
private lemma filter_lt_card_eq {m r : ℕ} (hr : r ≤ m) :
    (Finset.univ.filter (fun j : Fin m => j.val < r)).card = r := by
  have hbij : (Finset.univ.filter (fun j : Fin m => j.val < r)).card =
      (Finset.univ : Finset (Fin r)).card := by
    refine Finset.card_bij (fun (i : Fin m) hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (by simpa using congr_arg Fin.val h))
      (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hr⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
  simpa using hbij
private lemma kyFan_1d_bound {m : ℕ} (d α : Fin m → ℝ) (hd_anti : Antitone d)
    (hd_nonneg : ∀ i, 0 ≤ d i) (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∀ i, α i ≤ 1)
    (k : ℕ) (hα_sum : ∑ i, α i ≤ k) :
    ∑ i, α i * d i ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), d i := by
  by_cases hkm : m ≤ k
  · have hfilt : Finset.univ.filter (fun i : Fin m => i.val < k) = Finset.univ := by
      ext i; simp [Nat.lt_of_lt_of_le i.isLt hkm]
    rw [hfilt]
    exact Finset.sum_le_sum fun i _ => by nlinarith [hd_nonneg i, hα1 i]
  · have hlt : k < m := Nat.lt_of_not_le hkm
    let kFin : Fin m := ⟨k, hlt⟩
    let c : ℝ := d kFin
    have hc : 0 ≤ c := hd_nonneg kFin
    let S := Finset.univ.filter (fun i : Fin m => i.val < k)
    have hScard : (S.card : ℝ) = k := by exact_mod_cast filter_lt_card_eq hlt.le
    have hsplit : ∑ i : Fin m, α i * d i - ∑ i ∈ S, d i =
        ∑ i ∈ S, (α i - 1) * d i + ∑ i ∈ Sᶜ, α i * d i := by
      have h1 : ∑ i : Fin m, α i * d i = ∑ i ∈ S, α i * d i + ∑ i ∈ Sᶜ, α i * d i :=
        (Finset.sum_add_sum_compl S _).symm
      rw [h1, add_sub_right_comm, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun i _ => by ring
    have hpart1 : ∑ i ∈ S, (α i - 1) * d i ≤ ∑ i ∈ S, (α i - 1) * c := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hik : i ≤ kFin := le_of_lt (Fin.mk_lt_mk.mpr (Finset.mem_filter.mp hi).2)
      nlinarith [hd_anti hik, hα1 i]
    have hpart2 : ∑ i ∈ Sᶜ, α i * d i ≤ ∑ i ∈ Sᶜ, α i * c := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hnot : ¬(i.val < k) := by simpa [S] using hi
      have hki : kFin ≤ i := Fin.mk_le_mk.mpr (not_lt.mp hnot)
      nlinarith [hd_anti hki, hα0 i]
    have hsum_c : ∑ i ∈ S, (α i - 1) * c + ∑ i ∈ Sᶜ, α i * c = ((∑ i : Fin m, α i) - k) * c := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_one, hScard, ← add_mul]
      have : (∑ i ∈ S, α i) - (k : ℝ) + ∑ i ∈ Sᶜ, α i = (∑ i : Fin m, α i) - k := by
        rw [← Finset.sum_add_sum_compl S α]; ring
      rw [this]
    have hle0 : ((∑ i : Fin m, α i) - k) * c ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hα_sum) hc
    linarith
private noncomputable def kyFan {n : Type} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (k : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ P : Matrix n n ℂ, P.PosSemidef ∧ (1 - P).PosSemidef ∧
    (P.trace).re ≤ k ∧ r = (Matrix.trace (P * ρ)).re }
private lemma kyFan_eq_sum_top_eigenvalues {n : Type} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (k : ℕ)
    (e : Fin (Fintype.card n) ≃ n) (he : Antitone (hρ.isHermitian.eigenvalues ∘ e)) :
    kyFan ρ k = ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card n) => j.val < k),
      hρ.isHermitian.eigenvalues (e j) := by
  let U := hρ.isHermitian.eigenvectorUnitary
  let lam := hρ.isHermitian.eigenvalues
  have hspec : ρ = (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (lam i : ℂ)) * (U : Matrix n n ℂ)ᴴ :=
    spectral_decomp hρ.isHermitian
  have htr_P : ∀ P : Matrix n n ℂ,
      (Matrix.trace (P * ρ)).re =
      ∑ j : Fin (Fintype.card n),
        (((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)) (e j) (e j)).re * lam (e j) := by
    intro P
    have h1 : Matrix.trace (P * ρ) =
        Matrix.trace (((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)) *
          Matrix.diagonal (fun i => (lam i : ℂ))) := by
      conv_lhs => rw [hspec]
      calc Matrix.trace (P * ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (lam i : ℂ)) * (U : Matrix n n ℂ)ᴴ))
          = Matrix.trace ((P * ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (lam i : ℂ)))) * (U : Matrix n n ℂ)ᴴ) := by
            rw [← Matrix.mul_assoc]
        _ = Matrix.trace ((U : Matrix n n ℂ)ᴴ * (P * ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (lam i : ℂ))))) :=
            Matrix.trace_mul_comm _ _
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact (Equiv.sum_comp e _).symm
  let d₁ : n → ℝ := fun i => if (e.symm i).val < k then 1 else 0
  let d₀ : n → ℝ := fun i => if (e.symm i).val < k then 0 else 1
  let P₀ : Matrix n n ℂ := (U : Matrix n n ℂ) *
    Matrix.diagonal (fun i => (d₁ i : ℂ)) * (U : Matrix n n ℂ)ᴴ
  have hP₀_psd : P₀.PosSemidef :=
    posSemidef_conj_unitary U (posSemidef_diagonal_ofReal d₁ fun i => by dsimp [d₁]; split_ifs <;> norm_num)
  have h1P₀_psd : (1 - P₀).PosSemidef := by
    have heq : 1 - P₀ = (U : Matrix n n ℂ) *
        Matrix.diagonal (fun i => (d₀ i : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
      have h1 : (1 : Matrix n n ℂ) = (U : Matrix n n ℂ) * Matrix.diagonal (fun _ : n => (1 : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
        rw [Matrix.diagonal_one, Matrix.mul_one, unitary_mul_conjTranspose]
      conv_lhs => rw [h1]
      dsimp only [P₀]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j
      by_cases hij : i = j
      · subst hij; simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, d₁, d₀]; split_ifs <;> simp
      · simp [hij]
    rw [heq]
    exact posSemidef_conj_unitary U (posSemidef_diagonal_ofReal d₀ fun i => by dsimp [d₀]; split_ifs <;> norm_num)
  have hP₀_tr : (P₀.trace).re ≤ k := by
    dsimp only [P₀]
    rw [trace_conj_unitary, Matrix.trace_diagonal]
    simp only [Complex.re_sum, Complex.ofReal_re, d₁]
    rw [← Equiv.sum_comp e]
    simp only [Equiv.symm_apply_apply, Finset.sum_boole]
    exact_mod_cast filter_lt_card_le (Fintype.card n) k
  have hP₀_val : (Matrix.trace (P₀ * ρ)).re =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card n) => j.val < k), lam (e j) := by
    rw [htr_P P₀]
    have hdiag : (U : Matrix n n ℂ)ᴴ * P₀ * (U : Matrix n n ℂ) =
        Matrix.diagonal (fun i => (d₁ i : ℂ)) := by
      dsimp only [P₀]
      calc _ = ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
            Matrix.diagonal (fun i => (d₁ i : ℂ)) *
            ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [unitary_conjTranspose_mul, Matrix.one_mul, Matrix.mul_one]
    rw [hdiag]
    simp only [Matrix.diagonal_apply_eq, Complex.ofReal_re, d₁, Equiv.symm_apply_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hub : ∀ r ∈ { r : ℝ | ∃ P : Matrix n n ℂ, P.PosSemidef ∧ (1 - P).PosSemidef ∧
      (P.trace).re ≤ k ∧ r = (Matrix.trace (P * ρ)).re },
      r ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card n) => j.val < k), lam (e j) := by
    rintro r ⟨P, hP, h1P, hPtr, rfl⟩
    rw [htr_P P]
    let α : Fin (Fintype.card n) → ℝ := fun j =>
      (((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)) (e j) (e j)).re
    have hα0 : ∀ j, 0 ≤ α j := fun j =>
      posSemidef_diag_re_nonneg (posSemidef_conjTranspose_unitary U hP) (e j)
    have hα1 : ∀ j, α j ≤ 1 := by
      intro j
      have h := posSemidef_diag_re_nonneg (posSemidef_conjTranspose_unitary U h1P) (e j)
      have heq : (U : Matrix n n ℂ)ᴴ * (1 - P) * (U : Matrix n n ℂ) =
          1 - (U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, unitary_conjTranspose_mul]
      rw [heq, Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at h
      linarith
    have hαsum : ∑ j, α j ≤ k := by
      have heq : ∑ j, α j = (P.trace).re := by
        dsimp only [α]
        rw [Equiv.sum_comp e (fun i => (((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)) i i).re),
          ← Complex.re_sum]
        change (((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)).trace).re = (P.trace).re
        rw [trace_conjTranspose_unitary]
      linarith
    exact kyFan_1d_bound (lam ∘ e) α he (fun j => hρ.eigenvalues_nonneg (e j)) hα0 hα1 k hαsum
  unfold kyFan
  refine le_antisymm ?_ ?_
  · exact csSup_le ⟨_, P₀, hP₀_psd, h1P₀_psd, hP₀_tr, rfl⟩ hub
  · rw [← hP₀_val]
    exact le_csSup ⟨_, hub⟩ ⟨P₀, hP₀_psd, h1P₀_psd, hP₀_tr, rfl⟩
private lemma trace_mul_le_kyFan {n : Type} [Fintype n] [DecidableEq n]
    {ρ P : Matrix n n ℂ} (hρ : ρ.PosSemidef) (k : ℕ)
    (hP : P.PosSemidef) (h1P : (1 - P).PosSemidef) (hPtr : (P.trace).re ≤ k) :
    (Matrix.trace (P * ρ)).re ≤ kyFan ρ k := by
  obtain ⟨e, he⟩ := exists_antitone_equiv hρ.isHermitian.eigenvalues
  have hbdd : BddAbove { r : ℝ | ∃ P : Matrix n n ℂ, P.PosSemidef ∧ (1 - P).PosSemidef ∧
      (P.trace).re ≤ k ∧ r = (Matrix.trace (P * ρ)).re } := by
    let U := hρ.isHermitian.eigenvectorUnitary
    let lam := hρ.isHermitian.eigenvalues
    have hspec : ρ = (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (lam i : ℂ)) * (U : Matrix n n ℂ)ᴴ :=
      spectral_decomp hρ.isHermitian
    refine ⟨∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card n) => j.val < k), lam (e j), ?_⟩
    rintro r ⟨Q, hQ, h1Q, hQtr, rfl⟩
    have htr : (Matrix.trace (Q * ρ)).re =
        ∑ j : Fin (Fintype.card n),
          (((U : Matrix n n ℂ)ᴴ * Q * (U : Matrix n n ℂ)) (e j) (e j)).re * lam (e j) := by
      have h1 : Matrix.trace (Q * ρ) =
          Matrix.trace (((U : Matrix n n ℂ)ᴴ * Q * (U : Matrix n n ℂ)) *
            Matrix.diagonal (fun i => (lam i : ℂ))) := by
        conv_lhs => rw [hspec]
        calc Matrix.trace (Q * ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (lam i : ℂ)) * (U : Matrix n n ℂ)ᴴ))
            = Matrix.trace ((Q * ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (lam i : ℂ)))) * (U : Matrix n n ℂ)ᴴ) := by
              rw [← Matrix.mul_assoc]
          _ = Matrix.trace ((U : Matrix n n ℂ)ᴴ * (Q * ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (lam i : ℂ))))) :=
              Matrix.trace_mul_comm _ _
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [h1]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Complex.re_sum,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact (Equiv.sum_comp e _).symm
    rw [htr]
    let α : Fin (Fintype.card n) → ℝ := fun j =>
      (((U : Matrix n n ℂ)ᴴ * Q * (U : Matrix n n ℂ)) (e j) (e j)).re
    have hα0 : ∀ j, 0 ≤ α j := fun j =>
      posSemidef_diag_re_nonneg (posSemidef_conjTranspose_unitary U hQ) (e j)
    have hα1 : ∀ j, α j ≤ 1 := by
      intro j
      have h := posSemidef_diag_re_nonneg (posSemidef_conjTranspose_unitary U h1Q) (e j)
      have heq : (U : Matrix n n ℂ)ᴴ * (1 - Q) * (U : Matrix n n ℂ) =
          1 - (U : Matrix n n ℂ)ᴴ * Q * (U : Matrix n n ℂ) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, unitary_conjTranspose_mul]
      rw [heq, Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at h
      linarith
    have hαsum : ∑ j, α j ≤ k := by
      have heq : ∑ j, α j = (Q.trace).re := by
        dsimp only [α]
        rw [Equiv.sum_comp e (fun i => (((U : Matrix n n ℂ)ᴴ * Q * (U : Matrix n n ℂ)) i i).re),
          ← Complex.re_sum]
        change (((U : Matrix n n ℂ)ᴴ * Q * (U : Matrix n n ℂ)).trace).re = (Q.trace).re
        rw [trace_conjTranspose_unitary]
      linarith
    exact kyFan_1d_bound (lam ∘ e) α he (fun j => hρ.eigenvalues_nonneg (e j)) hα0 hα1 k hαsum
  exact le_csSup hbdd ⟨P, hP, h1P, hPtr, rfl⟩
private lemma kyFan_subadditive {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n]
    (ρ : ι → Matrix n n ℂ) (hρ : ∀ i, (ρ i).PosSemidef) (k : ℕ) :
    kyFan (∑ i, ρ i) k ≤ ∑ i, kyFan (ρ i) k := by
  unfold kyFan
  refine csSup_le ⟨0, 0, Matrix.PosSemidef.zero, by simpa using Matrix.PosSemidef.one,
    by simp, by simp⟩ ?_
  rintro r ⟨P, hP, h1P, hPtr, rfl⟩
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  exact Finset.sum_le_sum fun i _ => trace_mul_le_kyFan (hρ i) k hP h1P hPtr
private lemma kyFan_smul_nonneg {n : Type} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) {c : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    kyFan ((c : ℂ) • ρ) k = c * kyFan ρ k := by
  have hcρ : ((c : ℂ) • ρ).PosSemidef := hρ.smul (ofReal_nonneg_complex hc)
  refine le_antisymm ?_ ?_
  · unfold kyFan
    refine csSup_le ⟨0, 0, Matrix.PosSemidef.zero, by simpa using Matrix.PosSemidef.one,
      by simp, by simp⟩ ?_
    rintro r ⟨P, hP, h1P, hPtr, rfl⟩
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_left (trace_mul_le_kyFan hρ k hP h1P hPtr) hc
  · by_cases hc0 : c = 0
    · subst hc0
      rw [zero_mul]
      simpa using trace_mul_le_kyFan hcρ k Matrix.PosSemidef.zero
        (by simpa using Matrix.PosSemidef.one) (by simp)
    · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      rw [← le_div_iff₀' hcpos]
      unfold kyFan
      refine csSup_le ⟨0, 0, Matrix.PosSemidef.zero, by simpa using Matrix.PosSemidef.one,
        by simp, by simp⟩ ?_
      rintro r ⟨P, hP, h1P, hPtr, rfl⟩
      rw [le_div_iff₀' hcpos]
      have hle := trace_mul_le_kyFan hcρ k hP h1P hPtr
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hle
      exact hle
private lemma kyFan_transpose {n : Type} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (k : ℕ) :
    kyFan ρᵀ k = kyFan ρ k := by
  have hle : ∀ (A : Matrix n n ℂ), A.PosSemidef → kyFan Aᵀ k ≤ kyFan A k := by
    intro A hA
    unfold kyFan
    refine csSup_le ⟨0, 0, Matrix.PosSemidef.zero, by simpa using Matrix.PosSemidef.one,
      by simp, by simp⟩ ?_
    rintro r ⟨P, hP, h1P, hPtr, rfl⟩
    have hPt : Pᵀ.PosSemidef := posSemidef_transpose hP
    have h1Pt : (1 - Pᵀ).PosSemidef := by
      have : 1 - Pᵀ = (1 - P)ᵀ := by rw [Matrix.transpose_sub, Matrix.transpose_one]
      rw [this]; exact posSemidef_transpose h1P
    have hPt_tr : (Pᵀ.trace).re ≤ k := by rwa [Matrix.trace_transpose]
    have htr : (Matrix.trace (P * Aᵀ)).re = (Matrix.trace (Pᵀ * A)).re := by
      rw [← Matrix.trace_transpose (P * Aᵀ), Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.trace_mul_comm]
    rw [htr]
    exact trace_mul_le_kyFan hA k hPt h1Pt hPt_tr
  exact le_antisymm (hle ρ hρ) (by simpa using hle ρᵀ (posSemidef_transpose hρ))
private lemma kyFan_mul_conjTranspose_le {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (M : Matrix a b ℂ) (k : ℕ) :
    kyFan (M * Mᴴ) k ≤ kyFan (Mᴴ * M) k := by
  have hA : (M * Mᴴ).PosSemidef := by
    have : M * Mᴴ = (Mᴴ)ᴴ * Mᴴ := by rw [Matrix.conjTranspose_conjTranspose]
    rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self Mᴴ
  have hB : (Mᴴ * M).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  obtain ⟨e, he⟩ := exists_antitone_equiv hA.isHermitian.eigenvalues
  rw [kyFan_eq_sum_top_eigenvalues hA k e he]
  let U := hA.isHermitian.eigenvectorUnitary
  let lam := hA.isHermitian.eigenvalues
  have hspec : M * Mᴴ = (U : Matrix a a ℂ) * Matrix.diagonal (fun i => (lam i : ℂ)) * (U : Matrix a a ℂ)ᴴ :=
    spectral_decomp hA.isHermitian
  let S := (Finset.univ.filter (fun j : Fin (Fintype.card a) => j.val < k)).filter (fun j => 0 < lam (e j))
  have hsum_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card a) => j.val < k), lam (e j) =
      ∑ j ∈ S, lam (e j) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hjS => ?_
    have hnot : ¬(0 < lam (e j)) := by simpa [S, hj] using hjS
    exact le_antisymm (not_lt.mp hnot) (hA.eigenvalues_nonneg (e j))
  rw [hsum_eq]
  let u : Fin (Fintype.card a) → a → ℂ := fun j x => (U : Matrix a a ℂ) x (e j)
  have hu_ortho : ∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0 := by
    intro i j
    have h := congr_fun (congr_fun (unitary_conjTranspose_mul U) (e i)) (e j)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      e.injective.eq_iff] at h
    exact h
  have hu_eig : ∀ j, (M * Mᴴ) *ᵥ u j = (lam (e j) : ℂ) • u j := by
    intro j; ext x
    have h1 : (M * Mᴴ) * (U : Matrix a a ℂ) = (U : Matrix a a ℂ) * Matrix.diagonal (fun i => (lam i : ℂ)) := by
      rw [hspec, Matrix.mul_assoc, Matrix.mul_assoc, unitary_conjTranspose_mul, Matrix.mul_one]
    have h2 := congr_fun (congr_fun h1 x) (e j)
    rw [Matrix.mul_diagonal] at h2
    simpa [u, Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm] using h2
  let v : Fin (Fintype.card a) → b → ℂ := fun j =>
    (((Real.sqrt (lam (e j)))⁻¹ : ℝ) : ℂ) • (Mᴴ *ᵥ u j)
  have hv_ortho : ∀ i ∈ S, ∀ j ∈ S, star (v i) ⬝ᵥ v j = if i = j then 1 else 0 := by
    intro i hi j hj
    have hi_pos : 0 < lam (e i) := (Finset.mem_filter.mp hi).2
    have hdot : star (Mᴴ *ᵥ u i) ⬝ᵥ (Mᴴ *ᵥ u j) = star (u i) ⬝ᵥ ((M * Mᴴ) *ᵥ u j) := by
      rw [← Matrix.mulVec_mulVec]
      let w := Mᴴ *ᵥ u j
      change star (Mᴴ *ᵥ u i) ⬝ᵥ w = star (u i) ⬝ᵥ (M *ᵥ w)
      simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
        Finset.mul_sum, Finset.sum_mul, star_sum, star_mul', star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    dsimp only [v]
    simp only [Pi.smul_apply, smul_eq_mul, dotProduct, Pi.star_apply, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    have hpull : ∑ y : b, (((Real.sqrt (lam (e i)))⁻¹ : ℝ) : ℂ) * starRingEnd ℂ ((Mᴴ *ᵥ u i) y) *
        ((((Real.sqrt (lam (e j)))⁻¹ : ℝ) : ℂ) * (Mᴴ *ᵥ u j) y) =
        (((Real.sqrt (lam (e i)))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (lam (e j)))⁻¹ : ℝ) : ℂ) *
          (star (Mᴴ *ᵥ u i) ⬝ᵥ (Mᴴ *ᵥ u j)) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hpull, hdot, hu_eig j, dotProduct_smul, hu_ortho i j]
    split_ifs with hij
    · subst hij
      simp only [smul_eq_mul, mul_one, ← Complex.ofReal_mul]
      have hsq : (Real.sqrt (lam (e i)))⁻¹ * (Real.sqrt (lam (e i)))⁻¹ * lam (e i) = 1 := by
        rw [← mul_inv, Real.mul_self_sqrt hi_pos.le, inv_mul_cancel₀ hi_pos.ne']
      rw [hsq, Complex.ofReal_one]
    · simp
  let Q : Matrix b b ℂ := ∑ j ∈ S, pureState (v j)
  have hQ_psd : Q.PosSemidef := posSemidef_sum S (fun j => pureState (v j)) (fun j _ => posSemidef_pureState _)
  have hQ_herm : Qᴴ = Q := hQ_psd.isHermitian.eq
  have hQ_idem : Q * Q = Q := by
    dsimp only [Q]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · ext x y
      simp only [Matrix.mul_apply, pureState, Matrix.vecMulVec_apply, Pi.star_apply]
      have hpull : ∑ z : b, v i x * star (v i z) * (v i z * star (v i y)) =
          v i x * (star (v i) ⬝ᵥ v i) * star (v i y) := by
        simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ => by ring
      rw [hpull, hv_ortho i hi i hi, if_pos rfl, mul_one]
    · intro j hj hji
      ext x y
      simp only [Matrix.mul_apply, pureState, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.zero_apply]
      have hpull : ∑ z : b, v i x * star (v i z) * (v j z * star (v j y)) =
          v i x * (star (v i) ⬝ᵥ v j) * star (v j y) := by
        simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ => by ring
      rw [hpull, hv_ortho i hi j hj, if_neg (Ne.symm hji), mul_zero, zero_mul]
    · intro hnot; exact absurd hi hnot
  have h1Q_psd : (1 - Q).PosSemidef := by
    have heq : 1 - Q = (1 - Q)ᴴ * (1 - Q) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQ_herm, Matrix.sub_mul,
        Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hQ_idem]
      abel
    rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have hQ_tr : (Q.trace).re ≤ k := by
    dsimp only [Q]
    rw [Matrix.trace_sum, Complex.re_sum]
    have hterm : ∀ j ∈ S, ((pureState (v j)).trace).re = 1 := by
      intro j hj
      have h1 : (pureState (v j)).trace = star (v j) ⬝ᵥ v j := by
        simp [Matrix.trace, Matrix.diag_apply, pureState, Matrix.vecMulVec_apply, dotProduct, mul_comm]
      rw [h1, hv_ortho j hj j hj, if_pos rfl, Complex.one_re]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hScard : S.card ≤ k :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (filter_lt_card_le (Fintype.card a) k)
    exact_mod_cast hScard
  have hQ_val : (Matrix.trace (Q * (Mᴴ * M))).re = ∑ j ∈ S, lam (e j) := by
    dsimp only [Q]
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have htr1 : Matrix.trace (pureState (v j) * (Mᴴ * M)) = star (v j) ⬝ᵥ ((Mᴴ * M) *ᵥ v j) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState, Matrix.vecMulVec_apply,
        dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [htr1]
    have hMv : (Mᴴ * M) *ᵥ v j = (lam (e j) : ℂ) • v j := by
      dsimp only [v]
      rw [Matrix.mulVec_smul]
      have h1 : (Mᴴ * M) *ᵥ (Mᴴ *ᵥ u j) = Mᴴ *ᵥ ((M * Mᴴ) *ᵥ u j) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [h1, hu_eig j, Matrix.mulVec_smul, smul_comm]
    rw [hMv, dotProduct_smul, hv_ortho j hj j hj, if_pos rfl, smul_eq_mul, mul_one, Complex.ofReal_re]
  rw [← hQ_val]
  exact trace_mul_le_kyFan hB k hQ_psd h1Q_psd hQ_tr
private lemma kyFan_mul_conjTranspose_eq {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (M : Matrix a b ℂ) (k : ℕ) :
    kyFan (M * Mᴴ) k = kyFan (Mᴴ * M) k :=
  le_antisymm (kyFan_mul_conjTranspose_le M k)
    (by simpa [Matrix.conjTranspose_conjTranspose] using kyFan_mul_conjTranspose_le Mᴴ k)
private def redA {a b : Type} [Fintype b] (ψ : a × b → ℂ) : Matrix a a ℂ :=
  partialTraceRight (pureState ψ)
private def redB {a b : Type} [Fintype a] (ψ : a × b → ℂ) : Matrix b b ℂ :=
  Matrix.of fun k l => ∑ i, ψ (i, k) * star (ψ (i, l))
private lemma redA_eq_mul_conjTranspose {a b : Type} [Fintype b] (ψ : a × b → ℂ) :
    redA ψ = (Matrix.of fun i k => ψ (i, k)) * (Matrix.of fun i k => ψ (i, k))ᴴ := by
  ext i j
  simp [redA, partialTraceRight, pureState, Matrix.vecMulVec_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
private lemma redB_eq_conjTranspose_mul_transpose {a b : Type} [Fintype a] (ψ : a × b → ℂ) :
    redB ψ = ((Matrix.of fun i k => ψ (i, k))ᴴ * (Matrix.of fun i k => ψ (i, k)))ᵀ := by
  ext k l; simp [redB, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]
private lemma redA_posSemidef {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    (ψ : a × b → ℂ) : (redA ψ).PosSemidef := by
  rw [redA_eq_mul_conjTranspose]
  have h : (Matrix.of fun i k => ψ (i, k)) * (Matrix.of fun i k => ψ (i, k))ᴴ =
      ((Matrix.of fun i k => ψ (i, k))ᴴ)ᴴ * (Matrix.of fun i k => ψ (i, k))ᴴ := by
    rw [Matrix.conjTranspose_conjTranspose]
  rw [h]; exact Matrix.posSemidef_conjTranspose_mul_self _
private lemma redB_posSemidef {a b : Type} [Fintype a] [Fintype b] [DecidableEq b]
    (ψ : a × b → ℂ) : (redB ψ).PosSemidef := by
  rw [redB_eq_conjTranspose_mul_transpose]
  exact posSemidef_transpose (Matrix.posSemidef_conjTranspose_mul_self _)
private lemma kyFan_redA_eq_redB {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ψ : a × b → ℂ) (k : ℕ) :
    kyFan (redA ψ) k = kyFan (redB ψ) k := by
  rw [redA_eq_mul_conjTranspose, redB_eq_conjTranspose_mul_transpose,
    kyFan_transpose (Matrix.posSemidef_conjTranspose_mul_self _),
    kyFan_mul_conjTranspose_eq]
private lemma sum_redB_alice_meas {x y x' : Type} [Fintype x] [DecidableEq x]
    [Fintype y] [DecidableEq y] [Fintype x'] [DecidableEq x']
    (KA : ℕ) (V : Fin KA → Matrix x' x ℂ) (hV : ∑ i, (V i)ᴴ * V i = 1) (ψ : x × y → ℂ) :
    ∑ i, redB ((V i ⊗ₖ (1 : Matrix y y ℂ)) *ᵥ ψ) = redB ψ := by
  ext y₁ y₂
  simp only [Matrix.sum_apply, redB, Matrix.of_apply, Matrix.mulVec, dotProduct,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hsimp : ∀ (i : Fin KA) (x'₀ : x') (y₀ : y),
      (∑ z : x × y, (V i x'₀ z.1 * if y₀ = z.2 then (1 : ℂ) else 0) * ψ z) =
      ∑ x₀ : x, V i x'₀ x₀ * ψ (x₀, y₀) := by
    intro i x'₀ y₀
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₀ _ => by simp [mul_ite, ite_mul]
  simp_rw [hsimp]
  calc ∑ i : Fin KA, ∑ x'₀ : x',
        (∑ x₁ : x, V i x'₀ x₁ * ψ (x₁, y₁)) * star (∑ x₂ : x, V i x'₀ x₂ * ψ (x₂, y₂))
      = ∑ i : Fin KA, ∑ x'₀ : x', ∑ x₁ : x, ∑ x₂ : x,
          (star (V i x'₀ x₂) * V i x'₀ x₁) * (ψ (x₁, y₁) * star (ψ (x₂, y₂))) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x'₀ _ => ?_
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₂ _ => by rw [star_mul]; ring
    _ = ∑ x₁ : x, ∑ x₂ : x,
          (∑ i : Fin KA, ((V i)ᴴ * V i) x₂ x₁) * (ψ (x₁, y₁) * star (ψ (x₂, y₂))) := by
        simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        trans ∑ x'₀ : x', ∑ x₁ : x, ∑ x₂ : x, ∑ i : Fin KA,
            star (V i x'₀ x₂) * V i x'₀ x₁ * (ψ (x₁, y₁) * star (ψ (x₂, y₂)))
        · refine Finset.sum_congr rfl fun x'₀ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₂ _ => Finset.sum_comm
    _ = ∑ x₁ : x, ∑ x₂ : x, (1 : Matrix x x ℂ) x₂ x₁ * (ψ (x₁, y₁) * star (ψ (x₂, y₂))) := by
        refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
        have h := congr_fun (congr_fun hV x₂) x₁
        simp only [Matrix.sum_apply] at h; rw [h]
    _ = ∑ x₁ : x, ψ (x₁, y₁) * star (ψ (x₁, y₂)) := by
        refine Finset.sum_congr rfl fun x₁ _ => by simp [Matrix.one_apply]
private lemma sum_redA_bob_meas {x y y' : Type} [Fintype x] [DecidableEq x]
    [Fintype y] [DecidableEq y] [Fintype y'] [DecidableEq y']
    (KB : ℕ) (W : Fin KB → Matrix y' y ℂ) (hW : ∑ j, (W j)ᴴ * W j = 1) (ψ : x × y → ℂ) :
    ∑ j, redA (((1 : Matrix x x ℂ) ⊗ₖ W j) *ᵥ ψ) = redA ψ := by
  ext x₁ x₂
  simp only [Matrix.sum_apply, redA, partialTraceRight, pureState, Matrix.vecMulVec_apply,
    Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Pi.star_apply]
  have hsimp : ∀ (j : Fin KB) (x₀ : x) (y'₀ : y'),
      (∑ z : x × y, ((if x₀ = z.1 then (1 : ℂ) else 0) * W j y'₀ z.2) * ψ z) =
      ∑ y₀ : y, W j y'₀ y₀ * ψ (x₀, y₀) := by
    intro j x₀ y'₀
    rw [Fintype.sum_prod_type]
    simp [ite_mul]
  simp_rw [hsimp]
  calc ∑ j : Fin KB, ∑ y'₀ : y',
        (∑ y₁ : y, W j y'₀ y₁ * ψ (x₁, y₁)) * star (∑ y₂ : y, W j y'₀ y₂ * ψ (x₂, y₂))
      = ∑ j : Fin KB, ∑ y'₀ : y', ∑ y₁ : y, ∑ y₂ : y,
          (star (W j y'₀ y₂) * W j y'₀ y₁) * (ψ (x₁, y₁) * star (ψ (x₂, y₂))) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y'₀ _ => ?_
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y₂ _ => by rw [star_mul]; ring
    _ = ∑ y₁ : y, ∑ y₂ : y,
          (∑ j : Fin KB, ((W j)ᴴ * W j) y₂ y₁) * (ψ (x₁, y₁) * star (ψ (x₂, y₂))) := by
        simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        trans ∑ y'₀ : y', ∑ y₁ : y, ∑ y₂ : y, ∑ j : Fin KB,
            star (W j y'₀ y₂) * W j y'₀ y₁ * (ψ (x₁, y₁) * star (ψ (x₂, y₂)))
        · refine Finset.sum_congr rfl fun y'₀ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y₂ _ => Finset.sum_comm
    _ = ∑ y₁ : y, ∑ y₂ : y, (1 : Matrix y y ℂ) y₂ y₁ * (ψ (x₁, y₁) * star (ψ (x₂, y₂))) := by
        refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
        have h := congr_fun (congr_fun hW y₂) y₁
        simp only [Matrix.sum_apply] at h; rw [h]
    _ = ∑ y₁ : y, ψ (x₁, y₁) * star (ψ (x₂, y₁)) := by
        refine Finset.sum_congr rfl fun y₁ _ => by simp [Matrix.one_apply]
private lemma kyFan_LQCCFamily_le {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {n : ℕ} {x y ι : Type}
    [Fintype x] [DecidableEq x] [Fintype y] [DecidableEq y]
    {K : ι → Matrix (x × y) (a × b) ℂ} (hK : LQCCFamily a b n x y ι K) :
    ∃ _ : Fintype ι, ∀ (ψ : a × b → ℂ) (k : ℕ),
      kyFan (redA ψ) k ≤ ∑ t : ι, kyFan (redA (K t *ᵥ ψ)) k := by
  induction hK with
  | start => exact ⟨inferInstance, fun ψ k => by simp [Matrix.one_mulVec]⟩
  | @round n x y ι x' y' _ _ _ _ _ _ _ _ K hK KA KB V W hV hW ih =>
    obtain ⟨hF, hih⟩ := ih
    letI : Fintype ι := hF
    refine ⟨inferInstance, fun ψ k => ?_⟩
    have hstep1 : ∀ h : ι,
        kyFan (redA (K h *ᵥ ψ)) k ≤
          ∑ i : Fin KA, kyFan (redA ((V h i ⊗ₖ (1 : Matrix y y ℂ)) *ᵥ (K h *ᵥ ψ))) k := by
      intro h
      rw [kyFan_redA_eq_redB, ← sum_redB_alice_meas KA (V h) (hV h) (K h *ᵥ ψ)]
      calc kyFan (∑ i : Fin KA, redB ((V h i ⊗ₖ (1 : Matrix y y ℂ)) *ᵥ (K h *ᵥ ψ))) k
          ≤ ∑ i : Fin KA, kyFan (redB ((V h i ⊗ₖ (1 : Matrix y y ℂ)) *ᵥ (K h *ᵥ ψ))) k :=
            kyFan_subadditive _ (fun i => redB_posSemidef _) k
        _ = ∑ i : Fin KA, kyFan (redA ((V h i ⊗ₖ (1 : Matrix y y ℂ)) *ᵥ (K h *ᵥ ψ))) k :=
            Finset.sum_congr rfl fun i _ => (kyFan_redA_eq_redB _ k).symm
    have hstep2 : ∀ (h : ι) (i : Fin KA),
        kyFan (redA ((V h i ⊗ₖ (1 : Matrix y y ℂ)) *ᵥ (K h *ᵥ ψ))) k ≤
          ∑ j : Fin KB, kyFan (redA (((1 : Matrix x' x' ℂ) ⊗ₖ W (h, i) j) *ᵥ
            ((V h i ⊗ₖ (1 : Matrix y y ℂ)) *ᵥ (K h *ᵥ ψ)))) k := by
      intro h i
      rw [← sum_redA_bob_meas KB (W (h, i)) (hW (h, i))]
      exact kyFan_subadditive _ (fun j => redA_posSemidef _) k
    calc kyFan (redA ψ) k
        ≤ ∑ h : ι, kyFan (redA (K h *ᵥ ψ)) k := hih ψ k
      _ ≤ ∑ h : ι, ∑ i : Fin KA, kyFan (redA ((V h i ⊗ₖ (1 : Matrix y y ℂ)) *ᵥ (K h *ᵥ ψ))) k :=
          Finset.sum_le_sum fun h _ => hstep1 h
      _ ≤ ∑ h : ι, ∑ i : Fin KA, ∑ j : Fin KB,
            kyFan (redA (((1 : Matrix x' x' ℂ) ⊗ₖ W (h, i) j) *ᵥ
              ((V h i ⊗ₖ (1 : Matrix y y ℂ)) *ᵥ (K h *ᵥ ψ)))) k :=
          Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun i _ => hstep2 h i
      _ = ∑ t : (ι × Fin KA) × Fin KB,
            kyFan (redA ((((1 : Matrix x' x' ℂ) ⊗ₖ W t.1 t.2) *
              ((V t.1.1 t.1.2 ⊗ₖ (1 : Matrix y y ℂ)) * K t.1.1)) *ᵥ ψ)) k := by
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => by simp only [Matrix.mulVec_mulVec]
private lemma pureState_mul_eq_pureState_mulVec {m n : Type} [Fintype n]
    (K : Matrix m n ℂ) (ψ : n → ℂ) :
    K * pureState ψ * Kᴴ = pureState (K *ᵥ ψ) := by
  ext x y
  simp only [Matrix.mul_apply, pureState, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
private lemma sum_pureState_eq_pureState {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n]
    (u : ι → n → ℂ) (φ : n → ℂ) (hφ : IsUnitVec φ)
    (hsum : ∑ t, pureState (u t) = pureState φ) :
    ∃ α : ι → ℂ, (∑ t, ‖α t‖ ^ 2 = 1) ∧ ∀ t, u t = α t • φ := by
  let α : ι → ℂ := fun t => star φ ⬝ᵥ u t
  have hφ_dot : star φ ⬝ᵥ φ = 1 := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def]
    have h1 : ∀ z, starRingEnd ℂ (φ z) * φ z = ((‖φ z‖ ^ 2 : ℝ) : ℂ) := fun z => conj_mul_self_eq_norm_sq (φ z)
    simp_rw [h1, ← Complex.ofReal_sum]
    rw [hφ, Complex.ofReal_one]
  have hu_eq : ∀ t, u t = α t • φ := by
    intro t
    let v : n → ℂ := u t - α t • φ
    have hφv : star φ ⬝ᵥ v = 0 := by
      simp only [v, dotProduct_sub, dotProduct_smul, hφ_dot, smul_eq_mul, mul_one, α, sub_self]
    have hquad_zero : star v ⬝ᵥ (pureState φ *ᵥ v) = 0 := by
      have h1 : pureState φ *ᵥ v = (star φ ⬝ᵥ v) • φ := by
        ext x; simp [pureState, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
          Finset.mul_sum, mul_comm, mul_assoc]
      rw [h1, hφv, zero_smul, dotProduct_zero]
    have hquad_sum : star v ⬝ᵥ ((∑ s, pureState (u s)) *ᵥ v) =
        ∑ s, ((‖star (u s) ⬝ᵥ v‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have h1 : pureState (u s) *ᵥ v = (star (u s) ⬝ᵥ v) • u s := by
        ext x; simp [pureState, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
          Finset.mul_sum, mul_comm, mul_assoc]
      rw [h1, dotProduct_smul, smul_eq_mul]
      have hconj : star v ⬝ᵥ u s = starRingEnd ℂ (star (u s) ⬝ᵥ v) := by
        simp [dotProduct, Pi.star_apply, mul_comm]
      rw [hconj, mul_comm, conj_mul_self_eq_norm_sq]
    rw [hsum, hquad_zero, ← Complex.ofReal_sum] at hquad_sum
    have hreal : ∑ s, ‖star (u s) ⬝ᵥ v‖ ^ 2 = 0 := (Complex.ofReal_injective hquad_sum).symm
    have ht0 : ‖star (u t) ⬝ᵥ v‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => sq_nonneg _)).mp hreal t (Finset.mem_univ t)
    have hdot0 : star (u t) ⬝ᵥ v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp ht0)
    have hv_norm : star v ⬝ᵥ v = 0 := by
      calc star v ⬝ᵥ v = (star (u t) - star (α t • φ)) ⬝ᵥ v := by simp [v]
        _ = star (u t) ⬝ᵥ v - star (α t) * (star φ ⬝ᵥ v) := by
            rw [sub_dotProduct, Pi.star_def]
            congr 1; simp [dotProduct, Pi.star_apply, Finset.mul_sum, mul_assoc]
        _ = 0 := by rw [hdot0, hφv, mul_zero, sub_zero]
    have hv_sum : ∑ z, ‖v z‖ ^ 2 = 0 := by
      have h1 : star v ⬝ᵥ v = ((∑ z, ‖v z‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun z _ => conj_mul_self_eq_norm_sq (v z)
      rw [h1] at hv_norm
      exact Complex.ofReal_injective (by simpa using hv_norm)
    have hv0 : v = 0 := by
      ext z
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => sq_nonneg _)).mp hv_sum z (Finset.mem_univ z)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
    exact sub_eq_zero.mp hv0
  refine ⟨α, ?_, hu_eq⟩
  have htr := congr_arg Matrix.trace hsum
  have htr_φ : (pureState φ).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, pureState, Matrix.vecMulVec_apply, Pi.star_apply,
      Complex.star_def]
    have h1 : ∀ z, φ z * starRingEnd ℂ (φ z) = ((‖φ z‖ ^ 2 : ℝ) : ℂ) := fun z => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [h1, ← Complex.ofReal_sum]
    rw [hφ, Complex.ofReal_one]
  rw [Matrix.trace_sum, htr_φ] at htr
  have htr_t : ∀ t, (pureState (u t)).trace = ((‖α t‖ ^ 2 : ℝ) : ℂ) := by
    intro t; rw [hu_eq t]
    have hps : pureState (α t • φ) = ((‖α t‖ ^ 2 : ℝ) : ℂ) • pureState φ := by
      ext x y
      simp only [pureState, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply,
        star_mul', Matrix.smul_apply]
      have h1 : α t * φ x * (star (α t) * star (φ y)) = (starRingEnd ℂ (α t) * α t) * (φ x * star (φ y)) := by
        simp only [Complex.star_def]; ring
      rw [h1, conj_mul_self_eq_norm_sq]
    rw [hps, Matrix.trace_smul, htr_φ, smul_eq_mul, mul_one]
  simp_rw [htr_t, ← Complex.ofReal_sum] at htr
  exact Complex.ofReal_injective (by simpa using htr)
private lemma kyFan_le_of_LQCC {a b a' b' : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b']
    {Λ : Matrix (a × b) (a × b) ℂ → Matrix (a' × b') (a' × b') ℂ}
    {ψ : a × b → ℂ} {φ : a' × b' → ℂ}
    (hΛ : IsLQCC Λ) (hφ : IsUnitVec φ) (hconv : Λ (pureState ψ) = pureState φ) (k : ℕ) :
    kyFan (redA ψ) k ≤ kyFan (redA φ) k := by
  rcases hΛ with ⟨n, ι, hF, K, _, hK_fam, hΛ_eq⟩
  obtain ⟨hF', hmono⟩ := kyFan_LQCCFamily_le hK_fam
  have hF_eq : hF' = hF := Subsingleton.elim hF' hF
  subst hF_eq
  have hsum_pure : ∑ t : ι, pureState (K t *ᵥ ψ) = pureState φ := by
    have h1 := hΛ_eq (pureState ψ)
    rw [hconv] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun t _ => (pureState_mul_eq_pureState_mulVec (K t) ψ).symm
  obtain ⟨α, hα_sum, hα_eq⟩ := sum_pureState_eq_pureState (fun t => K t *ᵥ ψ) φ hφ hsum_pure
  have hredA_smul : ∀ t : ι, redA (K t *ᵥ ψ) = ((‖α t‖ ^ 2 : ℝ) : ℂ) • redA φ := by
    intro t; rw [hα_eq t]
    ext x y
    simp only [redA, partialTraceRight, pureState, Matrix.vecMulVec_apply, Matrix.of_apply,
      Pi.smul_apply, smul_eq_mul, Pi.star_apply, star_mul', Matrix.smul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have h1 : α t * φ (x, z) * (star (α t) * star (φ (y, z))) =
        (starRingEnd ℂ (α t) * α t) * (φ (x, z) * star (φ (y, z))) := by
      simp only [Complex.star_def]; ring
    rw [h1, conj_mul_self_eq_norm_sq]
  calc kyFan (redA ψ) k
      ≤ ∑ t : ι, kyFan (redA (K t *ᵥ ψ)) k := hmono ψ k
    _ = ∑ t : ι, ‖α t‖ ^ 2 * kyFan (redA φ) k := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hredA_smul t, kyFan_smul_nonneg (redA_posSemidef φ) (sq_nonneg _) k]
    _ = kyFan (redA φ) k := by rw [← Finset.sum_mul, hα_sum, one_mul]
private lemma charpoly_roots_hermitian {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A.charpoly.roots = Finset.univ.val.map (fun i => (hA.eigenvalues i : ℂ)) := by
  let U := hA.eigenvectorUnitary
  let D : Matrix n n ℂ := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
  have hspec : A = (U : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ := spectral_decomp hA
  have hchar : A.charpoly = D.charpoly := by
    rw [hspec, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, unitary_conjTranspose_mul, Matrix.one_mul]
  rw [hchar, Matrix.charpoly_diagonal]
  have hne : (∏ i : n, (Polynomial.X - Polynomial.C (hA.eigenvalues i : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
  rw [Polynomial.roots_prod _ _ hne]
  have hbind : (Finset.univ.val.bind fun i => (Polynomial.X - Polynomial.C (hA.eigenvalues i : ℂ)).roots) =
      Finset.univ.val.map (fun i => (hA.eigenvalues i : ℂ)) := by
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  exact hbind
private lemma list_ofFn_take_sum {M : ℕ} (f : Fin M → ℝ) (k : ℕ) :
    ((List.ofFn f).take k).sum =
      ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < k), f i := by
  induction M generalizing k with
  | zero => simp
  | succ M ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [List.ofFn_succ, List.take_succ_cons, List.sum_cons, ih (fun i => f i.succ) k]
      have hins : Finset.univ.filter (fun i : Fin (M + 1) => i.val < k + 1) =
          insert 0 ((Finset.univ.filter (fun i : Fin M => i.val < k)).map
            ⟨Fin.succ, Fin.succ_injective M⟩) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_map, Function.Embedding.coeFn_mk]
        refine Fin.cases (by simp) (fun j => ?_) i
        simp only [Fin.succ_ne_zero, false_or, Fin.val_succ, Nat.add_lt_add_iff_right]
        exact ⟨fun h => ⟨j, h, rfl⟩, fun ⟨j', hj', h⟩ => by cases Fin.succ_injective M h; exact hj'⟩
      rw [hins, Finset.sum_insert (by simp), Finset.sum_map]
      rfl
private lemma downward_closed_finset_eq {m : ℕ} (S : Finset (Fin m))
    (hdown : ∀ i j : Fin m, i ≤ j → j ∈ S → i ∈ S) :
    S = Finset.univ.filter (fun j : Fin m => j.val < S.card) := by
  have hsub : S ⊆ Finset.univ.filter (fun j : Fin m => j.val < S.card) := by
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
    by_contra hge
    have hcard_le : (Finset.univ.filter (fun i : Fin m => i.val < j.val + 1)).card ≤ S.card := by
      refine Finset.card_le_card fun i hi => ?_
      have hij : i ≤ j := Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hi).2)
      exact hdown i j hij hj
    rw [filter_lt_card_eq j.isLt] at hcard_le
    omega
  refine Finset.eq_of_subset_of_card_le hsub ?_
  have hle : S.card ≤ m := (Finset.card_le_univ S).trans (by simp)
  rw [filter_lt_card_eq hle]
private lemma multiset_sort_ofFn_antitone {r : ℕ} (p : Fin r → ℝ) (hpa : Antitone p) :
    ((List.ofFn p : Multiset ℝ).sort (· ≥ ·)) = List.ofFn p := by
  have hperm : ((List.ofFn p : Multiset ℝ).sort (· ≥ ·)).Perm (List.ofFn p) :=
    Multiset.coe_eq_coe.mp (Multiset.sort_eq (List.ofFn p : Multiset ℝ) (· ≥ ·))
  have hsorted1 : ((List.ofFn p : Multiset ℝ).sort (· ≥ ·)).Pairwise (· ≥ ·) :=
    Multiset.pairwise_sort _ _
  have hsorted2 : (List.ofFn p).Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact hpa (Fin.mk_le_mk.mpr (le_of_lt hij))
  exact List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h2 h1) hsorted1 hsorted2 hperm
private lemma schmidt_data_of_unitVec {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ψ : a × b → ℂ) (hψ : IsUnitVec ψ) :
    ∃ (r : ℕ) (p : Fin r → ℝ) (u : Fin r → a → ℂ) (v : Fin r → b → ℂ),
      0 < r ∧ (∀ i, 0 < p i) ∧ Antitone p ∧ (∑ i, p i = 1) ∧
      schmidtCoeffs ψ = List.ofFn p ∧
      IsSchmidtDecomp ψ p u v ∧
      (∀ k : ℕ, kyFan (redA ψ) k = ((List.ofFn p).take k).sum) := by
  have hρA : (redA ψ).PosSemidef := redA_posSemidef ψ
  let U := hρA.isHermitian.eigenvectorUnitary
  let lam := hρA.isHermitian.eigenvalues
  have hspec : redA ψ = (U : Matrix a a ℂ) * Matrix.diagonal (fun i => (lam i : ℂ)) * (U : Matrix a a ℂ)ᴴ :=
    spectral_decomp hρA.isHermitian
  obtain ⟨e, he⟩ := exists_antitone_equiv lam
  let S := Finset.univ.filter (fun j : Fin (Fintype.card a) => lam (e j) ≠ 0)
  let r := S.card
  have hr_le : r ≤ Fintype.card a := (Finset.card_le_univ S).trans (by simp)
  have hS_eq : S = Finset.univ.filter (fun j : Fin (Fintype.card a) => j.val < r) := by
    refine downward_closed_finset_eq S fun i j hij hj => ?_
    have hj_pos : 0 < lam (e j) := lt_of_le_of_ne (hρA.eigenvalues_nonneg (e j)) (Ne.symm (Finset.mem_filter.mp hj).2)
    have hi_pos : 0 < lam (e i) := lt_of_lt_of_le hj_pos (he hij)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_pos.ne'⟩
  have hlam_zero : ∀ j : Fin (Fintype.card a), ¬(j.val < r) → lam (e j) = 0 := by
    intro j hj
    by_contra hne
    have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
    rw [hS_eq] at hmem
    exact hj (Finset.mem_filter.mp hmem).2
  let p : Fin r → ℝ := fun j => lam (e ⟨j.val, lt_of_lt_of_le j.isLt hr_le⟩)
  have hp_pos : ∀ j : Fin r, 0 < p j := by
    intro j
    have hmem : (⟨j.val, lt_of_lt_of_le j.isLt hr_le⟩ : Fin (Fintype.card a)) ∈ S := by
      rw [hS_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
    exact lt_of_le_of_ne (hρA.eigenvalues_nonneg _) (Ne.symm (Finset.mem_filter.mp hmem).2)
  have hp_anti : Antitone p := fun i j hij => he (Fin.mk_le_mk.mpr hij)
  have hsum_all : ∑ j : Fin (Fintype.card a), lam (e j) = 1 := by
    rw [Equiv.sum_comp e lam]
    have htr : (redA ψ).trace = 1 := by
      simp only [Matrix.trace, Matrix.diag_apply, redA, partialTraceRight, pureState,
        Matrix.vecMulVec_apply, Matrix.of_apply, Pi.star_apply, Complex.star_def]
      have h1 : ∀ x y, ψ (x, y) * starRingEnd ℂ (ψ (x, y)) = ((‖ψ (x, y)‖ ^ 2 : ℝ) : ℂ) := fun x y => by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [h1, ← Complex.ofReal_sum]
      have hprod : (∑ i : a, ∑ j : b, ‖ψ (i, j)‖ ^ 2) = ∑ z : a × b, ‖ψ z‖ ^ 2 :=
        (Fintype.sum_prod_type (fun z : a × b => ‖ψ z‖ ^ 2)).symm
      rw [hprod, hψ, Complex.ofReal_one]
    rw [hspec, trace_conj_unitary, Matrix.trace_diagonal] at htr
    have hre := congr_arg Complex.re htr
    simpa using hre
  have hp_sum : ∑ j : Fin r, p j = 1 := by
    have hsub : ∑ j : Fin (Fintype.card a), lam (e j) = ∑ j ∈ S, lam (e j) := by
      symm; refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_
      rw [hS_eq] at hj
      exact hlam_zero j (by simpa using hj)
    rw [← hsum_all, hsub, hS_eq]
    exact Finset.sum_bij (fun (j : Fin r) _ => (⟨j.val, lt_of_lt_of_le j.isLt hr_le⟩ : Fin (Fintype.card a)))
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
      (fun i _ j _ h => Fin.ext (by simpa using congr_arg Fin.val h))
      (fun m hm => ⟨⟨m.val, (Finset.mem_filter.mp hm).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ => rfl)
  have hr_pos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := Nat.eq_zero_of_not_pos h0
    have hzero : ∑ j : Fin r, p j = 0 :=
      Finset.sum_eq_zero fun j _ => absurd j.isLt (by omega)
    linarith
  have hsc_eq : schmidtCoeffs ψ = List.ofFn p := by
    unfold schmidtCoeffs
    change (((redA ψ).charpoly.roots.map Complex.re).filter (· ≠ 0)).sort (· ≥ ·) = List.ofFn p
    rw [charpoly_roots_hermitian hρA.isHermitian, Multiset.map_map]
    have hcomp : Complex.re ∘ (fun i => (lam i : ℂ)) = lam := by ext i; simp
    rw [hcomp]
    have huniv : (Finset.univ : Finset a).val =
        (Finset.univ : Finset (Fin (Fintype.card a))).val.map e := by
      have : (Finset.univ : Finset a) = (Finset.univ : Finset (Fin (Fintype.card a))).map e.toEmbedding := by
        ext x; simp
      rw [this, Finset.map_val]
      rfl
    have hms : ((Finset.univ : Finset a).val.map lam).filter (· ≠ 0) = (List.ofFn p : Multiset ℝ) := by
      rw [huniv, Multiset.map_map, Multiset.filter_map]
      have hfilt : Multiset.filter ((fun x => x ≠ 0) ∘ lam ∘ ⇑e)
          (Finset.univ : Finset (Fin (Fintype.card a))).val = S.val := rfl
      rw [hfilt, hS_eq]
      have hlist : (Finset.univ.filter (fun j : Fin (Fintype.card a) => j.val < r)).val.map (lam ∘ e) =
          (List.ofFn p : Multiset ℝ) := by
        have hSfin : Finset.univ.filter (fun j : Fin (Fintype.card a) => j.val < r) =
            (Finset.univ : Finset (Fin r)).map
              ⟨fun j => ⟨j.val, lt_of_lt_of_le j.isLt hr_le⟩, fun i j h => Fin.ext (by simpa using congr_arg Fin.val h)⟩ := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          exact ⟨fun hm => ⟨⟨m.val, hm⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => by rw [← hj]; exact j.isLt⟩
        rw [hSfin, Finset.map_val, Multiset.map_map]
        have hfin_univ : (Finset.univ : Finset (Fin r)).val = (List.finRange r : Multiset (Fin r)) := rfl
        rw [hfin_univ, Multiset.map_coe, List.ofFn_eq_map]
        rfl
      exact hlist
    rw [hms]
    exact multiset_sort_ofFn_antitone p hp_anti
  have hkyFan_eq : ∀ k : ℕ, kyFan (redA ψ) k = ((List.ofFn p).take k).sum := by
    intro k
    rw [kyFan_eq_sum_top_eigenvalues hρA k e he, list_ofFn_take_sum]
    have hsplit : ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card a) => j.val < k), lam (e j) =
        ∑ j ∈ (Finset.univ.filter (fun j : Fin (Fintype.card a) => j.val < k)).filter (fun j => j.val < r), lam (e j) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hjnot => ?_
      exact hlam_zero j (by simpa [hj] using hjnot)
    rw [hsplit]
    refine (Finset.sum_bij
      (fun (j : Fin r) _ => (⟨j.val, lt_of_lt_of_le j.isLt hr_le⟩ : Fin (Fintype.card a)))
      (fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨hj, j.isLt⟩)
      (fun i _ j _ h => Fin.ext (by simpa using congr_arg Fin.val h))
      (fun m hm => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        exact ⟨⟨m.val, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, Fin.ext rfl⟩)
      (fun _ _ => rfl)).symm

  let uAll : Fin (Fintype.card a) → a → ℂ := fun j x => (U : Matrix a a ℂ) x (e j)
  have huAll_ortho : ∀ i j, ∑ x, star (uAll i x) * uAll j x = if i = j then 1 else 0 := by
    intro i j
    have h := congr_fun (congr_fun (unitary_conjTranspose_mul U) (e i)) (e j)
    simpa [uAll, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, e.injective.eq_iff] using h
  have huAll_eig : ∀ i j, ∑ x₁, ∑ x₂, star (uAll i x₁) * redA ψ x₁ x₂ * uAll j x₂ =
      if i = j then (lam (e i) : ℂ) else 0 := by
    intro i j
    have h1 : (U : Matrix a a ℂ)ᴴ * redA ψ * (U : Matrix a a ℂ) = Matrix.diagonal (fun k => (lam k : ℂ)) := by
      rw [hspec]
      calc _ = ((U : Matrix a a ℂ)ᴴ * (U : Matrix a a ℂ)) *
            Matrix.diagonal (fun k => (lam k : ℂ)) * ((U : Matrix a a ℂ)ᴴ * (U : Matrix a a ℂ)) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [unitary_conjTranspose_mul, Matrix.one_mul, Matrix.mul_one]
    have h2 := congr_fun (congr_fun h1 (e i)) (e j)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      e.injective.eq_iff, Finset.sum_mul] at h2
    rw [Finset.sum_comm] at h2
    exact h2
  let u : Fin r → a → ℂ := fun j => uAll ⟨j.val, lt_of_lt_of_le j.isLt hr_le⟩
  let v : Fin r → b → ℂ := fun j y =>
    (((Real.sqrt (p j))⁻¹ : ℝ) : ℂ) * ∑ x, star (u j x) * ψ (x, y)
  have hu_ortho : IsOrthonormalFamily u := fun i j => by
    simpa [u, Fin.ext_iff] using huAll_ortho ⟨i.val, lt_of_lt_of_le i.isLt hr_le⟩ ⟨j.val, lt_of_lt_of_le j.isLt hr_le⟩
  have hv_ortho : IsOrthonormalFamily v := by
    intro i j
    dsimp only [v]
    have hinner : ∑ y : b, star (∑ x₁ : a, star (u i x₁) * ψ (x₁, y)) * (∑ x₂ : a, star (u j x₂) * ψ (x₂, y)) =
        ∑ x₂ : a, ∑ x₁ : a, star (u j x₂) * redA ψ x₂ x₁ * u i x₁ := by
      simp_rw [star_sum, star_mul', star_star, redA, partialTraceRight, pureState,
        Matrix.vecMulVec_apply, Matrix.of_apply, Pi.star_apply]
      trans ∑ y : b, ∑ x₂ : a, ∑ x₁ : a,
          star (u j x₂) * (ψ (x₂, y) * star (ψ (x₁, y))) * u i x₁
      · refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul]
        trans ∑ x₁ : a, ∑ x₂ : a, u i x₁ * star (ψ (x₁, y)) * (star (u j x₂) * ψ (x₂, y))
        · refine Finset.sum_congr rfl fun x₁ _ => Finset.mul_sum _ _ _
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun x₁ _ => by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₂ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        simp_rw [Finset.mul_sum, Finset.sum_mul]
    have hpull : ∑ y : b, star ((((Real.sqrt (p i))⁻¹ : ℝ) : ℂ) * ∑ x, star (u i x) * ψ (x, y)) *
        ((((Real.sqrt (p j))⁻¹ : ℝ) : ℂ) * ∑ x, star (u j x) * ψ (x, y)) =
        (((Real.sqrt (p i))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (p j))⁻¹ : ℝ) : ℂ) *
          ∑ y : b, star (∑ x₁ : a, star (u i x₁) * ψ (x₁, y)) * (∑ x₂ : a, star (u j x₂) * ψ (x₂, y)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by simp only [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
    rw [hpull, hinner]
    have heig := huAll_eig ⟨j.val, lt_of_lt_of_le j.isLt hr_le⟩ ⟨i.val, lt_of_lt_of_le i.isLt hr_le⟩
    change (((Real.sqrt (p i))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (p j))⁻¹ : ℝ) : ℂ) *
      (∑ x₂, ∑ x₁, star (uAll ⟨j.val, lt_of_lt_of_le j.isLt hr_le⟩ x₂) * redA ψ x₂ x₁ *
        uAll ⟨i.val, lt_of_lt_of_le i.isLt hr_le⟩ x₁) = if i = j then 1 else 0
    rw [heig]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, ← Complex.ofReal_mul]
      have hsq : (Real.sqrt (p i))⁻¹ * (Real.sqrt (p i))⁻¹ * p i = 1 := by
        rw [← mul_inv, Real.mul_self_sqrt (hp_pos i).le, inv_mul_cancel₀ (hp_pos i).ne']
      change ((((Real.sqrt (p i))⁻¹ * (Real.sqrt (p i))⁻¹ * p i : ℝ) : ℂ)) = 1
      rw [hsq, Complex.ofReal_one]
    · have hne : (⟨j.val, lt_of_lt_of_le j.isLt hr_le⟩ : Fin (Fintype.card a)) ≠
          ⟨i.val, lt_of_lt_of_le i.isLt hr_le⟩ := fun h => hij (Fin.ext (by simpa using congr_arg Fin.val h)).symm
      simp [hij, hne]
  have hzero_coeff : ∀ (m : Fin (Fintype.card a)), ¬(m.val < r) →
      ∀ y : b, ∑ x : a, star (uAll m x) * ψ (x, y) = 0 := by
    intro m hm y
    have hsum0 : ∑ y' : b, ((‖∑ x : a, star (uAll m x) * ψ (x, y')‖ ^ 2 : ℝ) : ℂ) = 0 := by
      have heq : ∑ y' : b, ((‖∑ x : a, star (uAll m x) * ψ (x, y')‖ ^ 2 : ℝ) : ℂ) =
          ∑ x₂ : a, ∑ x₁ : a, star (uAll m x₂) * redA ψ x₂ x₁ * uAll m x₁ := by
        have h1 : ∀ y' : b, ((‖∑ x : a, star (uAll m x) * ψ (x, y')‖ ^ 2 : ℝ) : ℂ) =
            star (∑ x₁ : a, star (uAll m x₁) * ψ (x₁, y')) * (∑ x₂ : a, star (uAll m x₂) * ψ (x₂, y')) :=
          fun y' => by rw [Complex.star_def, conj_mul_self_eq_norm_sq]
        simp_rw [h1, star_sum, star_mul', star_star, redA, partialTraceRight, pureState,
          Matrix.vecMulVec_apply, Matrix.of_apply, Pi.star_apply]
        trans ∑ y' : b, ∑ x₂ : a, ∑ x₁ : a,
            star (uAll m x₂) * (ψ (x₂, y') * star (ψ (x₁, y'))) * uAll m x₁
        · refine Finset.sum_congr rfl fun y' _ => ?_
          rw [Finset.sum_mul]
          trans ∑ x₁ : a, ∑ x₂ : a, uAll m x₁ * star (ψ (x₁, y')) * (star (uAll m x₂) * ψ (x₂, y'))
          · refine Finset.sum_congr rfl fun x₁ _ => Finset.mul_sum _ _ _
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun x₁ _ => by ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₂ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₁ _ => by simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [heq, huAll_eig m m, if_pos rfl, hlam_zero m hm, Complex.ofReal_zero]
    rw [← Complex.ofReal_sum] at hsum0
    have hreal : ∑ y' : b, ‖∑ x : a, star (uAll m x) * ψ (x, y')‖ ^ 2 = 0 :=
      Complex.ofReal_injective (by simpa using hsum0)
    have hy0 := (Finset.sum_eq_zero_iff_of_nonneg (fun y' _ => sq_nonneg _)).mp hreal y (Finset.mem_univ y)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hy0)
  have hdecomp : ∀ x y, ψ (x, y) = ∑ j : Fin r, (Real.sqrt (p j) : ℂ) * u j x * v j y := by
    intro x y
    have hterm : ∀ j : Fin r, (Real.sqrt (p j) : ℂ) * u j x * v j y =
        u j x * ∑ x' : a, star (u j x') * ψ (x', y) := by
      intro j
      dsimp only [v]
      have hmul : (Real.sqrt (p j) : ℂ) * (((Real.sqrt (p j))⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hp_pos j)), Complex.ofReal_one]
      calc (Real.sqrt (p j) : ℂ) * u j x * ((((Real.sqrt (p j))⁻¹ : ℝ) : ℂ) * ∑ x', star (u j x') * ψ (x', y))
          = ((Real.sqrt (p j) : ℂ) * (((Real.sqrt (p j))⁻¹ : ℝ) : ℂ)) * (u j x * ∑ x', star (u j x') * ψ (x', y)) := by ring
        _ = u j x * ∑ x', star (u j x') * ψ (x', y) := by rw [hmul, one_mul]
    simp_rw [hterm]
    have hext : ∑ j : Fin r, u j x * ∑ x' : a, star (u j x') * ψ (x', y) =
        ∑ m : Fin (Fintype.card a), uAll m x * ∑ x' : a, star (uAll m x') * ψ (x', y) := by
      have h1 : ∑ m : Fin (Fintype.card a), uAll m x * ∑ x' : a, star (uAll m x') * ψ (x', y) =
          ∑ m ∈ Finset.univ.filter (fun m : Fin (Fintype.card a) => m.val < r),
            uAll m x * ∑ x' : a, star (uAll m x') * ψ (x', y) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm => ?_
        rw [hzero_coeff m (by simpa using hm) y, mul_zero]
      rw [h1]
      exact Finset.sum_bij (fun (j : Fin r) _ => ⟨j.val, lt_of_lt_of_le j.isLt hr_le⟩)
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
        (fun i _ j _ h => Fin.ext (by simpa using congr_arg Fin.val h))
        (fun m hm => ⟨⟨m.val, (Finset.mem_filter.mp hm).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    rw [hext]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcomp : ∀ x' : a, ∑ m : Fin (Fintype.card a), uAll m x * (star (uAll m x') * ψ (x', y)) =
        (if x = x' then 1 else 0) * ψ (x', y) := by
      intro x'
      have hpull : ∑ m : Fin (Fintype.card a), uAll m x * (star (uAll m x') * ψ (x', y)) =
          (∑ m : Fin (Fintype.card a), (U : Matrix a a ℂ) x (e m) * star ((U : Matrix a a ℂ) x' (e m))) * ψ (x', y) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => by dsimp only [uAll]; ring
      rw [hpull]
      congr 1
      rw [Equiv.sum_comp e (fun k => (U : Matrix a a ℂ) x k * star ((U : Matrix a a ℂ) x' k))]
      have h := congr_fun (congr_fun (unitary_mul_conjTranspose U) x) x'
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    simp_rw [hcomp]
    simp
  exact ⟨r, p, u, v, hr_pos, hp_pos, hp_anti, hp_sum, hsc_eq,
    ⟨fun j => (hp_pos j).le, hu_ortho, hv_ortho, hdecomp⟩, hkyFan_eq⟩
private noncomputable def canonVec (M r : ℕ) (hr : r ≤ M) (p : Fin r → ℝ) :
    Fin M × Fin M → ℂ :=
  fun z => if h : z.1 = z.2 ∧ z.1.val < r then (Real.sqrt (p ⟨z.1.val, h.2⟩) : ℂ) else 0
private lemma canonVec_schmidt (M r : ℕ) (hr : r ≤ M) (p : Fin r → ℝ)
    (hp0 : ∀ j, 0 ≤ p j) (hpsum : ∑ j, p j = 1) :
    let pPad : Fin M → ℝ := fun m => if h : m.val < r then p ⟨m.val, h⟩ else 0
    let eB : Fin M → Fin M → ℂ := fun m x => if x = m then 1 else 0
    IsUnitVec (canonVec M r hr p) ∧ IsSchmidtDecomp (canonVec M r hr p) pPad eB eB := by
  intro pPad eB
  constructor
  · unfold IsUnitVec canonVec
    rw [Fintype.sum_prod_type]
    have h1 : ∀ i : Fin M, ∑ j : Fin M,
        ‖if h : i = j ∧ i.val < r then (Real.sqrt (p ⟨i.val, h.2⟩) : ℂ) else 0‖ ^ 2 = pPad i := by
      intro i
      rw [Finset.sum_eq_single i]
      · by_cases hi : i.val < r
        · simp only [pPad, hi, true_and, dite_true, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hp0 _)]
        · simp [pPad, hi]
      · intro j _ hji
        simp [Ne.symm hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp_rw [h1]
    have hsplit : ∑ i : Fin M, pPad i = ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < r), pPad i := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      simp [pPad, show ¬(i.val < r) by simpa using hi]
    rw [hsplit, ← hpsum]
    exact (Finset.sum_bij (fun (j : Fin r) _ => ⟨j.val, lt_of_lt_of_le j.isLt hr⟩)
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
      (fun i _ j _ h => Fin.ext (by simpa using congr_arg Fin.val h))
      (fun m hm => ⟨⟨m.val, (Finset.mem_filter.mp hm).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun j _ => by simp [pPad, j.isLt])).symm
  · refine ⟨fun m => by dsimp [pPad]; split_ifs with h; exact hp0 _; norm_num, ?_, ?_, ?_⟩
    · intro i j; simp [eB, eq_comm]
    · intro i j; simp [eB, eq_comm]
    · intro x y
      simp only [canonVec, eB, pPad]
      rw [Finset.sum_eq_single x]
      · by_cases hxy : x = y
        · subst hxy
          by_cases hx : x.val < r <;> simp [hx]
        · simp [hxy, Ne.symm hxy]
      · intro i _ hix; simp [Ne.symm hix]
      · intro h; exact absurd (Finset.mem_univ x) h
private def finBasisVec (M r : ℕ) (hr : r ≤ M) (j : Fin r) (x : Fin M) : ℂ :=
  if x = ⟨j.val, lt_of_lt_of_le j.isLt hr⟩ then 1 else 0
private lemma local_isometry_to_fin_kraus {a : Type} [Fintype a] [DecidableEq a]
    {M r : ℕ} (hr : r ≤ M) (hM : 0 < M) (u : Fin r → a → ℂ) (hu : IsOrthonormalFamily u) :
    ∃ (KA : ℕ) (V : Fin KA → Matrix (Fin M) a ℂ),
      (∑ i, (V i)ᴴ * V i = 1) ∧
      ∃ i0 : Fin KA,
        (∀ j : Fin r, V i0 *ᵥ u j = finBasisVec M r hr j) ∧
        (∀ i : Fin KA, i ≠ i0 → ∀ j : Fin r, V i *ᵥ u j = 0) := by
  let P : Matrix a a ℂ := ∑ j : Fin r, pureState (u j)
  have hP_herm : Pᴴ = P := (posSemidef_sum Finset.univ _ (fun j _ => posSemidef_pureState _)).isHermitian.eq
  have hP_idem : P * P = P := by
    dsimp only [P]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · ext x y
      simp only [Matrix.mul_apply, pureState, Matrix.vecMulVec_apply, Pi.star_apply]
      have hpull : ∑ z : a, u i x * star (u i z) * (u i z * star (u i y)) =
          u i x * (∑ z : a, star (u i z) * u i z) * star (u i y) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ => by ring
      rw [hpull, hu i i, if_pos rfl, mul_one]
    · intro j _ hji
      ext x y
      simp only [Matrix.mul_apply, pureState, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.zero_apply]
      have hpull : ∑ z : a, u i x * star (u i z) * (u j z * star (u j y)) =
          u i x * (∑ z : a, star (u i z) * u j z) * star (u j y) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ => by ring
      rw [hpull, hu i j, if_neg (Ne.symm hji), mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hPu : ∀ j : Fin r, P *ᵥ u j = u j := by
    intro j; ext x
    simp only [P, Matrix.sum_mulVec, Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · simp only [Matrix.mulVec, dotProduct, pureState, Matrix.vecMulVec_apply, Pi.star_apply]
      have hpull : ∑ z : a, u j x * star (u j z) * u j z = u j x * ∑ z : a, star (u j z) * u j z := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
      rw [hpull, hu j j, if_pos rfl, mul_one]
    · intro i _ hij
      simp only [Matrix.mulVec, dotProduct, pureState, Matrix.vecMulVec_apply, Pi.star_apply]
      have hpull : ∑ z : a, u i x * star (u i z) * u j z = u i x * ∑ z : a, star (u i z) * u j z := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
      rw [hpull, hu i j, if_neg hij, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  let Q : Matrix a a ℂ := 1 - P
  have hQ_herm : Qᴴ = Q := by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP_herm]
  have hQ_idem : Q * Q = Q := by
    dsimp only [Q]; rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP_idem]; abel
  have hQu : ∀ j : Fin r, Q *ᵥ u j = 0 := by
    intro j; dsimp only [Q]; rw [Matrix.sub_mulVec, Matrix.one_mulVec, hPu j, sub_self]
  let V0 : Matrix (Fin M) a ℂ := Matrix.of fun m x => if hm : m.val < r then star (u ⟨m.val, hm⟩ x) else 0
  let eA : a ≃ Fin (Fintype.card a) := Fintype.equivFin a
  let Vx : a → Matrix (Fin M) a ℂ := fun x0 =>
    Matrix.of fun m x => if m = ⟨0, hM⟩ then Q x0 x else 0
  let V : Fin (1 + Fintype.card a) → Matrix (Fin M) a ℂ := fun idx =>
    match finSumFinEquiv.symm idx with
    | Sum.inl _ => V0
    | Sum.inr k => Vx (eA.symm k)
  refine ⟨1 + Fintype.card a, V, ?_, finSumFinEquiv (Sum.inl 0), ?_, ?_⟩
  · rw [← Equiv.sum_comp finSumFinEquiv (fun idx => (V idx)ᴴ * V idx), Fintype.sum_sum_type]
    simp only [V, Equiv.symm_apply_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have hV0 : V0ᴴ * V0 = P := by
      ext x y
      simp only [V0, P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.sum_apply, pureState, Matrix.vecMulVec_apply, Pi.star_apply]
      have hsplit : ∑ m : Fin M,
            star (if hm : m.val < r then star (u ⟨m.val, hm⟩ x) else 0) *
            (if hm : m.val < r then star (u ⟨m.val, hm⟩ y) else 0) =
          ∑ m ∈ Finset.univ.filter (fun m : Fin M => m.val < r),
            star (if hm : m.val < r then star (u ⟨m.val, hm⟩ x) else 0) *
            (if hm : m.val < r then star (u ⟨m.val, hm⟩ y) else 0) := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm => ?_
        have hnot : ¬(m.val < r) := by simpa using hm
        simp [hnot]
      rw [hsplit]
      refine (Finset.sum_bij (fun (j : Fin r) _ => ⟨j.val, lt_of_lt_of_le j.isLt hr⟩)
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
        (fun i _ j _ h => Fin.ext (by simpa using congr_arg Fin.val h))
        (fun m hm => ⟨⟨m.val, (Finset.mem_filter.mp hm).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun j _ => by simp [j.isLt])).symm
    have hVx : ∑ k : Fin (Fintype.card a), (Vx (eA.symm k))ᴴ * Vx (eA.symm k) = Q := by
      rw [Equiv.sum_comp eA.symm (fun x0 => (Vx x0)ᴴ * Vx x0)]
      ext x y
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Vx, Matrix.of_apply]
      have h1 : ∀ x0 : a, ∑ m : Fin M, star (if m = ⟨0, hM⟩ then Q x0 x else 0) *
          (if m = ⟨0, hM⟩ then Q x0 y else 0) = Qᴴ x x0 * Q x0 y := by
        intro x0
        rw [Finset.sum_eq_single ⟨0, hM⟩]
        · simp [Matrix.conjTranspose_apply]
        · intro m _ hm; simp [hm]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h1]
      have h2 := congr_fun (congr_fun (by rw [hQ_herm, hQ_idem] : Qᴴ * Q = Q) x) y
      simpa [Matrix.mul_apply] using h2
    rw [hV0, hVx]; dsimp only [Q]; abel
  · intro j
    simp only [V, Equiv.symm_apply_apply]
    ext m
    simp only [V0, finBasisVec, Matrix.mulVec, dotProduct, Matrix.of_apply]
    by_cases hm : m.val < r
    · simp only [hm, dite_true]
      have h := hu ⟨m.val, hm⟩ j
      rw [h]
      by_cases heq : (⟨m.val, hm⟩ : Fin r) = j
      · have hm_eq : m = ⟨j.val, lt_of_lt_of_le j.isLt hr⟩ :=
          Fin.ext (by simpa using congr_arg Fin.val heq)
        simp [hm_eq]
      · have hm_ne : m ≠ ⟨j.val, lt_of_lt_of_le j.isLt hr⟩ :=
          fun h' => heq (Fin.ext (by simpa using congr_arg Fin.val h'))
        simp [heq, hm_ne]
    · simp only [hm, dite_false]
      have hm_ne : m ≠ ⟨j.val, lt_of_lt_of_le j.isLt hr⟩ :=
        fun h' => hm (by rw [h']; exact j.isLt)
      simp [hm_ne]
  · intro i hi j
    dsimp only [V]
    cases hsym : finSumFinEquiv.symm i with
    | inl z =>
      have hz : z = 0 := Subsingleton.elim z 0
      subst hz
      have : i = finSumFinEquiv (Sum.inl 0) := by rw [← hsym, Equiv.apply_symm_apply]
      exact absurd this hi
    | inr k =>
      ext m
      simp only [Vx, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      by_cases hm : m = ⟨0, hM⟩
      · subst hm
        simp only [ite_true]
        exact congr_fun (hQu j) (eA.symm k)
      · simp [hm]
private lemma local_isometry_from_fin_kraus {a : Type} [Fintype a] [DecidableEq a]
    {M r : ℕ} (hr : r ≤ M) (ha : Nonempty a) (u : Fin r → a → ℂ) (hu : IsOrthonormalFamily u) :
    ∃ (KA : ℕ) (V : Fin KA → Matrix a (Fin M) ℂ),
      (∑ i, (V i)ᴴ * V i = 1) ∧
      ∃ i0 : Fin KA,
        (∀ j : Fin r, V i0 *ᵥ finBasisVec M r hr j = u j) ∧
        (∀ i : Fin KA, i ≠ i0 → ∀ j : Fin r, V i *ᵥ finBasisVec M r hr j = 0) := by
  let x0 : a := Classical.arbitrary a
  let V0 : Matrix a (Fin M) ℂ := Matrix.of fun x m => if hm : m.val < r then u ⟨m.val, hm⟩ x else 0
  let Vm : Fin M → Matrix a (Fin M) ℂ := fun m0 =>
    Matrix.of fun x m => if x = x0 ∧ m = m0 ∧ ¬(m0.val < r) then 1 else 0
  let V : Fin (1 + M) → Matrix a (Fin M) ℂ := fun idx =>
    match finSumFinEquiv.symm idx with
    | Sum.inl _ => V0
    | Sum.inr m0 => Vm m0
  refine ⟨1 + M, V, ?_, finSumFinEquiv (Sum.inl 0), ?_, ?_⟩
  · rw [← Equiv.sum_comp finSumFinEquiv (fun idx => (V idx)ᴴ * V idx), Fintype.sum_sum_type]
    simp only [V, Equiv.symm_apply_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    ext i j
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, V0, Vm, Matrix.of_apply]
    have hV0 : ∑ x : a, star (if hm : i.val < r then u ⟨i.val, hm⟩ x else 0) *
        (if hm : j.val < r then u ⟨j.val, hm⟩ x else 0) =
        if i = j ∧ i.val < r then 1 else 0 := by
      by_cases hi : i.val < r
      · by_cases hj : j.val < r
        · simp only [hi, hj, dite_true, and_true]
          have h := hu ⟨i.val, hi⟩ ⟨j.val, hj⟩
          rw [h]
          by_cases hij : i = j
          · subst hij; simp
          · have hne : (⟨i.val, hi⟩ : Fin r) ≠ ⟨j.val, hj⟩ :=
              fun h' => hij (Fin.ext (by simpa using congr_arg Fin.val h'))
            simp [hij, hne]
        · simp [hi, hj, show i ≠ j from fun h => hj (h ▸ hi)]
      · simp [hi]
    have hVm : ∑ m0 : Fin M, ∑ x : a,
        star (if x = x0 ∧ i = m0 ∧ ¬m0.val < r then (1 : ℂ) else 0) *
        (if x = x0 ∧ j = m0 ∧ ¬m0.val < r then (1 : ℂ) else 0) =
        if i = j ∧ ¬i.val < r then 1 else 0 := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single x0]
        · by_cases hij : i = j
          · subst hij; by_cases hi : i.val < r <;> simp [hi]
          · simp [hij, Ne.symm hij]
        · intro x _ hx; simp [hx]
        · intro h; exact absurd (Finset.mem_univ x0) h
      · intro m0 _ hm0
        refine Finset.sum_eq_zero fun x _ => by simp [Ne.symm hm0]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hV0, hVm]
    by_cases hij : i = j
    · subst hij; by_cases hi : i.val < r <;> simp [hi]
    · simp [hij]
  · intro j
    simp only [V, Equiv.symm_apply_apply]
    ext x
    simp only [V0, finBasisVec, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, j.isLt, dite_true]
  · intro i hi j
    dsimp only [V]
    cases hsym : finSumFinEquiv.symm i with
    | inl z =>
      have hz : z = 0 := Subsingleton.elim z 0
      subst hz
      exact absurd (by rw [← hsym, Equiv.apply_symm_apply]) hi
    | inr m0 =>
      ext x
      simp only [Vm, finBasisVec, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      by_cases hm : (⟨j.val, lt_of_lt_of_le j.isLt hr⟩ : Fin M) = m0
      · subst hm; simp [j.isLt]
      · simp [hm]
private lemma lqcc_from_local_kraus {a b a' b' : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b']
    {r : ℕ} (p : Fin r → ℝ) (u : Fin r → a → ℂ) (v : Fin r → b → ℂ)
    (u' : Fin r → a' → ℂ) (v' : Fin r → b' → ℂ)
    (ψ : a × b → ℂ) (φ : a' × b' → ℂ)
    (hψ : ∀ x y, ψ (x, y) = ∑ j : Fin r, (Real.sqrt (p j) : ℂ) * u j x * v j y)
    (hφ : ∀ x y, φ (x, y) = ∑ j : Fin r, (Real.sqrt (p j) : ℂ) * u' j x * v' j y)
    (KA KB : ℕ) (V : Fin KA → Matrix a' a ℂ) (W : Fin KB → Matrix b' b ℂ)
    (hV : ∑ i, (V i)ᴴ * V i = 1) (hW : ∑ j, (W j)ᴴ * W j = 1)
    (i0 : Fin KA) (j0 : Fin KB)
    (hV0 : ∀ m : Fin r, V i0 *ᵥ u m = u' m)
    (hV_other : ∀ i, i ≠ i0 → ∀ m : Fin r, V i *ᵥ u m = 0)
    (hW0 : ∀ m : Fin r, W j0 *ᵥ v m = v' m)
    (hW_other : ∀ j, j ≠ j0 → ∀ m : Fin r, W j *ᵥ v m = 0) :
    ∃ Λ : Matrix (a × b) (a × b) ℂ → Matrix (a' × b') (a' × b') ℂ,
      IsLQCC Λ ∧ Λ (pureState ψ) = pureState φ := by
  let Vfam : Unit → Fin KA → Matrix a' a ℂ := fun _ => V
  let Wfam : Unit × Fin KA → Fin KB → Matrix b' b ℂ := fun _ => W
  have hfam : LQCCFamily a b 1 a' b' ((Unit × Fin KA) × Fin KB)
      (fun s => ((1 : Matrix a' a' ℂ) ⊗ₖ Wfam s.1 s.2) *
        ((Vfam s.1.1 s.1.2 ⊗ₖ (1 : Matrix b b ℂ)) * (1 : Matrix (a × b) (a × b) ℂ))) :=
    LQCCFamily.round LQCCFamily.start KA KB Vfam Wfam (fun _ => hV) (fun _ => hW)
  let K : (Unit × Fin KA) × Fin KB → Matrix (a' × b') (a × b) ℂ :=
    fun s => ((1 : Matrix a' a' ℂ) ⊗ₖ Wfam s.1 s.2) *
      ((Vfam s.1.1 s.1.2 ⊗ₖ (1 : Matrix b b ℂ)) * (1 : Matrix (a × b) (a × b) ℂ))
  refine ⟨fun σ => ∑ s, K s * σ * (K s)ᴴ, ⟨1, _, inferInstance, K, Nat.one_pos, hfam, fun _ => rfl⟩, ?_⟩
  have hK_vec : ∀ (i : Fin KA) (j : Fin KB),
      K (((), i), j) *ᵥ ψ = fun z => ∑ m : Fin r, (Real.sqrt (p m) : ℂ) * (V i *ᵥ u m) z.1 * (W j *ᵥ v m) z.2 := by
    intro i j
    have hK_kron : K (((), i), j) = V i ⊗ₖ W j := by
      dsimp only [K, Vfam, Wfam]
      rw [Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rw [hK_kron]
    ext ⟨x', y'⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply]
    rw [Fintype.sum_prod_type]
    simp_rw [hψ]
    trans ∑ x : a, ∑ y : b, ∑ m : Fin r,
        (Real.sqrt (p m) : ℂ) * (V i x' x * u m x) * (W j y' y * v m y)
    · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    · trans ∑ y : b, ∑ x : a, ∑ m : Fin r,
          (Real.sqrt (p m) : ℂ) * (V i x' x * u m x) * (W j y' y * v m y)
      · exact Finset.sum_comm
      trans ∑ y : b, ∑ m : Fin r, ∑ x : a,
          (Real.sqrt (p m) : ℂ) * (V i x' x * u m x) * (W j y' y * v m y)
      · refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
  calc ∑ s, K s * pureState ψ * (K s)ᴴ
      = ∑ s, pureState (K s *ᵥ ψ) :=
        Finset.sum_congr rfl fun s _ => pureState_mul_eq_pureState_mulVec (K s) ψ
    _ = pureState (K (((), i0), j0) *ᵥ ψ) := by
        rw [Finset.sum_eq_single (((), i0), j0)]
        · intro ⟨⟨⟨⟩, i⟩, j⟩ _ hne
          have hzero : K (((), i), j) *ᵥ ψ = 0 := by
            rw [hK_vec i j]
            ext ⟨x', y'⟩
            simp only [Pi.zero_apply]
            refine Finset.sum_eq_zero fun m _ => ?_
            by_cases hi : i = i0
            · have hj : j ≠ j0 := fun h => hne (by subst hi; subst h; rfl)
              rw [hW_other j hj m]; simp
            · rw [hV_other i hi m]; simp
          rw [hzero]; ext x y; simp [pureState, Matrix.vecMulVec_apply]
        · intro h; exact absurd (Finset.mem_univ _) h
    _ = pureState φ := by
        congr 1
        rw [hK_vec i0 j0]
        ext ⟨x', y'⟩
        simp only [hV0, hW0, hφ]
private lemma canonVec_decomp_single (M r : ℕ) (hr : r ≤ M) (p : Fin r → ℝ) (x y : Fin M) :
    canonVec M r hr p (x, y) = ∑ j : Fin r,
      (Real.sqrt (p j) : ℂ) * finBasisVec M r hr j x * finBasisVec M r hr j y := by
  dsimp only [canonVec, finBasisVec]
  by_cases hx : x.val < r
  · rw [Finset.sum_eq_single ⟨x.val, hx⟩]
    · by_cases hxy : x = y
      · subst hxy; simp [hx]
      · simp [hxy, Ne.symm hxy]
    · intro j _ hjx
      have hne : x ≠ ⟨j.val, lt_of_lt_of_le j.isLt hr⟩ :=
        fun h => hjx (Fin.ext (by simpa using (congr_arg Fin.val h).symm))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dif_neg (fun h => hx h.2)]
    symm; refine Finset.sum_eq_zero fun j _ => ?_
    have hne : x ≠ ⟨j.val, lt_of_lt_of_le j.isLt hr⟩ := fun h => hx (h ▸ j.isLt)
    simp [hne]
private lemma lqcc_to_canonical {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {M r : ℕ} (hr : r ≤ M) (hM : 0 < M)
    (p : Fin r → ℝ) (u : Fin r → a → ℂ) (v : Fin r → b → ℂ) (ψ : a × b → ℂ)
    (hsd : IsSchmidtDecomp ψ p u v) :
    ∃ Λ : Matrix (a × b) (a × b) ℂ → Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ,
      IsLQCC Λ ∧ Λ (pureState ψ) = pureState (canonVec M r hr p) := by
  obtain ⟨KA, V, hV, i0, hV0, hV_oth⟩ := local_isometry_to_fin_kraus hr hM u hsd.2.1
  obtain ⟨KB, W, hW, j0, hW0, hW_oth⟩ := local_isometry_to_fin_kraus hr hM v hsd.2.2.1
  exact lqcc_from_local_kraus p u v (finBasisVec M r hr) (finBasisVec M r hr)
    ψ (canonVec M r hr p) hsd.2.2.2 (canonVec_decomp_single M r hr p)
    KA KB V W hV hW i0 j0 hV0 hV_oth hW0 hW_oth
private lemma lqcc_from_canonical {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {M r : ℕ} (hr : r ≤ M) (ha : Nonempty a) (hb : Nonempty b)
    (p : Fin r → ℝ) (u : Fin r → a → ℂ) (v : Fin r → b → ℂ) (ψ : a × b → ℂ)
    (hsd : IsSchmidtDecomp ψ p u v) :
    ∃ Λ : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ → Matrix (a × b) (a × b) ℂ,
      IsLQCC Λ ∧ Λ (pureState (canonVec M r hr p)) = pureState ψ := by
  obtain ⟨KA, V, hV, i0, hV0, hV_oth⟩ := local_isometry_from_fin_kraus hr ha u hsd.2.1
  obtain ⟨KB, W, hW, j0, hW0, hW_oth⟩ := local_isometry_from_fin_kraus hr hb v hsd.2.2.1
  exact lqcc_from_local_kraus p (finBasisVec M r hr) (finBasisVec M r hr)
    u v (canonVec M r hr p) ψ (canonVec_decomp_single M r hr p) hsd.2.2.2
    KA KB V W hV hW i0 j0 hV0 hV_oth hW0 hW_oth
theorem solution (E : BipartiteFunctional) :
    P2 E ↔ P2prime E ∧
      ∀ ⦃a b a' b' : Type⦄ [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
        [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b']
        (ψ : a × b → ℂ) (φ : a' × b' → ℂ), IsUnitVec ψ → IsUnitVec φ →
        Majorizes (schmidtCoeffs ψ) (schmidtCoeffs φ) → E (pureState ψ) ≤ E (pureState φ) := by
  constructor
  · 
    intro hP2
    have hmaj_mono :
        ∀ ⦃a b a' b' : Type⦄ [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
          [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b']
          (ψ : a × b → ℂ) (φ : a' × b' → ℂ), IsUnitVec ψ → IsUnitVec φ →
          Majorizes (schmidtCoeffs ψ) (schmidtCoeffs φ) → E (pureState ψ) ≤ E (pureState φ) := by
      intro a b a' b' _ _ _ _ _ _ _ _ ψ φ hψ hφ hmaj
      obtain ⟨r₁, p₁, u₁, v₁, hr₁_pos, hp₁_pos, hp₁_anti, hp₁_sum, hsc₁, hsd₁, _⟩ :=
        schmidt_data_of_unitVec ψ hψ
      obtain ⟨r₂, p₂, u₂, v₂, hr₂_pos, hp₂_pos, hp₂_anti, hp₂_sum, hsc₂, hsd₂, _⟩ :=
        schmidt_data_of_unitVec φ hφ
      let M := max r₁ r₂
      have hr₁M : r₁ ≤ M := le_max_left r₁ r₂
      have hr₂M : r₂ ≤ M := le_max_right r₁ r₂
      have hM_pos : 0 < M := lt_of_lt_of_le hr₁_pos hr₁M
      have ha_ne : Nonempty a := by
        by_contra h
        rw [not_nonempty_iff] at h
        have h0 : ∑ z : a × b, ‖ψ z‖ ^ 2 = 0 := by simp
        unfold IsUnitVec at hψ; linarith
      have hb_ne : Nonempty b := by
        by_contra h
        rw [not_nonempty_iff] at h
        have h0 : ∑ z : a × b, ‖ψ z‖ ^ 2 = 0 := by simp
        unfold IsUnitVec at hψ; linarith
      let ψc := canonVec M r₁ hr₁M p₁
      let φc := canonVec M r₂ hr₂M p₂
      let p₁Pad : Fin M → ℝ := fun m => if h : m.val < r₁ then p₁ ⟨m.val, h⟩ else 0
      let p₂Pad : Fin M → ℝ := fun m => if h : m.val < r₂ then p₂ ⟨m.val, h⟩ else 0
      let eB : Fin M → Fin M → ℂ := fun m x => if x = m then 1 else 0
      obtain ⟨hψc_unit, hψc_sd⟩ := canonVec_schmidt M r₁ hr₁M p₁ (fun j => (hp₁_pos j).le) hp₁_sum
      obtain ⟨hφc_unit, hφc_sd⟩ := canonVec_schmidt M r₂ hr₂M p₂ (fun j => (hp₂_pos j).le) hp₂_sum

      obtain ⟨Λ₁, hΛ₁_lqcc, hΛ₁_eq⟩ := lqcc_to_canonical hr₂M hM_pos p₂ u₂ v₂ φ hsd₂

      obtain ⟨Λ₂, hΛ₂_lqcc, hΛ₂_eq⟩ := lqcc_from_canonical hr₁M ha_ne hb_ne p₁ u₁ v₁ ψ hsd₁

      have hp₁Pad_anti : Antitone p₁Pad := by
        intro i j hij
        dsimp only [p₁Pad]
        split_ifs with hj hi hi
        · exact hp₁_anti hij
        · exact absurd (lt_of_le_of_lt (Fin.le_def.mp hij) hj) hi
        · exact (hp₁_pos _).le
        · exact le_rfl
      have hp₂Pad_anti : Antitone p₂Pad := by
        intro i j hij
        dsimp only [p₂Pad]
        split_ifs with hj hi hi
        · exact hp₂_anti hij
        · exact absurd (lt_of_le_of_lt (Fin.le_def.mp hij) hj) hi
        · exact (hp₂_pos _).le
        · exact le_rfl
      have hmaj_pad : Majorizes (List.ofFn p₁Pad) (List.ofFn p₂Pad) := by
        intro k hk
        rw [list_ofFn_take_sum, list_ofFn_take_sum]
        have hpad_sum : ∀ (r : ℕ) (hrM : r ≤ M) (p : Fin r → ℝ),
            (∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < k),
              (if h : i.val < r then p ⟨i.val, h⟩ else 0)) =
            ((List.ofFn p).take k).sum := by
          intro r hrM p
          rw [list_ofFn_take_sum]
          have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < k),
                (if h : i.val < r then p ⟨i.val, h⟩ else 0) =
              ∑ i ∈ (Finset.univ.filter (fun i : Fin M => i.val < k)).filter (fun i => i.val < r),
                (if h : i.val < r then p ⟨i.val, h⟩ else 0) := by
            symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot => ?_
            have : ¬(i.val < r) := by simpa [hi] using hnot
            simp [this]
          rw [h1]
          refine (Finset.sum_bij (fun (j : Fin r) _ => ⟨j.val, lt_of_lt_of_le j.isLt hrM⟩)
            (fun j hj => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact ⟨hj, j.isLt⟩)
            (fun i _ j _ h => Fin.ext (by simpa using congr_arg Fin.val h))
            (fun m hm => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
              exact ⟨⟨m.val, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, Fin.ext rfl⟩)
            (fun j _ => by simp [j.isLt])).symm
        change (∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < k),
            (if h : i.val < r₂ then p₂ ⟨i.val, h⟩ else 0)) ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < k),
            (if h : i.val < r₁ then p₁ ⟨i.val, h⟩ else 0)
        rw [hpad_sum r₂ hr₂M p₂, hpad_sum r₁ hr₁M p₁]
        have htake_le_one : ∀ (r : ℕ) (p : Fin r → ℝ), (∀ j, 0 ≤ p j) → ∑ j, p j = 1 →
            ∀ m : ℕ, ((List.ofFn p).take m).sum ≤ 1 := by
          intro r p hp0 hps m
          rw [list_ofFn_take_sum, ← hps]
          exact Finset.sum_le_univ_sum_of_nonneg hp0
        have htake_ge : ∀ (r : ℕ) (p : Fin r → ℝ), ∑ j, p j = 1 →
            ∀ m : ℕ, r ≤ m → ((List.ofFn p).take m).sum = 1 := by
          intro r p hps m hrm
          rw [List.take_of_length_le (by simp [hrm]), List.sum_ofFn, hps]
        by_cases hk_min : k ≤ min r₁ r₂
        · have h := hmaj k (by rw [hsc₁, hsc₂]; simp; omega)
          rwa [hsc₁, hsc₂] at h
        · rcases le_total r₁ r₂ with hr12 | hr21
          · have hr1k : r₁ ≤ k := by omega
            rw [htake_ge r₁ p₁ hp₁_sum k hr1k]
            exact htake_le_one r₂ p₂ (fun j => (hp₂_pos j).le) hp₂_sum k
          · have hr2k : r₂ ≤ k := by omega
            have hmin := hmaj r₂ (by rw [hsc₁, hsc₂]; simp; omega)
            rw [hsc₁, hsc₂, htake_ge r₂ p₂ hp₂_sum r₂ le_rfl] at hmin
            have hmono_take : ((List.ofFn p₁).take r₂).sum ≤ ((List.ofFn p₁).take k).sum := by
              rw [list_ofFn_take_sum, list_ofFn_take_sum]
              exact Finset.sum_le_sum_of_subset_of_nonneg
                (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hr2k⟩)
                (fun i _ _ => (hp₁_pos i).le)
            rw [htake_ge r₂ p₂ hp₂_sum k hr2k]
            exact hmin.trans hmono_take
      obtain ⟨Λmid, hΛmid_lqcc, hΛmid_eq⟩ :=
        (KEpf.Nielsen.solution M (Fintype.card_fin M) (Fintype.card_fin M)
          eB eB p₂Pad p₁Pad φc ψc hφc_unit hψc_unit hφc_sd hψc_sd
          hp₂Pad_anti hp₁Pad_anti).mpr hmaj_pad

      have h1 : E (pureState φc) ≤ E (pureState φ) := hP2 Λ₁ φ φc hΛ₁_lqcc hφ hφc_unit hΛ₁_eq
      have h2 : E (pureState ψc) ≤ E (pureState φc) := hP2 Λmid φc ψc hΛmid_lqcc hφc_unit hψc_unit hΛmid_eq
      have h3 : E (pureState ψ) ≤ E (pureState ψc) := hP2 Λ₂ ψc ψ hΛ₂_lqcc hψc_unit hψ hΛ₂_eq
      linarith
    refine ⟨?_, hmaj_mono⟩
    intro a b a' b' _ _ _ _ _ _ _ _ ψ φ hψ hφ hsc
    have h1 : E (pureState ψ) ≤ E (pureState φ) :=
      hmaj_mono ψ φ hψ hφ (fun k _ => by rw [hsc])
    have h2 : E (pureState φ) ≤ E (pureState ψ) :=
      hmaj_mono φ ψ hφ hψ (fun k _ => by rw [hsc])
    exact le_antisymm h1 h2
  · 
    rintro ⟨_, hmaj_mono⟩ a b a' b' _ _ _ _ _ _ _ _ Λ ψ φ hΛ hψ hφ hconv
    obtain ⟨r₁, p₁, _, _, _, _, _, _, hsc₁, _, hkf₁⟩ := schmidt_data_of_unitVec ψ hψ
    obtain ⟨r₂, p₂, _, _, _, _, _, _, hsc₂, _, hkf₂⟩ := schmidt_data_of_unitVec φ hφ
    have hmaj : Majorizes (schmidtCoeffs φ) (schmidtCoeffs ψ) := by
      intro k _
      rw [hsc₁, hsc₂, ← hkf₁ k, ← hkf₂ k]
      exact kyFan_le_of_LQCC hΛ hφ hconv k
    exact hmaj_mono φ ψ hφ hψ hmaj
end KEpf.P2iff

/-! ### DHRUniq.concentration_dilution (proof of the published theorem, reproduced) -/
namespace KEpf.Conc

open Matrix Kronecker
open scoped ComplexOrder
open ObliviousRSP (pureState)
open WildeQIT.EntManip (entEntropy tensorPowVec)
open DHRUniq
private lemma isUnitVec_sum_star_mul {ι : Type} [Fintype ι] {v : ι → ℂ} (hv : IsUnitVec v) :
    ∑ x, star (v x) * v x = 1 := by
  have h1 : ∀ x : ι, star (v x) * v x = ((‖v x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [h1, ← Complex.ofReal_sum]
  rw [hv, Complex.ofReal_one]
private lemma pureState_isDensityOperator {ι : Type} [Fintype ι] {v : ι → ℂ} (hv : IsUnitVec v) :
    WildeQIT.IsDensityOperator (pureState v) := by
  refine ⟨?_, ?_⟩
  · have h : pureState v = (Matrix.of (fun (_ : Unit) (x : ι) => star (v x)))ᴴ *
        Matrix.of (fun (_ : Unit) (x : ι) => star (v x)) := by
      ext x y; simp [pureState, Matrix.vecMulVec_apply, Matrix.mul_apply]
    rw [h]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  · simp only [Matrix.trace, Matrix.diag, pureState, Matrix.vecMulVec_apply, Pi.star_apply]
    have h1 : ∀ x : ι, v x * star (v x) = star (v x) * v x := fun x => mul_comm _ _
    simp_rw [h1]
    exact isUnitVec_sum_star_mul hv
private lemma isUnitVec_tensorPowVec {a b : Type} [Fintype a] [Fintype b]
    {ψ : a × b → ℂ} (hψ : IsUnitVec ψ) (n : ℕ) : IsUnitVec (tensorPowVec ψ n) := by
  unfold IsUnitVec tensorPowVec
  have hnorm : ∀ z : (Fin n → a) × (Fin n → b),
      ‖∏ i : Fin n, ψ (z.1 i, z.2 i)‖ ^ 2 = ∏ i : Fin n, ‖ψ (z.1 i, z.2 i)‖ ^ 2 := by
    intro z
    rw [norm_prod, Finset.prod_pow]
  simp_rw [hnorm]
  let eqv : (Fin n → a × b) ≃ (Fin n → a) × (Fin n → b) :=
    { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
      invFun := fun p i => (p.1 i, p.2 i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← eqv.sum_comp]
  have hsimp : ∀ f : Fin n → a × b,
      ∏ i : Fin n, ‖ψ ((eqv f).1 i, (eqv f).2 i)‖ ^ 2 = ∏ i : Fin n, ‖ψ (f i)‖ ^ 2 := by
    intro f; rfl
  simp_rw [hsimp]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (z : a × b) => ‖ψ z‖ ^ 2)]
  simp only [show ∑ z : a × b, ‖ψ z‖ ^ 2 = 1 from hψ, Finset.prod_const_one]
private lemma schmidtDecomp_sum_weights {ι a b : Type} [Fintype ι] [DecidableEq ι]
    [Fintype a] [Fintype b] {ψ : a × b → ℂ} {p : ι → ℝ} {e : ι → a → ℂ} {f : ι → b → ℂ}
    (hψ : IsUnitVec ψ) (hS : IsSchmidtDecomp ψ p e f) : ∑ i : ι, p i = 1 := by
  rcases hS with ⟨hp_nn, he, hf, hψ_eq⟩
  have hsum : ∑ z : a × b, star (ψ z) * ψ z = ∑ i : ι, (p i : ℂ) := by
    rw [Fintype.sum_prod_type]
    have hterm : ∀ x y, star (ψ (x, y)) * ψ (x, y) =
        ∑ i : ι, ∑ j : ι,
          ((Real.sqrt (p i) : ℂ) * (Real.sqrt (p j) : ℂ)) *
            (star (e i x) * e j x) * (star (f i y) * f j y) := by
      intro x y
      rw [hψ_eq x y, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
      ring
    simp_rw [hterm]
    trans ∑ i : ι, ∑ j : ι,
        ((Real.sqrt (p i) : ℂ) * (Real.sqrt (p j) : ℂ)) *
          (∑ x : a, star (e i x) * e j x) * (∑ y : b, star (f i y) * f j y)
    · trans ∑ x : a, ∑ i : ι, ∑ j : ι, ∑ y : b,
          ((Real.sqrt (p i) : ℂ) * (Real.sqrt (p j) : ℂ)) *
            (star (e i x) * e j x) * (star (f i y) * f j y)
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    · simp_rw [he _ _, hf _ _]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hterm : ∀ j : ι,
          ((Real.sqrt (p i) : ℂ) * (Real.sqrt (p j) : ℂ)) *
            (if i = j then (1 : ℂ) else 0) * (if i = j then (1 : ℂ) else 0) =
          if j = i then (p i : ℂ) else 0 := by
        intro j
        by_cases hij : j = i
        · subst hij
          simp only [↓reduceIte, mul_one]
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp_nn j)]
        · have hne : i ≠ j := Ne.symm hij
          simp [hij, hne]
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [isUnitVec_sum_star_mul hψ, ← Complex.ofReal_sum] at hsum
  exact_mod_cast hsum.symm
private lemma lqccFamily_comp_aux {a b x y : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype x] [DecidableEq x] [Fintype y] [DecidableEq y]
    {n₁ : ℕ} {ι₁ : Type} [Fintype ι₁]
    {K₁ : ι₁ → Matrix (x × y) (a × b) ℂ}
    (hK₁ : LQCCFamily a b n₁ x y ι₁ K₁)
    {n₂ : ℕ} {a' b' ι₂ : Type} [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b']
    {K₂ : ι₂ → Matrix (a' × b') (x × y) ℂ}
    (hK₂ : LQCCFamily x y n₂ a' b' ι₂ K₂) :
    ∃ (ι' : Type) (_ : Fintype ι') (K' : ι' → Matrix (a' × b') (a × b) ℂ) (π : ι' → ι₂),
      LQCCFamily a b (n₁ + n₂) a' b' ι' K' ∧
      ∀ (j : ι₂) (σ : Matrix (a × b) (a × b) ℂ),
        K₂ j * (∑ i, K₁ i * σ * (K₁ i)ᴴ) * (K₂ j)ᴴ =
          open Classical in ∑ t ∈ Finset.univ.filter (fun t => π t = j), K' t * σ * (K' t)ᴴ := by
  induction hK₂ with
  | start =>
    refine ⟨ι₁, inferInstance, K₁, fun _ => (), hK₁, ?_⟩
    intro j σ
    simp only [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
    have hj : j = () := rfl
    subst hj
    simp
  | @round n x₀ y₀ ι₀ x' y' _ _ _ _ _ _ _ _ K₀ hK₀ KA KB V W hV hW ih =>
    rcases ih with ⟨ι', hFin', K', π, hFam', hFiber⟩
    let : Fintype ι' := hFin'
    let V' : ι' → Fin KA → Matrix x' x₀ ℂ := fun t i => V (π t) i
    let W' : ι' × Fin KA → Fin KB → Matrix y' y₀ ℂ := fun p j => W (π p.1, p.2) j
    have hV' : ∀ t : ι', ∑ i : Fin KA, (V' t i)ᴴ * V' t i = 1 := fun t => hV (π t)
    have hW' : ∀ p : ι' × Fin KA, ∑ j : Fin KB, (W' p j)ᴴ * W' p j = 1 := fun p => hW (π p.1, p.2)
    let K'' : (ι' × Fin KA) × Fin KB → Matrix (x' × y') (a × b) ℂ :=
      fun t => ((1 : Matrix x' x' ℂ) ⊗ₖ W' t.1 t.2) *
        ((V' t.1.1 t.1.2 ⊗ₖ (1 : Matrix y₀ y₀ ℂ)) * K' t.1.1)
    have hFam'' : LQCCFamily a b (n₁ + (n + 1)) x' y' ((ι' × Fin KA) × Fin KB) K'' :=
      LQCCFamily.round hFam' KA KB V' W' hV' hW'
    let π' : (ι' × Fin KA) × Fin KB → (ι₀ × Fin KA) × Fin KB :=
      fun t => ((π t.1.1, t.1.2), t.2)
    refine ⟨(ι' × Fin KA) × Fin KB, inferInstance, K'', π', hFam'', ?_⟩
    intro ⟨⟨h₀, i₀⟩, j₀⟩ σ
    classical
    let A : Matrix (x' × y') (x₀ × y₀) ℂ :=
      ((1 : Matrix x' x' ℂ) ⊗ₖ W (h₀, i₀) j₀) * (V h₀ i₀ ⊗ₖ (1 : Matrix y₀ y₀ ℂ))
    have hLHS : (((1 : Matrix x' x' ℂ) ⊗ₖ W (h₀, i₀) j₀) *
        ((V h₀ i₀ ⊗ₖ (1 : Matrix y₀ y₀ ℂ)) * K₀ h₀)) *
        (∑ i, K₁ i * σ * (K₁ i)ᴴ) *
        (((1 : Matrix x' x' ℂ) ⊗ₖ W (h₀, i₀) j₀) *
          ((V h₀ i₀ ⊗ₖ (1 : Matrix y₀ y₀ ℂ)) * K₀ h₀))ᴴ =
        A * (K₀ h₀ * (∑ i, K₁ i * σ * (K₁ i)ᴴ) * (K₀ h₀)ᴴ) * Aᴴ := by
      simp only [A, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hLHS, hFiber h₀ σ, Matrix.mul_sum, Matrix.sum_mul]
    rw [Finset.sum_filter, Finset.sum_filter]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hcollapse : ∀ t : ι',
        ∑ i : Fin KA, ∑ j : Fin KB,
          (if π' ((t, i), j) = ((h₀, i₀), j₀) then K'' ((t, i), j) * σ * (K'' ((t, i), j))ᴴ else 0) =
        if π t = h₀ then A * (K' t * σ * (K' t)ᴴ) * Aᴴ else 0 := by
      intro t
      have hcond : ∀ (i : Fin KA) (j : Fin KB),
          (π' ((t, i), j) = ((h₀, i₀), j₀)) ↔ (π t = h₀ ∧ i = i₀ ∧ j = j₀) := by
        intro i j; simp [π', Prod.ext_iff, and_assoc]
      by_cases ht : π t = h₀
      · simp only [ht, ↓reduceIte]
        have hstep1 : ∀ i : Fin KA,
            ∑ j : Fin KB, (if π' ((t, i), j) = ((h₀, i₀), j₀) then
                K'' ((t, i), j) * σ * (K'' ((t, i), j))ᴴ else 0) =
              if i = i₀ then K'' ((t, i₀), j₀) * σ * (K'' ((t, i₀), j₀))ᴴ else 0 := by
          intro i
          by_cases hi : i = i₀
          · subst hi
            have : ∀ j : Fin KB, (if π' ((t, i), j) = ((h₀, i), j₀) then
                K'' ((t, i), j) * σ * (K'' ((t, i), j))ᴴ else 0) =
                if j = j₀ then K'' ((t, i), j₀) * σ * (K'' ((t, i), j₀))ᴴ else 0 := by
              intro j
              by_cases hj : j = j₀
              · subst hj; simp [π', ht]
              · simp [π', ht, hj]
            simp_rw [this]
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          · simp only [hi, ↓reduceIte]
            refine Finset.sum_eq_zero fun j _ => ?_
            have : π' ((t, i), j) ≠ ((h₀, i₀), j₀) := by simp [π', hi]
            simp [this]
        simp_rw [hstep1]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hK''_eq : K'' ((t, i₀), j₀) = A * K' t := by
          simp only [K'', V', W', A, ht, Matrix.mul_assoc]
        rw [hK''_eq]
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      · simp only [ht, ↓reduceIte]
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        have : π' ((t, i), j) ≠ ((h₀, i₀), j₀) := by simp [π', ht]
        simp [this]
    exact Finset.sum_congr rfl fun t _ => by convert (hcollapse t).symm
private lemma isLQCC_comp {a b x y a' b' : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype x] [DecidableEq x] [Fintype y] [DecidableEq y]
    [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b']
    {Λ₁ : Matrix (a × b) (a × b) ℂ → Matrix (x × y) (x × y) ℂ}
    {Λ₂ : Matrix (x × y) (x × y) ℂ → Matrix (a' × b') (a' × b') ℂ}
    (h₁ : IsLQCC Λ₁) (h₂ : IsLQCC Λ₂) : IsLQCC (fun σ => Λ₂ (Λ₁ σ)) := by
  rcases h₁ with ⟨n₁, ι₁, hF₁, K₁, hn₁, hFam₁, hEq₁⟩
  rcases h₂ with ⟨n₂, ι₂, hF₂, K₂, hn₂, hFam₂, hEq₂⟩
  let : Fintype ι₁ := hF₁
  let : Fintype ι₂ := hF₂
  rcases lqccFamily_comp_aux hFam₁ hFam₂ with ⟨ι', hF', K', π, hFam', hFiber⟩
  let : Fintype ι' := hF'
  refine ⟨n₁ + n₂, ι', hF', K', Nat.add_pos_left hn₁ n₂, hFam', ?_⟩
  intro σ
  dsimp only
  rw [hEq₂ (Λ₁ σ), hEq₁ σ]
  classical
  simp_rw [hFiber _ σ]
  exact Finset.sum_fiberwise Finset.univ π (fun t => K' t * σ * (K' t)ᴴ)
private lemma exists_LQCC_embed_subspace {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] {M : ℕ} (u : Fin M → A → ℂ) (v : Fin M → B → ℂ)
    (hu : IsOrthonormalFamily u) (hv : IsOrthonormalFamily v) :
    ∃ Λ : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ → Matrix (A × B) (A × B) ℂ,
      IsLQCC Λ ∧ ∀ c : Fin M → ℂ,
        Λ (pureState (fun p : Fin M × Fin M => if p.1 = p.2 then c p.1 else 0)) =
          pureState (fun z : A × B => ∑ k : Fin M, c k * u k z.1 * v k z.2) := by
  let V : Unit → Fin 1 → Matrix A (Fin M) ℂ := fun _ _ => Matrix.of (fun x i => u i x)
  let W : Unit × Fin 1 → Fin 1 → Matrix B (Fin M) ℂ := fun _ _ => Matrix.of (fun y j => v j y)
  have hV : ∀ h : Unit, ∑ i : Fin 1, (V h i)ᴴ * V h i = 1 := by
    intro _
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, V]
    ext i j
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hu i j
  have hW : ∀ h : Unit × Fin 1, ∑ j : Fin 1, (W h j)ᴴ * W h j = 1 := by
    intro _
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, W]
    ext i j
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hv i j
  let K : (Unit × Fin 1) × Fin 1 → Matrix (A × B) (Fin M × Fin M) ℂ :=
    fun t => ((1 : Matrix A A ℂ) ⊗ₖ W t.1 t.2) *
      ((V t.1.1 t.1.2 ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℂ)) *
        (1 : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ))
  have hFam : LQCCFamily (Fin M) (Fin M) 1 A B ((Unit × Fin 1) × Fin 1) K :=
    LQCCFamily.round LQCCFamily.start 1 1 V W hV hW
  refine ⟨fun σ => ∑ t, K t * σ * (K t)ᴴ,
    ⟨1, (Unit × Fin 1) × Fin 1, inferInstance, K, Nat.zero_lt_one, hFam, fun _ => rfl⟩, ?_⟩
  intro c
  let ψM : Fin M × Fin M → ℂ := fun p => if p.1 = p.2 then c p.1 else 0
  have hK_vec : K (((), 0), 0) *ᵥ ψM = fun z : A × B => ∑ k : Fin M, c k * u k z.1 * v k z.2 := by
    ext ⟨x, y⟩
    have hK_e : ∀ p : Fin M × Fin M, K (((), 0), 0) (x, y) p = u p.1 x * v p.2 y := by
      intro p
      simp only [K, Matrix.mul_one, Matrix.mul_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, V, W, Matrix.of_apply]
      rw [Fintype.sum_prod_type]
      simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']
      ring
    simp only [Matrix.mulVec, dotProduct, hK_e]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [ψM, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  dsimp only
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, Fin.default_eq_zero]
  ext z₁ z₂
  have hmul : (K (((), 0), 0) * pureState ψM * (K (((), 0), 0))ᴴ) z₁ z₂ =
      (K (((), 0), 0) *ᵥ ψM) z₁ * star ((K (((), 0), 0) *ᵥ ψM) z₂) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pureState, Matrix.vecMulVec_apply,
      Pi.star_apply, Matrix.mulVec, dotProduct]
    calc ∑ j, (∑ j₁, K (((), 0), 0) z₁ j₁ * (ψM j₁ * star (ψM j))) *
            star (K (((), 0), 0) z₂ j)
      _ = ∑ j, ∑ j₁, (K (((), 0), 0) z₁ j₁ * ψM j₁) *
            star (K (((), 0), 0) z₂ j * ψM j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j₁ _ => by simp only [star_mul']; ring
      _ = ∑ j₁, ∑ j, (K (((), 0), 0) z₁ j₁ * ψM j₁) *
            star (K (((), 0), 0) z₂ j * ψM j) := Finset.sum_comm
      _ = (∑ j₁, K (((), 0), 0) z₁ j₁ * ψM j₁) *
            star (∑ j, K (((), 0), 0) z₂ j * ψM j) := by
            rw [star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j₁ _ => (Finset.mul_sum _ _ _).symm
  rw [hmul, hK_vec]
  rfl
private lemma exists_LQCC_proj_subspace {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] {M : ℕ} (hM : 0 < M)
    (u : Fin M → A → ℂ) (v : Fin M → B → ℂ)
    (hu : IsOrthonormalFamily u) (hv : IsOrthonormalFamily v) :
    ∃ Λ : Matrix (A × B) (A × B) ℂ → Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ,
      IsLQCC Λ ∧ ∀ c : Fin M → ℂ,
        Λ (pureState (fun z : A × B => ∑ k : Fin M, c k * u k z.1 * v k z.2)) =
          pureState (fun p : Fin M × Fin M => if p.1 = p.2 then c p.1 else 0) := by
  let Pe : Matrix A A ℂ := Matrix.of (fun x₁ x₂ => ∑ i : Fin M, u i x₁ * star (u i x₂))
  let Qe : Matrix A A ℂ := 1 - Pe
  let Pf : Matrix B B ℂ := Matrix.of (fun y₁ y₂ => ∑ i : Fin M, v i y₁ * star (v i y₂))
  let Qf : Matrix B B ℂ := 1 - Pf
  have hPe_herm : Peᴴ = Pe := by
    ext x₁ x₂; simp [Pe, Matrix.conjTranspose_apply, star_sum, star_mul', mul_comm]
  have hPe_idem : Pe * Pe = Pe := by
    ext x₁ x₂
    simp only [Matrix.mul_apply, Pe, Matrix.of_apply]
    have h1 : ∀ x : A, (∑ i : Fin M, u i x₁ * star (u i x)) * (∑ j : Fin M, u j x * star (u j x₂)) =
        ∑ i : Fin M, ∑ j : Fin M, u i x₁ * star (u j x₂) * (star (u i x) * u j x) := by
      intro x; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    have h2 : ∀ j : Fin M, ∑ x : A, u i x₁ * star (u j x₂) * (star (u i x) * u j x) =
        u i x₁ * star (u j x₂) * (if i = j then 1 else 0) := by
      intro j; rw [← Finset.mul_sum, hu i j]
    simp_rw [h2]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hQe_sq : Qeᴴ * Qe = Qe := by
    have hQh : Qeᴴ = Qe := by simp [Qe, hPe_herm]
    rw [hQh]
    simp only [Qe, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hPe_idem, sub_self, sub_zero]
  have hQe_ann : ∀ (x₀ : A) (j : Fin M), ∑ x : A, Qe x₀ x * u j x = 0 := by
    intro x₀ j
    simp only [Qe, Matrix.sub_apply, Matrix.one_apply, Pe, Matrix.of_apply, sub_mul,
      Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    have h1 : ∀ x : A, (∑ i : Fin M, u i x₀ * star (u i x)) * u j x =
        ∑ i : Fin M, u i x₀ * (star (u i x) * u j x) := by
      intro x; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ i : Fin M, ∑ x : A, u i x₀ * (star (u i x) * u j x) =
        u i x₀ * (if i = j then 1 else 0) := by
      intro i; rw [← Finset.mul_sum, hu i j]
    simp_rw [h2]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      sub_self]
  have hPf_herm : Pfᴴ = Pf := by
    ext y₁ y₂; simp [Pf, Matrix.conjTranspose_apply, star_sum, star_mul', mul_comm]
  have hPf_idem : Pf * Pf = Pf := by
    ext y₁ y₂
    simp only [Matrix.mul_apply, Pf, Matrix.of_apply]
    have h1 : ∀ y : B, (∑ i : Fin M, v i y₁ * star (v i y)) * (∑ j : Fin M, v j y * star (v j y₂)) =
        ∑ i : Fin M, ∑ j : Fin M, v i y₁ * star (v j y₂) * (star (v i y) * v j y) := by
      intro y; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    have h2 : ∀ j : Fin M, ∑ y : B, v i y₁ * star (v j y₂) * (star (v i y) * v j y) =
        v i y₁ * star (v j y₂) * (if i = j then 1 else 0) := by
      intro j; rw [← Finset.mul_sum, hv i j]
    simp_rw [h2]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hQf_sq : Qfᴴ * Qf = Qf := by
    have hQh : Qfᴴ = Qf := by simp [Qf, hPf_herm]
    rw [hQh]
    simp only [Qf, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hPf_idem, sub_self, sub_zero]
  have hQf_ann : ∀ (y₀ : B) (j : Fin M), ∑ y : B, Qf y₀ y * v j y = 0 := by
    intro y₀ j
    simp only [Qf, Matrix.sub_apply, Matrix.one_apply, Pf, Matrix.of_apply, sub_mul,
      Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    have h1 : ∀ y : B, (∑ i : Fin M, v i y₀ * star (v i y)) * v j y =
        ∑ i : Fin M, v i y₀ * (star (v i y) * v j y) := by
      intro y; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ i : Fin M, ∑ y : B, v i y₀ * (star (v i y) * v j y) =
        v i y₀ * (if i = j then 1 else 0) := by
      intro i; rw [← Finset.mul_sum, hv i j]
    simp_rw [h2]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      sub_self]
  let i0 : Fin M := ⟨0, hM⟩
  let KA := Fintype.card (Option A)
  let KB := Fintype.card (Option B)
  let eqA : Fin KA ≃ Option A := (Fintype.equivFin (Option A)).symm
  let eqB : Fin KB ≃ Option B := (Fintype.equivFin (Option B)).symm
  let Vopt : Option A → Matrix (Fin M) A ℂ
    | none => Matrix.of (fun i x => star (u i x))
    | some x₀ => Matrix.of (fun i x => if i = i0 then Qe x₀ x else 0)
  let Wopt : Option B → Matrix (Fin M) B ℂ
    | none => Matrix.of (fun j y => star (v j y))
    | some y₀ => Matrix.of (fun j y => if j = i0 then Qf y₀ y else 0)
  let V : Unit → Fin KA → Matrix (Fin M) A ℂ := fun _ k => Vopt (eqA k)
  let W : Unit × Fin KA → Fin KB → Matrix (Fin M) B ℂ := fun _ l => Wopt (eqB l)
  have hV : ∀ h : Unit, ∑ k : Fin KA, (V h k)ᴴ * V h k = 1 := by
    intro _
    simp only [V]
    rw [eqA.sum_comp (fun o => (Vopt o)ᴴ * Vopt o), Fintype.sum_option]
    ext x₁ x₂
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Vopt, Matrix.of_apply, star_star]
    have hcomp : ∑ x₀ : A, ∑ i : Fin M,
        star (if i = i0 then Qe x₀ x₁ else 0) * (if i = i0 then Qe x₀ x₂ else 0) =
        (Qeᴴ * Qe) x₁ x₂ := by
      have hterm : ∀ x₀ : A, ∑ i : Fin M,
          star (if i = i0 then Qe x₀ x₁ else 0) * (if i = i0 then Qe x₀ x₂ else 0) =
          star (Qe x₀ x₁) * Qe x₀ x₂ := by
        intro x₀
        have : ∀ i : Fin M,
            star (if i = i0 then Qe x₀ x₁ else 0) * (if i = i0 then Qe x₀ x₂ else 0) =
              if i = i0 then star (Qe x₀ x₁) * Qe x₀ x₂ else 0 := by
          intro i; split_ifs <;> simp
        simp_rw [this]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp_rw [hterm]; rfl
    rw [hcomp, hQe_sq]
    change Pe x₁ x₂ + (1 - Pe) x₁ x₂ = (1 : Matrix A A ℂ) x₁ x₂
    simp
  have hW : ∀ h : Unit × Fin KA, ∑ l : Fin KB, (W h l)ᴴ * W h l = 1 := by
    intro _
    simp only [W]
    rw [eqB.sum_comp (fun o => (Wopt o)ᴴ * Wopt o), Fintype.sum_option]
    ext y₁ y₂
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Wopt, Matrix.of_apply, star_star]
    have hcomp : ∑ y₀ : B, ∑ j : Fin M,
        star (if j = i0 then Qf y₀ y₁ else 0) * (if j = i0 then Qf y₀ y₂ else 0) =
        (Qfᴴ * Qf) y₁ y₂ := by
      have hterm : ∀ y₀ : B, ∑ j : Fin M,
          star (if j = i0 then Qf y₀ y₁ else 0) * (if j = i0 then Qf y₀ y₂ else 0) =
          star (Qf y₀ y₁) * Qf y₀ y₂ := by
        intro y₀
        have : ∀ j : Fin M,
            star (if j = i0 then Qf y₀ y₁ else 0) * (if j = i0 then Qf y₀ y₂ else 0) =
              if j = i0 then star (Qf y₀ y₁) * Qf y₀ y₂ else 0 := by
          intro j; split_ifs <;> simp
        simp_rw [this]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp_rw [hterm]; rfl
    rw [hcomp, hQf_sq]
    change Pf y₁ y₂ + (1 - Pf) y₁ y₂ = (1 : Matrix B B ℂ) y₁ y₂
    simp
  let K : (Unit × Fin KA) × Fin KB → Matrix (Fin M × Fin M) (A × B) ℂ :=
    fun t => ((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ W t.1 t.2) *
      ((V t.1.1 t.1.2 ⊗ₖ (1 : Matrix B B ℂ)) * (1 : Matrix (A × B) (A × B) ℂ))
  have hFam : LQCCFamily A B 1 (Fin M) (Fin M) ((Unit × Fin KA) × Fin KB) K :=
    LQCCFamily.round LQCCFamily.start KA KB V W hV hW
  refine ⟨fun σ => ∑ t, K t * σ * (K t)ᴴ,
    ⟨1, (Unit × Fin KA) × Fin KB, inferInstance, K, Nat.zero_lt_one, hFam, fun _ => rfl⟩, ?_⟩
  intro c
  let ψ : A × B → ℂ := fun z => ∑ k : Fin M, c k * u k z.1 * v k z.2
  let ψM : Fin M × Fin M → ℂ := fun p => if p.1 = p.2 then c p.1 else 0
  have hK_vec : ∀ (k : Fin KA) (l : Fin KB),
      K (((), k), l) *ᵥ ψ = if eqA k = none ∧ eqB l = none then ψM else 0 := by
    intro k l
    have hK_e : ∀ (p : Fin M × Fin M) (z : A × B),
        K (((), k), l) p z = Vopt (eqA k) p.1 z.1 * Wopt (eqB l) p.2 z.2 := by
      intro p z
      simp only [K, Matrix.mul_one, Matrix.mul_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, V, W]
      rw [Fintype.sum_prod_type]
      simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']
      ring
    ext ⟨i, j⟩
    simp only [Matrix.mulVec, dotProduct, hK_e]
    rw [Fintype.sum_prod_type]
    have hfact : ∑ x : A, ∑ y : B, Vopt (eqA k) i x * Wopt (eqB l) j y * ψ (x, y) =
        ∑ m : Fin M, c m *
          (∑ x : A, Vopt (eqA k) i x * u m x) * (∑ y : B, Wopt (eqB l) j y * v m y) := by
      have h1 : ∀ x y, Vopt (eqA k) i x * Wopt (eqB l) j y * ψ (x, y) =
          ∑ m : Fin M, c m * (Vopt (eqA k) i x * u m x) * (Wopt (eqB l) j y * v m y) := by
        intro x y; simp only [ψ, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
      simp_rw [h1]
      trans ∑ x : A, ∑ m : Fin M, ∑ y : B,
          c m * (Vopt (eqA k) i x * u m x) * (Wopt (eqB l) j y * v m y)
      · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hfact]
    cases hA : eqA k with
    | some x₀ =>
      simp only [reduceCtorEq, false_and, ↓reduceIte, Pi.zero_apply]
      refine Finset.sum_eq_zero fun m _ => ?_
      have h0 : ∑ x : A, Vopt (some x₀) i x * u m x = 0 := by
        simp only [Vopt, Matrix.of_apply]
        by_cases hi : i = i0
        · simp [hi, hQe_ann x₀ m]
        · simp [hi]
      rw [h0, mul_zero, zero_mul]
    | none =>
      cases hB : eqB l with
      | some y₀ =>
        simp only [reduceCtorEq, and_false, ↓reduceIte, Pi.zero_apply]
        refine Finset.sum_eq_zero fun m _ => ?_
        have h0 : ∑ y : B, Wopt (some y₀) j y * v m y = 0 := by
          simp only [Wopt, Matrix.of_apply]
          by_cases hj : j = i0
          · simp [hj, hQf_ann y₀ m]
          · simp [hj]
        rw [h0, mul_zero]
      | none =>
        simp only [and_self, ↓reduceIte]
        have hA' : ∀ m : Fin M, ∑ x : A, Vopt none i x * u m x = if i = m then 1 else 0 :=
          fun m => by simpa [Vopt] using hu i m
        have hB' : ∀ m : Fin M, ∑ y : B, Wopt none j y * v m y = if j = m then 1 else 0 :=
          fun m => by simpa [Wopt] using hv j m
        simp_rw [hA', hB']
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ψM]
        by_cases hij : i = j <;> simp [hij]
  have hK_pure : ∀ (k : Fin KA) (l : Fin KB),
      K (((), k), l) * pureState ψ * (K (((), k), l))ᴴ =
        if eqA k = none ∧ eqB l = none then pureState ψM else 0 := by
    intro k l
    ext p₁ p₂
    have hmul : (K (((), k), l) * pureState ψ * (K (((), k), l))ᴴ) p₁ p₂ =
        (K (((), k), l) *ᵥ ψ) p₁ * star ((K (((), k), l) *ᵥ ψ) p₂) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pureState, Matrix.vecMulVec_apply,
        Pi.star_apply, Matrix.mulVec, dotProduct]
      calc ∑ j, (∑ j₁, K (((), k), l) p₁ j₁ * (ψ j₁ * star (ψ j))) *
              star (K (((), k), l) p₂ j)
        _ = ∑ j, ∑ j₁, (K (((), k), l) p₁ j₁ * ψ j₁) *
              star (K (((), k), l) p₂ j * ψ j) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j₁ _ => by simp only [star_mul']; ring
        _ = ∑ j₁, ∑ j, (K (((), k), l) p₁ j₁ * ψ j₁) *
              star (K (((), k), l) p₂ j * ψ j) := Finset.sum_comm
        _ = (∑ j₁, K (((), k), l) p₁ j₁ * ψ j₁) *
              star (∑ j, K (((), k), l) p₂ j * ψ j) := by
              rw [star_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j₁ _ => (Finset.mul_sum _ _ _).symm
    rw [hmul, hK_vec k l]
    split_ifs <;> simp [pureState, Matrix.vecMulVec_apply]
  dsimp only
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_unique]
  change ∑ k : Fin KA, ∑ l : Fin KB, K (((), k), l) * pureState ψ * (K (((), k), l))ᴴ = pureState ψM
  simp_rw [hK_pure]
  have hinner : ∀ k : Fin KA,
      ∑ l : Fin KB, (if eqA k = none ∧ eqB l = none then pureState ψM else 0) =
        if eqA k = none then pureState ψM else 0 := by
    intro k
    rw [eqB.sum_comp (fun o => if eqA k = none ∧ o = none then pureState ψM else 0),
      Fintype.sum_option]
    by_cases hk : eqA k = none <;> simp [hk]
  simp_rw [hinner]
  rw [eqA.sum_comp (fun o => if o = none then pureState ψM else 0), Fintype.sum_option]
  simp
private lemma list_ofFn_take_sum {M : ℕ} (f : Fin M → ℝ) (k : ℕ) (hk : k ≤ M) :
    ((List.ofFn f).take k).sum = ∑ i : Fin k, f ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ := by
  have htake : (List.ofFn f).take k = List.ofFn (fun i : Fin k => f ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left hk]
    · intro i h1 h2
      simp
  rw [htake, List.sum_ofFn]
theorem solution {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψ : a × b → ℂ) (hψ : IsUnitVec ψ) (ε : ℝ) (hε : 0 < ε)
    (hεS : ε < min (entEntropy ψ / 2) (1 / 2)) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
      (e : ι → (Fin n → a) → ℂ) (f : ι → (Fin n → b) → ℂ) (TYP : Finset ι),
      IsSchmidtDecomp (tensorPowVec ψ n) p e f →
      (∀ i ∈ TYP, (2 : ℝ) ^ (-((n : ℝ) * (entEntropy ψ + ε))) ≤ p i ∧
        p i ≤ (2 : ℝ) ^ (-((n : ℝ) * (entEntropy ψ - ε)))) →
      1 - ε ≤ ∑ i ∈ TYP, p i →
      (TYP.card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (entEntropy ψ + ε)) →
      ∃ (da db : ℕ) (Pa Pb : (Fin n → a) × (Fin n → b) → ℂ)
        (Λ Λ' : Matrix ((Fin n → a) × (Fin n → b)) ((Fin n → a) × (Fin n → b)) ℂ →
          Matrix ((Fin n → a) × (Fin n → b)) ((Fin n → a) × (Fin n → b)) ℂ),
        IsMaxEntRep da Pa ∧ IsMaxEntRep db Pb ∧ IsLQCC Λ ∧ IsLQCC Λ' ∧
        Λ (pureState (truncatedState TYP p e f)) = pureState Pa ∧
        |Real.logb 2 da / n - entEntropy ψ| < ε + 2 / n ∧
        Λ' (pureState Pb) = pureState (truncatedState TYP p e f) ∧
        |Real.logb 2 db / n - entEntropy ψ| < ε + 1 / n := by
  set S := entEntropy ψ
  have hε_half : ε < 1 / 2 := (lt_min_iff.mp hεS).2
  have hε_S2 : ε < S / 2 := (lt_min_iff.mp hεS).1
  have hS_sub_pos : 0 < S - ε := by linarith
  refine ⟨max 1 (Nat.ceil (2 / (S - ε))), ?_⟩
  intro n hn ι _ _ p e f TYP hSchmidt hTYP_bounds hTYP_sum hTYP_card
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ge_ceil : 2 / (S - ε) ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have hnSe : 2 ≤ (n : ℝ) * (S - ε) := by
    have := (div_le_iff₀ hS_sub_pos).mp hn_ge_ceil
    linarith
  set p_tot : ℝ := ∑ i ∈ TYP, p i
  have hp_tot_gt_half : 1 / 2 < p_tot := by linarith
  have hp_tot_pos : 0 < p_tot := by linarith
  have hp_sum_all : ∑ i : ι, p i = 1 :=
    schmidtDecomp_sum_weights (isUnitVec_tensorPowVec hψ n) hSchmidt
  have hp_tot_le_one : p_tot ≤ 1 := by
    calc p_tot = ∑ i ∈ TYP, p i := rfl
      _ ≤ ∑ i : ι, p i := Finset.sum_le_univ_sum_of_nonneg hSchmidt.1
      _ = 1 := hp_sum_all
  have hM_lower : p_tot * (2 : ℝ) ^ ((n : ℝ) * (S - ε)) ≤ (TYP.card : ℝ) := by
    have hsum_le : p_tot ≤ (TYP.card : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * (S - ε))) := by
      calc p_tot = ∑ i ∈ TYP, p i := rfl
        _ ≤ ∑ _i ∈ TYP, (2 : ℝ) ^ (-((n : ℝ) * (S - ε))) :=
            Finset.sum_le_sum fun i hi => (hTYP_bounds i hi).2
        _ = (TYP.card : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * (S - ε))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * (S - ε)) := Real.rpow_pos_of_pos two_pos _
    have hmul := mul_le_mul_of_nonneg_right hsum_le (le_of_lt hpow_pos)
    rw [mul_assoc, ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, mul_one] at hmul
    exact hmul
  have hx_gt_two : 2 < p_tot * (2 : ℝ) ^ ((n : ℝ) * (S - ε)) := by
    have h2pow : (4 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (S - ε)) := by
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ ((n : ℝ) * (S - ε)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hnSe
    nlinarith
  let M : ℕ := TYP.card
  have hM_pos : 0 < M := by
    have : (2 : ℝ) < (M : ℝ) := lt_of_lt_of_le hx_gt_two hM_lower
    exact_mod_cast (show (0 : ℝ) < (M : ℝ) by linarith)
  let da : ℕ := Nat.floor (p_tot * (2 : ℝ) ^ ((n : ℝ) * (S - ε)))
  let db : ℕ := M
  have hda_ge_two : 2 ≤ da := Nat.le_floor (le_of_lt hx_gt_two)
  have hda_pos : 0 < da := by omega
  have hda_le_M : da ≤ M := by
    have h1 : (da : ℝ) ≤ p_tot * (2 : ℝ) ^ ((n : ℝ) * (S - ε)) :=
      Nat.floor_le (by linarith)
    exact_mod_cast le_trans h1 hM_lower

  let enum : Fin M ≃ { i : ι // i ∈ TYP } :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe TYP)).symm
  let q0 : Fin M → ℝ := fun k => p (enum k).1 / p_tot
  let perm : Equiv.Perm (Fin M) := Tuple.sort (fun k => OrderDual.toDual (q0 k))
  let q : Fin M → ℝ := fun k => q0 (perm k)
  let u : Fin M → (Fin n → a) → ℂ := fun k => e (enum (perm k)).1
  let v : Fin M → (Fin n → b) → ℂ := fun k => f (enum (perm k)).1
  have hq_anti : Antitone q := fun i j hij =>
    OrderDual.ofDual_le_ofDual.mp (Tuple.monotone_sort (fun k => OrderDual.toDual (q0 k)) hij)
  have hq_nn : ∀ k : Fin M, 0 ≤ q k := fun k => div_nonneg (hSchmidt.1 _) (le_of_lt hp_tot_pos)
  have hq_sum : ∑ k : Fin M, q k = 1 := by
    simp only [q]
    rw [Equiv.sum_comp perm q0]
    simp only [q0, ← Finset.sum_div]
    rw [enum.sum_comp (fun x : { i : ι // i ∈ TYP } => p x.1), Finset.sum_coe_sort TYP p]
    exact div_self (ne_of_gt hp_tot_pos)
  have hq_le_inv_da : ∀ k : Fin M, q k ≤ 1 / (da : ℝ) := by
    intro k
    have hpi : p (enum (perm k)).1 ≤ (2 : ℝ) ^ (-((n : ℝ) * (S - ε))) :=
      (hTYP_bounds _ (enum (perm k)).2).2
    have hda_le : (da : ℝ) ≤ p_tot * (2 : ℝ) ^ ((n : ℝ) * (S - ε)) :=
      Nat.floor_le (by linarith)
    have hda_posR : (0 : ℝ) < da := Nat.cast_pos.mpr hda_pos
    calc q k = p (enum (perm k)).1 / p_tot := rfl
      _ ≤ (2 : ℝ) ^ (-((n : ℝ) * (S - ε))) / p_tot :=
          div_le_div_of_nonneg_right hpi (le_of_lt hp_tot_pos)
      _ = (p_tot * (2 : ℝ) ^ ((n : ℝ) * (S - ε)))⁻¹ := by
          rw [Real.rpow_neg two_pos.le, div_eq_mul_inv, mul_inv, mul_comm]
      _ ≤ (da : ℝ)⁻¹ :=
          inv_anti₀ hda_posR hda_le
      _ = 1 / (da : ℝ) := (one_div _).symm
  have hu_orth : IsOrthonormalFamily u := by
    intro i j
    have := hSchmidt.2.1 (enum (perm i)).1 (enum (perm j)).1
    have hiff : ((enum (perm i)).1 = (enum (perm j)).1) ↔ i = j := by
      constructor
      · intro h; exact perm.injective (enum.injective (Subtype.ext h))
      · intro h; subst h; rfl
    simpa [u, hiff] using this
  have hv_orth : IsOrthonormalFamily v := by
    intro i j
    have := hSchmidt.2.2.1 (enum (perm i)).1 (enum (perm j)).1
    have hiff : ((enum (perm i)).1 = (enum (perm j)).1) ↔ i = j := by
      constructor
      · intro h; exact perm.injective (enum.injective (Subtype.ext h))
      · intro h; subst h; rfl
    simpa [v, hiff] using this

  have htrunc_eq : truncatedState TYP p e f =
      fun z => ∑ k : Fin M, (Real.sqrt (q k) : ℂ) * u k z.1 * v k z.2 := by
    ext ⟨x, y⟩
    simp only [truncatedState]
    rw [Finset.mul_sum]
    change ∑ i ∈ TYP, (((Real.sqrt p_tot)⁻¹ : ℝ) : ℂ) * ((Real.sqrt (p i) : ℂ) * e i x * f i y) = _
    rw [← Finset.sum_coe_sort TYP (fun i =>
      (((Real.sqrt p_tot)⁻¹ : ℝ) : ℂ) * ((Real.sqrt (p i) : ℂ) * e i x * f i y))]
    rw [← enum.sum_comp, ← Equiv.sum_comp perm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsqrt : (((Real.sqrt p_tot)⁻¹ : ℝ) : ℂ) * (Real.sqrt (p (enum (perm k)).1) : ℂ) =
        (Real.sqrt (q k) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      rw [Real.sqrt_div (hSchmidt.1 _), div_eq_inv_mul]
    calc (((Real.sqrt p_tot)⁻¹ : ℝ) : ℂ) *
          ((Real.sqrt (p (enum (perm k)).1) : ℂ) * u k x * v k y)
      _ = ((((Real.sqrt p_tot)⁻¹ : ℝ) : ℂ) * (Real.sqrt (p (enum (perm k)).1) : ℂ)) * u k x * v k y := by
            ring
      _ = (Real.sqrt (q k) : ℂ) * u k x * v k y := by rw [hsqrt]

  let Pa : (Fin n → a) × (Fin n → b) → ℂ := fun z =>
    ∑ k : Fin da, (Real.sqrt (1 / (da : ℝ)) : ℂ) *
      u ⟨k.val, lt_of_lt_of_le k.isLt hda_le_M⟩ z.1 *
      v ⟨k.val, lt_of_lt_of_le k.isLt hda_le_M⟩ z.2
  let Pb : (Fin n → a) × (Fin n → b) → ℂ := fun z =>
    ∑ k : Fin db, (Real.sqrt (1 / (db : ℝ)) : ℂ) * u k z.1 * v k z.2
  have hPa_rep : IsMaxEntRep da Pa := by
    refine ⟨hda_pos, fun k => u ⟨k.val, lt_of_lt_of_le k.isLt hda_le_M⟩,
      fun k => v ⟨k.val, lt_of_lt_of_le k.isLt hda_le_M⟩, fun _ => by positivity, ?_, ?_, ?_⟩
    · intro i j
      have := hu_orth ⟨i.val, lt_of_lt_of_le i.isLt hda_le_M⟩ ⟨j.val, lt_of_lt_of_le j.isLt hda_le_M⟩
      have hiff : (⟨i.val, lt_of_lt_of_le i.isLt hda_le_M⟩ : Fin M) =
          ⟨j.val, lt_of_lt_of_le j.isLt hda_le_M⟩ ↔ i = j := by
        simp [Fin.ext_iff]
      simpa [hiff] using this
    · intro i j
      have := hv_orth ⟨i.val, lt_of_lt_of_le i.isLt hda_le_M⟩ ⟨j.val, lt_of_lt_of_le j.isLt hda_le_M⟩
      have hiff : (⟨i.val, lt_of_lt_of_le i.isLt hda_le_M⟩ : Fin M) =
          ⟨j.val, lt_of_lt_of_le j.isLt hda_le_M⟩ ↔ i = j := by
        simp [Fin.ext_iff]
      simpa [hiff] using this
    · intro x y; rfl
  have hPb_rep : IsMaxEntRep db Pb :=
    ⟨hM_pos, u, v, fun _ => by positivity, hu_orth, hv_orth, fun _ _ => rfl⟩

  rcases exists_LQCC_proj_subspace hM_pos u v hu_orth hv_orth with ⟨Λ_in, hΛ_in, hΛ_in_eq⟩
  rcases exists_LQCC_embed_subspace u v hu_orth hv_orth with ⟨Λ_out, hΛ_out, hΛ_out_eq⟩

  let r : Fin M → ℝ := fun k => if k.val < da then 1 / (da : ℝ) else 0
  let ΨM : Fin M × Fin M → ℂ := fun p => if p.1 = p.2 then (Real.sqrt (q p.1) : ℂ) else 0
  let ΦM : Fin M × Fin M → ℂ := fun p => if p.1 = p.2 then (Real.sqrt (r p.1) : ℂ) else 0
  let std : Fin M → Fin M → ℂ := fun i x => if x = i then 1 else 0
  have hstd : IsOrthonormalFamily std := by
    intro i j
    simp only [std]
    have : ∀ x : Fin M, star (if x = i then (1 : ℂ) else 0) * (if x = j then 1 else 0) =
        if x = i then (if i = j then 1 else 0) else 0 := by
      intro x; by_cases hx : x = i
      · rw [hx]; by_cases hij : i = j <;> simp [hij]
      · simp [hx]
    simp_rw [this]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hΨM_unit : IsUnitVec ΨM := by
    unfold IsUnitVec
    rw [Fintype.sum_prod_type]
    have h1 : ∀ i : Fin M, ∑ j : Fin M, ‖ΨM (i, j)‖ ^ 2 = q i := by
      intro i
      have h2 : ∀ j : Fin M, ‖ΨM (i, j)‖ ^ 2 = if i = j then q i else 0 := by
        intro j; simp only [ΨM]
        by_cases hij : i = j
        · simp only [hij, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs,
            Real.sq_sqrt (hq_nn j)]
        · simp [hij]
      simp_rw [h2]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp_rw [h1]
    exact hq_sum
  have hr_nn : ∀ k : Fin M, 0 ≤ r k := fun k => by
    simp only [r]; split_ifs <;> positivity
  have hr_sum : ∑ k : Fin M, r k = 1 := by
    have hsplit : ∑ k : Fin M, r k = ∑ _k : Fin da, (1 / (da : ℝ)) := by
      have : ∑ k : Fin M, (if k.val < da then (1 / (da : ℝ)) else 0) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin M => k.val < da), (1 / (da : ℝ)) := by
        rw [Finset.sum_filter]
      rw [this, Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      have hcard : (Finset.univ.filter (fun k : Fin M => k.val < da)).card = da := by
        let f_emb : Fin da ↪ Fin M :=
          ⟨fun k => ⟨k.val, lt_of_lt_of_le k.isLt hda_le_M⟩, fun a b h => Fin.ext (by simpa using h)⟩
        have hEq : Finset.univ.filter (fun k : Fin M => k.val < da) = Finset.univ.map f_emb := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f_emb]
          constructor
          · intro hk; exact ⟨⟨k.val, hk⟩, Fin.ext rfl⟩
          · rintro ⟨j, rfl⟩; exact j.isLt
        rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      exact hcard
    rw [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hda_pos))]
  have hΦM_unit : IsUnitVec ΦM := by
    unfold IsUnitVec
    rw [Fintype.sum_prod_type]
    have h1 : ∀ i : Fin M, ∑ j : Fin M, ‖ΦM (i, j)‖ ^ 2 = r i := by
      intro i
      have h2 : ∀ j : Fin M, ‖ΦM (i, j)‖ ^ 2 = if i = j then r i else 0 := by
        intro j; simp only [ΦM]
        by_cases hij : i = j
        · simp only [hij, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs,
            Real.sq_sqrt (hr_nn j)]
        · simp [hij]
      simp_rw [h2]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp_rw [h1]
    exact hr_sum
  have hΨM_S : IsSchmidtDecomp ΨM q std std := by
    refine ⟨hq_nn, hstd, hstd, fun x y => ?_⟩
    simp only [ΨM, std, mul_ite, mul_one, mul_zero]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy]
  have hΦM_S : IsSchmidtDecomp ΦM r std std := by
    refine ⟨hr_nn, hstd, hstd, fun x y => ?_⟩
    simp only [ΦM, std, mul_ite, mul_one, mul_zero]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy]
  have hr_anti : Antitone r := by
    intro i j hij
    simp only [r]
    by_cases hj : j.val < da
    · have hi : i.val < da := lt_of_le_of_lt hij hj
      simp [hi, hj]
    · by_cases hi : i.val < da
      · simp only [hi, hj, ↓reduceIte]; positivity
      · simp [hi, hj]
  have hMaj : Majorizes (List.ofFn r) (List.ofFn q) := by
    intro k hk
    simp only [List.length_ofFn, min_self] at hk
    rw [list_ofFn_take_sum q k hk, list_ofFn_take_sum r k hk]
    by_cases hkda : k ≤ da
    · have hr_part : ∑ i : Fin k, r ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ =
          ∑ _i : Fin k, (1 / (da : ℝ)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [r, lt_of_lt_of_le i.isLt hkda]
      rw [hr_part]
      exact Finset.sum_le_sum fun i _ => hq_le_inv_da _
    · push Not at hkda
      have hr_ge_one : 1 ≤ ∑ i : Fin k, r ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ := by
        let g_emb : Fin da ↪ Fin k :=
          ⟨fun j => ⟨j.val, lt_trans j.isLt hkda⟩, fun a b h => Fin.ext (by simpa using h)⟩
        have h1 : ∑ j : Fin da, r ⟨(g_emb j).val, lt_of_lt_of_le (g_emb j).isLt hk⟩ ≤
            ∑ i : Fin k, r ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ := by
          rw [← Finset.sum_map Finset.univ g_emb (fun i : Fin k => r ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)]
          exact Finset.sum_le_univ_sum_of_nonneg fun i => hr_nn _
        have h2 : ∑ j : Fin da, r ⟨(g_emb j).val, lt_of_lt_of_le (g_emb j).isLt hk⟩ = 1 := by
          have : ∀ j : Fin da, r ⟨(g_emb j).val, lt_of_lt_of_le (g_emb j).isLt hk⟩ = 1 / (da : ℝ) := by
            intro j
            have hlt : (g_emb j).val < da := j.isLt
            simp [r, hlt]
          simp_rw [this]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hda_pos))]
        linarith
      have hq_le_one : ∑ i : Fin k, q ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ ≤ 1 := by
        let g_emb : Fin k ↪ Fin M :=
          ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hk⟩, fun a b h => Fin.ext (by simpa using h)⟩
        calc ∑ i : Fin k, q ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
          _ = ∑ i ∈ Finset.univ.map g_emb, q i := (Finset.sum_map Finset.univ g_emb q).symm
          _ ≤ ∑ i : Fin M, q i := Finset.sum_le_univ_sum_of_nonneg hq_nn
          _ = 1 := hq_sum
      linarith
  rcases (KEpf.Nielsen.solution M (Fintype.card_fin M) (Fintype.card_fin M)
      std std q r ΨM ΦM hΨM_unit hΦM_unit hΨM_S hΦM_S hq_anti hr_anti).mpr hMaj
    with ⟨Λ_mid, hΛ_mid, hΛ_mid_eq⟩

  have hPbM_rep : IsMaxEntRep M (fun p : Fin M × Fin M => if p.1 = p.2 then ((Real.sqrt (1 / (M : ℝ)) : ℝ) : ℂ) else 0) := by
    refine ⟨hM_pos, std, std, fun _ => by positivity, hstd, hstd, fun x y => ?_⟩
    simp only [std, mul_ite, mul_one, mul_zero]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy]
  let e0 : Fin M → ℂ := fun i => if i = ⟨0, hM_pos⟩ then 1 else 0
  have he0 : IsUnitVec e0 := by
    unfold IsUnitVec e0
    have : ∀ i : Fin M, ‖if i = (⟨0, hM_pos⟩ : Fin M) then (1 : ℂ) else 0‖ ^ 2 =
        if i = ⟨0, hM_pos⟩ then (1 : ℝ) else 0 := by intro i; split_ifs <;> simp
    simp_rw [this]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rcases KEpf.L15.solution M (Fintype.card_fin M) (pureState ΨM)
      (pureState_isDensityOperator hΨM_unit) e0 e0 he0 he0 _ hPbM_rep
    with ⟨_, Λ'_mid, _, hΛ'_mid, _, hΛ'_mid_eq⟩

  let Λ : Matrix ((Fin n → a) × (Fin n → b)) ((Fin n → a) × (Fin n → b)) ℂ →
      Matrix ((Fin n → a) × (Fin n → b)) ((Fin n → a) × (Fin n → b)) ℂ :=
    fun σ => Λ_out (Λ_mid (Λ_in σ))
  let Λ' : Matrix ((Fin n → a) × (Fin n → b)) ((Fin n → a) × (Fin n → b)) ℂ →
      Matrix ((Fin n → a) × (Fin n → b)) ((Fin n → a) × (Fin n → b)) ℂ :=
    fun σ => Λ_out (Λ'_mid (Λ_in σ))
  have hΛ_lqcc : IsLQCC Λ := isLQCC_comp (isLQCC_comp hΛ_in hΛ_mid) hΛ_out
  have hΛ'_lqcc : IsLQCC Λ' := isLQCC_comp (isLQCC_comp hΛ_in hΛ'_mid) hΛ_out
  have hPa_eq_out : (fun z : (Fin n → a) × (Fin n → b) =>
      ∑ k : Fin M, (Real.sqrt (r k) : ℂ) * u k z.1 * v k z.2) = Pa := by
    ext ⟨x, y⟩
    simp only [Pa, r]
    let f_emb : Fin da ↪ Fin M :=
      ⟨fun k => ⟨k.val, lt_of_lt_of_le k.isLt hda_le_M⟩, fun a b h => Fin.ext (by simpa using h)⟩
    have hsplit : ∑ k : Fin M, (Real.sqrt (if k.val < da then 1 / (da : ℝ) else 0) : ℂ) * u k x * v k y =
        ∑ k ∈ Finset.univ.filter (fun k : Fin M => k.val < da),
          (Real.sqrt (1 / (da : ℝ)) : ℂ) * u k x * v k y := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp
    rw [hsplit]
    have hEq : Finset.univ.filter (fun k : Fin M => k.val < da) = Finset.univ.map f_emb := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f_emb]
      constructor
      · intro hk; exact ⟨⟨k.val, hk⟩, Fin.ext rfl⟩
      · rintro ⟨j, rfl⟩; exact j.isLt
    rw [hEq, Finset.sum_map]
    rfl
  have hΛ_act : Λ (pureState (truncatedState TYP p e f)) = pureState Pa := by
    simp only [Λ]
    rw [htrunc_eq, hΛ_in_eq (fun k => (Real.sqrt (q k) : ℂ))]
    change Λ_out (Λ_mid (pureState ΨM)) = pureState Pa
    rw [hΛ_mid_eq]
    change Λ_out (pureState (fun p : Fin M × Fin M => if p.1 = p.2 then (Real.sqrt (r p.1) : ℂ) else 0)) = pureState Pa
    rw [hΛ_out_eq (fun k => (Real.sqrt (r k) : ℂ)), hPa_eq_out]
  have hΛ'_act : Λ' (pureState Pb) = pureState (truncatedState TYP p e f) := by
    simp only [Λ']
    rw [hΛ_in_eq (fun _ => (Real.sqrt (1 / (db : ℝ)) : ℂ))]
    change Λ_out (Λ'_mid (pureState (fun p : Fin M × Fin M => if p.1 = p.2 then ((Real.sqrt (1 / (M : ℝ)) : ℝ) : ℂ) else 0))) = _
    rw [hΛ'_mid_eq]
    change Λ_out (pureState (fun p : Fin M × Fin M => if p.1 = p.2 then (Real.sqrt (q p.1) : ℂ) else 0)) = _
    rw [hΛ_out_eq (fun k => (Real.sqrt (q k) : ℂ)), ← htrunc_eq]

  have hda_bound : |Real.logb 2 (da : ℝ) / (n : ℝ) - S| < ε + 2 / (n : ℝ) := by
    have hda_posR : (0 : ℝ) < da := Nat.cast_pos.mpr hda_pos
    have hda_le : (da : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (S - ε)) := by
      calc (da : ℝ) ≤ p_tot * (2 : ℝ) ^ ((n : ℝ) * (S - ε)) := Nat.floor_le (by linarith)
        _ ≤ 1 * (2 : ℝ) ^ ((n : ℝ) * (S - ε)) :=
            mul_le_mul_of_nonneg_right hp_tot_le_one (Real.rpow_pos_of_pos two_pos _).le
        _ = (2 : ℝ) ^ ((n : ℝ) * (S - ε)) := one_mul _
    have hlog_upper : Real.logb 2 (da : ℝ) ≤ (n : ℝ) * (S - ε) := by
      have h1 := Real.logb_le_logb_of_le one_lt_two hda_posR hda_le
      rwa [Real.logb_rpow two_pos (by norm_num)] at h1
    have hda_gt : (2 : ℝ) ^ ((n : ℝ) * (S - ε) - 2) < (da : ℝ) := by
      have hfl : p_tot * (2 : ℝ) ^ ((n : ℝ) * (S - ε)) - 1 < (da : ℝ) := Nat.sub_one_lt_floor _
      have hhalf : (p_tot * (2 : ℝ) ^ ((n : ℝ) * (S - ε))) / 2 <
          p_tot * (2 : ℝ) ^ ((n : ℝ) * (S - ε)) - 1 := by linarith
      have hpow : (2 : ℝ) ^ ((n : ℝ) * (S - ε) - 2) =
          (1 / 4 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * (S - ε)) := by
        rw [Real.rpow_sub two_pos]; norm_num; ring
      rw [hpow]
      have h1 : (1 / 4 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * (S - ε)) <
          (p_tot * (2 : ℝ) ^ ((n : ℝ) * (S - ε))) / 2 := by
        have hpos := Real.rpow_pos_of_pos two_pos ((n : ℝ) * (S - ε))
        nlinarith
      linarith
    have hlog_lower : (n : ℝ) * (S - ε) - 2 < Real.logb 2 (da : ℝ) := by
      have h1 := Real.logb_lt_logb one_lt_two (Real.rpow_pos_of_pos two_pos _) hda_gt
      rwa [Real.logb_rpow two_pos (by norm_num)] at h1
    rw [abs_lt]
    constructor
    · have := (lt_div_iff₀ hn_pos).mpr (show ((S - ε - 2 / (n : ℝ)) * (n : ℝ)) < Real.logb 2 (da : ℝ) by
        have : (S - ε - 2 / (n : ℝ)) * (n : ℝ) = (n : ℝ) * (S - ε) - 2 := by
          field_simp [ne_of_gt hn_pos]
        linarith)
      linarith
    · have hdiv : Real.logb 2 (da : ℝ) / (n : ℝ) ≤ S - ε :=
        (div_le_iff₀ hn_pos).mpr (by linarith)
      have h2n : 0 < 2 / (n : ℝ) := div_pos two_pos hn_pos
      linarith
  have hdb_bound : |Real.logb 2 (db : ℝ) / (n : ℝ) - S| < ε + 1 / (n : ℝ) := by
    have hdb_posR : (0 : ℝ) < db := Nat.cast_pos.mpr hM_pos
    have hlog_upper : Real.logb 2 (db : ℝ) ≤ (n : ℝ) * (S + ε) := by
      have h1 := Real.logb_le_logb_of_le one_lt_two hdb_posR hTYP_card
      rwa [Real.logb_rpow two_pos (by norm_num)] at h1
    have hdb_gt : (2 : ℝ) ^ ((n : ℝ) * (S - ε) - 1) < (db : ℝ) := by
      have hpow : (2 : ℝ) ^ ((n : ℝ) * (S - ε) - 1) =
          (1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * (S - ε)) := by
        rw [Real.rpow_sub two_pos]; norm_num; ring
      rw [hpow]
      have hpos := Real.rpow_pos_of_pos two_pos ((n : ℝ) * (S - ε))
      have hlt : (1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * (S - ε)) <
          p_tot * (2 : ℝ) ^ ((n : ℝ) * (S - ε)) := by nlinarith
      exact lt_of_lt_of_le hlt hM_lower
    have hlog_lower : (n : ℝ) * (S - ε) - 1 < Real.logb 2 (db : ℝ) := by
      have h1 := Real.logb_lt_logb one_lt_two (Real.rpow_pos_of_pos two_pos _) hdb_gt
      rwa [Real.logb_rpow two_pos (by norm_num)] at h1
    rw [abs_lt]
    constructor
    · have := (lt_div_iff₀ hn_pos).mpr (show ((S - ε - 1 / (n : ℝ)) * (n : ℝ)) < Real.logb 2 (db : ℝ) by
        have : (S - ε - 1 / (n : ℝ)) * (n : ℝ) = (n : ℝ) * (S - ε) - 1 := by
          field_simp [ne_of_gt hn_pos]
        linarith)
      linarith
    · have hdiv : Real.logb 2 (db : ℝ) / (n : ℝ) ≤ S + ε :=
        (div_le_iff₀ hn_pos).mpr (by linarith)
      have h1n : 0 < 1 / (n : ℝ) := div_pos one_pos hn_pos
      linarith
  exact ⟨da, db, Pa, Pb, Λ, Λ', hPa_rep, hPb_rep, hΛ_lqcc, hΛ'_lqcc,
    hΛ_act, hda_bound, hΛ'_act, hdb_bound⟩
end KEpf.Conc

/-! ### DHRUniq.lemma_10 (proof of the published theorem, reproduced) -/
namespace KEpf.L10

open Matrix Kronecker
open scoped ComplexOrder MatrixOrder
open DHRUniq
open ObliviousRSP (pureState)
open WildeQIT (IsDensityOperator)
open WildeQIT.EntManip (tensorPowVec)
private def finMulArrowEquiv (α : Type) (m n : ℕ) : (Fin (m * n) → α) ≃ (Fin n → Fin m → α) where
  toFun f i j := f (finProdFinEquiv (j, i))
  invFun g k := g (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1
  left_inv f := by
    ext k
    exact congrArg f (finProdFinEquiv.apply_symm_apply k)
  right_inv g := by ext i j; simp
private lemma posSemidef_kronecker {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {A : Matrix α α ℂ} {B : Matrix β β ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (A ⊗ₖ B).PosSemidef := by
  have hA0 : (0 : Matrix α α ℂ) ≤ A := Matrix.nonneg_iff_posSemidef.mpr hA
  have hB0 : (0 : Matrix β β ℂ) ≤ B := Matrix.nonneg_iff_posSemidef.mpr hB
  have h1 : A = (CFC.sqrt A)ᴴ * CFC.sqrt A := by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self A hA0]
  have h2 : B = (CFC.sqrt B)ᴴ * CFC.sqrt B := by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self B hB0]
  have hkr_conj : (CFC.sqrt A ⊗ₖ CFC.sqrt B)ᴴ = (CFC.sqrt A)ᴴ ⊗ₖ (CFC.sqrt B)ᴴ := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
  have hkr : A ⊗ₖ B = (CFC.sqrt A ⊗ₖ CFC.sqrt B)ᴴ * (CFC.sqrt A ⊗ₖ CFC.sqrt B) := by
    rw [hkr_conj, ← Matrix.mul_kronecker_mul, ← h1, ← h2]
  rw [hkr]
  exact Matrix.posSemidef_conjTranspose_mul_self (CFC.sqrt A ⊗ₖ CFC.sqrt B)
private lemma tensorPowMat_posSemidef {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : Matrix (a × b) (a × b) ℂ) (hρ : ρ.PosSemidef) :
    ∀ n : ℕ, (tensorPowMat ρ n).PosSemidef
  | 0 => by
    have h1 : tensorPowMat ρ 0 = (1 : Matrix ((Fin 0 → a) × (Fin 0 → b)) _ ℂ) := by
      ext z w
      have hzw : z = w := Subsingleton.elim z w
      subst hzw
      simp [tensorPowMat]
    rw [h1]
    exact Matrix.PosSemidef.one
  | n + 1 => by
    let e : (Fin (n + 1) → a) × (Fin (n + 1) → b) → (a × b) × ((Fin n → a) × (Fin n → b)) :=
      fun z => ((z.1 0, z.2 0), (Fin.tail z.1, Fin.tail z.2))
    have hsub : tensorPowMat ρ (n + 1) = (ρ ⊗ₖ tensorPowMat ρ n).submatrix e e := by
      ext z w
      simp [tensorPowMat, e, Matrix.kroneckerMap_apply, Fin.prod_univ_succ, Fin.tail]
    rw [hsub]
    exact (posSemidef_kronecker hρ (tensorPowMat_posSemidef ρ hρ n)).submatrix e
private def prodArrowEquiv (a b : Type) (n : ℕ) :
    ((Fin n → a) × (Fin n → b)) ≃ (Fin n → a × b) where
  toFun z i := (z.1 i, z.2 i)
  invFun f := (fun i => (f i).1, fun i => (f i).2)
  left_inv z := by cases z; rfl
  right_inv f := by ext i <;> rfl
private lemma tensorPowMat_trace {a b : Type} [Fintype a] [Fintype b]
    (ρ : Matrix (a × b) (a × b) ℂ) (n : ℕ) :
    (tensorPowMat ρ n).trace = ρ.trace ^ n := by
  simp only [Matrix.trace, Matrix.diag_apply, tensorPowMat, Matrix.of_apply]
  have h1 : ∑ z : (Fin n → a) × (Fin n → b), ∏ i, ρ (z.1 i, z.2 i) (z.1 i, z.2 i) =
      ∑ f : Fin n → a × b, ∏ i, ρ (f i) (f i) :=
    Fintype.sum_equiv (prodArrowEquiv a b n) _ _ (fun _ => rfl)
  rw [h1, ← Fintype.prod_sum (fun (_ : Fin n) (p : a × b) => ρ p p)]
  simp
private lemma isDensityOperator_tensorPowMat {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : Matrix (a × b) (a × b) ℂ) (n : ℕ)
    (hρ : IsDensityOperator ρ) : IsDensityOperator (tensorPowMat ρ n) :=
  ⟨tensorPowMat_posSemidef ρ hρ.1 n, by rw [tensorPowMat_trace, hρ.2, one_pow]⟩
private lemma tensorPowMat_mul_eq_submatrix {a b : Type} (ρ : Matrix (a × b) (a × b) ℂ) (m n : ℕ) :
    (tensorPowMat ρ (m * n)).submatrix
      (Prod.map (finMulArrowEquiv a m n).symm (finMulArrowEquiv b m n).symm)
      (Prod.map (finMulArrowEquiv a m n).symm (finMulArrowEquiv b m n).symm) =
    tensorPowMat (tensorPowMat ρ m) n := by
  ext z w
  simp only [Matrix.submatrix_apply, Prod.map, tensorPowMat, Matrix.of_apply,
    finMulArrowEquiv, Equiv.coe_fn_symm_mk]
  rw [← Equiv.prod_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.prod_prod_type_right]
private lemma isDensityOperator_pureState {ι : Type} [Fintype ι] [DecidableEq ι]
    (ψ : ι → ℂ) (hψ : IsUnitVec ψ) : IsDensityOperator (pureState ψ) := by
  constructor
  · let R : Matrix (Fin 1) ι ℂ := Matrix.of fun _ j => star (ψ j)
    have h : pureState ψ = Rᴴ * R := by
      ext i j
      simp [R, pureState, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [h]
    exact Matrix.posSemidef_conjTranspose_mul_self R
  · simp only [Matrix.trace, Matrix.diag_apply, pureState, Matrix.vecMulVec_apply, Pi.star_apply,
      Complex.star_def]
    have hsum : ∀ z : ι, ψ z * starRingEnd ℂ (ψ z) = ((‖ψ z‖ ^ 2 : ℝ) : ℂ) := fun z => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hsum, ← Complex.ofReal_sum]
    rw [hψ, Complex.ofReal_one]
private lemma isUnitVec_tensorPowVec {a b : Type} [Fintype a] [Fintype b]
    (ψ : a × b → ℂ) (hψ : IsUnitVec ψ) (n : ℕ) : IsUnitVec (tensorPowVec ψ n) := by
  unfold IsUnitVec tensorPowVec
  have h1 : ∀ z : (Fin n → a) × (Fin n → b),
      ‖∏ i : Fin n, ψ (z.1 i, z.2 i)‖ ^ 2 = ∏ i : Fin n, ‖ψ (z.1 i, z.2 i)‖ ^ 2 := fun z => by
    rw [norm_prod, Finset.prod_pow]
  simp_rw [h1]
  have h2 : ∑ z : (Fin n → a) × (Fin n → b), ∏ i, ‖ψ (z.1 i, z.2 i)‖ ^ 2 =
      ∑ f : Fin n → a × b, ∏ i, ‖ψ (f i)‖ ^ 2 :=
    Fintype.sum_equiv (prodArrowEquiv a b n) _ _ (fun _ => rfl)
  rw [h2, ← Fintype.prod_sum (fun (_ : Fin n) (p : a × b) => ‖ψ p‖ ^ 2)]
  simp [show ∑ x : a × b, ‖ψ x‖ ^ 2 = 1 from hψ]
private lemma pureState_tensorPowVec_mul_eq_submatrix {a b : Type} (ψ : a × b → ℂ) (m n : ℕ) :
    (pureState (tensorPowVec ψ (m * n))).submatrix
      (Prod.map (finMulArrowEquiv a m n).symm (finMulArrowEquiv b m n).symm)
      (Prod.map (finMulArrowEquiv a m n).symm (finMulArrowEquiv b m n).symm) =
    pureState (tensorPowVec (tensorPowVec ψ m) n) := by
  ext z w
  simp only [Matrix.submatrix_apply, Prod.map, pureState, Matrix.vecMulVec_apply,
    Pi.star_apply, tensorPowVec, finMulArrowEquiv, Equiv.coe_fn_symm_mk]
  congr 1
  · rw [← Equiv.prod_comp finProdFinEquiv]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.prod_prod_type_right]
  · congr 1
    rw [← Equiv.prod_comp finProdFinEquiv]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.prod_prod_type_right]
private lemma eq_of_abs_sub_le_pos {x y : ℝ} (h : ∀ ε : ℝ, 0 < ε → |x - y| ≤ ε) : x = y := by
  by_contra hne
  have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have := h (|x - y| / 2) (half_pos hpos)
  linarith
theorem solution (E : BipartiteFunctional) (hE : LocallyInvariant E) :
    (E4prime E ↔ E4 E) ∧ (P4prime E ↔ P4 E) := by
  constructor
  · constructor
    · intro hE4' a b _ _ _ _ ρ m hm hρ
      apply eq_of_abs_sub_le_pos
      intro ε hε
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
      have hρm : IsDensityOperator (tensorPowMat ρ m) := isDensityOperator_tensorPowMat ρ m hρ
      obtain ⟨N₁, hN₁_pos, hN₁⟩ := hE4' ρ (ε / 2) (half_pos hε) hρ
      obtain ⟨N₂, hN₂_pos, hN₂⟩ := hE4' (tensorPowMat ρ m) (ε / 2) (half_pos hε) hρm
      let n := max N₁ N₂
      have hn₂ : N₂ ≤ n := le_max_right N₁ N₂
      have hmn₁ : N₁ ≤ m * n := le_trans (le_max_left N₁ N₂) (Nat.le_mul_of_pos_left n hm)
      have h1 := hN₁ (m * n) hmn₁
      have h2 := hN₂ n hn₂
      have hrel : E (tensorPowMat (tensorPowMat ρ m) n) = E (tensorPowMat ρ (m * n)) := by
        rw [← tensorPowMat_mul_eq_submatrix ρ m n]
        exact hE (finMulArrowEquiv a m n) (finMulArrowEquiv b m n) (tensorPowMat ρ (m * n))
          (isDensityOperator_tensorPowMat ρ (m * n) hρ)
      rw [hrel] at h2
      have hdiv : E (tensorPowMat ρ (m * n)) / ((m * n : ℕ) : ℝ) =
          (E (tensorPowMat ρ (m * n)) / (n : ℝ)) / (m : ℝ) := by
        rw [Nat.cast_mul, div_div, mul_comm (n : ℝ) (m : ℝ)]
      rw [hdiv] at h1
      have h2m_lo : (E (tensorPowMat ρ (m * n)) / (n : ℝ)) / (m : ℝ) - ε / 2 / (m : ℝ) ≤
          E (tensorPowMat ρ m) / (m : ℝ) := by
        have := div_le_div_of_nonneg_right h2.1 hm_pos.le
        rwa [sub_div] at this
      have h2m_hi : E (tensorPowMat ρ m) / (m : ℝ) ≤
          (E (tensorPowMat ρ (m * n)) / (n : ℝ)) / (m : ℝ) + ε / 2 / (m : ℝ) := by
        have := div_le_div_of_nonneg_right h2.2 hm_pos.le
        rwa [add_div] at this
      have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hεm : ε / 2 / (m : ℝ) ≤ ε / 2 := div_le_self (half_pos hε).le hm_ge1
      rw [abs_le]
      constructor <;> linarith
    · intro hE4 a b _ _ _ _ ρ ε hε hρ
      refine ⟨1, Nat.one_pos, fun n hn => ?_⟩
      rw [hE4 ρ n hn hρ]
      constructor <;> linarith
  · constructor
    · intro hP4' a b _ _ _ _ ψ m hm hψ
      apply eq_of_abs_sub_le_pos
      intro ε hε
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
      have hψm : IsUnitVec (tensorPowVec ψ m) := isUnitVec_tensorPowVec ψ hψ m
      obtain ⟨N₁, _, hN₁⟩ := hP4' ψ (ε / 2) (half_pos hε) hψ
      obtain ⟨N₂, _, hN₂⟩ := hP4' (tensorPowVec ψ m) (ε / 2) (half_pos hε) hψm
      let n := max N₁ N₂
      have hn₂ : N₂ ≤ n := le_max_right N₁ N₂
      have hmn₁ : N₁ ≤ m * n := le_trans (le_max_left N₁ N₂) (Nat.le_mul_of_pos_left n hm)
      have h1 := hN₁ (m * n) hmn₁
      have h2 := hN₂ n hn₂
      have hrel : E (pureState (tensorPowVec (tensorPowVec ψ m) n)) =
          E (pureState (tensorPowVec ψ (m * n))) := by
        rw [← pureState_tensorPowVec_mul_eq_submatrix ψ m n]
        exact hE (finMulArrowEquiv a m n) (finMulArrowEquiv b m n)
          (pureState (tensorPowVec ψ (m * n)))
          (isDensityOperator_pureState _ (isUnitVec_tensorPowVec ψ hψ (m * n)))
      rw [hrel] at h2
      have hdiv : E (pureState (tensorPowVec ψ (m * n))) / ((m * n : ℕ) : ℝ) =
          (E (pureState (tensorPowVec ψ (m * n))) / (n : ℝ)) / (m : ℝ) := by
        rw [Nat.cast_mul, div_div, mul_comm (n : ℝ) (m : ℝ)]
      rw [hdiv] at h1
      have h2m_lo : (E (pureState (tensorPowVec ψ (m * n))) / (n : ℝ)) / (m : ℝ) - ε / 2 / (m : ℝ) ≤
          E (pureState (tensorPowVec ψ m)) / (m : ℝ) := by
        have := div_le_div_of_nonneg_right h2.1 hm_pos.le
        rwa [sub_div] at this
      have h2m_hi : E (pureState (tensorPowVec ψ m)) / (m : ℝ) ≤
          (E (pureState (tensorPowVec ψ (m * n))) / (n : ℝ)) / (m : ℝ) + ε / 2 / (m : ℝ) := by
        have := div_le_div_of_nonneg_right h2.2 hm_pos.le
        rwa [add_div] at this
      have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hεm : ε / 2 / (m : ℝ) ≤ ε / 2 := div_le_self (half_pos hε).le hm_ge1
      rw [abs_le]
      constructor <;> linarith
    · intro hP4 a b _ _ _ _ ψ ε hε hψ
      refine ⟨1, Nat.one_pos, fun n hn => ?_⟩
      rw [hP4 ψ n hn hψ]
      constructor <;> linarith
end KEpf.L10

/-! ### DHRUniq.lemma_11 (proof of the published theorem, reproduced) -/
namespace KEpf.L11

open Matrix Kronecker Filter Topology
open scoped ComplexOrder
open ObliviousRSP (pureState)
open WildeQIT (IsDensityOperator)
open DHRUniq
private lemma isUnitVec_sum_star_mul {ι : Type} [Fintype ι] {v : ι → ℂ} (hv : IsUnitVec v) :
    ∑ x, star (v x) * v x = 1 := by
  have h1 : ∀ x : ι, star (v x) * v x = ((‖v x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [h1, ← Complex.ofReal_sum]
  rw [hv, Complex.ofReal_one]
private lemma isUnitVec_prod {a b : Type} [Fintype a] [Fintype b] {u : a → ℂ} {v : b → ℂ}
    (hu : IsUnitVec u) (hv : IsUnitVec v) : IsUnitVec (fun z : a × b => u z.1 * v z.2) := by
  unfold IsUnitVec
  rw [Fintype.sum_prod_type]
  simp_rw [norm_mul, mul_pow, ← Finset.mul_sum]
  rw [hv]
  simp only [mul_one]
  exact hu
private lemma pureState_trace_of_unit {ι : Type} [Fintype ι] {v : ι → ℂ} (hv : IsUnitVec v) :
    (pureState v).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, pureState, Matrix.vecMulVec_apply, Pi.star_apply]
  have h1 : ∀ x : ι, v x * star (v x) = star (v x) * v x := fun x => mul_comm _ _
  simp_rw [h1]
  exact isUnitVec_sum_star_mul hv
private lemma pureState_isDensityOperator {ι : Type} [Fintype ι] {v : ι → ℂ} (hv : IsUnitVec v) :
    IsDensityOperator (pureState v) := by
  refine ⟨?_, pureState_trace_of_unit hv⟩
  have h : pureState v = (Matrix.of (fun (_ : Unit) (x : ι) => star (v x)))ᴴ *
      Matrix.of (fun (_ : Unit) (x : ι) => star (v x)) := by
    ext x y
    simp [pureState, Matrix.vecMulVec_apply, Matrix.mul_apply]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _
private lemma spectral_decomp_density {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityOperator ρ) :
    ∃ (lam : ι → ℝ) (ψ : ι → ι → ℂ),
      (∀ k, 0 ≤ lam k) ∧ (∑ k, lam k = 1) ∧ (∀ k, IsUnitVec (ψ k)) ∧
        ρ = ∑ k, (lam k : ℂ) • pureState (ψ k) := by
  have hH : ρ.IsHermitian := hρ.1.isHermitian
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  refine ⟨hH.eigenvalues, fun k x => U x k, ?_, ?_, ?_, ?_⟩
  · exact hρ.1.eigenvalues_nonneg
  · have htr := hH.trace_eq_sum_eigenvalues
    rw [hρ.2] at htr
    have hre := congr_arg Complex.re htr
    simp only [Complex.one_re, Complex.re_sum] at hre
    exact hre.symm
  · intro k
    have hU : Uᴴ * U = 1 := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    have hkk := congr_fun (congr_fun hU k) k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hkk
    have h1 : ∀ x : ι, star (U x k) * U x k = ((‖U x k‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [h1, ← Complex.ofReal_sum] at hkk
    exact_mod_cast hkk
  · have hspec : ρ = U * Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ)) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        RCLike.ofReal_eq_complex_ofReal, Function.comp_def] using hH.spectral_theorem
    ext x y
    conv_lhs => rw [hspec]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pureState, Matrix.vecMulVec_apply,
      Pi.star_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
private lemma exists_LQCC_const_prod_any {a b a' b' : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b']
    (φA : a' → ℂ) (φB : b' → ℂ) (hφA : IsUnitVec φA) (hφB : IsUnitVec φB) :
    ∃ Λ : Matrix (a × b) (a × b) ℂ → Matrix (a' × b') (a' × b') ℂ,
      IsLQCC Λ ∧ ∀ σ, σ.trace = 1 → Λ σ = pureState (fun z => φA z.1 * φB z.2) := by
  let KA := Fintype.card a
  let KB := Fintype.card b
  let eqA : Fin KA ≃ a := (Fintype.equivFin a).symm
  let eqB : Fin KB ≃ b := (Fintype.equivFin b).symm
  let V : Unit → Fin KA → Matrix a' a ℂ := fun _ i =>
    Matrix.of (fun x y => if y = eqA i then φA x else 0)
  let W : Unit × Fin KA → Fin KB → Matrix b' b ℂ := fun _ j =>
    Matrix.of (fun x y => if y = eqB j then φB x else 0)
  have hV : ∀ h : Unit, ∑ i : Fin KA, (V h i)ᴴ * V h i = 1 := by
    intro _
    ext y₁ y₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply, V]
    have hterm : ∀ i : Fin KA,
        ∑ x : a', star (if y₁ = eqA i then φA x else 0) * (if y₂ = eqA i then φA x else 0) =
          if y₁ = eqA i ∧ y₂ = eqA i then 1 else 0 := by
      intro i
      by_cases h1 : y₁ = eqA i <;> by_cases h2 : y₂ = eqA i
      · simp only [h1, h2, ↓reduceIte, and_self]; exact isUnitVec_sum_star_mul hφA
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    simp_rw [hterm]
    rw [eqA.sum_comp (fun z => if y₁ = z ∧ y₂ = z then (1 : ℂ) else 0)]
    by_cases h12 : y₁ = y₂
    · subst h12; simp
    · simp [h12, Ne.symm h12]
  have hW : ∀ h : Unit × Fin KA, ∑ j : Fin KB, (W h j)ᴴ * W h j = 1 := by
    intro _
    ext y₁ y₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply, W]
    have hterm : ∀ j : Fin KB,
        ∑ x : b', star (if y₁ = eqB j then φB x else 0) * (if y₂ = eqB j then φB x else 0) =
          if y₁ = eqB j ∧ y₂ = eqB j then 1 else 0 := by
      intro j
      by_cases h1 : y₁ = eqB j <;> by_cases h2 : y₂ = eqB j
      · simp only [h1, h2, ↓reduceIte, and_self]; exact isUnitVec_sum_star_mul hφB
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    simp_rw [hterm]
    rw [eqB.sum_comp (fun z => if y₁ = z ∧ y₂ = z then (1 : ℂ) else 0)]
    by_cases h12 : y₁ = y₂
    · subst h12; simp
    · simp [h12, Ne.symm h12]
  let K : (Unit × Fin KA) × Fin KB → Matrix (a' × b') (a × b) ℂ :=
    fun t => ((1 : Matrix a' a' ℂ) ⊗ₖ W t.1 t.2) *
      ((V t.1.1 t.1.2 ⊗ₖ (1 : Matrix b b ℂ)) * (1 : Matrix (a × b) (a × b) ℂ))
  have hFam : LQCCFamily a b 1 a' b' ((Unit × Fin KA) × Fin KB) K :=
    LQCCFamily.round LQCCFamily.start KA KB V W hV hW
  refine ⟨fun σ => ∑ t, K t * σ * (K t)ᴴ,
    ⟨1, (Unit × Fin KA) × Fin KB, inferInstance, K, Nat.zero_lt_one, hFam, fun _ => rfl⟩, ?_⟩
  have hK_entry : ∀ (t : (Unit × Fin KA) × Fin KB) (x : a' × b') (y : a × b),
      K t x y = if y = (eqA t.1.2, eqB t.2) then φA x.1 * φB x.2 else 0 := by
    intro t x y
    simp only [K, Matrix.mul_one, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, V, W, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']
    by_cases h1 : y.1 = eqA t.1.2 <;> by_cases h2 : y.2 = eqB t.2 <;>
      simp [Prod.ext_iff, h1, h2, mul_comm]
  intro σ hσ_tr
  ext x y
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    pureState, Matrix.vecMulVec_apply, Pi.star_apply, hK_entry]
  have hterm : ∀ t : (Unit × Fin KA) × Fin KB,
      ∑ z₂ : a × b,
        (∑ z₁ : a × b, (if z₁ = (eqA t.1.2, eqB t.2) then φA x.1 * φB x.2 else 0) * σ z₁ z₂) *
          star (if z₂ = (eqA t.1.2, eqB t.2) then φA y.1 * φB y.2 else 0) =
        σ (eqA t.1.2, eqB t.2) (eqA t.1.2, eqB t.2) *
          ((φA x.1 * φB x.2) * star (φA y.1 * φB y.2)) := by
    intro t
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hstar : ∀ z₂ : a × b,
        star (if z₂ = (eqA t.1.2, eqB t.2) then φA y.1 * φB y.2 else 0) =
          if z₂ = (eqA t.1.2, eqB t.2) then star (φA y.1 * φB y.2) else 0 := by
      intro z₂; split_ifs <;> simp
    simp_rw [hstar]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  simp_rw [hterm, ← Finset.sum_mul]
  have htr : ∑ t : (Unit × Fin KA) × Fin KB, σ (eqA t.1.2, eqB t.2) (eqA t.1.2, eqB t.2) = 1 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Fintype.sum_unique]
    have h1 : ∀ i : Fin KA,
        ∑ j : Fin KB, σ (eqA i, eqB j) (eqA i, eqB j) = ∑ y0 : b, σ (eqA i, y0) (eqA i, y0) :=
      fun i => eqB.sum_comp (fun y0 => σ (eqA i, y0) (eqA i, y0))
    simp_rw [h1]
    rw [eqA.sum_comp (fun x0 => ∑ y0 : b, σ (x0, y0) (x0, y0))]
    have hprod : ∑ x0 : a, ∑ y0 : b, σ (x0, y0) (x0, y0) = ∑ z : a × b, σ z z :=
      (Fintype.sum_prod_type (fun z : a × b => σ z z)).symm
    rw [hprod]
    simpa [Matrix.trace, Matrix.diag] using hσ_tr
  rw [htr, one_mul]
private lemma quad_form_pureState {ι : Type} [Fintype ι] (ξ w : ι → ℂ) :
    (star w ⬝ᵥ (pureState ξ *ᵥ w)).re = ‖∑ z, star (ξ z) * w z‖ ^ 2 := by
  have h : star w ⬝ᵥ (pureState ξ *ᵥ w) =
      star (∑ z, star (ξ z) * w z) * (∑ z, star (ξ z) * w z) := by
    simp only [dotProduct, Matrix.mulVec, pureState, Matrix.vecMulVec_apply, Pi.star_apply]
    conv_rhs => rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z₂ _ => ?_
    simp only [star_mul', star_star]
    ring
  rw [h, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]
private lemma pureState_prod_eq_kronecker {a b : Type} (u : a → ℂ) (v : b → ℂ) :
    pureState (fun z : a × b => u z.1 * v z.2) = pureState u ⊗ₖ pureState v := by
  ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
  simp only [pureState, Matrix.vecMulVec_apply, Matrix.kroneckerMap_apply, Pi.star_apply,
    star_mul']
  ring
private lemma pureState_prod_isSeparable {a b : Type} [Fintype a] [Fintype b]
    (u : a → ℂ) (v : b → ℂ) (hu : IsUnitVec u) (hv : IsUnitVec v) :
    IsSeparable (pureState (fun z : a × b => u z.1 * v z.2)) := by
  refine ⟨pureState_isDensityOperator (isUnitVec_prod hu hv),
    Unit, inferInstance, fun _ => 1, fun _ => pureState u, fun _ => pureState v,
    fun _ => zero_lt_one, fun _ => pureState_isDensityOperator hu,
    fun _ => pureState_isDensityOperator hv, ?_⟩
  rw [pureState_prod_eq_kronecker]
  simp [hasSum_unique]
private lemma quad_form_kronecker_density {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρA : Matrix a a ℂ} {ρB : Matrix b b ℂ}
    (hA : IsDensityOperator ρA) (hB : IsDensityOperator ρB) (w : a × b → ℂ) :
    0 ≤ (star w ⬝ᵥ ((ρA ⊗ₖ ρB) *ᵥ w)).re := by
  rcases spectral_decomp_density hA with ⟨α, u, hα_nn, _, _, hA_eq⟩
  rcases spectral_decomp_density hB with ⟨β, v, hβ_nn, _, _, hB_eq⟩
  have hkron : ρA ⊗ₖ ρB = ∑ x : a, ∑ y : b, ((α x * β y : ℝ) : ℂ) •
      pureState (fun z : a × b => u x z.1 * v y z.2) := by
    ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    rw [hA_eq, hB_eq]
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      pureState, Matrix.vecMulVec_apply, Pi.star_apply, Complex.ofReal_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [star_mul']
    ring
  rw [hkron]
  have hlin : (star w ⬝ᵥ ((∑ x : a, ∑ y : b, ((α x * β y : ℝ) : ℂ) •
      pureState (fun z : a × b => u x z.1 * v y z.2)) *ᵥ w)).re =
      ∑ x : a, ∑ y : b, (α x * β y) * ‖∑ z, star (u x z.1 * v y z.2) * w z‖ ^ 2 := by
    simp only [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, quad_form_pureState]
  rw [hlin]
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (hα_nn x) (hβ_nn y)) (sq_nonneg _)
private lemma pureState_separable_eq_prod {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ψ : a × b → ℂ} (hψ : IsUnitVec ψ)
    (hsep : IsSeparable (pureState ψ)) :
    ∃ (u : a → ℂ) (v : b → ℂ),
      IsUnitVec u ∧ IsUnitVec v ∧ pureState ψ = pureState (fun z => u z.1 * v z.2) := by
  rcases hsep with ⟨_, ι, _, r, ρA, ρB, hr_pos, hρA, hρB, hsum⟩
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : pureState ψ = 0 := by
      have hz : (fun i : ι => (r i : ℂ) • (ρA i ⊗ₖ ρB i)) = 0 := funext fun i => h.elim i
      rw [hz] at hsum
      exact hsum.unique hasSum_zero
    have htr := pureState_trace_of_unit hψ
    rw [h0, Matrix.trace_zero] at htr
    exact zero_ne_one htr
  obtain ⟨i₀⟩ := hne
  rcases spectral_decomp_density (hρA i₀) with ⟨α, u, hα_nn, hα_sum, hu_unit, hA_eq⟩
  rcases spectral_decomp_density (hρB i₀) with ⟨β, v, hβ_nn, hβ_sum, hv_unit, hB_eq⟩
  have hx₀ : ∃ x₀ : a, 0 < α x₀ := by
    by_contra hall
    push Not at hall
    have : ∑ x : a, α x ≤ 0 := Finset.sum_nonpos fun x _ => hall x
    linarith
  have hy₀ : ∃ y₀ : b, 0 < β y₀ := by
    by_contra hall
    push Not at hall
    have : ∑ y : b, β y ≤ 0 := Finset.sum_nonpos fun y _ => hall y
    linarith
  rcases hx₀ with ⟨x₀, hα0⟩
  rcases hy₀ with ⟨y₀, hβ0⟩
  let φ : a × b → ℂ := fun z => u x₀ z.1 * v y₀ z.2
  have hφ_unit : IsUnitVec φ := isUnitVec_prod (hu_unit x₀) (hv_unit y₀)
  let c : ℂ := ∑ z, star (ψ z) * φ z
  let w : a × b → ℂ := fun z => φ z - c * ψ z
  have hψw : ∑ z, star (ψ z) * w z = 0 := by
    have h1 : ∀ z, star (ψ z) * w z = star (ψ z) * φ z - c * (star (ψ z) * ψ z) := by
      intro z; simp only [w]; ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, isUnitVec_sum_star_mul hψ, mul_one, c,
      sub_self]
  let L : Matrix (a × b) (a × b) ℂ →L[ℝ] ℝ :=
    { toFun := fun M => (star w ⬝ᵥ (M *ᵥ w)).re
      map_add' := fun M N => by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun t M => by
        simp only [RingHom.id_apply, smul_eq_mul]
        have hsmul : (t • M) *ᵥ w = (t : ℂ) • (M *ᵥ w) := by
          ext z
          simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
            Complex.real_smul, Finset.mul_sum, mul_assoc]
        rw [hsmul, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
      cont := by
        apply Complex.continuous_re.comp
        simp only [dotProduct, Matrix.mulVec]
        refine continuous_finsetSum _ fun z₁ _ => continuous_const.mul ?_
        refine continuous_finsetSum _ fun z₂ _ => ?_
        have hentry : Continuous (fun M : Matrix (a × b) (a × b) ℂ => M z₁ z₂) :=
          (continuous_apply z₂).comp (continuous_apply z₁)
        exact hentry.mul continuous_const }
  have hsum_L : HasSum (fun i => L ((r i : ℂ) • (ρA i ⊗ₖ ρB i))) (L (pureState ψ)) :=
    hsum.map L L.continuous
  have hL_pure : L (pureState ψ) = 0 := by
    change (star w ⬝ᵥ (pureState ψ *ᵥ w)).re = 0
    rw [quad_form_pureState, hψw, norm_zero, zero_pow two_ne_zero]
  rw [hL_pure] at hsum_L
  have hL_term : ∀ i, L ((r i : ℂ) • (ρA i ⊗ₖ ρB i)) =
      r i * (star w ⬝ᵥ ((ρA i ⊗ₖ ρB i) *ᵥ w)).re := by
    intro i
    change L ((r i) • (ρA i ⊗ₖ ρB i)) = _
    rw [map_smul, smul_eq_mul]
    rfl
  simp_rw [hL_term] at hsum_L
  have hnn : ∀ i, 0 ≤ r i * (star w ⬝ᵥ ((ρA i ⊗ₖ ρB i) *ᵥ w)).re := fun i =>
    mul_nonneg (le_of_lt (hr_pos i)) (quad_form_kronecker_density (hρA i) (hρB i) w)
  have hle0 : r i₀ * (star w ⬝ᵥ ((ρA i₀ ⊗ₖ ρB i₀) *ᵥ w)).re ≤ 0 :=
    le_hasSum hsum_L i₀ (fun j _ => hnn j)
  have hq0 : (star w ⬝ᵥ ((ρA i₀ ⊗ₖ ρB i₀) *ᵥ w)).re = 0 := by
    have hge := quad_form_kronecker_density (hρA i₀) (hρB i₀) w
    have : r i₀ * (star w ⬝ᵥ ((ρA i₀ ⊗ₖ ρB i₀) *ᵥ w)).re = 0 :=
      le_antisymm hle0 (hnn i₀)
    exact (mul_eq_zero.mp this).resolve_left (ne_of_gt (hr_pos i₀))
  have hkron_eq : (star w ⬝ᵥ ((ρA i₀ ⊗ₖ ρB i₀) *ᵥ w)).re =
      ∑ x : a, ∑ y : b, (α x * β y) * ‖∑ z, star (u x z.1 * v y z.2) * w z‖ ^ 2 := by
    have hkron : ρA i₀ ⊗ₖ ρB i₀ = ∑ x : a, ∑ y : b, ((α x * β y : ℝ) : ℂ) •
        pureState (fun z : a × b => u x z.1 * v y z.2) := by
      ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
      rw [hA_eq, hB_eq]
      simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        pureState, Matrix.vecMulVec_apply, Pi.star_apply, Complex.ofReal_mul]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [star_mul']
      ring
    rw [hkron]
    simp only [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, quad_form_pureState]
  rw [hkron_eq] at hq0
  have hterm_le : (α x₀ * β y₀) * ‖∑ z, star (φ z) * w z‖ ^ 2 ≤ 0 := by
    have h1 : (α x₀ * β y₀) * ‖∑ z, star (φ z) * w z‖ ^ 2 ≤
        ∑ y : b, (α x₀ * β y) * ‖∑ z, star (u x₀ z.1 * v y z.2) * w z‖ ^ 2 :=
      Finset.single_le_sum
        (f := fun y : b => (α x₀ * β y) * ‖∑ z, star (u x₀ z.1 * v y z.2) * w z‖ ^ 2)
        (fun y _ => mul_nonneg (mul_nonneg (hα_nn x₀) (hβ_nn y)) (sq_nonneg _))
        (Finset.mem_univ y₀)
    have h2 : ∑ y : b, (α x₀ * β y) * ‖∑ z, star (u x₀ z.1 * v y z.2) * w z‖ ^ 2 ≤
        ∑ x : a, ∑ y : b, (α x * β y) * ‖∑ z, star (u x z.1 * v y z.2) * w z‖ ^ 2 :=
      Finset.single_le_sum
        (f := fun x : a => ∑ y : b, (α x * β y) * ‖∑ z, star (u x z.1 * v y z.2) * w z‖ ^ 2)
        (fun x _ => Finset.sum_nonneg fun y _ =>
          mul_nonneg (mul_nonneg (hα_nn x) (hβ_nn y)) (sq_nonneg _))
        (Finset.mem_univ x₀)
    linarith
  have hφw : ∑ z, star (φ z) * w z = 0 := by
    have hsq0 : ‖∑ z, star (φ z) * w z‖ ^ 2 = 0 := by
      have hpos : 0 < α x₀ * β y₀ := mul_pos hα0 hβ0
      nlinarith [sq_nonneg ‖∑ z, star (φ z) * w z‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hww : ∑ z, ‖w z‖ ^ 2 = 0 := by
    have hsum_w : ∑ z, star (w z) * w z = 0 := by
      have h1 : ∀ z, star (w z) * w z = star (φ z) * w z - star c * (star (ψ z) * w z) := by
        intro z; simp only [w, star_sub, star_mul']; ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hφw, hψw, mul_zero, sub_zero]
    have h2 : ∀ z, star (w z) * w z = ((‖w z‖ ^ 2 : ℝ) : ℂ) := by
      intro z; rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [h2, ← Complex.ofReal_sum] at hsum_w
    exact_mod_cast hsum_w
  have hw0 : ∀ z, w z = 0 := fun z => by
    have hle : ‖w z‖ ^ 2 ≤ 0 := by
      calc ‖w z‖ ^ 2 ≤ ∑ z', ‖w z'‖ ^ 2 :=
            Finset.single_le_sum (f := fun z' => ‖w z'‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ z)
        _ = 0 := hww
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
  have hφ_eq : ∀ z, φ z = c * ψ z := fun z => sub_eq_zero.mp (hw0 z)
  have hc_norm : c * star c = 1 := by
    have h1 : ∑ z, star (φ z) * φ z = (c * star c) * ∑ z, star (ψ z) * ψ z := by
      simp_rw [hφ_eq, star_mul']
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => by ring
    rw [isUnitVec_sum_star_mul hφ_unit, isUnitVec_sum_star_mul hψ, mul_one] at h1
    exact h1.symm
  refine ⟨u x₀, v y₀, hu_unit x₀, hv_unit y₀, ?_⟩
  ext z₁ z₂
  simp only [pureState, Matrix.vecMulVec_apply, Pi.star_apply]
  change ψ z₁ * star (ψ z₂) = φ z₁ * star (φ z₂)
  rw [hφ_eq z₁, hφ_eq z₂, star_mul']
  calc ψ z₁ * star (ψ z₂)
    _ = 1 * (ψ z₁ * star (ψ z₂)) := (one_mul _).symm
    _ = (c * star c) * (ψ z₁ * star (ψ z₂)) := by rw [hc_norm]
    _ = c * ψ z₁ * (star c * star (ψ z₂)) := by ring
private lemma proof_P0 (E : BipartiteFunctional) (h2 : P2 E) (h4 : P4 E) : P0 E := by
  intro a b _ _ _ _ ψ hψ hsep
  rcases pureState_separable_eq_prod hψ hsep with ⟨u, v, hu, hv, hψ_eq⟩
  let u2 : (Fin 2 → a) → ℂ := fun x => u (x 0) * u (x 1)
  let v2 : (Fin 2 → b) → ℂ := fun y => v (y 0) * v (y 1)
  have hu2 : IsUnitVec u2 := by
    unfold IsUnitVec u2
    let heqv : (Fin 2 → a) ≃ a × a :=
      { toFun := fun f => (f 0, f 1)
        invFun := fun p i => if i = 0 then p.1 else p.2
        left_inv := fun f => by ext i; fin_cases i <;> simp
        right_inv := fun p => by simp }
    rw [← heqv.symm.sum_comp]
    have hsimp : ∀ p : a × a, ‖u (heqv.symm p 0) * u (heqv.symm p 1)‖ ^ 2 =
        ‖u p.1‖ ^ 2 * ‖u p.2‖ ^ 2 := fun p => by
      simp [heqv, mul_pow]
    rw [Fintype.sum_prod_type]
    simp_rw [hsimp, ← Finset.mul_sum]
    rw [hu]; simp only [mul_one]; exact hu
  have hv2 : IsUnitVec v2 := by
    unfold IsUnitVec v2
    let heqv : (Fin 2 → b) ≃ b × b :=
      { toFun := fun f => (f 0, f 1)
        invFun := fun p i => if i = 0 then p.1 else p.2
        left_inv := fun f => by ext i; fin_cases i <;> simp
        right_inv := fun p => by simp }
    rw [← heqv.symm.sum_comp]
    have hsimp : ∀ p : b × b, ‖v (heqv.symm p 0) * v (heqv.symm p 1)‖ ^ 2 =
        ‖v p.1‖ ^ 2 * ‖v p.2‖ ^ 2 := fun p => by
      simp [heqv, mul_pow]
    rw [Fintype.sum_prod_type]
    simp_rw [hsimp, ← Finset.mul_sum]
    rw [hv]; simp only [mul_one]; exact hv
  have hpeq : pureState (WildeQIT.EntManip.tensorPowVec ψ 2) =
      pureState (fun z : (Fin 2 → a) × (Fin 2 → b) => u2 z.1 * v2 z.2) := by
    ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    simp only [pureState, Matrix.vecMulVec_apply, Pi.star_apply,
      WildeQIT.EntManip.tensorPowVec, Fin.prod_univ_two, u2, v2, star_mul']
    have h0 := congr_fun (congr_fun hψ_eq (x₁ 0, y₁ 0)) (x₂ 0, y₂ 0)
    have h1 := congr_fun (congr_fun hψ_eq (x₁ 1, y₁ 1)) (x₂ 1, y₂ 1)
    simp only [pureState, Matrix.vecMulVec_apply, Pi.star_apply, star_mul'] at h0 h1
    calc ψ (x₁ 0, y₁ 0) * ψ (x₁ 1, y₁ 1) * (star (ψ (x₂ 0, y₂ 0)) * star (ψ (x₂ 1, y₂ 1)))
      _ = (ψ (x₁ 0, y₁ 0) * star (ψ (x₂ 0, y₂ 0))) *
            (ψ (x₁ 1, y₁ 1) * star (ψ (x₂ 1, y₂ 1))) := by ring
      _ = (u (x₁ 0) * v (y₁ 0) * (star (u (x₂ 0)) * star (v (y₂ 0)))) *
            (u (x₁ 1) * v (y₁ 1) * (star (u (x₂ 1)) * star (v (y₂ 1)))) := by rw [h0, h1]
      _ = u (x₁ 0) * u (x₁ 1) * (v (y₁ 0) * v (y₁ 1)) *
            (star (u (x₂ 0)) * star (u (x₂ 1)) * (star (v (y₂ 0)) * star (v (y₂ 1)))) := by ring
  have hpow_unit : IsUnitVec (WildeQIT.EntManip.tensorPowVec ψ 2) := by
    have htr : (pureState (WildeQIT.EntManip.tensorPowVec ψ 2)).trace = 1 := by
      rw [hpeq]
      exact pureState_trace_of_unit (isUnitVec_prod hu2 hv2)
    unfold IsUnitVec
    simp only [Matrix.trace, Matrix.diag, pureState, Matrix.vecMulVec_apply, Pi.star_apply] at htr
    have h1 : ∀ z : (Fin 2 → a) × (Fin 2 → b),
        WildeQIT.EntManip.tensorPowVec ψ 2 z * star (WildeQIT.EntManip.tensorPowVec ψ 2 z) =
          ((‖WildeQIT.EntManip.tensorPowVec ψ 2 z‖ ^ 2 : ℝ) : ℂ) := by
      intro z
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [h1, ← Complex.ofReal_sum] at htr
    exact_mod_cast htr
  rcases exists_LQCC_const_prod_any (a := a) (b := b) u2 v2 hu2 hv2 with ⟨Λ₁, hΛ₁, hΛ₁_eq⟩
  rcases exists_LQCC_const_prod_any (a := Fin 2 → a) (b := Fin 2 → b) u v hu hv with
    ⟨Λ₂, hΛ₂, hΛ₂_eq⟩
  have hle1 : E (pureState (WildeQIT.EntManip.tensorPowVec ψ 2)) ≤ E (pureState ψ) :=
    h2 Λ₁ ψ (WildeQIT.EntManip.tensorPowVec ψ 2) hΛ₁ hψ hpow_unit
      ((hΛ₁_eq (pureState ψ) (pureState_trace_of_unit hψ)).trans hpeq.symm)
  have hle2 : E (pureState ψ) ≤ E (pureState (WildeQIT.EntManip.tensorPowVec ψ 2)) :=
    h2 Λ₂ (WildeQIT.EntManip.tensorPowVec ψ 2) ψ hΛ₂ hpow_unit hψ
      ((hΛ₂_eq (pureState (WildeQIT.EntManip.tensorPowVec ψ 2))
        (pureState_trace_of_unit hpow_unit)).trans hψ_eq.symm)
  have heq : E (pureState (WildeQIT.EntManip.tensorPowVec ψ 2)) = E (pureState ψ) :=
    le_antisymm hle1 hle2
  have hadd := h4 ψ 2 (by norm_num) hψ
  rw [heq] at hadd
  norm_num at hadd
  linarith
private lemma psiPlus_isMaxEntRep {d : ℕ} (hd : 0 < d) : IsMaxEntRep d (psiPlus d) := by
  refine ⟨hd, fun i x => if x = i then 1 else 0, fun i y => if y = i then 1 else 0,
    fun _ => by positivity, ?_, ?_, ?_⟩
  · intro i j
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro i j
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro x y
    simp only [psiPlus, mul_ite, mul_one, mul_zero, one_div, Real.sqrt_inv]
    by_cases h : x = y
    · subst h; simp
    · simp [h]
private lemma isMaxEntRep_isUnitVec {a b : Type} [Fintype a] [Fintype b] {d : ℕ} {ψ : a × b → ℂ}
    (hψ : IsMaxEntRep d ψ) : IsUnitVec ψ := by
  rcases hψ with ⟨hd, e, f, _, he, hf, hψ_eq⟩
  have hsum : ∑ z : a × b, star (ψ z) * ψ z = 1 := by
    rw [Fintype.sum_prod_type]
    have hterm : ∀ x y, star (ψ (x, y)) * ψ (x, y) =
        ∑ i : Fin d, ∑ j : Fin d, ((1 / (d : ℝ) : ℝ) : ℂ) *
          (star (e i x) * e j x) * (star (f i y) * f j y) := by
      intro x y
      rw [hψ_eq x y, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsq : star ((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ) *
          ((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ) = ((1 / (d : ℝ) : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (by positivity)]
      simp only [star_mul']
      calc star (Real.sqrt (1 / (d : ℝ)) : ℂ) * star (e i x) * star (f i y) *
            ((Real.sqrt (1 / (d : ℝ)) : ℂ) * e j x * f j y)
        _ = (star (Real.sqrt (1 / (d : ℝ)) : ℂ) * (Real.sqrt (1 / (d : ℝ)) : ℂ)) *
              (star (e i x) * e j x) * (star (f i y) * f j y) := by ring
        _ = ((1 / (d : ℝ) : ℝ) : ℂ) * (star (e i x) * e j x) * (star (f i y) * f j y) := by
              rw [hsq]
    simp_rw [hterm]
    trans ∑ i : Fin d, ∑ j : Fin d, ((1 / (d : ℝ) : ℝ) : ℂ) *
        (∑ x : a, star (e i x) * e j x) * (∑ y : b, star (f i y) * f j y)
    · trans ∑ x : a, ∑ i : Fin d, ∑ j : Fin d, ∑ y : b,
          ((1 / (d : ℝ) : ℝ) : ℂ) * (star (e i x) * e j x) * (star (f i y) * f j y)
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    · simp_rw [he _ _, hf _ _]
      have hdiag : ∀ i : Fin d,
          ∑ j : Fin d, ((1 / (d : ℝ) : ℝ) : ℂ) * (if i = j then (1 : ℂ) else 0) *
              (if i = j then (1 : ℂ) else 0) = ((1 / (d : ℝ) : ℝ) : ℂ) := by
        intro i
        have hterm2 : ∀ j : Fin d,
            ((1 / (d : ℝ) : ℝ) : ℂ) * (if i = j then (1 : ℂ) else 0) *
              (if i = j then (1 : ℂ) else 0) =
              if j = i then ((1 / (d : ℝ) : ℝ) : ℂ) else 0 := by
          intro j; by_cases h : j = i
          · subst h; simp
          · simp [h, Ne.symm h]
        simp_rw [hterm2]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
      field_simp [hd0]
  unfold IsUnitVec
  have h1 : ∀ z : a × b, star (ψ z) * ψ z = ((‖ψ z‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [h1, ← Complex.ofReal_sum] at hsum
  exact_mod_cast hsum
private lemma maxEnt_eq_psiPlus (E : BipartiteFunctional) (h2 : P2 E)
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {d : ℕ} {ψ : a × b → ℂ} (hψ : IsMaxEntRep d ψ) :
    E (pureState ψ) = E (pureState (psiPlus d)) := by
  have hψ_unit : IsUnitVec ψ := isMaxEntRep_isUnitVec hψ
  rcases hψ with ⟨hd, e, f, _, he, hf, hψ_eq⟩
  have hpd_unit : IsUnitVec (psiPlus d) := isMaxEntRep_isUnitVec (psiPlus_isMaxEntRep hd)

  let V₁ : Unit → Fin 1 → Matrix a (Fin d) ℂ := fun _ _ => Matrix.of (fun x i => e i x)
  let W₁ : Unit × Fin 1 → Fin 1 → Matrix b (Fin d) ℂ := fun _ _ => Matrix.of (fun y j => f j y)
  have hV₁ : ∀ h : Unit, ∑ i : Fin 1, (V₁ h i)ᴴ * V₁ h i = 1 := by
    intro _
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, V₁]
    ext i j
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using he i j
  have hW₁ : ∀ h : Unit × Fin 1, ∑ j : Fin 1, (W₁ h j)ᴴ * W₁ h j = 1 := by
    intro _
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, W₁]
    ext i j
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hf i j
  let K₁ : (Unit × Fin 1) × Fin 1 → Matrix (a × b) (Fin d × Fin d) ℂ :=
    fun t => ((1 : Matrix a a ℂ) ⊗ₖ W₁ t.1 t.2) *
      ((V₁ t.1.1 t.1.2 ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ))
  have hFam₁ : LQCCFamily (Fin d) (Fin d) 1 a b ((Unit × Fin 1) × Fin 1) K₁ :=
    LQCCFamily.round LQCCFamily.start 1 1 V₁ W₁ hV₁ hW₁
  have hK₁_vec : K₁ (((), 0), 0) *ᵥ psiPlus d = ψ := by
    ext ⟨x, y⟩
    have hK₁_e : ∀ p : Fin d × Fin d, K₁ (((), 0), 0) (x, y) p = e p.1 x * f p.2 y := by
      intro p
      simp only [K₁, Matrix.mul_one, Matrix.mul_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, V₁, W₁, Matrix.of_apply]
      rw [Fintype.sum_prod_type]
      simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']
      ring
    simp only [Matrix.mulVec, dotProduct, hK₁_e]
    rw [Fintype.sum_prod_type, hψ_eq x y]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [psiPlus, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      one_div, Real.sqrt_inv]
    ring
  have hle1 : E (pureState ψ) ≤ E (pureState (psiPlus d)) := by
    refine h2 (fun σ => ∑ t, K₁ t * σ * (K₁ t)ᴴ) (psiPlus d) ψ
      ⟨1, (Unit × Fin 1) × Fin 1, inferInstance, K₁, Nat.zero_lt_one, hFam₁, fun _ => rfl⟩
      hpd_unit hψ_unit ?_
    simp only [Fintype.sum_prod_type, Fintype.sum_unique, Fin.default_eq_zero]
    ext z₁ z₂
    have hmul : (K₁ (((), 0), 0) * pureState (psiPlus d) * (K₁ (((), 0), 0))ᴴ) z₁ z₂ =
        (K₁ (((), 0), 0) *ᵥ psiPlus d) z₁ * star ((K₁ (((), 0), 0) *ᵥ psiPlus d) z₂) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pureState, Matrix.vecMulVec_apply,
        Pi.star_apply, Matrix.mulVec, dotProduct]
      calc ∑ j, (∑ j₁, K₁ (((), 0), 0) z₁ j₁ * (psiPlus d j₁ * star (psiPlus d j))) *
              star (K₁ (((), 0), 0) z₂ j)
        _ = ∑ j, ∑ j₁, (K₁ (((), 0), 0) z₁ j₁ * psiPlus d j₁) *
              star (K₁ (((), 0), 0) z₂ j * psiPlus d j) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j₁ _ => by simp only [star_mul']; ring
        _ = ∑ j₁, ∑ j, (K₁ (((), 0), 0) z₁ j₁ * psiPlus d j₁) *
              star (K₁ (((), 0), 0) z₂ j * psiPlus d j) := Finset.sum_comm
        _ = (∑ j₁, K₁ (((), 0), 0) z₁ j₁ * psiPlus d j₁) *
              star (∑ j, K₁ (((), 0), 0) z₂ j * psiPlus d j) := by
              rw [star_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j₁ _ => (Finset.mul_sum _ _ _).symm
    rw [hmul, hK₁_vec]
    rfl

  let Pe : Matrix a a ℂ := Matrix.of (fun x₁ x₂ => ∑ i : Fin d, e i x₁ * star (e i x₂))
  let Qe : Matrix a a ℂ := 1 - Pe
  let Pf : Matrix b b ℂ := Matrix.of (fun y₁ y₂ => ∑ i : Fin d, f i y₁ * star (f i y₂))
  let Qf : Matrix b b ℂ := 1 - Pf
  have hPe_herm : Peᴴ = Pe := by
    ext x₁ x₂; simp [Pe, Matrix.conjTranspose_apply, star_sum, star_mul', mul_comm]
  have hPe_idem : Pe * Pe = Pe := by
    ext x₁ x₂
    simp only [Matrix.mul_apply, Pe, Matrix.of_apply]
    have h1 : ∀ x : a, (∑ i : Fin d, e i x₁ * star (e i x)) * (∑ j : Fin d, e j x * star (e j x₂)) =
        ∑ i : Fin d, ∑ j : Fin d, e i x₁ * star (e j x₂) * (star (e i x) * e j x) := by
      intro x
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    have h2 : ∀ j : Fin d, ∑ x : a, e i x₁ * star (e j x₂) * (star (e i x) * e j x) =
        e i x₁ * star (e j x₂) * (if i = j then 1 else 0) := by
      intro j; rw [← Finset.mul_sum, he i j]
    simp_rw [h2]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hQe_sq : Qeᴴ * Qe = Qe := by
    have hQh : Qeᴴ = Qe := by simp [Qe, hPe_herm]
    rw [hQh]
    simp only [Qe, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hPe_idem, sub_self, sub_zero]
  have hQe_ann : ∀ (x₀ : a) (j : Fin d), ∑ x : a, Qe x₀ x * e j x = 0 := by
    intro x₀ j
    simp only [Qe, Matrix.sub_apply, Matrix.one_apply, Pe, Matrix.of_apply, sub_mul,
      Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    have h1 : ∀ x : a, (∑ i : Fin d, e i x₀ * star (e i x)) * e j x =
        ∑ i : Fin d, e i x₀ * (star (e i x) * e j x) := by
      intro x; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ i : Fin d, ∑ x : a, e i x₀ * (star (e i x) * e j x) =
        e i x₀ * (if i = j then 1 else 0) := by
      intro i; rw [← Finset.mul_sum, he i j]
    simp_rw [h2]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      sub_self]
  have hPf_herm : Pfᴴ = Pf := by
    ext y₁ y₂; simp [Pf, Matrix.conjTranspose_apply, star_sum, star_mul', mul_comm]
  have hPf_idem : Pf * Pf = Pf := by
    ext y₁ y₂
    simp only [Matrix.mul_apply, Pf, Matrix.of_apply]
    have h1 : ∀ y : b, (∑ i : Fin d, f i y₁ * star (f i y)) * (∑ j : Fin d, f j y * star (f j y₂)) =
        ∑ i : Fin d, ∑ j : Fin d, f i y₁ * star (f j y₂) * (star (f i y) * f j y) := by
      intro y
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    have h2 : ∀ j : Fin d, ∑ y : b, f i y₁ * star (f j y₂) * (star (f i y) * f j y) =
        f i y₁ * star (f j y₂) * (if i = j then 1 else 0) := by
      intro j; rw [← Finset.mul_sum, hf i j]
    simp_rw [h2]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hQf_sq : Qfᴴ * Qf = Qf := by
    have hQh : Qfᴴ = Qf := by simp [Qf, hPf_herm]
    rw [hQh]
    simp only [Qf, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hPf_idem, sub_self, sub_zero]
  have hQf_ann : ∀ (y₀ : b) (j : Fin d), ∑ y : b, Qf y₀ y * f j y = 0 := by
    intro y₀ j
    simp only [Qf, Matrix.sub_apply, Matrix.one_apply, Pf, Matrix.of_apply, sub_mul,
      Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    have h1 : ∀ y : b, (∑ i : Fin d, f i y₀ * star (f i y)) * f j y =
        ∑ i : Fin d, f i y₀ * (star (f i y) * f j y) := by
      intro y; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ i : Fin d, ∑ y : b, f i y₀ * (star (f i y) * f j y) =
        f i y₀ * (if i = j then 1 else 0) := by
      intro i; rw [← Finset.mul_sum, hf i j]
    simp_rw [h2]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      sub_self]
  let i0 : Fin d := ⟨0, hd⟩
  let KA := Fintype.card (Option a)
  let KB := Fintype.card (Option b)
  let eqA : Fin KA ≃ Option a := (Fintype.equivFin (Option a)).symm
  let eqB : Fin KB ≃ Option b := (Fintype.equivFin (Option b)).symm
  let Vopt : Option a → Matrix (Fin d) a ℂ
    | none => Matrix.of (fun i x => star (e i x))
    | some x₀ => Matrix.of (fun i x => if i = i0 then Qe x₀ x else 0)
  let Wopt : Option b → Matrix (Fin d) b ℂ
    | none => Matrix.of (fun j y => star (f j y))
    | some y₀ => Matrix.of (fun j y => if j = i0 then Qf y₀ y else 0)
  let V₂ : Unit → Fin KA → Matrix (Fin d) a ℂ := fun _ k => Vopt (eqA k)
  let W₂ : Unit × Fin KA → Fin KB → Matrix (Fin d) b ℂ := fun _ l => Wopt (eqB l)
  have hV₂ : ∀ h : Unit, ∑ k : Fin KA, (V₂ h k)ᴴ * V₂ h k = 1 := by
    intro _
    simp only [V₂]
    rw [eqA.sum_comp (fun o => (Vopt o)ᴴ * Vopt o), Fintype.sum_option]
    ext x₁ x₂
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Vopt, Matrix.of_apply, star_star]
    have hcomp : ∑ x₀ : a, ∑ i : Fin d,
        star (if i = i0 then Qe x₀ x₁ else 0) * (if i = i0 then Qe x₀ x₂ else 0) =
        (Qeᴴ * Qe) x₁ x₂ := by
      have hterm : ∀ x₀ : a, ∑ i : Fin d,
          star (if i = i0 then Qe x₀ x₁ else 0) * (if i = i0 then Qe x₀ x₂ else 0) =
          star (Qe x₀ x₁) * Qe x₀ x₂ := by
        intro x₀
        have : ∀ i : Fin d,
            star (if i = i0 then Qe x₀ x₁ else 0) * (if i = i0 then Qe x₀ x₂ else 0) =
              if i = i0 then star (Qe x₀ x₁) * Qe x₀ x₂ else 0 := by
          intro i; split_ifs <;> simp
        simp_rw [this]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp_rw [hterm]
      rfl
    rw [hcomp, hQe_sq]
    change Pe x₁ x₂ + (1 - Pe) x₁ x₂ = (1 : Matrix a a ℂ) x₁ x₂
    simp
  have hW₂ : ∀ h : Unit × Fin KA, ∑ l : Fin KB, (W₂ h l)ᴴ * W₂ h l = 1 := by
    intro _
    simp only [W₂]
    rw [eqB.sum_comp (fun o => (Wopt o)ᴴ * Wopt o), Fintype.sum_option]
    ext y₁ y₂
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Wopt, Matrix.of_apply, star_star]
    have hcomp : ∑ y₀ : b, ∑ j : Fin d,
        star (if j = i0 then Qf y₀ y₁ else 0) * (if j = i0 then Qf y₀ y₂ else 0) =
        (Qfᴴ * Qf) y₁ y₂ := by
      have hterm : ∀ y₀ : b, ∑ j : Fin d,
          star (if j = i0 then Qf y₀ y₁ else 0) * (if j = i0 then Qf y₀ y₂ else 0) =
          star (Qf y₀ y₁) * Qf y₀ y₂ := by
        intro y₀
        have : ∀ j : Fin d,
            star (if j = i0 then Qf y₀ y₁ else 0) * (if j = i0 then Qf y₀ y₂ else 0) =
              if j = i0 then star (Qf y₀ y₁) * Qf y₀ y₂ else 0 := by
          intro j; split_ifs <;> simp
        simp_rw [this]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp_rw [hterm]
      rfl
    rw [hcomp, hQf_sq]
    change Pf y₁ y₂ + (1 - Pf) y₁ y₂ = (1 : Matrix b b ℂ) y₁ y₂
    simp
  let K₂ : (Unit × Fin KA) × Fin KB → Matrix (Fin d × Fin d) (a × b) ℂ :=
    fun t => ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ W₂ t.1 t.2) *
      ((V₂ t.1.1 t.1.2 ⊗ₖ (1 : Matrix b b ℂ)) * (1 : Matrix (a × b) (a × b) ℂ))
  have hFam₂ : LQCCFamily a b 1 (Fin d) (Fin d) ((Unit × Fin KA) × Fin KB) K₂ :=
    LQCCFamily.round LQCCFamily.start KA KB V₂ W₂ hV₂ hW₂
  have hK₂_vec : ∀ (k : Fin KA) (l : Fin KB),
      K₂ (((), k), l) *ᵥ ψ =
        if eqA k = none ∧ eqB l = none then psiPlus d else 0 := by
    intro k l
    have hK₂_e : ∀ (p : Fin d × Fin d) (z : a × b),
        K₂ (((), k), l) p z = Vopt (eqA k) p.1 z.1 * Wopt (eqB l) p.2 z.2 := by
      intro p z
      simp only [K₂, Matrix.mul_one, Matrix.mul_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, V₂, W₂]
      rw [Fintype.sum_prod_type]
      simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']
      ring
    ext ⟨i, j⟩
    simp only [Matrix.mulVec, dotProduct, hK₂_e]
    rw [Fintype.sum_prod_type]
    have hfact : ∑ x : a, ∑ y : b, Vopt (eqA k) i x * Wopt (eqB l) j y * ψ (x, y) =
        ∑ m : Fin d, ((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ) *
          (∑ x : a, Vopt (eqA k) i x * e m x) * (∑ y : b, Wopt (eqB l) j y * f m y) := by
      have h1 : ∀ x y, Vopt (eqA k) i x * Wopt (eqB l) j y * ψ (x, y) =
          ∑ m : Fin d, ((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ) *
            (Vopt (eqA k) i x * e m x) * (Wopt (eqB l) j y * f m y) := by
        intro x y; rw [hψ_eq x y, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
      simp_rw [h1]
      trans ∑ x : a, ∑ m : Fin d, ∑ y : b,
          ((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ) * (Vopt (eqA k) i x * e m x) *
            (Wopt (eqB l) j y * f m y)
      · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hfact]
    cases hA : eqA k with
    | some x₀ =>
      simp only [reduceCtorEq, false_and, ↓reduceIte, Pi.zero_apply]
      refine Finset.sum_eq_zero fun m _ => ?_
      have h0 : ∑ x : a, Vopt (some x₀) i x * e m x = 0 := by
        simp only [Vopt, Matrix.of_apply]
        by_cases hi : i = i0
        · simp [hi, hQe_ann x₀ m]
        · simp [hi]
      rw [h0, mul_zero, zero_mul]
    | none =>
      cases hB : eqB l with
      | some y₀ =>
        simp only [reduceCtorEq, and_false, ↓reduceIte, Pi.zero_apply]
        refine Finset.sum_eq_zero fun m _ => ?_
        have h0 : ∑ y : b, Wopt (some y₀) j y * f m y = 0 := by
          simp only [Wopt, Matrix.of_apply]
          by_cases hj : j = i0
          · simp [hj, hQf_ann y₀ m]
          · simp [hj]
        rw [h0, mul_zero]
      | none =>
        simp only [and_self, ↓reduceIte]
        have hA' : ∀ m : Fin d, ∑ x : a, Vopt none i x * e m x = if i = m then 1 else 0 :=
          fun m => by simpa [Vopt] using he i m
        have hB' : ∀ m : Fin d, ∑ y : b, Wopt none j y * f m y = if j = m then 1 else 0 :=
          fun m => by simpa [Wopt] using hf j m
        simp_rw [hA', hB']
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte, psiPlus, one_div, Real.sqrt_inv]
  have hle2 : E (pureState (psiPlus d)) ≤ E (pureState ψ) := by
    refine h2 (fun σ => ∑ t, K₂ t * σ * (K₂ t)ᴴ) ψ (psiPlus d)
      ⟨1, (Unit × Fin KA) × Fin KB, inferInstance, K₂, Nat.zero_lt_one, hFam₂, fun _ => rfl⟩
      hψ_unit hpd_unit ?_
    have hK₂_pure : ∀ (k : Fin KA) (l : Fin KB),
        K₂ (((), k), l) * pureState ψ * (K₂ (((), k), l))ᴴ =
          if eqA k = none ∧ eqB l = none then pureState (psiPlus d) else 0 := by
      intro k l
      ext p₁ p₂
      have hmul : (K₂ (((), k), l) * pureState ψ * (K₂ (((), k), l))ᴴ) p₁ p₂ =
          (K₂ (((), k), l) *ᵥ ψ) p₁ * star ((K₂ (((), k), l) *ᵥ ψ) p₂) := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pureState, Matrix.vecMulVec_apply,
          Pi.star_apply, Matrix.mulVec, dotProduct]
        calc ∑ j, (∑ j₁, K₂ (((), k), l) p₁ j₁ * (ψ j₁ * star (ψ j))) *
                star (K₂ (((), k), l) p₂ j)
          _ = ∑ j, ∑ j₁, (K₂ (((), k), l) p₁ j₁ * ψ j₁) *
                star (K₂ (((), k), l) p₂ j * ψ j) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun j₁ _ => by simp only [star_mul']; ring
          _ = ∑ j₁, ∑ j, (K₂ (((), k), l) p₁ j₁ * ψ j₁) *
                star (K₂ (((), k), l) p₂ j * ψ j) := Finset.sum_comm
          _ = (∑ j₁, K₂ (((), k), l) p₁ j₁ * ψ j₁) *
                star (∑ j, K₂ (((), k), l) p₂ j * ψ j) := by
                rw [star_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun j₁ _ => (Finset.mul_sum _ _ _).symm
      rw [hmul, hK₂_vec k l]
      split_ifs <;> simp [pureState, Matrix.vecMulVec_apply]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Fintype.sum_unique]
    simp_rw [hK₂_pure]
    have hinner : ∀ k : Fin KA,
        ∑ l : Fin KB, (if eqA k = none ∧ eqB l = none then pureState (psiPlus d) else 0) =
          if eqA k = none then pureState (psiPlus d) else 0 := by
      intro k
      rw [eqB.sum_comp (fun o => if eqA k = none ∧ o = none then pureState (psiPlus d) else 0),
        Fintype.sum_option]
      simp
    simp_rw [hinner]
    rw [eqA.sum_comp (fun o => if o = none then pureState (psiPlus d) else 0), Fintype.sum_option]
    simp
  exact le_antisymm hle1 hle2
private lemma maxEnt_mono (E : BipartiteFunctional) (h2 : P2 E) {d₁ d₂ : ℕ}
    (hd₁ : 0 < d₁) (hle : d₁ ≤ d₂) :
    E (pureState (psiPlus d₁)) ≤ E (pureState (psiPlus d₂)) := by
  have hd₂ : 0 < d₂ := lt_of_lt_of_le hd₁ hle
  let ψ_emb : Fin d₂ × Fin d₂ → ℂ := fun z =>
    if z.1 = z.2 ∧ z.1.val < d₁ then ((Real.sqrt d₁)⁻¹ : ℝ) else 0
  have hrep : IsMaxEntRep d₁ ψ_emb := by
    refine ⟨hd₁, fun k x => if x.val = k.val then 1 else 0,
      fun k y => if y.val = k.val then 1 else 0, fun _ => by positivity, ?_, ?_, ?_⟩
    · intro i j
      have : ∀ x : Fin d₂, star (if x.val = i.val then (1 : ℂ) else 0) *
          (if x.val = j.val then 1 else 0) =
          if x = ⟨i.val, lt_of_lt_of_le i.isLt hle⟩ then (if i = j then 1 else 0) else 0 := by
        intro x
        by_cases hx : x = ⟨i.val, lt_of_lt_of_le i.isLt hle⟩
        · subst hx; by_cases hij : i = j
          · subst hij; simp
          · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
            simp [hij, hne]
        · have hne : x.val ≠ i.val := fun h => hx (Fin.ext h)
          simp [hx, hne]
      simp_rw [this]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · intro i j
      have : ∀ y : Fin d₂, star (if y.val = i.val then (1 : ℂ) else 0) *
          (if y.val = j.val then 1 else 0) =
          if y = ⟨i.val, lt_of_lt_of_le i.isLt hle⟩ then (if i = j then 1 else 0) else 0 := by
        intro y
        by_cases hy : y = ⟨i.val, lt_of_lt_of_le i.isLt hle⟩
        · subst hy; by_cases hij : i = j
          · subst hij; simp
          · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
            simp [hij, hne]
        · have hne : y.val ≠ i.val := fun h => hy (Fin.ext h)
          simp [hy, hne]
      simp_rw [this]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · intro x y
      simp only [ψ_emb, one_div, Real.sqrt_inv]
      by_cases hxy : x = y
      · subst hxy
        by_cases hlt : x.val < d₁
        · simp only [true_and, hlt, ↓reduceIte]
          have : ∀ k : Fin d₁, (((Real.sqrt d₁)⁻¹ : ℝ) : ℂ) * (if x.val = k.val then 1 else 0) *
              (if x.val = k.val then 1 else 0) =
              if k = ⟨x.val, hlt⟩ then (((Real.sqrt d₁)⁻¹ : ℝ) : ℂ) else 0 := by
            intro k
            by_cases hk : k = ⟨x.val, hlt⟩
            · subst hk; simp
            · have hne : x.val ≠ k.val := fun h => hk (Fin.ext h.symm)
              simp [hk, hne]
          simp_rw [this]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        · simp only [true_and, hlt, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun k _ => ?_
          have hne : x.val ≠ k.val := fun h => hlt (h ▸ k.isLt)
          simp [hne]
      · simp only [hxy, false_and, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hx : x.val = k.val
        · have hy : y.val ≠ k.val := fun hy => hxy (Fin.ext (hx.trans hy.symm))
          simp [hx, hy]
        · simp [hx]
  have hunit_emb : IsUnitVec ψ_emb := isMaxEntRep_isUnitVec hrep
  have hunit_d2 : IsUnitVec (psiPlus d₂) := isMaxEntRep_isUnitVec (psiPlus_isMaxEntRep hd₂)
  let e0 : Fin d₂ → ℂ := fun i => if i = ⟨0, hd₂⟩ then 1 else 0
  have he0 : IsUnitVec e0 := by
    unfold IsUnitVec e0
    have : ∀ i : Fin d₂, ‖if i = (⟨0, hd₂⟩ : Fin d₂) then (1 : ℂ) else 0‖ ^ 2 =
        if i = ⟨0, hd₂⟩ then (1 : ℝ) else 0 := by
      intro i; split_ifs <;> simp
    simp_rw [this]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rcases KEpf.L15.solution d₂ (Fintype.card_fin d₂) (pureState ψ_emb)
    (pureState_isDensityOperator hunit_emb) e0 e0 he0 he0 (psiPlus d₂) (psiPlus_isMaxEntRep hd₂)
    with ⟨_, Λ₂, _, hΛ₂, _, hΛ₂_eq⟩
  have hle_emb : E (pureState ψ_emb) ≤ E (pureState (psiPlus d₂)) :=
    h2 Λ₂ (psiPlus d₂) ψ_emb hΛ₂ hunit_d2 hunit_emb hΛ₂_eq
  rw [maxEnt_eq_psiPlus E h2 hrep] at hle_emb
  exact hle_emb
private lemma tensorPowVec_psiPlus_isMaxEntRep {d n : ℕ} (hd : 0 < d) :
    IsMaxEntRep (d ^ n) (WildeQIT.EntManip.tensorPowVec (psiPlus d) n) := by
  have hdn : 0 < d ^ n := pow_pos hd n
  have hcard : Fintype.card (Fin n → Fin d) = d ^ n := by simp
  let eqv : Fin (d ^ n) ≃ (Fin n → Fin d) := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨hdn, fun k x => if x = eqv k then 1 else 0, fun k y => if y = eqv k then 1 else 0,
    fun _ => by positivity, ?_, ?_, ?_⟩
  · intro i j
    have : ∀ x : Fin n → Fin d, star (if x = eqv i then (1 : ℂ) else 0) *
        (if x = eqv j then 1 else 0) = if x = eqv i then (if i = j then 1 else 0) else 0 := by
      intro x
      by_cases hx : x = eqv i
      · subst hx; by_cases hij : i = j
        · subst hij; simp
        · simp [hij, eqv.injective.ne hij]
      · simp [hx]
    simp_rw [this]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · intro i j
    have : ∀ y : Fin n → Fin d, star (if y = eqv i then (1 : ℂ) else 0) *
        (if y = eqv j then 1 else 0) = if y = eqv i then (if i = j then 1 else 0) else 0 := by
      intro y
      by_cases hy : y = eqv i
      · subst hy; by_cases hij : i = j
        · subst hij; simp
        · simp [hij, eqv.injective.ne hij]
      · simp [hy]
    simp_rw [this]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · intro x y
    simp only [WildeQIT.EntManip.tensorPowVec, psiPlus, one_div, Real.sqrt_inv]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hsum : ∑ i : Fin (d ^ n), (((Real.sqrt ((d ^ n : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
          (if x = eqv i then 1 else 0) * (if x = eqv i then 1 else 0) =
          (((Real.sqrt ((d ^ n : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by
        have h1 : ∀ i : Fin (d ^ n), (((Real.sqrt ((d ^ n : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
            (if x = eqv i then 1 else 0) * (if x = eqv i then 1 else 0) =
            if i = eqv.symm x then (((Real.sqrt ((d ^ n : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) else 0 := by
          intro i
          by_cases hi : i = eqv.symm x
          · subst hi; simp
          · have hne : x ≠ eqv i := fun h => hi ((eqv.symm_apply_eq).mpr h).symm
            simp [hi, hne]
        simp_rw [h1]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsum]
      norm_cast
      rw [inv_pow]
      congr 1
      have hsq : ((Real.sqrt (d : ℝ)) ^ n) ^ 2 = ((d ^ n : ℕ) : ℝ) := by
        rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg d), Nat.cast_pow]
      exact (Real.sqrt_eq_iff_eq_sq (Nat.cast_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _)).mpr
        hsq.symm |>.symm
    · have hne : ∃ t : Fin n, x t ≠ y t := by
        by_contra hall; push Not at hall; exact hxy (funext hall)
      rcases hne with ⟨t, ht⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hx : x = eqv i
      · have hy : y ≠ eqv i := fun hy => hxy (hx.trans hy.symm)
        simp [hx, hy]
      · simp [hx]
private lemma proof_P1 (E : BipartiteFunctional) (h0 : P0 E) (h1 : P1prime E) (h2 : P2 E)
    (h4 : P4 E) : P1 E := by
  intro a b _ _ _ _ d ψ hψ
  rw [maxEnt_eq_psiPlus E h2 hψ]
  rcases hψ with ⟨hd, _⟩
  by_cases hd1 : d = 1
  · subst hd1
    have hsep : IsSeparable (pureState (psiPlus 1)) := by
      let u : Fin 1 → ℂ := fun _ => 1
      have hu : IsUnitVec u := by simp [IsUnitVec, u]
      have heq : psiPlus 1 = fun z : Fin 1 × Fin 1 => u z.1 * u z.2 := by
        ext ⟨i, j⟩; fin_cases i; fin_cases j; simp [psiPlus, u]
      rw [heq]
      exact pureState_prod_isSeparable u u hu hu
    rw [h0 (psiPlus 1) (isMaxEntRep_isUnitVec (psiPlus_isMaxEntRep hd)) hsep]
    simp
  · have hd2 : 2 ≤ d := by omega
    let w : ℕ → ℝ := fun m => E (pureState (psiPlus m))
    have hw_pow : ∀ (m n : ℕ), 0 < m → 1 ≤ n → w (m ^ n) = (n : ℝ) * w m := by
      intro m n hm hn
      have hrep := tensorPowVec_psiPlus_isMaxEntRep (n := n) hm
      have heq := maxEnt_eq_psiPlus E h2 hrep
      have hadd := h4 (psiPlus m) n hn (isMaxEntRep_isUnitVec (psiPlus_isMaxEntRep hm))
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      change E (pureState (psiPlus (m ^ n))) = (n : ℝ) * E (pureState (psiPlus m))
      rw [← heq]
      exact (div_eq_iff hn0).mp hadd |>.trans (mul_comm _ _)
    have hw2 : w 2 = 1 := h1
    have hw2_pow : ∀ k : ℕ, w (2 ^ k) = (k : ℝ) := by
      intro k
      rcases k with _ | k
      · simp only [pow_zero, Nat.cast_zero]
        have hsep : IsSeparable (pureState (psiPlus 1)) := by
          let u : Fin 1 → ℂ := fun _ => 1
          have hu : IsUnitVec u := by simp [IsUnitVec, u]
          have heq : psiPlus 1 = fun z : Fin 1 × Fin 1 => u z.1 * u z.2 := by
            ext ⟨i, j⟩; fin_cases i; fin_cases j; simp [psiPlus, u]
          rw [heq]
          exact pureState_prod_isSeparable u u hu hu
        exact h0 (psiPlus 1) (isMaxEntRep_isUnitVec (psiPlus_isMaxEntRep zero_lt_one)) hsep
      · rw [hw_pow 2 (k + 1) (by norm_num) (Nat.succ_pos k), hw2, mul_one]
    have hdiff : ∀ ε : ℝ, 0 < ε → |w d - Real.logb 2 (d : ℝ)| ≤ ε := by
      intro ε hε
      obtain ⟨n₁, hn₁⟩ := exists_nat_gt (1 / ε)
      have hn₁_pos : 0 < n₁ := by
        by_contra h0; push Not at h0
        have : n₁ = 0 := Nat.eq_zero_of_le_zero h0
        subst this; simp at hn₁; linarith [div_pos zero_lt_one hε]
      have hlog_nn : 0 ≤ Real.logb 2 (d : ℝ) :=
        Real.logb_nonneg one_lt_two (by exact_mod_cast (show 1 ≤ d by omega))
      let n₂ : ℕ := Nat.floor ((n₁ : ℝ) * Real.logb 2 (d : ℝ))
      have hn₂_le : (n₂ : ℝ) ≤ (n₁ : ℝ) * Real.logb 2 (d : ℝ) :=
        Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hlog_nn)
      have hn₂_lt : (n₁ : ℝ) * Real.logb 2 (d : ℝ) < (n₂ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hpow_le : 2 ^ n₂ ≤ d ^ n₁ := by
        have h1 : (2 : ℝ) ^ (n₂ : ℝ) ≤ (2 : ℝ) ^ ((n₁ : ℝ) * Real.logb 2 (d : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hn₂_le
        have h2 : (2 : ℝ) ^ ((n₁ : ℝ) * Real.logb 2 (d : ℝ)) = ((d : ℝ) ^ n₁) := by
          rw [mul_comm, Real.rpow_mul (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hd), Real.rpow_natCast]
        rw [Real.rpow_natCast, h2] at h1
        exact_mod_cast h1
      have hpow_lt : d ^ n₁ ≤ 2 ^ (n₂ + 1) := by
        have h1 : (2 : ℝ) ^ ((n₁ : ℝ) * Real.logb 2 (d : ℝ)) ≤ (2 : ℝ) ^ ((n₂ : ℝ) + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt hn₂_lt)
        have h2 : (2 : ℝ) ^ ((n₁ : ℝ) * Real.logb 2 (d : ℝ)) = ((d : ℝ) ^ n₁) := by
          rw [mul_comm, Real.rpow_mul (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hd), Real.rpow_natCast]
        have h3 : (2 : ℝ) ^ ((n₂ : ℝ) + 1) = (2 : ℝ) ^ (n₂ + 1) := by
          rw [← Nat.cast_add_one, Real.rpow_natCast]
        rw [h2, h3] at h1
        exact_mod_cast h1
      have hmono1 : (n₂ : ℝ) ≤ (n₁ : ℝ) * w d := by
        have := maxEnt_mono E h2 (pow_pos (by norm_num) n₂) hpow_le
        change w (2 ^ n₂) ≤ w (d ^ n₁) at this
        rwa [hw2_pow n₂, hw_pow d n₁ hd hn₁_pos] at this
      have hmono2 : (n₁ : ℝ) * w d ≤ (n₂ : ℝ) + 1 := by
        have := maxEnt_mono E h2 (pow_pos hd n₁) hpow_lt
        change w (d ^ n₁) ≤ w (2 ^ (n₂ + 1)) at this
        rw [hw_pow d n₁ hd hn₁_pos, hw2_pow (n₂ + 1)] at this
        simpa using this
      have hn₁_real : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁_pos
      have habs : |(n₁ : ℝ) * w d - (n₁ : ℝ) * Real.logb 2 (d : ℝ)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      have habs2 : |w d - Real.logb 2 (d : ℝ)| ≤ 1 / (n₁ : ℝ) := by
        rw [le_div_iff₀ hn₁_real, mul_comm, ← abs_of_pos hn₁_real, ← abs_mul, mul_sub]
        exact habs
      have hinv : 1 / (n₁ : ℝ) ≤ ε := by
        rw [div_le_iff₀ hn₁_real]
        have := (div_lt_iff₀ hε).mp hn₁
        linarith
      exact le_trans habs2 hinv
    by_contra hne
    have hpos : 0 < |w d - Real.logb 2 (d : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have := hdiff (|w d - Real.logb 2 (d : ℝ)| / 2) (half_pos hpos)
    linarith
private lemma separable_finite_convex_comb {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {σ : Matrix (a × b) (a × b) ℂ} (hsep : IsSeparable σ) :
    ∃ (M : ℕ) (p : Fin M → ℝ) (u : Fin M → a → ℂ) (v : Fin M → b → ℂ),
      (∀ k, 0 ≤ p k) ∧ (∑ k, p k = 1) ∧ (∀ k, IsUnitVec (u k)) ∧ (∀ k, IsUnitVec (v k)) ∧
        σ = ∑ k, (p k : ℂ) • pureState (fun z => u k z.1 * v k z.2) := by
  rcases hsep with ⟨hσ_dens, ι, _, r, ρA, ρB, hr_pos, hρA, hρB, hsum⟩
  let Ua : Set (a → ℂ) := { u | IsUnitVec u }
  let Ub : Set (b → ℂ) := { v | IsUnitVec v }
  have hUa_compact : IsCompact Ua := by
    have hclosed : IsClosed Ua := by
      have hcont : Continuous (fun u : a → ℂ => ∑ x : a, ‖u x‖ ^ 2) :=
        continuous_finsetSum _ fun x _ => (continuous_norm.comp (continuous_apply x)).pow 2
      exact isClosed_singleton.preimage hcont
    have hsub : Ua ⊆ Metric.closedBall (0 : a → ℂ) 1 := by
      intro u hu
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro x
      have hle : ‖u x‖ ^ 2 ≤ 1 := by
        calc ‖u x‖ ^ 2 ≤ ∑ x', ‖u x'‖ ^ 2 :=
              Finset.single_le_sum (f := fun x' => ‖u x'‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
          _ = 1 := hu
      nlinarith [norm_nonneg (u x)]
    exact (isCompact_closedBall (0 : a → ℂ) 1).of_isClosed_subset hclosed hsub
  have hUb_compact : IsCompact Ub := by
    have hclosed : IsClosed Ub := by
      have hcont : Continuous (fun v : b → ℂ => ∑ y : b, ‖v y‖ ^ 2) :=
        continuous_finsetSum _ fun y _ => (continuous_norm.comp (continuous_apply y)).pow 2
      exact isClosed_singleton.preimage hcont
    have hsub : Ub ⊆ Metric.closedBall (0 : b → ℂ) 1 := by
      intro v hv
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro y
      have hle : ‖v y‖ ^ 2 ≤ 1 := by
        calc ‖v y‖ ^ 2 ≤ ∑ y', ‖v y'‖ ^ 2 :=
              Finset.single_le_sum (f := fun y' => ‖v y'‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ y)
          _ = 1 := hv
      nlinarith [norm_nonneg (v y)]
    exact (isCompact_closedBall (0 : b → ℂ) 1).of_isClosed_subset hclosed hsub
  let F : (a → ℂ) × (b → ℂ) → Matrix (a × b) (a × b) ℂ :=
    fun p => pureState (fun z => p.1 z.1 * p.2 z.2)
  have hF_cont : Continuous F := by
    refine continuous_pi fun z₁ => continuous_pi fun z₂ => ?_
    simp only [F, pureState, Matrix.vecMulVec_apply, Pi.star_apply]
    refine Continuous.mul ?_ ?_
    · exact ((continuous_apply z₁.1).comp continuous_fst).mul
        ((continuous_apply z₁.2).comp continuous_snd)
    · exact continuous_star.comp (((continuous_apply z₂.1).comp continuous_fst).mul
        ((continuous_apply z₂.2).comp continuous_snd))
  let S : Set (Matrix (a × b) (a × b) ℂ) := F '' (Ua ×ˢ Ub)
  have hS_compact : IsCompact S := (hUa_compact.prod hUb_compact).image hF_cont
  have hH_closed : IsClosed (convexHull ℝ S) := by
    by_cases hS_empty : S = ∅
    · rw [hS_empty, convexHull_empty]; exact isClosed_empty
    · obtain ⟨s₀, hs₀⟩ := Set.nonempty_iff_ne_empty.mpr hS_empty
      let N := Module.finrank ℝ (Matrix (a × b) (a × b) ℂ) + 1
      let Δ : Set (Fin N → ℝ) := { w | (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 }
      have hΔ_compact : IsCompact Δ := by
        have hclosed : IsClosed Δ := by
          have hΔeq : Δ = (⋂ k : Fin N, { w : Fin N → ℝ | 0 ≤ w k }) ∩ { w | ∑ k, w k = 1 } := by
            ext w; simp [Δ]
          rw [hΔeq]
          exact (isClosed_iInter fun k => isClosed_le continuous_const (continuous_apply k)).inter
            (isClosed_singleton.preimage (continuous_finsetSum _ fun k _ => continuous_apply k))
        have hsub : Δ ⊆ Metric.closedBall (0 : Fin N → ℝ) 1 := by
          intro w hw
          rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
          intro k
          rw [Real.norm_of_nonneg (hw.1 k)]
          calc w k ≤ ∑ j, w j := Finset.single_le_sum (f := w) (fun j _ => hw.1 j) (Finset.mem_univ k)
            _ = 1 := hw.2
        exact (isCompact_closedBall (0 : Fin N → ℝ) 1).of_isClosed_subset hclosed hsub
      let SN : Set (Fin N → Matrix (a × b) (a × b) ℂ) := Set.univ.pi (fun _ => S)
      have hSN_compact : IsCompact SN := isCompact_univ_pi (fun _ => hS_compact)
      let comb : (Fin N → ℝ) × (Fin N → Matrix (a × b) (a × b) ℂ) → Matrix (a × b) (a × b) ℂ :=
        fun p => ∑ k : Fin N, p.1 k • p.2 k
      have hcomb_cont : Continuous comb :=
        continuous_finsetSum _ fun k _ =>
          ((continuous_apply k).comp continuous_fst).smul ((continuous_apply k).comp continuous_snd)
      have hEq : convexHull ℝ S = comb '' (Δ ×ˢ SN) := by
        ext x
        constructor
        · intro hx
          rcases eq_pos_convex_span_of_mem_convexHull hx with
            ⟨ι', hFin', z', w', hz'_sub, haff, hw'_pos, hw'_sum, hx_eq⟩
          let : Fintype ι' := hFin'
          have hcard_le : Fintype.card ι' ≤ N :=
            le_trans haff.card_le_finrank_succ (Nat.add_le_add_right (Submodule.finrank_le _) 1)
          let eqI : Fin (Fintype.card ι') ≃ ι' := (Fintype.equivFin ι').symm
          let wN : Fin N → ℝ := fun k =>
            if hk : k.val < Fintype.card ι' then w' (eqI ⟨k.val, hk⟩) else 0
          let zN : Fin N → Matrix (a × b) (a × b) ℂ := fun k =>
            if hk : k.val < Fintype.card ι' then z' (eqI ⟨k.val, hk⟩) else s₀
          refine ⟨(wN, zN), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
          · intro k; simp only [wN]; split_ifs with hk
            · exact le_of_lt (hw'_pos _)
            · exact le_refl 0
          · let f_emb : Fin (Fintype.card ι') ↪ Fin N :=
              ⟨fun k => ⟨k.val, lt_of_lt_of_le k.isLt hcard_le⟩, fun a b h => Fin.ext (by simpa using h)⟩
            have hsum_split : ∑ k : Fin N, wN k =
                ∑ k ∈ Finset.univ.filter (fun k : Fin N => k.val < Fintype.card ι'), wN k := by
              rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ => ?_
              simp only [wN]; split_ifs <;> rfl
            have hfilt : Finset.univ.filter (fun k : Fin N => k.val < Fintype.card ι') =
                Finset.univ.map f_emb := by
              ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f_emb]
              exact ⟨fun hk => ⟨⟨k.val, hk⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
            rw [hsum_split, hfilt, Finset.sum_map]
            have hsimp : ∀ j : Fin (Fintype.card ι'), wN (f_emb j) = w' (eqI j) := fun j => by
              have hval : (f_emb j).val = j.val := rfl
              simp only [wN, hval, dif_pos j.isLt, Fin.eta]
            simp_rw [hsimp, eqI.sum_comp w']
            exact hw'_sum
          · intro k _; simp only [zN]; split_ifs with hk
            · exact hz'_sub ⟨eqI ⟨k.val, hk⟩, rfl⟩
            · exact hs₀
          · simp only [comb]
            let f_emb : Fin (Fintype.card ι') ↪ Fin N :=
              ⟨fun k => ⟨k.val, lt_of_lt_of_le k.isLt hcard_le⟩, fun a b h => Fin.ext (by simpa using h)⟩
            have hsum_split : ∑ k : Fin N, wN k • zN k =
                ∑ k ∈ Finset.univ.filter (fun k : Fin N => k.val < Fintype.card ι'), wN k • zN k := by
              rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ => ?_
              simp only [wN]; split_ifs <;> simp
            have hfilt : Finset.univ.filter (fun k : Fin N => k.val < Fintype.card ι') =
                Finset.univ.map f_emb := by
              ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f_emb]
              exact ⟨fun hk => ⟨⟨k.val, hk⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
            rw [hsum_split, hfilt, Finset.sum_map]
            have hsimp : ∀ j : Fin (Fintype.card ι'), wN (f_emb j) • zN (f_emb j) =
                w' (eqI j) • z' (eqI j) := fun j => by
              have hval : (f_emb j).val = j.val := rfl
              simp only [wN, zN, hval, dif_pos j.isLt, Fin.eta]
            simp_rw [hsimp, eqI.sum_comp (fun i => w' i • z' i)]
            exact hx_eq
        · rintro ⟨⟨wN, zN⟩, ⟨hwN, hzN⟩, rfl⟩
          exact (convex_convexHull ℝ S).sum_mem (fun k _ => hwN.1 k) hwN.2
            (fun k _ => subset_convexHull ℝ S (hzN k (Set.mem_univ k)))
      rw [hEq]
      exact ((hΔ_compact.prod hSN_compact).image hcomb_cont).isClosed
  have hmem_kron : ∀ i : ι, ρA i ⊗ₖ ρB i ∈ convexHull ℝ S := by
    intro i
    rcases spectral_decomp_density (hρA i) with ⟨α, u, hα_nn, hα_sum, hu_unit, hA_eq⟩
    rcases spectral_decomp_density (hρB i) with ⟨β, v, hβ_nn, hβ_sum, hv_unit, hB_eq⟩
    have hkron : ρA i ⊗ₖ ρB i = ∑ p : a × b, (α p.1 * β p.2) • F (u p.1, v p.2) := by
      ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
      rw [hA_eq, hB_eq, Fintype.sum_prod_type]
      simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, F,
        pureState, Matrix.vecMulVec_apply, Pi.star_apply, Complex.real_smul, Complex.ofReal_mul]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [star_mul']; ring
    rw [hkron]
    refine (convex_convexHull ℝ S).sum_mem (fun p _ => mul_nonneg (hα_nn p.1) (hβ_nn p.2)) ?_ ?_
    · rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, hβ_sum, mul_one]
      exact hα_sum
    · intro p _
      exact subset_convexHull ℝ S ⟨(u p.1, v p.2), ⟨hu_unit p.1, hv_unit p.2⟩, rfl⟩

  let trRe : Matrix (a × b) (a × b) ℂ →L[ℝ] ℝ :=
    { toFun := fun M => (Matrix.trace M).re
      map_add' := fun M N => by simp [Matrix.trace_add]
      map_smul' := fun t M => by
        simp only [RingHom.id_apply, smul_eq_mul, Matrix.trace, Matrix.diag, Matrix.smul_apply,
          Complex.real_smul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, ← Finset.mul_sum]
      cont := Complex.continuous_re.comp (continuous_finsetSum _ fun z _ =>
        (continuous_apply z).comp (continuous_apply z)) }
  have hsum_r : HasSum r 1 := by
    have h := hsum.map trRe trRe.continuous
    have htr_term : ∀ i, trRe ((r i : ℂ) • (ρA i ⊗ₖ ρB i)) = r i := by
      intro i
      have htr_k : (ρA i ⊗ₖ ρB i).trace = 1 := by
        rw [Matrix.trace_kronecker, (hρA i).2, (hρB i).2, mul_one]
      simp [trRe, htr_k]
    change HasSum (fun i => trRe ((r i : ℂ) • (ρA i ⊗ₖ ρB i))) (trRe σ) at h
    simp_rw [htr_term] at h
    have htr_σ : trRe σ = 1 := by
      change (Matrix.trace σ).re = 1
      rw [hσ_dens.2, Complex.one_re]
    rwa [htr_σ] at h
  have hne : Nonempty ι := by
    by_contra h; rw [not_nonempty_iff] at h
    have h0 : (1 : ℝ) = 0 := by
      have hz : r = 0 := funext fun i => h.elim i
      rw [hz] at hsum_r
      exact hsum_r.unique hasSum_zero
    norm_num at h0
  obtain ⟨i₀⟩ := hne
  have hσ_mem : σ ∈ convexHull ℝ S := by
    let g : Finset ι → Matrix (a × b) (a × b) ℂ :=
      fun G => (∑ i ∈ G, r i)⁻¹ • ∑ i ∈ G, r i • (ρA i ⊗ₖ ρB i)
    have hsum_real : HasSum (fun i => r i • (ρA i ⊗ₖ ρB i)) σ := by
      have : (fun i => r i • (ρA i ⊗ₖ ρB i)) = fun i => (r i : ℂ) • (ρA i ⊗ₖ ρB i) := by
        ext i z₁ z₂; simp [Complex.real_smul]
      rwa [this]
    have htend : Tendsto g atTop (𝓝 σ) := by
      have h1 : Tendsto (fun G : Finset ι => (∑ i ∈ G, r i)⁻¹) atTop (𝓝 (1 : ℝ)⁻¹) :=
        hsum_r.inv₀ one_ne_zero
      simpa using h1.smul hsum_real
    have hev : ∀ᶠ G : Finset ι in atTop, g G ∈ convexHull ℝ S := by
      filter_upwards [Filter.eventually_ge_atTop {i₀}] with G hG
      have hi₀ : i₀ ∈ G := hG (Finset.mem_singleton_self i₀)
      have hR_pos : 0 < ∑ i ∈ G, r i :=
        Finset.sum_pos (fun i _ => hr_pos i) ⟨i₀, hi₀⟩
      have heq : g G = ∑ i ∈ G, ((∑ j ∈ G, r j)⁻¹ * r i) • (ρA i ⊗ₖ ρB i) := by
        simp only [g, Finset.smul_sum, smul_smul]
      rw [heq]
      refine (convex_convexHull ℝ S).sum_mem
        (fun i _ => mul_nonneg (inv_nonneg.mpr (le_of_lt hR_pos)) (le_of_lt (hr_pos i))) ?_ ?_
      · rw [← Finset.mul_sum, inv_mul_cancel₀ (ne_of_gt hR_pos)]
      · intro i _; exact hmem_kron i
    exact hH_closed.mem_of_tendsto htend hev
  rw [convexHull_eq] at hσ_mem
  rcases hσ_mem with ⟨ι', t, w, z, hw_nn, hw_sum, hz_mem, hcenter⟩
  let M := t.card
  let eqM : Fin M ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  have huv : ∀ k : Fin M, ∃ u : a → ℂ, ∃ v : b → ℂ,
      IsUnitVec u ∧ IsUnitVec v ∧ z (eqM k).1 = F (u, v) := by
    intro k
    rcases hz_mem (eqM k).1 (eqM k).2 with ⟨⟨u, v⟩, ⟨hu, hv⟩, hEq⟩
    exact ⟨u, v, hu, hv, hEq.symm⟩
  choose u v hu hv hz_eq using huv
  refine ⟨M, fun k => w (eqM k).1, u, v, fun k => hw_nn _ (eqM k).2, ?_, hu, hv, ?_⟩
  · rw [eqM.sum_comp (fun x : t => w x.1), Finset.sum_coe_sort t w]
    exact hw_sum
  · rw [← hcenter, t.centerMass_eq_of_sum_1 z hw_sum]
    rw [← Finset.sum_coe_sort t (fun i => w i • z i), ← eqM.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hz_eq k]
    ext z₁ z₂; simp [F, Complex.real_smul]
theorem solution (E : BipartiteFunctional) (h1 : P1prime E) (h2 : P2 E) (h4 : P4 E) :
    (P0 E ∧ P1 E) ∧ (E2 E → E0 E) ∧
      ((∀ ⦃a b : Type⦄ [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
          (σ : Matrix (a × b) (a × b) ℂ), IsDensityOperator σ → 0 ≤ E σ) →
        E6prime E → E0 E) := by
  have h0 : P0 E := proof_P0 E h2 h4
  have hp1 : P1 E := proof_P1 E h0 h1 h2 h4
  refine ⟨⟨h0, hp1⟩, ?_, ?_⟩
  · 
    intro hE2 a b _ _ _ _ σ hsep
    rcases separable_finite_convex_comb hsep with ⟨M, p, u, v, hp_nn, hp_sum, hu, hv, hσ_eq⟩
    have hM_pos : 0 < M := by
      by_contra h0; push Not at h0
      have : M = 0 := Nat.eq_zero_of_le_zero h0
      subst this; simp at hp_sum
    let k0 : Fin M := ⟨0, hM_pos⟩
    let φ : a × b → ℂ := fun z => u k0 z.1 * v k0 z.2
    have hφ_unit : IsUnitVec φ := isUnitVec_prod (hu k0) (hv k0)
    have hφ_sep : IsSeparable (pureState φ) := pureState_prod_isSeparable (u k0) (v k0) (hu k0) (hv k0)
    have hEφ : E (pureState φ) = 0 := h0 φ hφ_unit hφ_sep

    rcases exists_LQCC_const_prod_any (a := a) (b := b) (u k0) (v k0) (hu k0) (hv k0) with
      ⟨Λ_down, hΛ_down, hΛ_down_eq⟩
    have hlow : 0 ≤ E σ := by
      have := hE2 Λ_down σ hΛ_down hsep.1
      rwa [hΛ_down_eq σ hsep.1.2, hEφ] at this

    let KA := Fintype.card (Fin M × a)
    let KB := Fintype.card b
    let eqA : Fin KA ≃ Fin M × a := (Fintype.equivFin (Fin M × a)).symm
    let eqB : Fin KB ≃ b := (Fintype.equivFin b).symm
    let V : Unit → Fin KA → Matrix a a ℂ := fun _ idx =>
      Matrix.of (fun x y => if y = (eqA idx).2 then
        ((Real.sqrt (p (eqA idx).1) : ℝ) : ℂ) * u (eqA idx).1 x else 0)
    let W : Unit × Fin KA → Fin KB → Matrix b b ℂ := fun h j =>
      Matrix.of (fun x y => if y = eqB j then v (eqA h.2).1 x else 0)
    have hV : ∀ h : Unit, ∑ idx : Fin KA, (V h idx)ᴴ * V h idx = 1 := by
      intro _
      ext y₁ y₂
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.one_apply, V]
      rw [eqA.sum_comp (fun t =>
        ∑ x : a, star (if y₁ = t.2 then ((Real.sqrt (p t.1) : ℝ) : ℂ) * u t.1 x else 0) *
          (if y₂ = t.2 then ((Real.sqrt (p t.1) : ℝ) : ℂ) * u t.1 x else 0))]
      rw [Fintype.sum_prod_type]
      have hterm : ∀ (k : Fin M) (x₀ : a),
          ∑ x : a, star (if y₁ = x₀ then ((Real.sqrt (p k) : ℝ) : ℂ) * u k x else 0) *
            (if y₂ = x₀ then ((Real.sqrt (p k) : ℝ) : ℂ) * u k x else 0) =
            if y₁ = x₀ ∧ y₂ = x₀ then (p k : ℂ) else 0 := by
        intro k x₀
        by_cases h1 : y₁ = x₀ <;> by_cases h2 : y₂ = x₀
        · simp only [h1, h2, ↓reduceIte, and_self, star_mul']
          have hsq : star ((Real.sqrt (p k) : ℝ) : ℂ) * ((Real.sqrt (p k) : ℝ) : ℂ) = (p k : ℂ) := by
            rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
              Real.mul_self_sqrt (hp_nn k)]
          have hpull : ∀ x : a,
              star ((Real.sqrt (p k) : ℝ) : ℂ) * star (u k x) *
                (((Real.sqrt (p k) : ℝ) : ℂ) * u k x) =
              (p k : ℂ) * (star (u k x) * u k x) := by
            intro x
            calc star ((Real.sqrt (p k) : ℝ) : ℂ) * star (u k x) *
                  (((Real.sqrt (p k) : ℝ) : ℂ) * u k x)
              _ = (star ((Real.sqrt (p k) : ℝ) : ℂ) * ((Real.sqrt (p k) : ℝ) : ℂ)) *
                    (star (u k x) * u k x) := by ring
              _ = (p k : ℂ) * (star (u k x) * u k x) := by rw [hsq]
          simp_rw [hpull, ← Finset.mul_sum]
          rw [isUnitVec_sum_star_mul (hu k), mul_one]
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      by_cases h12 : y₁ = y₂
      · subst h12
        simp only [and_self, ↓reduceIte]
        have hinner : ∀ x₀ : a, ∑ k : Fin M, (if y₁ = x₀ then (p k : ℂ) else 0) =
            if y₁ = x₀ then ∑ k : Fin M, (p k : ℂ) else 0 := fun x₀ => by
          split_ifs <;> simp
        simp_rw [hinner]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [← Complex.ofReal_sum, hp_sum, Complex.ofReal_one]
      · simp only [h12, ↓reduceIte]
        refine Finset.sum_eq_zero fun x₀ _ => Finset.sum_eq_zero fun k _ => ?_
        have : ¬ (y₁ = x₀ ∧ y₂ = x₀) := fun ⟨a1, a2⟩ => h12 (a1.trans a2.symm)
        simp [this]
    have hW : ∀ h : Unit × Fin KA, ∑ j : Fin KB, (W h j)ᴴ * W h j = 1 := by
      intro h
      ext y₁ y₂
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.one_apply, W]
      have hterm : ∀ j : Fin KB,
          ∑ x : b, star (if y₁ = eqB j then v (eqA h.2).1 x else 0) *
            (if y₂ = eqB j then v (eqA h.2).1 x else 0) =
            if y₁ = eqB j ∧ y₂ = eqB j then 1 else 0 := by
        intro j
        by_cases h1 : y₁ = eqB j <;> by_cases h2 : y₂ = eqB j
        · simp only [h1, h2, ↓reduceIte, and_self]; exact isUnitVec_sum_star_mul (hv (eqA h.2).1)
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      simp_rw [hterm]
      rw [eqB.sum_comp (fun z => if y₁ = z ∧ y₂ = z then (1 : ℂ) else 0)]
      by_cases h12 : y₁ = y₂
      · subst h12; simp
      · simp [h12, Ne.symm h12]
    let K : (Unit × Fin KA) × Fin KB → Matrix (a × b) (a × b) ℂ :=
      fun t => ((1 : Matrix a a ℂ) ⊗ₖ W t.1 t.2) *
        ((V t.1.1 t.1.2 ⊗ₖ (1 : Matrix b b ℂ)) * (1 : Matrix (a × b) (a × b) ℂ))
    have hFam : LQCCFamily a b 1 a b ((Unit × Fin KA) × Fin KB) K :=
      LQCCFamily.round LQCCFamily.start KA KB V W hV hW
    let Λ_up : Matrix (a × b) (a × b) ℂ → Matrix (a × b) (a × b) ℂ :=
      fun τ => ∑ t, K t * τ * (K t)ᴴ
    have hΛ_up_eq : Λ_up (pureState φ) = σ := by
      have hK_entry : ∀ (t : (Unit × Fin KA) × Fin KB) (x y : a × b),
          K t x y = if y = ((eqA t.1.2).2, eqB t.2) then
            ((Real.sqrt (p (eqA t.1.2).1) : ℝ) : ℂ) * (u (eqA t.1.2).1 x.1 * v (eqA t.1.2).1 x.2)
          else 0 := by
        intro t x y
        simp only [K, Matrix.mul_one, Matrix.mul_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply, V, W, Matrix.of_apply]
        rw [Fintype.sum_prod_type]
        simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
          Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']
        by_cases h1 : y.1 = (eqA t.1.2).2 <;> by_cases h2 : y.2 = eqB t.2 <;>
          simp [Prod.ext_iff, h1, h2]; ring
      rw [hσ_eq]
      ext x y
      simp only [Λ_up, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.smul_apply, smul_eq_mul, pureState, Matrix.vecMulVec_apply, Pi.star_apply, hK_entry]
      have hterm : ∀ t : (Unit × Fin KA) × Fin KB,
          ∑ z₂ : a × b,
            (∑ z₁ : a × b,
              (if z₁ = ((eqA t.1.2).2, eqB t.2) then
                ((Real.sqrt (p (eqA t.1.2).1) : ℝ) : ℂ) *
                  (u (eqA t.1.2).1 x.1 * v (eqA t.1.2).1 x.2) else 0) *
                (φ z₁ * star (φ z₂))) *
              star (if z₂ = ((eqA t.1.2).2, eqB t.2) then
                ((Real.sqrt (p (eqA t.1.2).1) : ℝ) : ℂ) *
                  (u (eqA t.1.2).1 y.1 * v (eqA t.1.2).1 y.2) else 0) =
            (φ ((eqA t.1.2).2, eqB t.2) * star (φ ((eqA t.1.2).2, eqB t.2))) *
              ((p (eqA t.1.2).1 : ℂ) *
                ((u (eqA t.1.2).1 x.1 * v (eqA t.1.2).1 x.2) *
                  star (u (eqA t.1.2).1 y.1 * v (eqA t.1.2).1 y.2))) := by
        intro t
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hstar : ∀ z₂ : a × b,
            star (if z₂ = ((eqA t.1.2).2, eqB t.2) then
              ((Real.sqrt (p (eqA t.1.2).1) : ℝ) : ℂ) *
                (u (eqA t.1.2).1 y.1 * v (eqA t.1.2).1 y.2) else 0) =
            if z₂ = ((eqA t.1.2).2, eqB t.2) then
              ((Real.sqrt (p (eqA t.1.2).1) : ℝ) : ℂ) *
                star (u (eqA t.1.2).1 y.1 * v (eqA t.1.2).1 y.2) else 0 := by
          intro z₂; split_ifs <;> simp [star_mul']
        simp_rw [hstar]
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hsq : ((Real.sqrt (p (eqA t.1.2).1) : ℝ) : ℂ) *
            ((Real.sqrt (p (eqA t.1.2).1) : ℝ) : ℂ) = (p (eqA t.1.2).1 : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp_nn _)]
        calc ((Real.sqrt (p (eqA t.1.2).1) : ℝ) : ℂ) *
              (u (eqA t.1.2).1 x.1 * v (eqA t.1.2).1 x.2) *
              (φ ((eqA t.1.2).2, eqB t.2) * star (φ ((eqA t.1.2).2, eqB t.2))) *
              (((Real.sqrt (p (eqA t.1.2).1) : ℝ) : ℂ) *
                star (u (eqA t.1.2).1 y.1 * v (eqA t.1.2).1 y.2))
          _ = (φ ((eqA t.1.2).2, eqB t.2) * star (φ ((eqA t.1.2).2, eqB t.2))) *
                ((((Real.sqrt (p (eqA t.1.2).1) : ℝ) : ℂ) *
                  ((Real.sqrt (p (eqA t.1.2).1) : ℝ) : ℂ)) *
                ((u (eqA t.1.2).1 x.1 * v (eqA t.1.2).1 x.2) *
                  star (u (eqA t.1.2).1 y.1 * v (eqA t.1.2).1 y.2))) := by ring
          _ = _ := by rw [hsq]
      simp_rw [hterm]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [Fintype.sum_unique]
      rw [eqA.sum_comp (fun q => ∑ j : Fin KB,
        (φ (q.2, eqB j) * star (φ (q.2, eqB j))) *
          ((p q.1 : ℂ) * ((u q.1 x.1 * v q.1 x.2) * star (u q.1 y.1 * v q.1 y.2))))]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hpull : ∀ x₀ : a, ∑ j : Fin KB,
          (φ (x₀, eqB j) * star (φ (x₀, eqB j))) *
            ((p k : ℂ) * ((u k x.1 * v k x.2) * star (u k y.1 * v k y.2))) =
          (∑ y₀ : b, φ (x₀, y₀) * star (φ (x₀, y₀))) *
            ((p k : ℂ) * ((u k x.1 * v k x.2) * star (u k y.1 * v k y.2))) := by
        intro x₀
        rw [← Finset.sum_mul, eqB.sum_comp (fun y₀ => φ (x₀, y₀) * star (φ (x₀, y₀)))]
      simp_rw [hpull, ← Finset.sum_mul]
      have hprod : ∑ x₀ : a, ∑ y₀ : b, φ (x₀, y₀) * star (φ (x₀, y₀)) =
          ∑ z : a × b, φ z * star (φ z) :=
        (Fintype.sum_prod_type (fun z : a × b => φ z * star (φ z))).symm
      rw [hprod]
      have htr : ∑ z : a × b, φ z * star (φ z) = 1 := by
        simpa [Matrix.trace, Matrix.diag, pureState, Matrix.vecMulVec_apply] using
          pureState_trace_of_unit hφ_unit
      rw [htr, one_mul]
    have hup : E σ ≤ 0 := by
      have := hE2 Λ_up (pureState φ)
        ⟨1, (Unit × Fin KA) × Fin KB, inferInstance, K, Nat.zero_lt_one, hFam, fun _ => rfl⟩
        (pureState_isDensityOperator hφ_unit)
      rwa [hΛ_up_eq, hEφ] at this
    exact le_antisymm hup hlow
  · 
    intro hnonneg hE6 a b _ _ _ _ σ hsep
    rcases separable_finite_convex_comb hsep with ⟨M, p, u, v, hp_nn, hp_sum, hu, hv, hσ_eq⟩
    have hlow : 0 ≤ E σ := hnonneg σ hsep.1
    have hup : E σ ≤ ∑ k : Fin M, p k * E (pureState (fun z => u k z.1 * v k z.2)) :=
      hE6 σ (Fin M) p (fun k z => u k z.1 * v k z.2) hsep.1 hp_nn hp_sum
        (fun k => isUnitVec_prod (hu k) (hv k)) hσ_eq
    have hzero : ∑ k : Fin M, p k * E (pureState (fun z => u k z.1 * v k z.2)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [h0 _ (isUnitVec_prod (hu k) (hv k)) (pureState_prod_isSeparable (u k) (v k) (hu k) (hv k)),
        mul_zero]
    rw [hzero] at hup
    exact le_antisymm hup hlow
end KEpf.L11

/-! ### DHRUniq.fannes_inequality (proof of the published theorem, reproduced) -/
namespace KEpf.Fannes

open Matrix Filter Topology Polynomial
open scoped MatrixOrder ComplexOrder
open WildeQIT (IsDensityOperator traceNorm)
open WildeQIT.QMemory (vonNeumann)
private lemma unitary_conjTranspose_mul {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.mp U.2
private lemma unitary_mul_conjTranspose {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff.mp U.2
private lemma spectral_decomp {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    RCLike.ofReal_eq_complex_ofReal, Function.comp_def] using hA.spectral_theorem
private lemma posSemidef_eq_sqrt_conjTranspose_mul {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    A = (CFC.sqrt A)ᴴ * CFC.sqrt A := by
  rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq,
    CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.mpr hA)]
private lemma posSemidef_diagonal_ofReal {n : Type} [Fintype n] [DecidableEq n]
    (d : n → ℝ) (hd : ∀ i, 0 ≤ d i) :
    (Matrix.diagonal (fun i => (d i : ℂ))).PosSemidef := by
  have h : Matrix.diagonal (fun i => (d i : ℂ)) =
      (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))ᴴ *
        Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (hd i)]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _
private lemma posSemidef_conj_unitary {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) {D : Matrix n n ℂ} (hD : D.PosSemidef) :
    ((U : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ).PosSemidef := by
  have h1 := posSemidef_eq_sqrt_conjTranspose_mul hD
  have h2 : (U : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ =
      (CFC.sqrt D * (U : Matrix n n ℂ)ᴴ)ᴴ * (CFC.sqrt D * (U : Matrix n n ℂ)ᴴ) := by
    conv_lhs => rw [h1]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [h2]
  exact Matrix.posSemidef_conjTranspose_mul_self _
private lemma posSemidef_conjTranspose_unitary {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) {D : Matrix n n ℂ} (hD : D.PosSemidef) :
    ((U : Matrix n n ℂ)ᴴ * D * (U : Matrix n n ℂ)).PosSemidef := by
  have h1 := posSemidef_eq_sqrt_conjTranspose_mul hD
  have h2 : (U : Matrix n n ℂ)ᴴ * D * (U : Matrix n n ℂ) =
      (CFC.sqrt D * (U : Matrix n n ℂ))ᴴ * (CFC.sqrt D * (U : Matrix n n ℂ)) := by
    conv_lhs => rw [h1]
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [h2]
  exact Matrix.posSemidef_conjTranspose_mul_self _
private lemma conj_mul_self_eq_norm_sq (z : ℂ) : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
private lemma ofReal_nonneg_complex {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) :=
  Complex.le_def.mpr ⟨by simpa using hr, by simp⟩
private lemma posSemidef_dotProduct_nonneg {n : Type} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) (v : n → ℂ) :
    0 ≤ star v ⬝ᵥ (M *ᵥ v) := by
  have h := hM.2 (Finsupp.equivFunOnFinite.symm v)
  have heq : (Finsupp.equivFunOnFinite.symm v).sum
      (fun i xi => (Finsupp.equivFunOnFinite.symm v).sum fun j xj => star xi * M i j * xj) =
      star v ⬝ᵥ (M *ᵥ v) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    refine Finset.sum_congr rfl fun j _ => ?_
    change star (v i) * M i j * v j = star (v i) * (M i j * v j)
    ring
  rwa [← heq]
private lemma posSemidef_of_dotProduct_nonneg {n : Type} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hH : M.IsHermitian) (h : ∀ v : n → ℂ, 0 ≤ star v ⬝ᵥ (M *ᵥ v)) :
    M.PosSemidef := by
  refine ⟨hH, fun x => ?_⟩
  have heq : x.sum (fun i xi => x.sum fun j xj => star xi * M i j * xj) =
      star (x : n → ℂ) ⬝ᵥ (M *ᵥ (x : n → ℂ)) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [heq]
  exact h x
private lemma posSemidef_diag_re_nonneg {n : Type} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) (i : n) : 0 ≤ (M i i).re := by
  have h := hM.2 (Finsupp.single i 1)
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)] at h
  simp only [star_one, one_mul, mul_one] at h
  exact (Complex.le_def.mp h).1
private lemma trace_conj_unitary {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    ((U : Matrix n n ℂ) * A * (U : Matrix n n ℂ)ᴴ).trace = A.trace := by
  rw [Matrix.trace_mul_cycle, unitary_conjTranspose_mul, Matrix.one_mul]
private lemma trace_mul_posSemidef_re_nonneg {n : Type} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (Matrix.trace (A * B)).re := by
  have h1 := posSemidef_eq_sqrt_conjTranspose_mul hA
  have h2 := posSemidef_eq_sqrt_conjTranspose_mul hB
  let S := CFC.sqrt A
  let T := CFC.sqrt B
  have htr : Matrix.trace (A * B) = Matrix.trace ((T * Sᴴ)ᴴ * (T * Sᴴ)) := by
    rw [h1, h2, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Matrix.trace (Sᴴ * S * (Tᴴ * T))
        = Matrix.trace (Sᴴ * (S * (Tᴴ * T))) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace ((S * (Tᴴ * T)) * Sᴴ) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (S * Tᴴ * (T * Sᴴ)) := by simp only [Matrix.mul_assoc]
  have hpsd := Matrix.posSemidef_conjTranspose_mul_self (T * Sᴴ)
  rw [htr]
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => posSemidef_diag_re_nonneg hpsd i
private lemma traceNorm_eq_sum_abs_eigenvalues {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    traceNorm A = ∑ i, |hA.eigenvalues i| := by
  let U := hA.eigenvectorUnitary
  let D : Matrix n n ℂ := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
  let P : Matrix n n ℂ := (U : Matrix n n ℂ) *
    Matrix.diagonal (fun i => ((|hA.eigenvalues i| : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ
  have hspec : A = (U : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ := spectral_decomp hA
  have hP_psd : P.PosSemidef :=
    posSemidef_conj_unitary U (posSemidef_diagonal_ofReal (fun i => |hA.eigenvalues i|)
      (fun i => abs_nonneg _))
  have hP_sq : P * P = Aᴴ * A := by
    rw [hA.eq, hspec]
    dsimp only [P, D]
    calc ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => ((|hA.eigenvalues i| : ℝ) : ℂ)) *
            (U : Matrix n n ℂ)ᴴ) *
          ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => ((|hA.eigenvalues i| : ℝ) : ℂ)) *
            (U : Matrix n n ℂ)ᴴ)
        = (U : Matrix n n ℂ) * (Matrix.diagonal (fun i => ((|hA.eigenvalues i| : ℝ) : ℂ)) *
            ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
            Matrix.diagonal (fun i => ((|hA.eigenvalues i| : ℝ) : ℂ))) * (U : Matrix n n ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (U : Matrix n n ℂ) * (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
            ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
            Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))) * (U : Matrix n n ℂ)ᴴ := by
          rw [unitary_conjTranspose_mul, Matrix.mul_one, Matrix.mul_one,
            Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.diagonal_apply_eq, ← Complex.ofReal_mul, abs_mul_abs_self]
          · simp [Matrix.diagonal_apply_ne _ hij]
      _ = ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
            (U : Matrix n n ℂ)ᴴ) *
          ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
            (U : Matrix n n ℂ)ᴴ) := by
          simp only [Matrix.mul_assoc]
  have hsqrt : CFC.sqrt (Aᴴ * A) = P := by
    have hP0 : (0 : Matrix n n ℂ) ≤ P := Matrix.nonneg_iff_posSemidef.mpr hP_psd
    have hM0 : (0 : Matrix n n ℂ) ≤ Aᴴ * A :=
      Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self A)
    exact (CFC.sqrt_eq_iff (Aᴴ * A) P hM0 hP0).mpr hP_sq
  unfold traceNorm
  rw [hsqrt, trace_conj_unitary, Matrix.trace_diagonal]
  simp
private lemma aeval_conj_diagonal {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ) (p : Polynomial ℝ) :
    Polynomial.aeval ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ) p =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i => ((p.eval (d i) : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
  let A : Matrix n n ℂ := (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.eval_add, Complex.ofReal_add]
    rw [hp, hq, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  | monomial k c =>
    have hpow : ∀ m : ℕ, A ^ m =
        (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (((d i) ^ m : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
      intro m
      induction m with
      | zero =>
        simp [Matrix.diagonal_one, unitary_mul_conjTranspose]
      | succ m hm =>
        rw [pow_succ, hm]
        dsimp only [A]
        calc ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (((d i) ^ m : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ) *
              ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ)
            = (U : Matrix n n ℂ) * (Matrix.diagonal (fun i => (((d i) ^ m : ℝ) : ℂ)) *
                ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
                Matrix.diagonal (fun i => (d i : ℂ))) * (U : Matrix n n ℂ)ᴴ := by
              simp only [Matrix.mul_assoc]
          _ = _ := by
              rw [unitary_conjTranspose_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
              congr 2; ext i j
              by_cases hij : i = j
              · subst hij; simp [pow_succ, Complex.ofReal_mul]
              · simp [hij]
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
    change (c : ℂ) • A ^ k = _
    rw [hpow k, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp [Polynomial.eval_monomial, Complex.ofReal_mul]
    · simp [hij]
private lemma cfc_eval_eq_aeval {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsSelfAdjoint A) (p : Polynomial ℝ) :
    cfc (fun x => p.eval x) A = Polynomial.aeval A p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hcontp : ContinuousOn (fun x => p.eval x) (spectrum ℝ A) := p.continuous.continuousOn
    have hcontq : ContinuousOn (fun x => q.eval x) (spectrum ℝ A) := q.continuous.continuousOn
    simp only [Polynomial.eval_add, map_add]
    rw [cfc_add (hf := hcontp) (hg := hcontq), hp, hq]
  | monomial k c =>
    have hcont : ContinuousOn (fun x : ℝ => c * x ^ k) (spectrum ℝ A) :=
      (continuous_const.mul (continuous_pow k)).continuousOn
    have h1 : (fun x : ℝ => (Polynomial.monomial k c).eval x) = fun x => c * x ^ k := by
      ext x; simp [Polynomial.eval_monomial]
    rw [h1, cfc_const_mul c (fun x : ℝ => x ^ k) A (hf := (continuous_pow k).continuousOn),
      cfc_pow_id (R := ℝ) A k, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, Matrix.one_mul]
private lemma cfc_conj_diagonal {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ) (f : ℝ → ℝ) :
    cfc f ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ) =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (f (d i) : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
  let A : Matrix n n ℂ := (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ
  have hA_sa : IsSelfAdjoint A := by
    rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose]
    dsimp only [A]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose]
    simp only [Matrix.mul_assoc]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hspec : spectrum ℝ A ⊆ Set.range d := by
    intro x hx
    rw [spectrum.mem_iff] at hx
    by_contra hnot
    apply hx
    have hne : ∀ i, (x : ℂ) - (d i : ℂ) ≠ 0 := by
      intro i h0
      apply hnot
      exact ⟨i, Complex.ofReal_injective (sub_eq_zero.mp h0).symm⟩
    have halg : algebraMap ℝ (Matrix n n ℂ) x - A =
        (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (x : ℂ) - (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
      have h1 : algebraMap ℝ (Matrix n n ℂ) x =
          (U : Matrix n n ℂ) * Matrix.diagonal (fun _ : n => (x : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
        have hdiag : Matrix.diagonal (fun _ : n => (x : ℂ)) = (x : ℂ) • (1 : Matrix n n ℂ) := by
          ext i j; by_cases hij : i = j <;> simp [hij]
        rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, unitary_mul_conjTranspose,
          Algebra.algebraMap_eq_smul_one]
        rfl
      rw [h1]
      dsimp only [A]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    refine isUnit_iff_exists_inv.mpr ⟨(U : Matrix n n ℂ) *
      Matrix.diagonal (fun i => ((x : ℂ) - (d i : ℂ))⁻¹) * (U : Matrix n n ℂ)ᴴ, ?_⟩
    rw [halg]
    calc _ = (U : Matrix n n ℂ) * (Matrix.diagonal (fun i => (x : ℂ) - (d i : ℂ)) *
          ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
          Matrix.diagonal (fun i => ((x : ℂ) - (d i : ℂ))⁻¹)) * (U : Matrix n n ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [unitary_conjTranspose_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          have h1 : Matrix.diagonal (fun i => ((x : ℂ) - (d i : ℂ)) * ((x : ℂ) - (d i : ℂ))⁻¹) = 1 := by
            ext i j
            by_cases hij : i = j
            · subst hij; simp [mul_inv_cancel₀ (hne i)]
            · simp [hij]
          rw [h1, Matrix.mul_one, unitary_mul_conjTranspose]

  let s : Finset ℝ := Finset.univ.image d
  let p : Polynomial ℝ :=
    ∑ x ∈ s, Polynomial.C (f x) *
      ∏ y ∈ s.erase x, Polynomial.C ((x - y)⁻¹) * (Polynomial.X - Polynomial.C y)
  have hp_eq : ∀ x ∈ s, p.eval x = f x := by
    intro x hx
    dsimp only [p]
    rw [Polynomial.eval_finset_sum]
    rw [Finset.sum_eq_single x]
    · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      have hprod : ∏ y ∈ s.erase x, (Polynomial.C (x - y)⁻¹ * (Polynomial.X - Polynomial.C y)).eval x = 1 := by
        refine Finset.prod_eq_one fun y hy => ?_
        have hxy : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hy).1)
        simp [inv_mul_cancel₀ hxy]
      rw [hprod, mul_one]
    · intro z hz hzx
      rw [Polynomial.eval_mul, Polynomial.eval_prod]
      have hx_mem : x ∈ s.erase z := Finset.mem_erase.mpr ⟨Ne.symm hzx, hx⟩
      have h0 : ∏ y ∈ s.erase z, (Polynomial.C (z - y)⁻¹ * (Polynomial.X - Polynomial.C y)).eval x = 0 :=
        Finset.prod_eq_zero hx_mem (by simp)
      rw [h0, mul_zero]
    · intro hnot; exact absurd hx hnot
  have hcongr : Set.EqOn f (fun x => p.eval x) (spectrum ℝ A) := by
    intro x hx
    obtain ⟨i, rfl⟩ := hspec hx
    exact (hp_eq (d i) (Finset.mem_image_of_mem d (Finset.mem_univ i))).symm
  have hcfc : cfc f A = cfc (fun x => p.eval x) A := cfc_congr hcongr
  rw [show ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ) = A from rfl,
    hcfc, cfc_eval_eq_aeval hA_sa p, aeval_conj_diagonal]
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij
    simp [hp_eq (d i) (Finset.mem_image_of_mem d (Finset.mem_univ i))]
  · simp [hij]
private noncomputable def natEntropy {n : Type} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) : ℝ :=
  -(Matrix.trace (ρ * cfc Real.log ρ)).re
private lemma natEntropy_conj_diagonal {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ) :
    natEntropy ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ) =
      ∑ i, Real.negMulLog (d i) := by
  unfold natEntropy
  rw [cfc_conj_diagonal]
  have hmul : ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ) *
      ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (Real.log (d i) : ℂ)) * (U : Matrix n n ℂ)ᴴ) =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i => ((d i * Real.log (d i) : ℝ) : ℂ)) *
        (U : Matrix n n ℂ)ᴴ := by
    calc _ = (U : Matrix n n ℂ) * (Matrix.diagonal (fun i => (d i : ℂ)) *
          ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
          Matrix.diagonal (fun i => (Real.log (d i) : ℂ))) * (U : Matrix n n ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [unitary_conjTranspose_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp [Complex.ofReal_mul]
          · simp [hij]
  rw [hmul, trace_conj_unitary, Matrix.trace_diagonal]
  simp only [Complex.re_sum, Complex.ofReal_re, ← Finset.sum_neg_distrib, Real.negMulLog, neg_mul]
private lemma vonNeumann_eq_natEntropy_div_log_two {n : Type} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) :
    vonNeumann ρ = natEntropy ρ / Real.log 2 := by
  let U := hρ.eigenvectorUnitary
  have hspec := spectral_decomp hρ
  conv_lhs => rw [hspec]
  conv_rhs => rw [hspec]
  rw [natEntropy_conj_diagonal]
  unfold vonNeumann
  rw [cfc_conj_diagonal]
  have hmul : ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) * (U : Matrix n n ℂ)ᴴ) *
      ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (Real.logb 2 (hρ.eigenvalues i) : ℂ)) *
        (U : Matrix n n ℂ)ᴴ) =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i => ((hρ.eigenvalues i * Real.logb 2 (hρ.eigenvalues i) : ℝ) : ℂ)) *
        (U : Matrix n n ℂ)ᴴ := by
    calc _ = (U : Matrix n n ℂ) * (Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) *
          ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
          Matrix.diagonal (fun i => (Real.logb 2 (hρ.eigenvalues i) : ℂ))) * (U : Matrix n n ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [unitary_conjTranspose_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp [Complex.ofReal_mul]
          · simp [hij]
  rw [hmul, trace_conj_unitary, Matrix.trace_diagonal]
  simp only [Complex.re_sum, Complex.ofReal_re, ← Finset.sum_neg_distrib, Finset.sum_div,
    Real.logb, Real.negMulLog]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring
private lemma sum_negMulLog_diag_ge_natEntropy {n : Type} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (U : Matrix.unitaryGroup n ℂ) :
    natEntropy ρ ≤ ∑ i, Real.negMulLog (((U : Matrix n n ℂ)ᴴ * ρ * (U : Matrix n n ℂ)) i i).re := by
  let V := hρ.isHermitian.eigenvectorUnitary
  let μ := hρ.isHermitian.eigenvalues
  have hspec : ρ = (V : Matrix n n ℂ) * Matrix.diagonal (fun j => (μ j : ℂ)) * (V : Matrix n n ℂ)ᴴ :=
    spectral_decomp hρ.isHermitian
  conv_lhs => rw [hspec]
  conv_rhs => rw [hspec]
  rw [natEntropy_conj_diagonal]
  let W : Matrix n n ℂ := (U : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ)
  have hWW : W * Wᴴ = 1 := by
    dsimp only [W]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc (U : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ) * ((V : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ))
        = (U : Matrix n n ℂ)ᴴ * ((V : Matrix n n ℂ) * (V : Matrix n n ℂ)ᴴ) * (U : Matrix n n ℂ) := by
          simp only [Matrix.mul_assoc]
      _ = (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) := by
          rw [unitary_mul_conjTranspose, Matrix.mul_one]
      _ = 1 := unitary_conjTranspose_mul U
  have hWhW : Wᴴ * W = 1 := by
    dsimp only [W]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc (V : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) * ((U : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ))
        = (V : Matrix n n ℂ)ᴴ * ((U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ) * (V : Matrix n n ℂ) := by
          simp only [Matrix.mul_assoc]
      _ = (V : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ) := by
          rw [unitary_mul_conjTranspose, Matrix.mul_one]
      _ = 1 := unitary_conjTranspose_mul V
  have hrow : ∀ i, ∑ j, ‖W i j‖ ^ 2 = 1 := by
    intro i
    have h := congr_arg Complex.re (congr_fun (congr_fun hWW i) i)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Complex.one_re,
      Complex.re_sum] at h
    convert h using 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hcol : ∀ j, ∑ i, ‖W i j‖ ^ 2 = 1 := by
    intro j
    have h := congr_arg Complex.re (congr_fun (congr_fun hWhW j) j)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Complex.one_re,
      Complex.re_sum] at h
    convert h using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, conj_mul_self_eq_norm_sq, Complex.ofReal_re]
  have hdiag : ∀ i, (((U : Matrix n n ℂ)ᴴ *
      ((V : Matrix n n ℂ) * Matrix.diagonal (fun j => (μ j : ℂ)) * (V : Matrix n n ℂ)ᴴ) *
      (U : Matrix n n ℂ)) i i).re = ∑ j, ‖W i j‖ ^ 2 * μ j := by
    intro i
    have hmat : (U : Matrix n n ℂ)ᴴ *
        ((V : Matrix n n ℂ) * Matrix.diagonal (fun j => (μ j : ℂ)) * (V : Matrix n n ℂ)ᴴ) *
        (U : Matrix n n ℂ) = W * Matrix.diagonal (fun j => (μ j : ℂ)) * Wᴴ := by
      dsimp only [W]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [hmat, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_right_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hμ_nonneg : ∀ j, 0 ≤ μ j := fun j => hρ.eigenvalues_nonneg j
  have hstep : ∀ i, ∑ j, ‖W i j‖ ^ 2 * Real.negMulLog (μ j) ≤
      Real.negMulLog ((((U : Matrix n n ℂ)ᴴ *
        ((V : Matrix n n ℂ) * Matrix.diagonal (fun j => (μ j : ℂ)) * (V : Matrix n n ℂ)ᴴ) *
        (U : Matrix n n ℂ)) i i).re) := by
    intro i
    rw [hdiag i]
    exact Real.concaveOn_negMulLog.le_map_sum
      (fun j _ => sq_nonneg _) (hrow i) (fun j _ => hμ_nonneg j)
  calc ∑ j, Real.negMulLog (μ j)
      = ∑ j, (∑ i, ‖W i j‖ ^ 2) * Real.negMulLog (μ j) := by
        refine Finset.sum_congr rfl fun j _ => by rw [hcol j, one_mul]
    _ = ∑ i, ∑ j, ‖W i j‖ ^ 2 * Real.negMulLog (μ j) := by
        simp_rw [Finset.sum_mul]
        exact Finset.sum_comm
    _ ≤ ∑ i, Real.negMulLog ((((U : Matrix n n ℂ)ᴴ *
          ((V : Matrix n n ℂ) * Matrix.diagonal (fun j => (μ j : ℂ)) * (V : Matrix n n ℂ)ᴴ) *
          (U : Matrix n n ℂ)) i i).re) := Finset.sum_le_sum fun i _ => hstep i
private lemma natEntropy_concave {n : Type} [Fintype n] [DecidableEq n]
    {ρ₁ ρ₂ : Matrix n n ℂ} (hρ₁ : ρ₁.PosSemidef) (hρ₂ : ρ₂.PosSemidef)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * natEntropy ρ₁ + (1 - p) * natEntropy ρ₂ ≤
      natEntropy ((p : ℂ) • ρ₁ + ((1 - p : ℝ) : ℂ) • ρ₂) := by
  let ρ : Matrix n n ℂ := (p : ℂ) • ρ₁ + ((1 - p : ℝ) : ℂ) • ρ₂
  have hρ : ρ.PosSemidef :=
    (hρ₁.smul (ofReal_nonneg_complex hp0)).add
      (hρ₂.smul (ofReal_nonneg_complex (sub_nonneg.mpr hp1)))
  let U := hρ.isHermitian.eigenvectorUnitary
  have hspec := spectral_decomp hρ.isHermitian
  have hdiag : ∀ i, hρ.isHermitian.eigenvalues i =
      p * (((U : Matrix n n ℂ)ᴴ * ρ₁ * (U : Matrix n n ℂ)) i i).re +
      (1 - p) * (((U : Matrix n n ℂ)ᴴ * ρ₂ * (U : Matrix n n ℂ)) i i).re := by
    intro i
    have h1 : (U : Matrix n n ℂ)ᴴ * ρ * (U : Matrix n n ℂ) =
        Matrix.diagonal (fun j => (hρ.isHermitian.eigenvalues j : ℂ)) := by
      calc (U : Matrix n n ℂ)ᴴ * ρ * (U : Matrix n n ℂ)
          = (U : Matrix n n ℂ)ᴴ * ((U : Matrix n n ℂ) *
              Matrix.diagonal (fun j => (hρ.isHermitian.eigenvalues j : ℂ)) * (U : Matrix n n ℂ)ᴴ) *
              (U : Matrix n n ℂ) := by rw [← hspec]
        _ = ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
              Matrix.diagonal (fun j => (hρ.isHermitian.eigenvalues j : ℂ)) *
              ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [unitary_conjTranspose_mul, Matrix.one_mul, Matrix.mul_one]
    have h2 : (U : Matrix n n ℂ)ᴴ * ρ * (U : Matrix n n ℂ) =
        (p : ℂ) • ((U : Matrix n n ℂ)ᴴ * ρ₁ * (U : Matrix n n ℂ)) +
        ((1 - p : ℝ) : ℂ) • ((U : Matrix n n ℂ)ᴴ * ρ₂ * (U : Matrix n n ℂ)) := by
      dsimp only [ρ]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul]
    have h3 := congr_arg Complex.re (congr_fun (congr_fun (h1.symm.trans h2) i) i)
    simpa using h3
  have hdiag_nonneg : ∀ (M : Matrix n n ℂ), M.PosSemidef → ∀ i,
      0 ≤ (((U : Matrix n n ℂ)ᴴ * M * (U : Matrix n n ℂ)) i i).re :=
    fun M hM i => posSemidef_diag_re_nonneg (posSemidef_conjTranspose_unitary U hM) i
  have hne : natEntropy ρ = ∑ i, Real.negMulLog (hρ.isHermitian.eigenvalues i) := by
    conv_lhs => rw [hspec]
    exact natEntropy_conj_diagonal U hρ.isHermitian.eigenvalues
  change p * natEntropy ρ₁ + (1 - p) * natEntropy ρ₂ ≤ natEntropy ρ
  rw [hne]
  have hle₁ := sum_negMulLog_diag_ge_natEntropy hρ₁ U
  have hle₂ := sum_negMulLog_diag_ge_natEntropy hρ₂ U
  calc p * natEntropy ρ₁ + (1 - p) * natEntropy ρ₂
      ≤ p * ∑ i, Real.negMulLog (((U : Matrix n n ℂ)ᴴ * ρ₁ * (U : Matrix n n ℂ)) i i).re +
        (1 - p) * ∑ i, Real.negMulLog (((U : Matrix n n ℂ)ᴴ * ρ₂ * (U : Matrix n n ℂ)) i i).re := by
        gcongr
    _ = ∑ i, (p * Real.negMulLog (((U : Matrix n n ℂ)ᴴ * ρ₁ * (U : Matrix n n ℂ)) i i).re +
        (1 - p) * Real.negMulLog (((U : Matrix n n ℂ)ᴴ * ρ₂ * (U : Matrix n n ℂ)) i i).re) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    _ ≤ ∑ i, Real.negMulLog (hρ.isHermitian.eigenvalues i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hdiag i]
        exact Real.concaveOn_negMulLog.2 (hdiag_nonneg ρ₁ hρ₁ i) (hdiag_nonneg ρ₂ hρ₂ i)
          hp0 (sub_nonneg.mpr hp1) (by ring)
private lemma isUnit_of_conj_unitary_pos {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ) (hd : ∀ i, 0 < d i) :
    IsUnit ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ) := by
  refine isUnit_iff_exists_inv.mpr ⟨(U : Matrix n n ℂ) *
    Matrix.diagonal (fun i => (((d i)⁻¹ : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ, ?_⟩
  calc _ = (U : Matrix n n ℂ) * (Matrix.diagonal (fun i => (d i : ℂ)) *
        ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
        Matrix.diagonal (fun i => (((d i)⁻¹ : ℝ) : ℂ))) * (U : Matrix n n ℂ)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [unitary_conjTranspose_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        have h1 : Matrix.diagonal (fun i => (d i : ℂ) * (((d i)⁻¹ : ℝ) : ℂ)) = 1 := by
          ext i j
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul,
              mul_inv_cancel₀ (hd i).ne', Complex.ofReal_one]
          · simp [hij]
        rw [h1, Matrix.mul_one, unitary_mul_conjTranspose]
private lemma one_sub_conjTranspose_mul_posSemidef {n : Type} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : (1 - M * Mᴴ).PosSemidef) :
    (1 - Mᴴ * M).PosSemidef := by
  refine posSemidef_of_dotProduct_nonneg
    (Matrix.isHermitian_one.sub (Matrix.posSemidef_conjTranspose_mul_self M).isHermitian) ?_
  intro v
  let w := M *ᵥ v
  have hnorm : ∀ u : n → ℂ, (star u ⬝ᵥ u).re = ∑ i, ‖u i‖ ^ 2 := fun u => by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conj_mul_self_eq_norm_sq, Complex.ofReal_re]
  have hMw : (star w ⬝ᵥ ((M * Mᴴ) *ᵥ w)).re ≤ (star w ⬝ᵥ w).re := by
    have h := posSemidef_dotProduct_nonneg hM w
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at h
    have hre := (Complex.le_def.mp h).1
    simp only [Complex.sub_re, Complex.zero_re] at hre
    linarith
  have hMhw : ∑ i, ‖(Mᴴ *ᵥ w) i‖ ^ 2 ≤ ∑ i, ‖w i‖ ^ 2 := by
    have heq : star w ⬝ᵥ ((M * Mᴴ) *ᵥ w) = star (Mᴴ *ᵥ w) ⬝ᵥ (Mᴴ *ᵥ w) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      congr 1; ext i
      simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
    rw [heq, hnorm, hnorm] at hMw
    exact hMw
  have hww : ∑ i, ‖w i‖ ^ 2 = (star v ⬝ᵥ (Mᴴ *ᵥ w)).re := by
    have heq : star w ⬝ᵥ w = star v ⬝ᵥ (Mᴴ *ᵥ w) := by
      change star (M *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ (Mᴴ *ᵥ w)
      simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
        Finset.mul_sum, Finset.sum_mul, star_sum, star_mul']
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [← hnorm, heq]
  have hcs : (star v ⬝ᵥ (Mᴴ *ᵥ w)).re ≤
      Real.sqrt (∑ i, ‖v i‖ ^ 2) * Real.sqrt (∑ i, ‖(Mᴴ *ᵥ w) i‖ ^ 2) := by
    have h1 : (star v ⬝ᵥ (Mᴴ *ᵥ w)).re ≤ ∑ i, ‖v i‖ * ‖(Mᴴ *ᵥ w) i‖ := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      calc (star (v i) * (Mᴴ *ᵥ w) i).re
          ≤ ‖star (v i) * (Mᴴ *ᵥ w) i‖ := Complex.re_le_norm _
        _ = ‖v i‖ * ‖(Mᴴ *ᵥ w) i‖ := by rw [norm_mul, norm_star]
    exact h1.trans (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖v i‖)
      (fun i => ‖(Mᴴ *ᵥ w) i‖))
  have hsq : ∑ i, ‖w i‖ ^ 2 ≤ ∑ i, ‖v i‖ ^ 2 := by
    by_cases hw0 : ∑ i, ‖w i‖ ^ 2 = 0
    · rw [hw0]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · have hw_pos : 0 < ∑ i, ‖w i‖ ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hw0)
      have hsqrt_pos : 0 < Real.sqrt (∑ i, ‖w i‖ ^ 2) := Real.sqrt_pos.mpr hw_pos
      have hbound : ∑ i, ‖w i‖ ^ 2 ≤
          Real.sqrt (∑ i, ‖v i‖ ^ 2) * Real.sqrt (∑ i, ‖w i‖ ^ 2) := by
        calc ∑ i, ‖w i‖ ^ 2
            = (star v ⬝ᵥ (Mᴴ *ᵥ w)).re := hww
          _ ≤ Real.sqrt (∑ i, ‖v i‖ ^ 2) * Real.sqrt (∑ i, ‖(Mᴴ *ᵥ w) i‖ ^ 2) := hcs
          _ ≤ Real.sqrt (∑ i, ‖v i‖ ^ 2) * Real.sqrt (∑ i, ‖w i‖ ^ 2) := by gcongr
      have hsqrt_le : Real.sqrt (∑ i, ‖w i‖ ^ 2) ≤ Real.sqrt (∑ i, ‖v i‖ ^ 2) := by
        have : Real.sqrt (∑ i, ‖w i‖ ^ 2) * Real.sqrt (∑ i, ‖w i‖ ^ 2) ≤
            Real.sqrt (∑ i, ‖v i‖ ^ 2) * Real.sqrt (∑ i, ‖w i‖ ^ 2) := by
          rwa [Real.mul_self_sqrt hw_pos.le]
        exact le_of_mul_le_mul_right this hsqrt_pos
      rwa [Real.sqrt_le_sqrt_iff (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsqrt_le
  have hgoal_eq : star v ⬝ᵥ ((1 - Mᴴ * M) *ᵥ v) =
      (((∑ i, ‖v i‖ ^ 2) - (∑ i, ‖w i‖ ^ 2) : ℝ) : ℂ) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    have h1 : star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun i _ => conj_mul_self_eq_norm_sq (v i)
    have h2 : star v ⬝ᵥ ((Mᴴ * M) *ᵥ v) = ((∑ i, ‖w i‖ ^ 2 : ℝ) : ℂ) := by
      have heq : star v ⬝ᵥ ((Mᴴ * M) *ᵥ v) = star w ⬝ᵥ w := by
        dsimp only [w]
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        congr 1; ext i
        simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
      rw [heq]
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun i _ => conj_mul_self_eq_norm_sq (w i)
    rw [h1, h2, Complex.ofReal_sub]
  rw [hgoal_eq]
  exact ofReal_nonneg_complex (sub_nonneg.mpr hsq)
private lemma inv_sub_inv_posSemidef {n : Type} [Fintype n] [DecidableEq n]
    {A C : Matrix n n ℂ} (hA : A.PosSemidef) (hAu : IsUnit A)
    (hC : C.PosSemidef) (hCu : IsUnit C) (hAC : (C - A).PosSemidef) :
    (A⁻¹ - C⁻¹).PosSemidef := by
  let S := CFC.sqrt C
  let T := CFC.sqrt A
  have hSH : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)).isHermitian.eq
  have hTH : Tᴴ = T := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have hSS : S * S = C := CFC.sqrt_mul_sqrt_self C (Matrix.nonneg_iff_posSemidef.mpr hC)
  have hTT : T * T = A := CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.mpr hA)
  have hS_unit : IsUnit S := isUnit_of_mul_isUnit_left (by rwa [hSS])
  have hT_unit : IsUnit T := isUnit_of_mul_isUnit_left (by rwa [hTT])
  have hS_det : IsUnit S.det := hS_unit.map Matrix.detMonoidHom
  have hT_det : IsUnit T.det := hT_unit.map Matrix.detMonoidHom
  have hSinvH : (S⁻¹)ᴴ = S⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hSH]
  have hTinvH : (T⁻¹)ᴴ = T⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hTH]
  let M : Matrix n n ℂ := S⁻¹ * T
  have hMMH : (1 - M * Mᴴ).PosSemidef := by
    have heq : 1 - M * Mᴴ = (S⁻¹)ᴴ * (C - A) * S⁻¹ := by
      dsimp only [M]
      rw [Matrix.conjTranspose_mul, hTH, hSinvH, Matrix.mul_sub, Matrix.sub_mul, ← hSS, ← hTT]
      have h1 : S⁻¹ * (S * S) * S⁻¹ = 1 := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hS_det, Matrix.one_mul,
          Matrix.mul_nonsing_inv _ hS_det]
      rw [h1]
      simp only [Matrix.mul_assoc]
    rw [heq]
    have h1 := posSemidef_eq_sqrt_conjTranspose_mul hAC
    have h2 : (S⁻¹)ᴴ * (C - A) * S⁻¹ = (CFC.sqrt (C - A) * S⁻¹)ᴴ * (CFC.sqrt (C - A) * S⁻¹) := by
      conv_lhs => rw [h1]
      rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [h2]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hMHM : (1 - Mᴴ * M).PosSemidef := one_sub_conjTranspose_mul_posSemidef hMMH
  have hCinv : C⁻¹ = S⁻¹ * S⁻¹ := by
    have h : (S⁻¹ * S⁻¹) * C = 1 := by
      rw [← hSS, Matrix.mul_assoc, ← Matrix.mul_assoc S⁻¹ S S, Matrix.nonsing_inv_mul _ hS_det,
        Matrix.one_mul, Matrix.nonsing_inv_mul _ hS_det]
    exact Matrix.inv_eq_left_inv h
  have hAinv : A⁻¹ = T⁻¹ * T⁻¹ := by
    have h : (T⁻¹ * T⁻¹) * A = 1 := by
      rw [← hTT, Matrix.mul_assoc, ← Matrix.mul_assoc T⁻¹ T T, Matrix.nonsing_inv_mul _ hT_det,
        Matrix.one_mul, Matrix.nonsing_inv_mul _ hT_det]
    exact Matrix.inv_eq_left_inv h
  have hfinal : A⁻¹ - C⁻¹ = (T⁻¹)ᴴ * (1 - Mᴴ * M) * T⁻¹ := by
    dsimp only [M]
    rw [hTinvH, Matrix.conjTranspose_mul, hTH, hSinvH, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, ← hAinv]
    congr 1
    rw [hCinv]
    calc S⁻¹ * S⁻¹
        = (T⁻¹ * T) * (S⁻¹ * S⁻¹) * (T * T⁻¹) := by
          rw [Matrix.nonsing_inv_mul _ hT_det, Matrix.mul_nonsing_inv _ hT_det,
            Matrix.one_mul, Matrix.mul_one]
      _ = T⁻¹ * (T * S⁻¹ * (S⁻¹ * T)) * T⁻¹ := by simp only [Matrix.mul_assoc]
  rw [hfinal]
  have h1 := posSemidef_eq_sqrt_conjTranspose_mul hMHM
  have h2 : (T⁻¹)ᴴ * (1 - Mᴴ * M) * T⁻¹ =
      (CFC.sqrt (1 - Mᴴ * M) * T⁻¹)ᴴ * (CFC.sqrt (1 - Mᴴ * M) * T⁻¹) := by
    symm
    rw [Matrix.conjTranspose_mul]
    calc (T⁻¹)ᴴ * (CFC.sqrt (1 - Mᴴ * M))ᴴ * (CFC.sqrt (1 - Mᴴ * M) * T⁻¹)
        = (T⁻¹)ᴴ * ((CFC.sqrt (1 - Mᴴ * M))ᴴ * CFC.sqrt (1 - Mᴴ * M)) * T⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = (T⁻¹)ᴴ * (1 - Mᴴ * M) * T⁻¹ := by rw [← h1]
  rw [h2]
  exact Matrix.posSemidef_conjTranspose_mul_self _
private lemma inv_conj_diagonal {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ) (hd : ∀ i, 0 < d i) :
    ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ)⁻¹ =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (((d i)⁻¹ : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
  refine Matrix.inv_eq_left_inv ?_
  calc ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (((d i)⁻¹ : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ) *
        ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ)
      = (U : Matrix n n ℂ) * (Matrix.diagonal (fun i => (((d i)⁻¹ : ℝ) : ℂ)) *
          ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
          Matrix.diagonal (fun i => (d i : ℂ))) * (U : Matrix n n ℂ)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [unitary_conjTranspose_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        have h1 : Matrix.diagonal (fun i => (((d i)⁻¹ : ℝ) : ℂ) * (d i : ℂ)) = 1 := by
          ext i j
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul,
              inv_mul_cancel₀ (hd i).ne', Complex.ofReal_one]
          · simp [hij]
        rw [h1, Matrix.mul_one, unitary_mul_conjTranspose]
private lemma integral_inv_sub_inv (m R : ℝ) (hm : 0 < m) (hR : 0 ≤ R) :
    ∫ t in (0 : ℝ)..R, (1 / (1 + t) - 1 / (m + t)) =
      Real.log m - Real.log ((m + R) / (1 + R)) := by
  let F : ℝ → ℝ := fun t => Real.log (1 + t) - Real.log (m + t)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) R,
      HasDerivAt F (1 / (1 + t) - 1 / (m + t)) t := by
    intro t ht
    rw [Set.uIcc_of_le hR] at ht
    have h1 : 1 + t ≠ 0 := by linarith [ht.1]
    have h2 : m + t ≠ 0 := by linarith [ht.1]
    have hd1 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + t)) t := by
      have := (hasDerivAt_id t).const_add 1
      simpa [one_div] using this.log h1
    have hd2 : HasDerivAt (fun x => Real.log (m + x)) (1 / (m + t)) t := by
      have := (hasDerivAt_id t).const_add m
      simpa [one_div] using this.log h2
    exact hd1.sub hd2
  have hint : IntervalIntegrable (fun t => 1 / (1 + t) - 1 / (m + t)) MeasureTheory.volume 0 R := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hR]
    refine ContinuousOn.sub ?_ ?_
    · refine continuousOn_const.div (continuousOn_const.add continuousOn_id) ?_
      intro t ht; linarith [ht.1]
    · refine continuousOn_const.div (continuousOn_const.add continuousOn_id) ?_
      intro t ht; linarith [ht.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  rw [add_zero, add_zero, Real.log_one, zero_sub,
    Real.log_div (by linarith) (by linarith)]
  ring
private lemma tendsto_log_ratio (m : ℝ) (hm : 0 < m) :
    Tendsto (fun R : ℝ => Real.log ((m + R) / (1 + R))) atTop (𝓝 0) := by
  have hratio : Tendsto (fun R : ℝ => (m + R) / (1 + R)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun R : ℝ => (m / R + 1) / (1 / R + 1)) atTop (𝓝 ((0 + 1) / (0 + 1))) := by
      refine Tendsto.div ?_ ?_ (by norm_num)
      · exact (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
      · exact (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
    simp only [zero_add, div_one] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    field_simp [hR.ne']
  have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
  simpa [Function.comp_def, Real.log_one] using hcomp
private lemma cfc_log_sub_posSemidef {n : Type} [Fintype n] [DecidableEq n]
    (UA UC : Matrix.unitaryGroup n ℂ) (a c : n → ℝ)
    (ha_pos : ∀ i, 0 < a i) (hc_pos : ∀ i, 0 < c i)
    (hAC : ((UC : Matrix n n ℂ) * Matrix.diagonal (fun i => (c i : ℂ)) * (UC : Matrix n n ℂ)ᴴ -
            (UA : Matrix n n ℂ) * Matrix.diagonal (fun i => (a i : ℂ)) * (UA : Matrix n n ℂ)ᴴ).PosSemidef) :
    (cfc Real.log ((UC : Matrix n n ℂ) * Matrix.diagonal (fun i => (c i : ℂ)) * (UC : Matrix n n ℂ)ᴴ) -
     cfc Real.log ((UA : Matrix n n ℂ) * Matrix.diagonal (fun i => (a i : ℂ)) * (UA : Matrix n n ℂ)ᴴ)).PosSemidef := by
  let A : Matrix n n ℂ := (UA : Matrix n n ℂ) * Matrix.diagonal (fun i => (a i : ℂ)) * (UA : Matrix n n ℂ)ᴴ
  let C : Matrix n n ℂ := (UC : Matrix n n ℂ) * Matrix.diagonal (fun i => (c i : ℂ)) * (UC : Matrix n n ℂ)ᴴ
  have hlogA : cfc Real.log A =
      (UA : Matrix n n ℂ) * Matrix.diagonal (fun i => (Real.log (a i) : ℂ)) * (UA : Matrix n n ℂ)ᴴ :=
    cfc_conj_diagonal UA a Real.log
  have hlogC : cfc Real.log C =
      (UC : Matrix n n ℂ) * Matrix.diagonal (fun i => (Real.log (c i) : ℂ)) * (UC : Matrix n n ℂ)ᴴ :=
    cfc_conj_diagonal UC c Real.log
  have hH_diag : ∀ (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ),
      ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ).IsHermitian := by
    intro U d
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose]
    simp only [Matrix.mul_assoc]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  refine posSemidef_of_dotProduct_nonneg (by rw [hlogC, hlogA]; exact (hH_diag UC _).sub (hH_diag UA _)) ?_
  intro v
  have hquad : ∀ (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ),
      star v ⬝ᵥ (((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) *
        (U : Matrix n n ℂ)ᴴ) *ᵥ v) =
      ((∑ i, ‖((U : Matrix n n ℂ)ᴴ *ᵥ v) i‖ ^ 2 * d i : ℝ) : ℂ) := by
    intro U d
    let w := (U : Matrix n n ℂ)ᴴ *ᵥ v
    have h1 : ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) *
        (U : Matrix n n ℂ)ᴴ) *ᵥ v = (U : Matrix n n ℂ) *ᵥ (Matrix.diagonal (fun i => (d i : ℂ)) *ᵥ w) := by
      simp only [w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1, Matrix.dotProduct_mulVec]
    have h2 : (star v ᵥ* (U : Matrix n n ℂ)) = star w := by
      ext i
      simp [w, Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
    rw [h2]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, mul_right_comm, conj_mul_self_eq_norm_sq, Complex.ofReal_mul]
  change 0 ≤ star v ⬝ᵥ ((cfc Real.log C - cfc Real.log A) *ᵥ v)
  rw [Matrix.sub_mulVec, dotProduct_sub, hlogC, hlogA, hquad, hquad, ← Complex.ofReal_sub]
  refine ofReal_nonneg_complex (sub_nonneg.mpr ?_)
  let wA := fun i => ‖((UA : Matrix n n ℂ)ᴴ *ᵥ v) i‖ ^ 2
  let wC := fun i => ‖((UC : Matrix n n ℂ)ᴴ *ᵥ v) i‖ ^ 2
  have hsum_eq : ∑ i, wA i = ∑ i, wC i := by
    have h1 : ∀ (U : Matrix.unitaryGroup n ℂ),
        ∑ i, ‖((U : Matrix n n ℂ)ᴴ *ᵥ v) i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
      intro U
      have h := hquad U (fun _ => 1)
      have hU' : (U : Matrix n n ℂ) * Matrix.diagonal (fun _ : n => ((1 : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ = 1 := by
        simp [Matrix.diagonal_one, unitary_mul_conjTranspose]
      rw [hU', Matrix.one_mulVec] at h
      have hre := congr_arg Complex.re h
      simp only [Complex.ofReal_re, mul_one] at hre
      rw [← hre]
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [conj_mul_self_eq_norm_sq, Complex.ofReal_re]
    rw [h1 UA, h1 UC]
  have hadd_smul : ∀ (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ) (t : ℝ),
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ + (t : ℂ) • 1 =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i => ((d i + t : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
    intro U d t
    have h1 : (t : ℂ) • (1 : Matrix n n ℂ) =
        (U : Matrix n n ℂ) * Matrix.diagonal (fun _ : n => (t : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
      have : Matrix.diagonal (fun _ : n => (t : ℂ)) = (t : ℂ) • (1 : Matrix n n ℂ) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [this, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, unitary_mul_conjTranspose]
    rw [h1, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp [Complex.ofReal_add]
    · simp [hij]
  have hpt : ∀ t : ℝ, 0 ≤ t →
      ∑ i, wA i * (1 / (1 + t) - 1 / (a i + t)) ≤
      ∑ i, wC i * (1 / (1 + t) - 1 / (c i + t)) := by
    intro t ht
    have hAt : A + (t : ℂ) • 1 =
        (UA : Matrix n n ℂ) * Matrix.diagonal (fun i => ((a i + t : ℝ) : ℂ)) * (UA : Matrix n n ℂ)ᴴ :=
      hadd_smul UA a t
    have hCt : C + (t : ℂ) • 1 =
        (UC : Matrix n n ℂ) * Matrix.diagonal (fun i => ((c i + t : ℝ) : ℂ)) * (UC : Matrix n n ℂ)ᴴ :=
      hadd_smul UC c t
    have hAt_psd : (A + (t : ℂ) • 1).PosSemidef := by
      rw [hAt]; exact posSemidef_conj_unitary UA (posSemidef_diagonal_ofReal _ fun i => by linarith [ha_pos i])
    have hCt_psd : (C + (t : ℂ) • 1).PosSemidef := by
      rw [hCt]; exact posSemidef_conj_unitary UC (posSemidef_diagonal_ofReal _ fun i => by linarith [hc_pos i])
    have hAt_u : IsUnit (A + (t : ℂ) • 1) := by
      rw [hAt]; exact isUnit_of_conj_unitary_pos UA _ (fun i => by linarith [ha_pos i])
    have hCt_u : IsUnit (C + (t : ℂ) • 1) := by
      rw [hCt]; exact isUnit_of_conj_unitary_pos UC _ (fun i => by linarith [hc_pos i])
    have hsub_t : ((C + (t : ℂ) • 1) - (A + (t : ℂ) • 1)).PosSemidef := by
      simpa [A, C, add_sub_add_right_eq_sub] using hAC
    have hinv := inv_sub_inv_posSemidef hAt_psd hAt_u hCt_psd hCt_u hsub_t
    have hinv_v := posSemidef_dotProduct_nonneg hinv v
    rw [Matrix.sub_mulVec, dotProduct_sub, hAt, hCt,
      inv_conj_diagonal UA _ (fun i => by linarith [ha_pos i]),
      inv_conj_diagonal UC _ (fun i => by linarith [hc_pos i]),
      hquad UA (fun i => (a i + t)⁻¹), hquad UC (fun i => (c i + t)⁻¹),
      ← Complex.ofReal_sub] at hinv_v
    have hinv_re : ∑ i, wC i * (c i + t)⁻¹ ≤ ∑ i, wA i * (a i + t)⁻¹ := by
      have := (Complex.le_def.mp hinv_v).1
      simp only [Complex.ofReal_re, Complex.zero_re] at this
      linarith
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_eq, one_div]
    linarith
  have hR_le : ∀ R : ℝ, 0 ≤ R →
      ∑ i, wA i * (Real.log (a i) - Real.log ((a i + R) / (1 + R))) ≤
      ∑ i, wC i * (Real.log (c i) - Real.log ((c i + R) / (1 + R))) := by
    intro R hR
    have hint_side : ∀ (w d : n → ℝ), (∀ i, 0 < d i) →
        ∫ t in (0 : ℝ)..R, (∑ i, w i * (1 / (1 + t) - 1 / (d i + t))) =
          ∑ i, w i * (Real.log (d i) - Real.log ((d i + R) / (1 + R))) := by
      intro w d hd
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [intervalIntegral.integral_const_mul, integral_inv_sub_inv (d i) R (hd i) hR]
      · intro i _
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hR]
        refine continuousOn_const.mul (ContinuousOn.sub ?_ ?_)
        · exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
            (fun t ht => by linarith [ht.1])
        · exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
            (fun t ht => by linarith [ht.1, hd i])
    rw [← hint_side wA a ha_pos, ← hint_side wC c hc_pos]
    refine intervalIntegral.integral_mono_on hR ?_ ?_ (fun t ht => hpt t ht.1)
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hR]
      refine continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (ContinuousOn.sub ?_ ?_)
      · exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
          (fun t ht => by linarith [ht.1])
      · exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
          (fun t ht => by linarith [ht.1, ha_pos i])
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hR]
      refine continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (ContinuousOn.sub ?_ ?_)
      · exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
          (fun t ht => by linarith [ht.1])
      · exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
          (fun t ht => by linarith [ht.1, hc_pos i])
  have htendA : Tendsto (fun R : ℝ => ∑ i, wA i * (Real.log (a i) - Real.log ((a i + R) / (1 + R))))
      atTop (𝓝 (∑ i, wA i * Real.log (a i))) := by
    have : ∑ i, wA i * Real.log (a i) = ∑ i, wA i * (Real.log (a i) - 0) := by simp
    rw [this]
    exact tendsto_finsetSum _ fun i _ =>
      tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_log_ratio (a i) (ha_pos i)))
  have htendC : Tendsto (fun R : ℝ => ∑ i, wC i * (Real.log (c i) - Real.log ((c i + R) / (1 + R))))
      atTop (𝓝 (∑ i, wC i * Real.log (c i))) := by
    have : ∑ i, wC i * Real.log (c i) = ∑ i, wC i * (Real.log (c i) - 0) := by simp
    rw [this]
    exact tendsto_finsetSum _ fun i _ =>
      tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_log_ratio (c i) (hc_pos i)))
  exact le_of_tendsto_of_tendsto htendA htendC
    ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun R hR => hR_le R hR)
private lemma trace_mul_cfc_log_le_add {n : Type} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.trace (A * cfc Real.log A)).re ≤ (Matrix.trace (A * cfc Real.log (A + B))).re := by
  let UA := hA.isHermitian.eigenvectorUnitary
  let a := hA.isHermitian.eigenvalues
  have hA_spec : A = (UA : Matrix n n ℂ) * Matrix.diagonal (fun i => (a i : ℂ)) * (UA : Matrix n n ℂ)ᴴ :=
    spectral_decomp hA.isHermitian
  have hAB : (A + B).PosSemidef := hA.add hB
  let UC := hAB.isHermitian.eigenvectorUnitary
  let c := hAB.isHermitian.eigenvalues
  have hAB_spec : A + B =
      (UC : Matrix n n ℂ) * Matrix.diagonal (fun i => (c i : ℂ)) * (UC : Matrix n n ℂ)ᴴ :=
    spectral_decomp hAB.isHermitian
  let α : n → ℝ := fun j => (((UC : Matrix n n ℂ)ᴴ * A * (UC : Matrix n n ℂ)) j j).re
  have hα_zero : ∀ j, c j = 0 → α j = 0 := by
    intro j hcj
    have hA_le : 0 ≤ α j := posSemidef_diag_re_nonneg (posSemidef_conjTranspose_unitary UC hA) j
    have hB_le : 0 ≤ (((UC : Matrix n n ℂ)ᴴ * B * (UC : Matrix n n ℂ)) j j).re :=
      posSemidef_diag_re_nonneg (posSemidef_conjTranspose_unitary UC hB) j
    have hsum : α j + (((UC : Matrix n n ℂ)ᴴ * B * (UC : Matrix n n ℂ)) j j).re = c j := by
      have h1 : (UC : Matrix n n ℂ)ᴴ * (A + B) * (UC : Matrix n n ℂ) =
          Matrix.diagonal (fun k => (c k : ℂ)) := by
        calc (UC : Matrix n n ℂ)ᴴ * (A + B) * (UC : Matrix n n ℂ)
            = (UC : Matrix n n ℂ)ᴴ * ((UC : Matrix n n ℂ) *
                Matrix.diagonal (fun k => (c k : ℂ)) * (UC : Matrix n n ℂ)ᴴ) * (UC : Matrix n n ℂ) := by
              rw [← hAB_spec]
          _ = ((UC : Matrix n n ℂ)ᴴ * (UC : Matrix n n ℂ)) *
                Matrix.diagonal (fun k => (c k : ℂ)) * ((UC : Matrix n n ℂ)ᴴ * (UC : Matrix n n ℂ)) := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [unitary_conjTranspose_mul, Matrix.one_mul, Matrix.mul_one]
      have h2 := congr_arg Complex.re (congr_fun (congr_fun h1 j) j)
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Complex.add_re,
        Matrix.diagonal_apply_eq, Complex.ofReal_re] at h2
      exact h2
    linarith
  have htr_diag : ∀ (M : Matrix n n ℂ) (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ),
      (Matrix.trace (M * ((U : Matrix n n ℂ) * Matrix.diagonal (fun j => (d j : ℂ)) *
        (U : Matrix n n ℂ)ᴴ))).re =
      ∑ j, (((U : Matrix n n ℂ)ᴴ * M * (U : Matrix n n ℂ)) j j).re * d j := by
    intro M U d
    have h1 : Matrix.trace (M * ((U : Matrix n n ℂ) * Matrix.diagonal (fun j => (d j : ℂ)) *
        (U : Matrix n n ℂ)ᴴ)) =
        Matrix.trace (((U : Matrix n n ℂ)ᴴ * M * (U : Matrix n n ℂ)) *
          Matrix.diagonal (fun j => (d j : ℂ))) := by
      calc Matrix.trace (M * ((U : Matrix n n ℂ) * Matrix.diagonal (fun j => (d j : ℂ)) * (U : Matrix n n ℂ)ᴴ))
          = Matrix.trace ((M * ((U : Matrix n n ℂ) * Matrix.diagonal (fun j => (d j : ℂ)))) * (U : Matrix n n ℂ)ᴴ) := by
            rw [← Matrix.mul_assoc]
        _ = Matrix.trace ((U : Matrix n n ℂ)ᴴ * (M * ((U : Matrix n n ℂ) * Matrix.diagonal (fun j => (d j : ℂ))))) :=
            Matrix.trace_mul_comm _ _
        _ = Matrix.trace (((U : Matrix n n ℂ)ᴴ * M * (U : Matrix n n ℂ)) * Matrix.diagonal (fun j => (d j : ℂ))) := by
            simp only [Matrix.mul_assoc]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hadd_smul : ∀ (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ) (t : ℝ),
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ + (t : ℂ) • 1 =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i => ((d i + t : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
    intro U d t
    have h1 : (t : ℂ) • (1 : Matrix n n ℂ) =
        (U : Matrix n n ℂ) * Matrix.diagonal (fun _ : n => (t : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
      have : Matrix.diagonal (fun _ : n => (t : ℂ)) = (t : ℂ) • (1 : Matrix n n ℂ) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [this, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, unitary_mul_conjTranspose]
    rw [h1, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp [Complex.ofReal_add]
    · simp [hij]
  have hstep : ∀ ε : ℝ, 0 < ε →
      ∑ i, a i * Real.log (a i + ε) ≤ ∑ j, α j * Real.log (c j + ε) := by
    intro ε hε
    have hAε : A + (ε : ℂ) • 1 =
        (UA : Matrix n n ℂ) * Matrix.diagonal (fun i => ((a i + ε : ℝ) : ℂ)) * (UA : Matrix n n ℂ)ᴴ := by
      conv_lhs => rw [hA_spec]
      exact hadd_smul UA a ε
    have hCε : A + B + (ε : ℂ) • 1 =
        (UC : Matrix n n ℂ) * Matrix.diagonal (fun j => ((c j + ε : ℝ) : ℂ)) * (UC : Matrix n n ℂ)ᴴ := by
      conv_lhs => rw [hAB_spec]
      exact hadd_smul UC c ε
    have hsub_ε : (((UC : Matrix n n ℂ) * Matrix.diagonal (fun j => ((c j + ε : ℝ) : ℂ)) * (UC : Matrix n n ℂ)ᴴ) -
        ((UA : Matrix n n ℂ) * Matrix.diagonal (fun i => ((a i + ε : ℝ) : ℂ)) * (UA : Matrix n n ℂ)ᴴ)).PosSemidef := by
      rw [← hAε, ← hCε]
      have : (A + B + (ε : ℂ) • 1) - (A + (ε : ℂ) • 1) = B := by abel
      rwa [this]
    have hlog_psd := cfc_log_sub_posSemidef UA UC (fun i => a i + ε) (fun j => c j + ε)
      (fun i => by linarith [hA.eigenvalues_nonneg i])
      (fun j => by linarith [hAB.eigenvalues_nonneg j]) hsub_ε
    have htr_nonneg := trace_mul_posSemidef_re_nonneg hA hlog_psd
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, sub_nonneg,
      cfc_conj_diagonal, cfc_conj_diagonal, htr_diag, htr_diag] at htr_nonneg
    have hdiagA : ∀ i, (((UA : Matrix n n ℂ)ᴴ * A * (UA : Matrix n n ℂ)) i i).re = a i := by
      intro i
      have h1 : (UA : Matrix n n ℂ)ᴴ * A * (UA : Matrix n n ℂ) = Matrix.diagonal (fun k => (a k : ℂ)) := by
        calc (UA : Matrix n n ℂ)ᴴ * A * (UA : Matrix n n ℂ)
            = (UA : Matrix n n ℂ)ᴴ * ((UA : Matrix n n ℂ) *
                Matrix.diagonal (fun k => (a k : ℂ)) * (UA : Matrix n n ℂ)ᴴ) * (UA : Matrix n n ℂ) := by
              rw [← hA_spec]
          _ = ((UA : Matrix n n ℂ)ᴴ * (UA : Matrix n n ℂ)) *
                Matrix.diagonal (fun k => (a k : ℂ)) * ((UA : Matrix n n ℂ)ᴴ * (UA : Matrix n n ℂ)) := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [unitary_conjTranspose_mul, Matrix.one_mul, Matrix.mul_one]
      have := congr_arg Complex.re (congr_fun (congr_fun h1 i) i)
      simpa using this
    simpa only [hdiagA, α] using htr_nonneg
  have hLHS : (Matrix.trace (A * cfc Real.log A)).re = ∑ i, a i * Real.log (a i) := by
    conv_lhs => rw [hA_spec]
    rw [cfc_conj_diagonal]
    have hmul : ((UA : Matrix n n ℂ) * Matrix.diagonal (fun i => (a i : ℂ)) * (UA : Matrix n n ℂ)ᴴ) *
        ((UA : Matrix n n ℂ) * Matrix.diagonal (fun i => (Real.log (a i) : ℂ)) * (UA : Matrix n n ℂ)ᴴ) =
        (UA : Matrix n n ℂ) * Matrix.diagonal (fun i => ((a i * Real.log (a i) : ℝ) : ℂ)) *
          (UA : Matrix n n ℂ)ᴴ := by
      calc _ = (UA : Matrix n n ℂ) * (Matrix.diagonal (fun i => (a i : ℂ)) *
            ((UA : Matrix n n ℂ)ᴴ * (UA : Matrix n n ℂ)) *
            Matrix.diagonal (fun i => (Real.log (a i) : ℂ))) * (UA : Matrix n n ℂ)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [unitary_conjTranspose_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij; simp [Complex.ofReal_mul]
            · simp [hij]
    rw [hmul, trace_conj_unitary, Matrix.trace_diagonal]
    simp
  have hRHS : (Matrix.trace (A * cfc Real.log (A + B))).re = ∑ j, α j * Real.log (c j) := by
    conv_lhs => rw [hAB_spec]
    rw [cfc_conj_diagonal, htr_diag]
  rw [hLHS, hRHS]
  have htendA : Tendsto (fun ε : ℝ => ∑ i, a i * Real.log (a i + ε)) (𝓝[>] 0)
      (𝓝 (∑ i, a i * Real.log (a i))) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    by_cases hai : a i = 0
    · simp [hai]
    · have h1 : Tendsto (fun ε : ℝ => a i + ε) (𝓝[>] 0) (𝓝 (a i + 0)) :=
        tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
      rw [add_zero] at h1
      exact tendsto_const_nhds.mul ((Real.continuousAt_log hai).tendsto.comp h1)
  have htendC : Tendsto (fun ε : ℝ => ∑ j, α j * Real.log (c j + ε)) (𝓝[>] 0)
      (𝓝 (∑ j, α j * Real.log (c j))) := by
    refine tendsto_finsetSum _ fun j _ => ?_
    by_cases hcj : c j = 0
    · simp [hα_zero j hcj]
    · have h1 : Tendsto (fun ε : ℝ => c j + ε) (𝓝[>] 0) (𝓝 (c j + 0)) :=
        tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
      rw [add_zero] at h1
      exact tendsto_const_nhds.mul ((Real.continuousAt_log hcj).tendsto.comp h1)
  exact le_of_tendsto_of_tendsto htendA htendC (eventually_nhdsWithin_of_forall fun ε hε => hstep ε hε)
private lemma natEntropy_smul_pos {n : Type} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : IsDensityOperator ρ) {p : ℝ} (hp : 0 < p) :
    natEntropy ((p : ℂ) • ρ) = p * natEntropy ρ + Real.negMulLog p := by
  let U := hρ.1.isHermitian.eigenvectorUnitary
  let d := hρ.1.isHermitian.eigenvalues
  have hspec : ρ = (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ :=
    spectral_decomp hρ.1.isHermitian
  have hsmul : (p : ℂ) • ρ =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i => ((p * d i : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
    conv_lhs => rw [hspec]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp [Complex.ofReal_mul]
    · simp [hij]
  have hsum : ∑ i, d i = 1 := by
    have htr := hρ.2
    rw [hspec, trace_conj_unitary, Matrix.trace_diagonal] at htr
    have := congr_arg Complex.re htr
    simpa using this
  rw [hsmul, natEntropy_conj_diagonal]
  conv_rhs => rw [hspec]
  rw [natEntropy_conj_diagonal]
  simp only [Real.negMulLog]
  calc ∑ i, -(p * d i) * Real.log (p * d i)
      = ∑ i, (p * (-(d i) * Real.log (d i)) + (-(p) * Real.log p) * d i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hdi : d i = 0
        · simp [hdi]
        · rw [Real.log_mul hp.ne' hdi]; ring
    _ = p * ∑ i, -(d i) * Real.log (d i) + (-(p) * Real.log p) * ∑ i, d i := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = p * ∑ i, -(d i) * Real.log (d i) + -p * Real.log p := by rw [hsum, mul_one]
private lemma natEntropy_convex_upper {n : Type} [Fintype n] [DecidableEq n]
    {ρ₁ ρ₂ : Matrix n n ℂ} (hρ₁ : IsDensityOperator ρ₁) (hρ₂ : IsDensityOperator ρ₂)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    natEntropy ((p : ℂ) • ρ₁ + ((1 - p : ℝ) : ℂ) • ρ₂) ≤
      p * natEntropy ρ₁ + (1 - p) * natEntropy ρ₂ + Real.negMulLog p + Real.negMulLog (1 - p) := by
  let A : Matrix n n ℂ := (p : ℂ) • ρ₁
  let B : Matrix n n ℂ := ((1 - p : ℝ) : ℂ) • ρ₂
  have hA : A.PosSemidef := hρ₁.1.smul (ofReal_nonneg_complex hp0.le)
  have hB : B.PosSemidef := hρ₂.1.smul (ofReal_nonneg_complex (sub_nonneg.mpr hp1.le))
  have h1 := trace_mul_cfc_log_le_add hA hB
  have h2 := trace_mul_cfc_log_le_add hB hA
  rw [add_comm B A] at h2
  have hsum : natEntropy (A + B) ≤ natEntropy A + natEntropy B := by
    unfold natEntropy
    rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re]
    linarith
  have hEA := natEntropy_smul_pos hρ₁ hp0
  have hEB := natEntropy_smul_pos hρ₂ (sub_pos.mpr hp1)
  dsimp only [A, B] at hsum
  linarith
private lemma natEntropy_le_log_support_card {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hsum : ∑ i, d i = 1) (S : Finset n) (hS_supp : ∀ i, i ∉ S → d i = 0)
    (hS_ne : S.Nonempty) :
    natEntropy ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ) ≤
      Real.log (S.card : ℝ) := by
  rw [natEntropy_conj_diagonal]
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_ne.card_pos
  have hsum_S : ∑ i ∈ S, d i = 1 := by
    rw [← hsum]
    exact Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => hS_supp i hi)
  have hE_S : ∑ i, Real.negMulLog (d i) = ∑ i ∈ S, Real.negMulLog (d i) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
    rw [hS_supp i hi, Real.negMulLog_zero]
  rw [hE_S]
  have hconc := Real.concaveOn_negMulLog.le_map_sum (t := S)
    (w := fun _ => (S.card : ℝ)⁻¹) (p := d)
    (fun _ _ => inv_nonneg.mpr hS_pos.le)
    (by simp [mul_inv_cancel₀ hS_pos.ne'])
    (fun i _ => hd i)
  simp only [smul_eq_mul] at hconc
  rw [← Finset.mul_sum, ← Finset.mul_sum, hsum_S, mul_one, Real.negMulLog, Real.log_inv] at hconc
  have hmul := mul_le_mul_of_nonneg_left hconc hS_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hS_pos.ne', one_mul] at hmul
  have hrhs : (S.card : ℝ) * (-((S.card : ℝ)⁻¹) * -Real.log (S.card : ℝ)) = Real.log (S.card : ℝ) := by
    field_simp [hS_pos.ne']
  linarith
private lemma log_one_add_le_aux (T : ℝ) (hT : 0 ≤ T) :
    Real.log (1 + T) ≤ T - T ^ 2 / (2 * (1 + T)) := by
  let h : ℝ → ℝ := fun x => x - x ^ 2 / (2 * (1 + x)) - Real.log (1 + x)
  have hh0 : h 0 = 0 := by simp [h]
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) T,
      HasDerivAt h (x ^ 2 / (2 * (1 + x) ^ 2)) x := by
    intro x hx
    have hx1 : 1 + x ≠ 0 := by linarith [hx.1]
    have hd1 : HasDerivAt (fun t => t) 1 x := hasDerivAt_id x
    have hd2 : HasDerivAt (fun t => t ^ 2 / (2 * (1 + t)))
        ((2 * x * (2 * (1 + x)) - x ^ 2 * 2) / (2 * (1 + x)) ^ 2) x := by
      have hnum : HasDerivAt (fun t => t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have hden : HasDerivAt (fun t => 2 * (1 + t)) 2 x := by
        simpa using ((hasDerivAt_id x).const_add 1).const_mul 2
      exact hnum.div hden (by linarith [hx.1])
    have hd3 : HasDerivAt (fun t => Real.log (1 + t)) (1 / (1 + x)) x := by
      simpa [one_div] using ((hasDerivAt_id x).const_add 1).log hx1
    have hall := (hd1.sub hd2).sub hd3
    have heq_d : 1 - (2 * x * (2 * (1 + x)) - x ^ 2 * 2) / (2 * (1 + x)) ^ 2 - 1 / (1 + x) =
        x ^ 2 / (2 * (1 + x) ^ 2) := by
      have h2x1 : 2 * (1 + x) ≠ 0 := by linarith [hx.1]
      field_simp [hx1, h2x1]
      ring
    rw [heq_d] at hall
    exact hall
  have hmono : MonotoneOn h (Set.Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T) ?_ ?_ ?_
    · intro x hx
      exact (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hderiv x (interior_subset hx)).deriv]
      positivity
  have hge := hmono (Set.left_mem_Icc.mpr hT) (Set.right_mem_Icc.mpr hT) hT
  rw [hh0] at hge
  dsimp only [h] at hge
  linarith
private lemma numerical_fannes_bound {d : ℕ} (hd : 2 ≤ d) {T : ℝ} (hT0 : 0 < T) (hT : T ≤ 1 / 6) :
    T * Real.logb 2 ((d - 1 : ℕ) : ℝ) +
      ((1 + T) * Real.log (1 + T) - T * Real.log T) / Real.log 2 ≤
    (2 * T) * Real.logb 2 (d : ℝ) + Real.negMulLog (2 * T) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd1_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hdim : 2 ≤ 2 * Real.logb 2 (d : ℝ) - Real.logb 2 ((d - 1 : ℕ) : ℝ) := by
    rw [hd1_cast, Real.logb, Real.logb, ← mul_div_assoc, ← sub_div, le_div_iff₀ hlog2_pos]
    have h4 : (4 : ℝ) * ((d : ℝ) - 1) ≤ (d : ℝ) ^ 2 := by nlinarith [sq_nonneg ((d : ℝ) - 2)]
    have hlog4 : Real.log 4 + Real.log ((d : ℝ) - 1) ≤ 2 * Real.log (d : ℝ) := by
      have h1 : Real.log (4 * ((d : ℝ) - 1)) ≤ Real.log ((d : ℝ) ^ 2) :=
        Real.log_le_log (by linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd]) h4
      rw [Real.log_mul (by norm_num) (by linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd]),
        Real.log_pow, Nat.cast_ofNat] at h1
      exact h1
    have h4eq : Real.log 4 = 2 * Real.log 2 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.log_pow]; norm_num
    linarith
  have hT_bound : ((1 + T) * Real.log (1 + T) - T * Real.log T) / Real.log 2 ≤
      2 * T + Real.negMulLog (2 * T) := by
    rw [div_le_iff₀ hlog2_pos, Real.negMulLog, Real.log_mul two_ne_zero hT0.ne']
    have h1T : (1 + T) * Real.log (1 + T) ≤ T * (1 + T / 2) := by
      have hle := log_one_add_le_aux T hT0.le
      have hmul := mul_le_mul_of_nonneg_left hle (by linarith : 0 ≤ 1 + T)
      have heq : (1 + T) * (T - T ^ 2 / (2 * (1 + T))) = T * (1 + T / 2) := by
        field_simp [show (1 + T : ℝ) ≠ 0 by linarith]
        ring
      linarith
    have h1T_num : T * (1 + T / 2) ≤ (13 / 12 : ℝ) * T := by nlinarith
    have hlog2_lo : (0.693147 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hlog3_lo : (3 / 2 : ℝ) * Real.log 2 ≤ Real.log 3 := by
      have h89 : Real.log ((2 : ℝ) ^ 3) ≤ Real.log ((3 : ℝ) ^ 2) :=
        Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow, Real.log_pow] at h89
      push_cast at h89
      linarith
    have hlogT : Real.log (1 / 6) ≥ Real.log T := Real.log_le_log hT0 hT
    have hlog6 : -Real.log T ≥ Real.log 2 + Real.log 3 := by
      have : Real.log (1 / 6 : ℝ) = -(Real.log 2 + Real.log 3) := by
        rw [one_div, Real.log_inv, show (6 : ℝ) = 2 * 3 by norm_num,
          Real.log_mul two_ne_zero three_ne_zero]
      linarith
    have hcoeff : 0 ≤ 2 * Real.log 2 - 1 := by linarith
    have hmain : 0 ≤ Real.log 2 - 13 / 12 + (2 * Real.log 2 - 1) * Real.log 3 := by nlinarith
    have hmulT : (13 / 12 : ℝ) * T - T * Real.log T ≤
        (2 * T + -(2 * T) * (Real.log 2 + Real.log T)) * Real.log 2 := by
      have hdiff : (2 * T + -(2 * T) * (Real.log 2 + Real.log T)) * Real.log 2 -
          ((13 / 12 : ℝ) * T - T * Real.log T) =
          T * (2 * Real.log 2 - 2 * (Real.log 2) ^ 2 - 13 / 12 + (2 * Real.log 2 - 1) * (-Real.log T)) := by
        ring
      rw [← sub_nonneg, hdiff]
      refine mul_nonneg hT0.le ?_
      have := mul_le_mul_of_nonneg_left hlog6 hcoeff
      nlinarith
    linarith
  nlinarith
theorem solution {n : Type} [Fintype n] [DecidableEq n] (σ ρ : Matrix n n ℂ)
    (hσ : IsDensityOperator σ) (hρ : IsDensityOperator ρ) (hclose : traceNorm (σ - ρ) ≤ 1 / 3) :
    |vonNeumann σ - vonNeumann ρ| ≤
      traceNorm (σ - ρ) * Real.logb 2 (Fintype.card n) + Real.negMulLog (traceNorm (σ - ρ)) := by
  have hΔ : (σ - ρ).IsHermitian := hσ.1.isHermitian.sub hρ.1.isHermitian
  let U := hΔ.eigenvectorUnitary
  let lam := hΔ.eigenvalues
  have hΔ_spec : σ - ρ = (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (lam i : ℂ)) *
      (U : Matrix n n ℂ)ᴴ := spectral_decomp hΔ
  let Δpos : Matrix n n ℂ := (U : Matrix n n ℂ) *
    Matrix.diagonal (fun i => ((max (lam i) 0 : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ
  let Δneg : Matrix n n ℂ := (U : Matrix n n ℂ) *
    Matrix.diagonal (fun i => ((max (-lam i) 0 : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ
  have hΔpos_psd : Δpos.PosSemidef :=
    posSemidef_conj_unitary U (posSemidef_diagonal_ofReal _ fun _ => le_max_right _ _)
  have hΔneg_psd : Δneg.PosSemidef :=
    posSemidef_conj_unitary U (posSemidef_diagonal_ofReal _ fun _ => le_max_right _ _)
  have hΔ_eq : σ - ρ = Δpos - Δneg := by
    conv_lhs => rw [hΔ_spec]
    dsimp only [Δpos, Δneg]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, ← Complex.ofReal_sub]
      congr 1
      rcases le_total (lam i) 0 with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
    · simp [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij]
  let T : ℝ := ∑ i, max (lam i) 0
  have hT_eq_neg : ∑ i, max (-lam i) 0 = T := by
    have htr0 : (σ - ρ).trace = 0 := by rw [Matrix.trace_sub, hσ.2, hρ.2, sub_self]
    rw [hΔ_eq, Matrix.trace_sub] at htr0
    dsimp only [Δpos, Δneg] at htr0
    rw [trace_conj_unitary, trace_conj_unitary, Matrix.trace_diagonal, Matrix.trace_diagonal] at htr0
    have hre := congr_arg Complex.re htr0
    simp only [Complex.sub_re, Complex.re_sum, Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  have htrNorm : traceNorm (σ - ρ) = 2 * T := by
    rw [traceNorm_eq_sum_abs_eigenvalues hΔ]
    have hadd : ∑ i, |lam i| = (∑ i, max (lam i) 0) + ∑ i, max (-lam i) 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases le_total (lam i) 0 with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]; ring
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]; ring
    rw [hadd, hT_eq_neg]
    ring
  have hT_nonneg : 0 ≤ T := Finset.sum_nonneg fun _ _ => le_max_right _ _
  by_cases hT0 : T = 0
  · have hlam0 : ∀ i, lam i = 0 := by
      intro i
      have hpos0 : max (lam i) 0 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => le_max_right (lam j) 0)).mp hT0 i (Finset.mem_univ i)
      have hneg0 : max (-lam i) 0 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => le_max_right (-lam j) 0)).mp
          (hT_eq_neg.trans hT0) i (Finset.mem_univ i)
      linarith [le_max_left (lam i) 0, le_max_left (-lam i) 0]
    have hσρ : σ = ρ := by
      have h0 : σ - ρ = 0 := by
        rw [hΔ_spec]
        have : Matrix.diagonal (fun i => (lam i : ℂ)) = 0 := by
          ext i j; by_cases hij : i = j <;> simp [hij, hlam0]
        rw [this, Matrix.mul_zero, Matrix.zero_mul]
      exact sub_eq_zero.mp h0
    rw [htrNorm, hT0, hσρ, sub_self, abs_zero]
    simp [Real.negMulLog_zero]
  · have hT_pos : 0 < T := lt_of_le_of_ne hT_nonneg (Ne.symm hT0)
    have hT_le : T ≤ 1 / 6 := by linarith
    have hex_pos : ∃ i, 0 < lam i := by
      by_contra hall
      push_neg at hall
      have : T = 0 := Finset.sum_eq_zero fun i _ => max_eq_right (hall i)
      exact hT0 this
    have hex_neg : ∃ i, lam i < 0 := by
      by_contra hall
      push_neg at hall
      have : ∑ i, max (-lam i) 0 = 0 :=
        Finset.sum_eq_zero fun i _ => max_eq_right (neg_nonpos.mpr (hall i))
      exact hT0 (hT_eq_neg.symm.trans this)
    obtain ⟨i_pos, hi_pos⟩ := hex_pos
    obtain ⟨i_neg, hi_neg⟩ := hex_neg
    have hcard_ge2 : 2 ≤ Fintype.card n := by
      have hne : i_pos ≠ i_neg := fun h => by subst h; linarith
      have hsub : ({i_pos, i_neg} : Finset n) ⊆ Finset.univ := Finset.subset_univ _
      have h2 : ({i_pos, i_neg} : Finset n).card = 2 := Finset.card_pair hne
      calc 2 = ({i_pos, i_neg} : Finset n).card := h2.symm
        _ ≤ Finset.univ.card := Finset.card_le_card hsub
        _ = Fintype.card n := rfl
    let ωpos : Matrix n n ℂ := ((T⁻¹ : ℝ) : ℂ) • Δpos
    let ωneg : Matrix n n ℂ := ((T⁻¹ : ℝ) : ℂ) • Δneg
    have hωpos_eq : ωpos = (U : Matrix n n ℂ) *
        Matrix.diagonal (fun i => ((max (lam i) 0 / T : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
      dsimp only [ωpos, Δpos]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext i j
      by_cases hij : i = j
      · subst hij; simp [div_eq_inv_mul, Complex.ofReal_mul]
      · simp [hij]
    have hωneg_eq : ωneg = (U : Matrix n n ℂ) *
        Matrix.diagonal (fun i => ((max (-lam i) 0 / T : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
      dsimp only [ωneg, Δneg]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext i j
      by_cases hij : i = j
      · subst hij; simp [div_eq_inv_mul, Complex.ofReal_mul]
      · simp [hij]
    have hωpos : IsDensityOperator ωpos := by
      refine ⟨hΔpos_psd.smul (ofReal_nonneg_complex (inv_nonneg.mpr hT_pos.le)), ?_⟩
      rw [hωpos_eq, trace_conj_unitary, Matrix.trace_diagonal, ← Complex.ofReal_sum,
        ← Finset.sum_div]
      change (((T / T : ℝ) : ℂ)) = 1
      rw [div_self hT_pos.ne', Complex.ofReal_one]
    have hωneg : IsDensityOperator ωneg := by
      refine ⟨hΔneg_psd.smul (ofReal_nonneg_complex (inv_nonneg.mpr hT_pos.le)), ?_⟩
      rw [hωneg_eq, trace_conj_unitary, Matrix.trace_diagonal, ← Complex.ofReal_sum,
        ← Finset.sum_div, hT_eq_neg, div_self hT_pos.ne', Complex.ofReal_one]
    have hωpos_ent_nonneg : 0 ≤ natEntropy ωpos := by
      rw [hωpos_eq, natEntropy_conj_diagonal]
      refine Finset.sum_nonneg fun i _ => Real.negMulLog_nonneg ?_ ?_
      · exact div_nonneg (le_max_right _ _) hT_pos.le
      · rw [div_le_one hT_pos]
        exact Finset.single_le_sum (fun j _ => le_max_right (lam j) 0) (Finset.mem_univ i)
    have hωneg_ent_nonneg : 0 ≤ natEntropy ωneg := by
      rw [hωneg_eq, natEntropy_conj_diagonal]
      refine Finset.sum_nonneg fun i _ => Real.negMulLog_nonneg ?_ ?_
      · exact div_nonneg (le_max_right _ _) hT_pos.le
      · rw [div_le_one hT_pos, ← hT_eq_neg]
        exact Finset.single_le_sum (fun j _ => le_max_right (-lam j) 0) (Finset.mem_univ i)
    have hωpos_ent_le : natEntropy ωpos ≤ Real.log ((Fintype.card n - 1 : ℕ) : ℝ) := by
      let S := Finset.univ.filter (fun i : n => 0 < lam i)
      have hS_ne : S.Nonempty := ⟨i_pos, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_pos⟩⟩
      have hS_card : S.card ≤ Fintype.card n - 1 := by
        have hnot : i_neg ∉ S := by simp [S]; linarith
        have hlt : S.card < Fintype.card n := by
          have hsub : S ⊂ Finset.univ := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.subset_univ _, fun heq => hnot (heq ▸ Finset.mem_univ i_neg)⟩
          exact Finset.card_lt_card hsub
        omega
      rw [hωpos_eq]
      refine (natEntropy_le_log_support_card U (fun i => max (lam i) 0 / T)
        (fun i => div_nonneg (le_max_right _ _) hT_pos.le)
        (by rw [← Finset.sum_div]; exact div_self hT_pos.ne')
        S (fun i hi => by
          have : ¬(0 < lam i) := by simpa [S] using hi
          rw [max_eq_right (not_lt.mp this), zero_div]) hS_ne).trans ?_
      exact Real.log_le_log (Nat.cast_pos.mpr hS_ne.card_pos) (Nat.cast_le.mpr hS_card)
    have hωneg_ent_le : natEntropy ωneg ≤ Real.log ((Fintype.card n - 1 : ℕ) : ℝ) := by
      let S := Finset.univ.filter (fun i : n => lam i < 0)
      have hS_ne : S.Nonempty := ⟨i_neg, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_neg⟩⟩
      have hS_card : S.card ≤ Fintype.card n - 1 := by
        have hnot : i_pos ∉ S := by simp [S]; linarith
        have hlt : S.card < Fintype.card n := by
          have hsub : S ⊂ Finset.univ := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.subset_univ _, fun heq => hnot (heq ▸ Finset.mem_univ i_pos)⟩
          exact Finset.card_lt_card hsub
        omega
      rw [hωneg_eq]
      refine (natEntropy_le_log_support_card U (fun i => max (-lam i) 0 / T)
        (fun i => div_nonneg (le_max_right _ _) hT_pos.le)
        (by rw [← Finset.sum_div, hT_eq_neg]; exact div_self hT_pos.ne')
        S (fun i hi => by
          have : ¬(lam i < 0) := by simpa [S] using hi
          rw [max_eq_right (neg_nonpos.mpr (not_lt.mp this)), zero_div]) hS_ne).trans ?_
      exact Real.log_le_log (Nat.cast_pos.mpr hS_ne.card_pos) (Nat.cast_le.mpr hS_card)
    let p : ℝ := 1 / (1 + T)
    have hp0 : 0 < p := by positivity
    have hp1 : p < 1 := by
      dsimp only [p]
      rw [div_lt_one (by linarith)]
      linarith
    have h1mp : 1 - p = T / (1 + T) := by
      dsimp only [p]; field_simp [show (1 + T : ℝ) ≠ 0 by linarith]; ring
    have hcouple : (p : ℂ) • ρ + ((1 - p : ℝ) : ℂ) • ωpos =
        (p : ℂ) • σ + ((1 - p : ℝ) : ℂ) • ωneg := by
      have h1 : ((1 - p : ℝ) : ℂ) • ωpos = (p : ℂ) • Δpos := by
        dsimp only [ωpos]
        rw [smul_smul, ← Complex.ofReal_mul, h1mp]
        congr 1
        dsimp only [p]
        field_simp [hT_pos.ne', show (1 + T : ℝ) ≠ 0 by linarith]
      have h2 : ((1 - p : ℝ) : ℂ) • ωneg = (p : ℂ) • Δneg := by
        dsimp only [ωneg]
        rw [smul_smul, ← Complex.ofReal_mul, h1mp]
        congr 1
        dsimp only [p]
        field_simp [hT_pos.ne', show (1 + T : ℝ) ≠ 0 by linarith]
      rw [h1, h2, ← smul_add, ← smul_add]
      congr 1
      have hsub : (ρ + Δpos) - (σ + Δneg) = 0 := by
        calc (ρ + Δpos) - (σ + Δneg) = (Δpos - Δneg) - (σ - ρ) := by abel
          _ = 0 := sub_eq_zero.mpr hΔ_eq.symm
      exact sub_eq_zero.mp hsub
    have hbin : (1 + T) * (Real.negMulLog p + Real.negMulLog (1 - p)) =
        (1 + T) * Real.log (1 + T) - T * Real.log T := by
      rw [Real.negMulLog, Real.negMulLog, h1mp]
      dsimp only [p]
      rw [one_div, Real.log_inv, Real.log_div hT_pos.ne' (by linarith)]
      field_simp [show (1 + T : ℝ) ≠ 0 by linarith]
      ring
    have hdir1 : natEntropy ρ - natEntropy σ ≤
        T * Real.log ((Fintype.card n - 1 : ℕ) : ℝ) +
          ((1 + T) * Real.log (1 + T) - T * Real.log T) := by
      have hlo := natEntropy_concave hρ.1 hωpos.1 hp0.le hp1.le
      have hhi := natEntropy_convex_upper hσ hωneg hp0 hp1
      rw [← hcouple] at hhi
      have hcomb : p * natEntropy ρ + (1 - p) * natEntropy ωpos ≤
          p * natEntropy σ + (1 - p) * natEntropy ωneg + Real.negMulLog p + Real.negMulLog (1 - p) :=
        hlo.trans hhi
      have hmul := mul_le_mul_of_nonneg_left hcomb (by linarith : 0 ≤ 1 + T)
      have hmul_p : (1 + T) * p = 1 := by
        dsimp only [p]; field_simp [show (1 + T : ℝ) ≠ 0 by linarith]
      have hmul_1mp : (1 + T) * (1 - p) = T := by
        rw [h1mp]; field_simp [show (1 + T : ℝ) ≠ 0 by linarith]
      have hsimp : natEntropy ρ + T * natEntropy ωpos ≤
          natEntropy σ + T * natEntropy ωneg + ((1 + T) * Real.log (1 + T) - T * Real.log T) := by
        calc natEntropy ρ + T * natEntropy ωpos
            = (1 + T) * (p * natEntropy ρ + (1 - p) * natEntropy ωpos) := by
              rw [mul_add, ← mul_assoc, hmul_p, one_mul, ← mul_assoc, hmul_1mp]
          _ ≤ (1 + T) * (p * natEntropy σ + (1 - p) * natEntropy ωneg +
                Real.negMulLog p + Real.negMulLog (1 - p)) := hmul
          _ = natEntropy σ + T * natEntropy ωneg +
                (1 + T) * (Real.negMulLog p + Real.negMulLog (1 - p)) := by
              rw [show p * natEntropy σ + (1 - p) * natEntropy ωneg + Real.negMulLog p +
                Real.negMulLog (1 - p) =
                (p * natEntropy σ + (1 - p) * natEntropy ωneg) +
                (Real.negMulLog p + Real.negMulLog (1 - p)) by ring,
                mul_add, mul_add, ← mul_assoc, hmul_p, one_mul, ← mul_assoc, hmul_1mp]
          _ = natEntropy σ + T * natEntropy ωneg +
                ((1 + T) * Real.log (1 + T) - T * Real.log T) := by rw [hbin]
      nlinarith
    have hdir2 : natEntropy σ - natEntropy ρ ≤
        T * Real.log ((Fintype.card n - 1 : ℕ) : ℝ) +
          ((1 + T) * Real.log (1 + T) - T * Real.log T) := by
      have hlo := natEntropy_concave hσ.1 hωneg.1 hp0.le hp1.le
      have hhi := natEntropy_convex_upper hρ hωpos hp0 hp1
      rw [hcouple] at hhi
      have hcomb : p * natEntropy σ + (1 - p) * natEntropy ωneg ≤
          p * natEntropy ρ + (1 - p) * natEntropy ωpos + Real.negMulLog p + Real.negMulLog (1 - p) :=
        hlo.trans hhi
      have hmul := mul_le_mul_of_nonneg_left hcomb (by linarith : 0 ≤ 1 + T)
      have hmul_p : (1 + T) * p = 1 := by
        dsimp only [p]; field_simp [show (1 + T : ℝ) ≠ 0 by linarith]
      have hmul_1mp : (1 + T) * (1 - p) = T := by
        rw [h1mp]; field_simp [show (1 + T : ℝ) ≠ 0 by linarith]
      have hsimp : natEntropy σ + T * natEntropy ωneg ≤
          natEntropy ρ + T * natEntropy ωpos + ((1 + T) * Real.log (1 + T) - T * Real.log T) := by
        calc natEntropy σ + T * natEntropy ωneg
            = (1 + T) * (p * natEntropy σ + (1 - p) * natEntropy ωneg) := by
              rw [mul_add, ← mul_assoc, hmul_p, one_mul, ← mul_assoc, hmul_1mp]
          _ ≤ (1 + T) * (p * natEntropy ρ + (1 - p) * natEntropy ωpos +
                Real.negMulLog p + Real.negMulLog (1 - p)) := hmul
          _ = natEntropy ρ + T * natEntropy ωpos +
                (1 + T) * (Real.negMulLog p + Real.negMulLog (1 - p)) := by
              rw [show p * natEntropy ρ + (1 - p) * natEntropy ωpos + Real.negMulLog p +
                Real.negMulLog (1 - p) =
                (p * natEntropy ρ + (1 - p) * natEntropy ωpos) +
                (Real.negMulLog p + Real.negMulLog (1 - p)) by ring,
                mul_add, mul_add, ← mul_assoc, hmul_p, one_mul, ← mul_assoc, hmul_1mp]
          _ = natEntropy ρ + T * natEntropy ωpos +
                ((1 + T) * Real.log (1 + T) - T * Real.log T) := by rw [hbin]
      nlinarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [vonNeumann_eq_natEntropy_div_log_two hσ.1.isHermitian,
      vonNeumann_eq_natEntropy_div_log_two hρ.1.isHermitian, ← sub_div,
      abs_div, abs_of_pos hlog2_pos, htrNorm]
    have habs : |natEntropy σ - natEntropy ρ| / Real.log 2 ≤
        T * Real.logb 2 ((Fintype.card n - 1 : ℕ) : ℝ) +
          ((1 + T) * Real.log (1 + T) - T * Real.log T) / Real.log 2 := by
      rw [Real.logb, ← mul_div_assoc, ← add_div]
      refine div_le_div_of_nonneg_right ?_ hlog2_pos.le
      rw [abs_le]
      constructor <;> linarith
    exact habs.trans (numerical_fannes_bound hcard_ge2 hT_pos hT_le)
end KEpf.Fannes

/-! ### DHRUniq.traceNorm_partialTrace_le (proof of the published theorem, reproduced) -/
namespace KEpf.PTr

open Matrix
open scoped MatrixOrder ComplexOrder
open WildeQIT (IsDensityOperator traceNorm partialTraceRight)
private lemma posSemidef_eq_sqrt_conjTranspose_mul {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    A = (CFC.sqrt A)ᴴ * CFC.sqrt A := by
  rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq,
    CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.mpr hA)]
private lemma posSemidef_diagonal_ofReal {n : Type} [Fintype n] [DecidableEq n]
    (d : n → ℝ) (hd : ∀ i, 0 ≤ d i) :
    (Matrix.diagonal (fun i => (d i : ℂ))).PosSemidef := by
  have h : Matrix.diagonal (fun i => (d i : ℂ)) =
      (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))ᴴ *
        Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (hd i)]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _
private lemma posSemidef_conj_unitary {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) {D : Matrix n n ℂ} (hD : D.PosSemidef) :
    ((U : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ).PosSemidef := by
  have h1 := posSemidef_eq_sqrt_conjTranspose_mul hD
  have h2 : (U : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ =
      (CFC.sqrt D * (U : Matrix n n ℂ)ᴴ)ᴴ * (CFC.sqrt D * (U : Matrix n n ℂ)ᴴ) := by
    conv_lhs => rw [h1]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [h2]
  exact Matrix.posSemidef_conjTranspose_mul_self _
private lemma unitary_conjTranspose_mul {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.mp U.2
private lemma unitary_mul_conjTranspose {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff.mp U.2
private lemma trace_conj_unitary {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    ((U : Matrix n n ℂ) * A * (U : Matrix n n ℂ)ᴴ).trace = A.trace := by
  rw [Matrix.trace_mul_cycle, unitary_conjTranspose_mul, Matrix.one_mul]
private lemma trace_conjTranspose_unitary {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    ((U : Matrix n n ℂ)ᴴ * A * (U : Matrix n n ℂ)).trace = A.trace := by
  rw [Matrix.trace_mul_cycle, unitary_mul_conjTranspose, Matrix.one_mul]
private lemma spectral_decomp {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    RCLike.ofReal_eq_complex_ofReal, Function.comp_def] using hA.spectral_theorem
private lemma posSemidef_diag_re_nonneg {n : Type} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) (i : n) : 0 ≤ (M i i).re := by
  have h := hM.2 (Finsupp.single i 1)
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)] at h
  simp only [star_one, one_mul, mul_one] at h
  exact (Complex.le_def.mp h).1
private lemma traceNorm_eq_sum_abs_eigenvalues {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    traceNorm A = ∑ i, |hA.eigenvalues i| := by
  let U := hA.eigenvectorUnitary
  let D : Matrix n n ℂ := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
  let P : Matrix n n ℂ := (U : Matrix n n ℂ) *
    Matrix.diagonal (fun i => ((|hA.eigenvalues i| : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ
  have hspec : A = (U : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ := spectral_decomp hA
  have hP_psd : P.PosSemidef :=
    posSemidef_conj_unitary U (posSemidef_diagonal_ofReal (fun i => |hA.eigenvalues i|)
      (fun i => abs_nonneg _))
  have hP_sq : P * P = Aᴴ * A := by
    rw [hA.eq, hspec]
    dsimp only [P, D]
    calc ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => ((|hA.eigenvalues i| : ℝ) : ℂ)) *
            (U : Matrix n n ℂ)ᴴ) *
          ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => ((|hA.eigenvalues i| : ℝ) : ℂ)) *
            (U : Matrix n n ℂ)ᴴ)
        = (U : Matrix n n ℂ) * (Matrix.diagonal (fun i => ((|hA.eigenvalues i| : ℝ) : ℂ)) *
            ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
            Matrix.diagonal (fun i => ((|hA.eigenvalues i| : ℝ) : ℂ))) * (U : Matrix n n ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (U : Matrix n n ℂ) * (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
            ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
            Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))) * (U : Matrix n n ℂ)ᴴ := by
          rw [unitary_conjTranspose_mul, Matrix.mul_one, Matrix.mul_one,
            Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.diagonal_apply_eq, ← Complex.ofReal_mul, abs_mul_abs_self]
          · simp [Matrix.diagonal_apply_ne _ hij]
      _ = ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
            (U : Matrix n n ℂ)ᴴ) *
          ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
            (U : Matrix n n ℂ)ᴴ) := by
          simp only [Matrix.mul_assoc]
  have hsqrt : CFC.sqrt (Aᴴ * A) = P := by
    have hP0 : (0 : Matrix n n ℂ) ≤ P := Matrix.nonneg_iff_posSemidef.mpr hP_psd
    have hM0 : (0 : Matrix n n ℂ) ≤ Aᴴ * A :=
      Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self A)
    exact (CFC.sqrt_eq_iff (Aᴴ * A) P hM0 hP0).mpr hP_sq
  unfold traceNorm
  rw [hsqrt, trace_conj_unitary, Matrix.trace_diagonal]
  simp
private lemma jordan_decomp_hermitian {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ∃ P Q : Matrix n n ℂ, P.PosSemidef ∧ Q.PosSemidef ∧ A = P - Q ∧
      (P.trace + Q.trace).re = traceNorm A := by
  let U := hA.eigenvectorUnitary
  let P : Matrix n n ℂ := (U : Matrix n n ℂ) *
    Matrix.diagonal (fun i => ((max (hA.eigenvalues i) 0 : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ
  let Q : Matrix n n ℂ := (U : Matrix n n ℂ) *
    Matrix.diagonal (fun i => ((max (-hA.eigenvalues i) 0 : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ
  refine ⟨P, Q, ?_, ?_, ?_, ?_⟩
  · exact posSemidef_conj_unitary U
      (posSemidef_diagonal_ofReal (fun i => max (hA.eigenvalues i) 0) (fun _ => le_max_right _ _))
  · exact posSemidef_conj_unitary U
      (posSemidef_diagonal_ofReal (fun i => max (-hA.eigenvalues i) 0) (fun _ => le_max_right _ _))
  · conv_lhs => rw [spectral_decomp hA]
    dsimp only [U, P, Q]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, ← Complex.ofReal_sub]
      congr 1
      rcases le_total (hA.eigenvalues i) 0 with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
    · simp [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij]
  · rw [traceNorm_eq_sum_abs_eigenvalues hA]
    dsimp only [P, Q]
    rw [trace_conj_unitary, trace_conj_unitary, Matrix.trace_diagonal, Matrix.trace_diagonal]
    simp only [Complex.add_re, Complex.re_sum, Complex.ofReal_re, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total (hA.eigenvalues i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]; ring
private lemma traceNorm_le_trace_add_of_sub {n : Type} [Fintype n] [DecidableEq n]
    {B C : Matrix n n ℂ} (hB : B.PosSemidef) (hC : C.PosSemidef) :
    traceNorm (B - C) ≤ (B.trace + C.trace).re := by
  have hBC : (B - C).IsHermitian := hB.isHermitian.sub hC.isHermitian
  rw [traceNorm_eq_sum_abs_eigenvalues hBC]
  let U := hBC.eigenvectorUnitary
  have hdiag : (U : Matrix n n ℂ)ᴴ * (B - C) * (U : Matrix n n ℂ) =
      Matrix.diagonal (fun i => (hBC.eigenvalues i : ℂ)) := by
    have hspec := spectral_decomp hBC
    calc (U : Matrix n n ℂ)ᴴ * (B - C) * (U : Matrix n n ℂ)
        = (U : Matrix n n ℂ)ᴴ * ((U : Matrix n n ℂ) *
            Matrix.diagonal (fun i => (hBC.eigenvalues i : ℂ)) * (U : Matrix n n ℂ)ᴴ) *
            (U : Matrix n n ℂ) := by rw [← hspec]
      _ = ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
            Matrix.diagonal (fun i => (hBC.eigenvalues i : ℂ)) *
            ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (hBC.eigenvalues i : ℂ)) := by
          rw [unitary_conjTranspose_mul, Matrix.one_mul, Matrix.mul_one]
  let B' : Matrix n n ℂ := (U : Matrix n n ℂ)ᴴ * B * (U : Matrix n n ℂ)
  let C' : Matrix n n ℂ := (U : Matrix n n ℂ)ᴴ * C * (U : Matrix n n ℂ)
  have hB'_psd : B'.PosSemidef := by
    have h1 := posSemidef_eq_sqrt_conjTranspose_mul hB
    have h2 : B' = (CFC.sqrt B * (U : Matrix n n ℂ))ᴴ * (CFC.sqrt B * (U : Matrix n n ℂ)) := by
      dsimp only [B']; conv_lhs => rw [h1]
      rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [h2]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have hC'_psd : C'.PosSemidef := by
    have h1 := posSemidef_eq_sqrt_conjTranspose_mul hC
    have h2 : C' = (CFC.sqrt C * (U : Matrix n n ℂ))ᴴ * (CFC.sqrt C * (U : Matrix n n ℂ)) := by
      dsimp only [C']; conv_lhs => rw [h1]
      rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [h2]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have hsub' : B' - C' = Matrix.diagonal (fun i => (hBC.eigenvalues i : ℂ)) := by
    dsimp only [B', C']
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, hdiag]
  have hstep : ∀ i : n, |hBC.eigenvalues i| ≤ (B' i i).re + (C' i i).re := by
    intro i
    have heq : (hBC.eigenvalues i : ℂ) = B' i i - C' i i := by
      have := congr_fun (congr_fun hsub' i) i
      simpa using this.symm
    have hre : hBC.eigenvalues i = (B' i i).re - (C' i i).re := by
      have := congr_arg Complex.re heq
      simpa using this
    have hb := posSemidef_diag_re_nonneg hB'_psd i
    have hc := posSemidef_diag_re_nonneg hC'_psd i
    rw [hre, abs_le]
    constructor <;> linarith
  calc ∑ i, |hBC.eigenvalues i|
      ≤ ∑ i, ((B' i i).re + (C' i i).re) := Finset.sum_le_sum fun i _ => hstep i
    _ = (B'.trace + C'.trace).re := by
        simp [Matrix.trace, Matrix.diag_apply, Finset.sum_add_distrib]
    _ = (B.trace + C.trace).re := by
        rw [trace_conjTranspose_unitary U B, trace_conjTranspose_unitary U C]
private lemma partialTraceRight_sub {a b : Type} [Fintype b]
    (X Y : Matrix (a × b) (a × b) ℂ) :
    partialTraceRight (X - Y) = partialTraceRight X - partialTraceRight Y := by
  ext i j
  simp [partialTraceRight, Finset.sum_sub_distrib]
private lemma partialTraceRight_trace {a b : Type} [Fintype a] [Fintype b]
    (X : Matrix (a × b) (a × b) ℂ) :
    (partialTraceRight X).trace = X.trace := by
  simp [Matrix.trace, Matrix.diag_apply, partialTraceRight, Fintype.sum_prod_type]
private lemma partialTraceRight_posSemidef {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {P : Matrix (a × b) (a × b) ℂ} (hP : P.PosSemidef) :
    (partialTraceRight P).PosSemidef := by
  have h1 := posSemidef_eq_sqrt_conjTranspose_mul hP
  let S := CFC.sqrt P
  let Sk : b → Matrix (a × b) a ℂ := fun k z i => S z (i, k)
  have hsum : partialTraceRight P = ∑ k : b, (Sk k)ᴴ * Sk k := by
    ext i j
    simp only [partialTraceRight, Matrix.of_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hP_entry := congr_fun (congr_fun h1 (i, k)) (j, k)
    rw [hP_entry]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rfl
  rw [hsum]
  refine Finset.sum_induction (fun k => (Sk k)ᴴ * Sk k) (fun M => M.PosSemidef)
    (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero (fun k _ => ?_)
  exact Matrix.posSemidef_conjTranspose_mul_self (Sk k)
theorem solution {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (σ ρ : Matrix (a × b) (a × b) ℂ)
    (hσ : IsDensityOperator σ) (hρ : IsDensityOperator ρ) :
    traceNorm (partialTraceRight σ - partialTraceRight ρ) ≤ traceNorm (σ - ρ) := by
  have hH : (σ - ρ).IsHermitian := hσ.1.isHermitian.sub hρ.1.isHermitian
  obtain ⟨P, Q, hP, hQ, hPQ, htr⟩ := jordan_decomp_hermitian hH
  have hptr : partialTraceRight σ - partialTraceRight ρ =
      partialTraceRight P - partialTraceRight Q := by
    rw [← partialTraceRight_sub, hPQ, partialTraceRight_sub]
  rw [hptr, ← htr]
  calc traceNorm (partialTraceRight P - partialTraceRight Q)
      ≤ ((partialTraceRight P).trace + (partialTraceRight Q).trace).re :=
        traceNorm_le_trace_add_of_sub (partialTraceRight_posSemidef hP)
          (partialTraceRight_posSemidef hQ)
    _ = (P.trace + Q.trace).re := by
        rw [partialTraceRight_trace, partialTraceRight_trace]
end KEpf.PTr

/-! ### AgnosticTNS.Aux.A37.pure_trace_distance (proof of the published theorem, reproduced) -/
namespace KEpf.A37

open Matrix
open scoped ComplexOrder MatrixOrder
namespace AgnosticTNS.Aux.A37pf
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]
noncomputable def NN (v : ι → ℂ) : ℝ := ∑ x, ‖v x‖ ^ 2
lemma traceNorm_eq (X : Matrix ι ι ℂ) (hX : X.IsHermitian) :
    WildeQIT.traceNorm X = ∑ i, |hX.eigenvalues i| := by
  set U : Matrix ι ι ℂ := (hX.eigenvectorUnitary : Matrix ι ι ℂ)
  have hspec : X = U * Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * star U := by
    conv_lhs => rw [hX.spectral_theorem]
    rfl
  have hU : star U * U = 1 := Unitary.coe_star_mul_self _
  have conj_mul : ∀ d e : ι → ℂ, (U * Matrix.diagonal d * star U) * (U * Matrix.diagonal e * star U) =
      U * Matrix.diagonal (fun i => d i * e i) * star U := by
    intro d e
    have : U * Matrix.diagonal d * star U * (U * Matrix.diagonal e * star U) =
        U * Matrix.diagonal d * (star U * U) * Matrix.diagonal e * star U := by
      simp only [Matrix.mul_assoc]
    rw [this, hU, Matrix.mul_one, Matrix.mul_assoc U (Matrix.diagonal d), Matrix.diagonal_mul_diagonal]
  have trace_conj : ∀ d : ι → ℂ, Matrix.trace (U * Matrix.diagonal d * star U) = ∑ i, d i := by
    intro d; rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal]
  set B : Matrix ι ι ℂ := U * Matrix.diagonal (fun i => ((|hX.eigenvalues i| : ℝ) : ℂ)) * star U
  have hB : 0 ≤ B := by
    rw [Matrix.nonneg_iff_posSemidef]
    have := (Matrix.PosSemidef.diagonal (R := ℂ) (n := ι)
      (d := fun i => ((|hX.eigenvalues i| : ℝ) : ℂ)) (fun i => by
        simp only [Pi.zero_apply]; exact_mod_cast abs_nonneg _)).mul_mul_conjTranspose_same U
    simpa [B, Matrix.star_eq_conjTranspose] using this
  have hBB : B * B = Xᴴ * X := by
    have e1 : Xᴴ * X = (U * Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * star U) *
        (U * Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * star U) := by
      rw [hX.eq, ← hspec]
    rw [e1, conj_mul, conj_mul]
    have : (fun i => ((|hX.eigenvalues i| : ℝ) : ℂ) * ((|hX.eigenvalues i| : ℝ) : ℂ)) =
        fun i => ((hX.eigenvalues i : ℝ) : ℂ) * ((hX.eigenvalues i : ℝ) : ℂ) := by
      funext i; rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, abs_mul_abs_self]
    rw [this]
  unfold WildeQIT.traceNorm
  rw [CFC.sqrt_unique hBB hB, trace_conj]
  simp [Complex.ofReal_re]
end AgnosticTNS.Aux.A37pf
open Matrix
open scoped ComplexOrder MatrixOrder
namespace AgnosticTNS.Aux.A37pf2
open AgnosticTNS.Aux.A37pf
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]
lemma dot_self (u : ι → ℂ) : star u ⬝ᵥ u = ((NN u : ℝ) : ℂ) := by
  simp only [NN, dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
lemma vmv_mul (a b c e : ι → ℂ) :
    vecMulVec a (star b) * vecMulVec c (star e) = (star b ⬝ᵥ c) • vecMulVec a (star e) := by
  ext x y
  simp only [mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct, Pi.star_apply,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring
lemma spec (X : Matrix ι ι ℂ) (hX : X.IsHermitian) :
    X = (hX.eigenvectorUnitary : Matrix ι ι ℂ) * Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) *
      star (hX.eigenvectorUnitary : Matrix ι ι ℂ) := by
  conv_lhs => rw [hX.spectral_theorem]
  rfl
lemma conj_mul' (U : Matrix ι ι ℂ) (hU : star U * U = 1) (d e : ι → ℂ) :
    (U * Matrix.diagonal d * star U) * (U * Matrix.diagonal e * star U) =
      U * Matrix.diagonal (fun i => d i * e i) * star U := by
  have : U * Matrix.diagonal d * star U * (U * Matrix.diagonal e * star U) =
      U * Matrix.diagonal d * (star U * U) * Matrix.diagonal e * star U := by
    simp only [Matrix.mul_assoc]
  rw [this, hU, Matrix.mul_one, Matrix.mul_assoc U (Matrix.diagonal d), Matrix.diagonal_mul_diagonal]
lemma trace_conj' (U : Matrix ι ι ℂ) (hU : star U * U = 1) (d : ι → ℂ) :
    Matrix.trace (U * Matrix.diagonal d * star U) = ∑ i, d i := by
  rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal]
lemma sq_eigs (X : Matrix ι ι ℂ) (hX : X.IsHermitian) :
    (X * X).trace.re = ∑ i, (hX.eigenvalues i) ^ 2 := by
  have hU : star (hX.eigenvectorUnitary : Matrix ι ι ℂ) * (hX.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    Unitary.coe_star_mul_self _
  have e : X * X = (hX.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ) * ((hX.eigenvalues i : ℝ) : ℂ)) *
      star (hX.eigenvectorUnitary : Matrix ι ι ℂ) := by
    conv_lhs => rw [spec X hX]
    exact conj_mul' _ hU _ _
  rw [e, trace_conj' _ hU]
  simp [pow_two, ← Complex.ofReal_mul]
lemma rank_le_two (u v : ι → ℂ) :
    (vecMulVec u (star u) - vecMulVec v (star v)).rank ≤ 2 := by
  unfold Matrix.rank
  have hle : LinearMap.range (vecMulVec u (star u) - vecMulVec v (star v)).mulVecLin ≤
      Submodule.span ℂ (Set.range ![u, v]) := by
    rintro y ⟨x, rfl⟩
    have : (vecMulVec u (star u) - vecMulVec v (star v)).mulVecLin x =
        (star u ⬝ᵥ x) • u - (star v ⬝ᵥ x) • v := by
      rw [mulVecLin_apply]
      funext k
      rw [sub_mulVec]
      simp only [Pi.sub_apply, mulVec, dotProduct, vecMulVec_apply,
        Pi.smul_apply, smul_eq_mul, Pi.star_apply, Finset.sum_mul]
      congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    refine Submodule.sub_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
  calc Module.finrank ℂ (LinearMap.range (vecMulVec u (star u) - vecMulVec v (star v)).mulVecLin)
      ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range ![u, v])) := Submodule.finrank_mono hle
    _ ≤ Fintype.card (Fin 2) := finrank_range_le_card _
    _ = 2 := by simp
lemma trace_sq (u v : ι → ℂ) (hu : NN u = 1) (hv : NN v = 1) :
    ((vecMulVec u (star u) - vecMulVec v (star v)) * (vecMulVec u (star u) - vecMulVec v (star v))).trace.re
      = 2 - 2 * ‖star u ⬝ᵥ v‖ ^ 2 := by
  rw [sub_mul, mul_sub, mul_sub, vmv_mul, vmv_mul, vmv_mul, vmv_mul]
  simp only [trace_sub, trace_smul, trace_vecMulVec, smul_eq_mul, Complex.sub_re]
  rw [dot_self, dot_self, hu, hv]
  have h1 : u ⬝ᵥ star v = star (star u ⬝ᵥ v) := by
    rw [star_dotProduct, star_star, dotProduct_comm]
  have h2 : v ⬝ᵥ star u = star u ⬝ᵥ v := by rw [dotProduct_comm]
  have h3 : star v ⬝ᵥ u = star (star u ⬝ᵥ v) := star_dotProduct _ _
  rw [h1, h2, h3, dotProduct_comm u (star u), dot_self, hu, dotProduct_comm v (star v), dot_self, hv]
  have : (star (star u ⬝ᵥ v) * (star u ⬝ᵥ v)).re = ‖star u ⬝ᵥ v‖ ^ 2 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    norm_cast
  have h4 : ((star u ⬝ᵥ v) * star (star u ⬝ᵥ v)).re = ‖star u ⬝ᵥ v‖ ^ 2 := by
    rw [mul_comm]; exact this
  simp only [Complex.ofReal_one, one_mul, Complex.one_re]
  rw [this, h4]; ring
end AgnosticTNS.Aux.A37pf2
namespace AgnosticTNS.Aux.A37pf3
open AgnosticTNS.Aux.A37pf AgnosticTNS.Aux.A37pf2
lemma key_real {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℝ)
    (hc : (Finset.univ.filter fun i => f i ≠ 0).card ≤ 2) (hs : ∑ i, f i = 0) :
    (∑ i, |f i|) ^ 2 = 2 * ∑ i, f i ^ 2 := by
  set N := Finset.univ.filter fun i => f i ≠ 0 with hN
  have hz : ∀ x ∈ (Finset.univ : Finset ι), x ∉ N → f x = 0 := by
    intro x _ hx; rw [hN, Finset.mem_filter] at hx; push Not at hx; exact hx (Finset.mem_univ x)
  have e1 : ∑ i, f i = ∑ i ∈ N, f i :=
    (Finset.sum_subset (Finset.subset_univ N) hz).symm
  have e2 : ∑ i, |f i| = ∑ i ∈ N, |f i| :=
    (Finset.sum_subset (Finset.subset_univ N) fun x hx hx' => by rw [hz x hx hx', abs_zero]).symm
  have e3 : ∑ i, f i ^ 2 = ∑ i ∈ N, f i ^ 2 :=
    (Finset.sum_subset (Finset.subset_univ N) fun x hx hx' => by rw [hz x hx hx']; ring).symm
  rw [e1] at hs; rw [e2, e3]
  interval_cases hcard : N.card
  · rw [Finset.card_eq_zero] at hcard; simp [hcard]
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hcard
    rw [ha] at hs ⊢; simp only [Finset.sum_singleton] at hs ⊢
    rw [hs]; simp
  · obtain ⟨a, b, hab, h⟩ := Finset.card_eq_two.1 hcard
    rw [h] at hs ⊢
    rw [Finset.sum_pair hab] at hs ⊢; rw [Finset.sum_pair hab]
    have hb : f b = -f a := by linarith
    rw [hb, abs_neg]
    have := sq_abs (f a)
    nlinarith
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem pure_eq (u v : ι → ℂ) (hu : NN u = 1) (hv : NN v = 1) :
    WildeQIT.traceNorm (vecMulVec u (star u) - vecMulVec v (star v)) =
      2 * Real.sqrt (1 - ‖star u ⬝ᵥ v‖ ^ 2) := by
  set A := vecMulVec u (star u) - vecMulVec v (star v) with hA
  have hH : A.IsHermitian := by
    rw [hA]; unfold IsHermitian
    rw [conjTranspose_sub, conjTranspose_vecMulVec, conjTranspose_vecMulVec, star_star, star_star]
  rw [traceNorm_eq A hH]
  have hrank := rank_le_two u v
  rw [← hA, hH.rank_eq_card_non_zero_eigs, Fintype.card_subtype] at hrank
  have hsq : ∑ i, hH.eigenvalues i ^ 2 = 2 - 2 * ‖star u ⬝ᵥ v‖ ^ 2 := by
    rw [← sq_eigs A hH]; exact trace_sq u v hu hv
  have htr : ∑ i, hH.eigenvalues i = 0 := by
    have h1 := hH.trace_eq_sum_eigenvalues
    have h2 : A.trace = 0 := by
      rw [hA, trace_sub, trace_vecMulVec, trace_vecMulVec, dotProduct_comm u (star u),
        dotProduct_comm v (star v), dot_self, dot_self, hu, hv]; simp
    rw [h2] at h1
    have := congrArg Complex.re h1
    simpa [Complex.re_sum] using this.symm
  have hk := key_real (fun i => hH.eigenvalues i) hrank htr
  have hc : 0 ≤ 1 - ‖star u ⬝ᵥ v‖ ^ 2 := by
    have : 0 ≤ ∑ i, hH.eigenvalues i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith
  have hnn : 0 ≤ ∑ i, |hH.eigenvalues i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have key : (∑ i, |hH.eigenvalues i|) ^ 2 = (2 * Real.sqrt (1 - ‖star u ⬝ᵥ v‖ ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hc, hk, hsq]; ring
  exact (pow_left_inj₀ hnn (by positivity) (by norm_num : (2:ℕ) ≠ 0)).1 key
end AgnosticTNS.Aux.A37pf3
open AgnosticTNS.Aux.A37pf AgnosticTNS.Aux.A37pf3 in
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (u v : ι → ℂ)
    (hu : ∑ x, ‖u x‖ ^ 2 = 1) (hv : ∑ x, ‖v x‖ ^ 2 = 1) :
    WildeQIT.traceNorm (vecMulVec u (star u) - vecMulVec v (star v)) =
      2 * Real.sqrt (1 - ‖star u ⬝ᵥ v‖ ^ 2) :=
  pure_eq u v hu hv
end KEpf.A37

/-! ### DHRUniq.traceNorm_pureState_sub (proof of the published theorem, reproduced) -/
namespace KEpf.PSub

set_option autoImplicit false
open DHRUniq ObliviousRSP WildeQIT
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (ψ φ : ι → ℂ)
    (hψ : IsUnitVec ψ) (hφ : IsUnitVec φ) (ε : ℝ) (hε : 1 - ε ≤ ‖∑ z, star (ψ z) * φ z‖ ^ 2) :
    traceNorm (pureState ψ - pureState φ) = 2 * Real.sqrt (1 - ‖∑ z, star (ψ z) * φ z‖ ^ 2) ∧
      2 * Real.sqrt (1 - ‖∑ z, star (ψ z) * φ z‖ ^ 2) ≤ 2 * Real.sqrt ε := by
  constructor
  · exact KEpf.A37.solution ψ φ hψ hφ
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num)
end KEpf.PSub

/-! ### DHRUniq.uniqueness_theorem (proof of the published theorem, reproduced) -/
namespace KEpf.Uniq

open Matrix Kronecker Filter Topology Polynomial
open scoped MatrixOrder ComplexOrder
open ObliviousRSP (pureState)
open WildeQIT (IsDensityOperator traceNorm partialTraceRight)
open WildeQIT.QMemory (vonNeumann)
open WildeQIT.EntManip (entEntropy tensorPowVec)
open DHRUniq
private lemma isUnitVec_sum_star_mul {ι : Type} [Fintype ι] {v : ι → ℂ} (hv : IsUnitVec v) :
    ∑ x, star (v x) * v x = 1 := by
  have h1 : ∀ x : ι, star (v x) * v x = ((‖v x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [h1, ← Complex.ofReal_sum]
  rw [hv, Complex.ofReal_one]
private lemma isUnitVec_prod {a b : Type} [Fintype a] [Fintype b] {u : a → ℂ} {v : b → ℂ}
    (hu : IsUnitVec u) (hv : IsUnitVec v) : IsUnitVec (fun z : a × b => u z.1 * v z.2) := by
  unfold IsUnitVec
  rw [Fintype.sum_prod_type]
  simp_rw [norm_mul, mul_pow, ← Finset.mul_sum]
  rw [hv]
  simp only [mul_one]
  exact hu
private lemma pureState_isDensityOperator {ι : Type} [Fintype ι] {v : ι → ℂ} (hv : IsUnitVec v) :
    IsDensityOperator (pureState v) := by
  refine ⟨?_, ?_⟩
  · have h : pureState v = (Matrix.of (fun (_ : Unit) (x : ι) => star (v x)))ᴴ *
        Matrix.of (fun (_ : Unit) (x : ι) => star (v x)) := by
      ext x y; simp [pureState, Matrix.vecMulVec_apply, Matrix.mul_apply]
    rw [h]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  · simp only [Matrix.trace, Matrix.diag, pureState, Matrix.vecMulVec_apply, Pi.star_apply]
    have h1 : ∀ x : ι, v x * star (v x) = star (v x) * v x := fun x => mul_comm _ _
    simp_rw [h1]
    exact isUnitVec_sum_star_mul hv
private lemma isUnitVec_tensorPowVec {a b : Type} [Fintype a] [Fintype b]
    {ψ : a × b → ℂ} (hψ : IsUnitVec ψ) (n : ℕ) : IsUnitVec (tensorPowVec ψ n) := by
  unfold IsUnitVec tensorPowVec
  have hnorm : ∀ z : (Fin n → a) × (Fin n → b),
      ‖∏ i : Fin n, ψ (z.1 i, z.2 i)‖ ^ 2 = ∏ i : Fin n, ‖ψ (z.1 i, z.2 i)‖ ^ 2 := by
    intro z; rw [norm_prod, Finset.prod_pow]
  simp_rw [hnorm]
  let eqv : (Fin n → a × b) ≃ (Fin n → a) × (Fin n → b) :=
    { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
      invFun := fun p i => (p.1 i, p.2 i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← eqv.sum_comp]
  have hsimp : ∀ f : Fin n → a × b,
      ∏ i : Fin n, ‖ψ ((eqv f).1 i, (eqv f).2 i)‖ ^ 2 = ∏ i : Fin n, ‖ψ (f i)‖ ^ 2 := fun _ => rfl
  simp_rw [hsimp]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (z : a × b) => ‖ψ z‖ ^ 2)]
  simp only [show ∑ z : a × b, ‖ψ z‖ ^ 2 = 1 from hψ, Finset.prod_const_one]
private lemma partialTraceRight_pureState_isDensityOperator {a b : Type} [Fintype a] [Fintype b]
    {ψ : a × b → ℂ} (hψ : IsUnitVec ψ) : IsDensityOperator (partialTraceRight (pureState ψ)) := by
  let M : Matrix a b ℂ := Matrix.of (fun x y => ψ (x, y))
  have hEq : partialTraceRight (pureState ψ) = (Mᴴ)ᴴ * Mᴴ := by
    ext x₁ x₂
    simp [partialTraceRight, pureState, Matrix.vecMulVec_apply, Matrix.mul_apply, M]
  refine ⟨hEq ▸ Matrix.posSemidef_conjTranspose_mul_self Mᴴ, ?_⟩
  simp only [Matrix.trace, Matrix.diag, partialTraceRight, Matrix.of_apply, pureState,
    Matrix.vecMulVec_apply, Pi.star_apply]
  have hprod : ∑ x : a, ∑ y : b, ψ (x, y) * star (ψ (x, y)) =
      ∑ z : a × b, star (ψ z) * ψ z := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => mul_comm _ _
  rw [hprod, isUnitVec_sum_star_mul hψ]
private lemma unitary_conjTranspose_mul {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.mp U.2
private lemma unitary_mul_conjTranspose {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff.mp U.2
private lemma trace_conj_unitary {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    ((U : Matrix n n ℂ) * A * (U : Matrix n n ℂ)ᴴ).trace = A.trace := by
  rw [Matrix.trace_mul_cycle, unitary_conjTranspose_mul, Matrix.one_mul]
private lemma spectral_decomp {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    RCLike.ofReal_eq_complex_ofReal, Function.comp_def] using hA.spectral_theorem
private lemma aeval_conj_diagonal {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ) (p : Polynomial ℝ) :
    Polynomial.aeval ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ) p =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i => ((p.eval (d i) : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
  let A : Matrix n n ℂ := (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.eval_add, Complex.ofReal_add]
    rw [hp, hq, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  | monomial k c =>
    have hpow : ∀ m : ℕ, A ^ m =
        (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (((d i) ^ m : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
      intro m
      induction m with
      | zero => simp [Matrix.diagonal_one, unitary_mul_conjTranspose]
      | succ m hm =>
        rw [pow_succ, hm]
        dsimp only [A]
        calc ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (((d i) ^ m : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ) *
              ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ)
            = (U : Matrix n n ℂ) * (Matrix.diagonal (fun i => (((d i) ^ m : ℝ) : ℂ)) *
                ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
                Matrix.diagonal (fun i => (d i : ℂ))) * (U : Matrix n n ℂ)ᴴ := by
              simp only [Matrix.mul_assoc]
          _ = _ := by
              rw [unitary_conjTranspose_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
              congr 2; ext i j
              by_cases hij : i = j
              · subst hij; simp [pow_succ, Complex.ofReal_mul]
              · simp [hij]
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
    change (c : ℂ) • A ^ k = _
    rw [hpow k, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp [Polynomial.eval_monomial, Complex.ofReal_mul]
    · simp [hij]
private lemma cfc_eval_eq_aeval {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsSelfAdjoint A) (p : Polynomial ℝ) :
    cfc (fun x => p.eval x) A = Polynomial.aeval A p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hcontp : ContinuousOn (fun x => p.eval x) (spectrum ℝ A) := p.continuous.continuousOn
    have hcontq : ContinuousOn (fun x => q.eval x) (spectrum ℝ A) := q.continuous.continuousOn
    simp only [Polynomial.eval_add, map_add]
    rw [cfc_add (hf := hcontp) (hg := hcontq), hp, hq]
  | monomial k c =>
    have h1 : (fun x : ℝ => (Polynomial.monomial k c).eval x) = fun x => c * x ^ k := by
      ext x; simp [Polynomial.eval_monomial]
    rw [h1, cfc_const_mul c (fun x : ℝ => x ^ k) A (hf := (continuous_pow k).continuousOn),
      cfc_pow_id (R := ℝ) A k, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, Matrix.one_mul]
private lemma cfc_conj_diagonal {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ) (f : ℝ → ℝ) :
    cfc f ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ) =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (f (d i) : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
  let A : Matrix n n ℂ := (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ
  have hA_sa : IsSelfAdjoint A := by
    rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose]
    dsimp only [A]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose]
    simp only [Matrix.mul_assoc]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hspec : spectrum ℝ A ⊆ Set.range d := by
    intro x hx
    rw [spectrum.mem_iff] at hx
    by_contra hnot
    apply hx
    have hne : ∀ i, (x : ℂ) - (d i : ℂ) ≠ 0 := by
      intro i h0; apply hnot
      exact ⟨i, Complex.ofReal_injective (sub_eq_zero.mp h0).symm⟩
    have halg : algebraMap ℝ (Matrix n n ℂ) x - A =
        (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (x : ℂ) - (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
      have h1 : algebraMap ℝ (Matrix n n ℂ) x =
          (U : Matrix n n ℂ) * Matrix.diagonal (fun _ : n => (x : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
        have hdiag : Matrix.diagonal (fun _ : n => (x : ℂ)) = (x : ℂ) • (1 : Matrix n n ℂ) := by
          ext i j; by_cases hij : i = j <;> simp [hij]
        rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, unitary_mul_conjTranspose,
          Algebra.algebraMap_eq_smul_one]
        rfl
      rw [h1]
      dsimp only [A]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    refine isUnit_iff_exists_inv.mpr ⟨(U : Matrix n n ℂ) *
      Matrix.diagonal (fun i => ((x : ℂ) - (d i : ℂ))⁻¹) * (U : Matrix n n ℂ)ᴴ, ?_⟩
    rw [halg]
    calc _ = (U : Matrix n n ℂ) * (Matrix.diagonal (fun i => (x : ℂ) - (d i : ℂ)) *
          ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
          Matrix.diagonal (fun i => ((x : ℂ) - (d i : ℂ))⁻¹)) * (U : Matrix n n ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [unitary_conjTranspose_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          have h1 : Matrix.diagonal (fun i => ((x : ℂ) - (d i : ℂ)) * ((x : ℂ) - (d i : ℂ))⁻¹) = 1 := by
            ext i j
            by_cases hij : i = j
            · subst hij; simp [mul_inv_cancel₀ (hne i)]
            · simp [hij]
          rw [h1, Matrix.mul_one, unitary_mul_conjTranspose]
  let s : Finset ℝ := Finset.univ.image d
  let p : Polynomial ℝ :=
    ∑ x ∈ s, Polynomial.C (f x) *
      ∏ y ∈ s.erase x, Polynomial.C ((x - y)⁻¹) * (Polynomial.X - Polynomial.C y)
  have hp_eq : ∀ x ∈ s, p.eval x = f x := by
    intro x hx
    dsimp only [p]
    rw [Polynomial.eval_finsetSum, Finset.sum_eq_single x]
    · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      have hprod : ∏ y ∈ s.erase x, (Polynomial.C (x - y)⁻¹ * (Polynomial.X - Polynomial.C y)).eval x = 1 := by
        refine Finset.prod_eq_one fun y hy => ?_
        have hxy : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hy).1)
        simp [inv_mul_cancel₀ hxy]
      rw [hprod, mul_one]
    · intro z hz hzx
      rw [Polynomial.eval_mul, Polynomial.eval_prod]
      have hx_mem : x ∈ s.erase z := Finset.mem_erase.mpr ⟨Ne.symm hzx, hx⟩
      have h0 : ∏ y ∈ s.erase z, (Polynomial.C (z - y)⁻¹ * (Polynomial.X - Polynomial.C y)).eval x = 0 :=
        Finset.prod_eq_zero hx_mem (by simp)
      rw [h0, mul_zero]
    · intro hnot; exact absurd hx hnot
  have hcongr : Set.EqOn f (fun x => p.eval x) (spectrum ℝ A) := by
    intro x hx
    obtain ⟨i, rfl⟩ := hspec hx
    exact (hp_eq (d i) (Finset.mem_image_of_mem d (Finset.mem_univ i))).symm
  have hcfc : cfc f A = cfc (fun x => p.eval x) A := cfc_congr hcongr
  rw [show ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ) = A from rfl,
    hcfc, cfc_eval_eq_aeval hA_sa p, aeval_conj_diagonal]
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij; simp [hp_eq (d i) (Finset.mem_image_of_mem d (Finset.mem_univ i))]
  · simp [hij]
private lemma vonNeumann_eq_sum_eigenvalues {n : Type} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hH : ρ.IsHermitian) :
    vonNeumann ρ = - ∑ i : n, hH.eigenvalues i * Real.logb 2 (hH.eigenvalues i) := by
  let U := hH.eigenvectorUnitary
  let d := hH.eigenvalues
  have hspec : ρ = (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ :=
    spectral_decomp hH
  unfold vonNeumann
  conv_lhs => rw [hspec]
  rw [cfc_conj_diagonal]
  have hmul : ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ) *
      ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (Real.logb 2 (d i) : ℂ)) * (U : Matrix n n ℂ)ᴴ) =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i => ((d i * Real.logb 2 (d i) : ℝ) : ℂ)) *
        (U : Matrix n n ℂ)ᴴ := by
    calc _ = (U : Matrix n n ℂ) * (Matrix.diagonal (fun i => (d i : ℂ)) *
          ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
          Matrix.diagonal (fun i => (Real.logb 2 (d i) : ℂ))) * (U : Matrix n n ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [unitary_conjTranspose_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp [Complex.ofReal_mul]
          · simp [hij]
  rw [hmul, trace_conj_unitary, Matrix.trace_diagonal]
  simp only [Complex.re_sum, Complex.ofReal_re]
  rfl
private lemma charpoly_diagonal_eq {n : Type} [Fintype n] [DecidableEq n] (d : n → ℂ) :
    (Matrix.diagonal d).charpoly = ∏ i : n, (Polynomial.X - Polynomial.C (d i)) := by
  unfold Matrix.charpoly Matrix.charmatrix
  have hdiag : Matrix.scalar n Polynomial.X - Polynomial.C.mapMatrix (Matrix.diagonal d) =
      Matrix.diagonal (fun i => Polynomial.X - Polynomial.C (d i)) := by
    apply Matrix.ext; intro i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.scalar_apply, RingHom.mapMatrix_apply]
    · simp [Matrix.scalar_apply, RingHom.mapMatrix_apply, hij]
  rw [hdiag, Matrix.det_diagonal]
private lemma charpoly_roots_re_eq_eigenvalues {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hH : A.IsHermitian) :
    A.charpoly.roots.map Complex.re = Finset.univ.val.map hH.eigenvalues := by
  let U := hH.eigenvectorUnitary
  let D : Matrix n n ℂ := Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))
  have hcp : A.charpoly = D.charpoly := by
    have hspec : A = (U : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ := spectral_decomp hH
    conv_lhs => rw [hspec]
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, unitary_conjTranspose_mul, Matrix.one_mul]
  rw [hcp, charpoly_diagonal_eq]
  have hne : (∏ i : n, (Polynomial.X - Polynomial.C (hH.eigenvalues i : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
  rw [Polynomial.roots_prod (fun i => Polynomial.X - Polynomial.C (hH.eigenvalues i : ℂ)) Finset.univ hne]
  have hroots : Finset.univ.val.bind (fun i => (Polynomial.X - Polynomial.C (hH.eigenvalues i : ℂ)).roots) =
      Finset.univ.val.map (fun i => (hH.eigenvalues i : ℂ)) := by
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  rw [hroots, Multiset.map_map]
  simp
private lemma schmidtCoeffs_multiset {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    (ψ : a × b → ℂ) (hψ : IsUnitVec ψ) :
    let hH := (partialTraceRight_pureState_isDensityOperator hψ).1.isHermitian
    (schmidtCoeffs ψ : Multiset ℝ) = (Finset.univ.val.map hH.eigenvalues).filter (· ≠ 0) := by
  intro hH
  classical
  unfold schmidtCoeffs
  rw [Multiset.sort_eq, charpoly_roots_re_eq_eigenvalues hH]
private lemma schmidtCoeffs_props {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    (ψ : a × b → ℂ) (hψ : IsUnitVec ψ) :
    (∀ x ∈ schmidtCoeffs ψ, 0 < x) ∧
    (schmidtCoeffs ψ).sum = 1 ∧
    (schmidtCoeffs ψ).Pairwise (· ≥ ·) ∧
    entEntropy ψ = - ((schmidtCoeffs ψ).map (fun x => x * Real.logb 2 x)).sum := by
  have hρ := partialTraceRight_pureState_isDensityOperator hψ
  have hH := hρ.1.isHermitian
  have hms := schmidtCoeffs_multiset ψ hψ
  dsimp only at hms
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ (schmidtCoeffs ψ : Multiset ℝ) := Multiset.mem_coe.mpr hx
    rw [hms, Multiset.mem_filter, Multiset.mem_map] at hx'
    rcases hx' with ⟨⟨i, _, rfl⟩, hne⟩
    exact lt_of_le_of_ne (hρ.1.eigenvalues_nonneg i) (Ne.symm hne)
  · have hsum_ms : (schmidtCoeffs ψ).sum = ((schmidtCoeffs ψ : Multiset ℝ)).sum := rfl
    rw [hsum_ms, hms]
    have hfilt_sum : ((Finset.univ.val.map hH.eigenvalues).filter (· ≠ 0)).sum =
        (Finset.univ.val.map hH.eigenvalues).sum := by
      conv_rhs => rw [← Multiset.filter_add_not (· ≠ 0) (Finset.univ.val.map hH.eigenvalues), Multiset.sum_add]
      have h0 : ((Finset.univ.val.map hH.eigenvalues).filter (fun x => ¬ x ≠ 0)).sum = 0 := by
        apply Multiset.sum_eq_zero
        intro x hx
        rw [Multiset.mem_filter] at hx
        exact not_not.mp hx.2
      rw [h0, add_zero]
    rw [hfilt_sum]
    have htr := hH.trace_eq_sum_eigenvalues
    rw [hρ.2] at htr
    have hre := congr_arg Complex.re htr
    simp only [Complex.one_re, Complex.re_sum] at hre
    exact hre.symm
  · classical
    unfold schmidtCoeffs
    exact Multiset.pairwise_sort _ (· ≥ ·)
  · unfold entEntropy
    rw [vonNeumann_eq_sum_eigenvalues hH]
    congr 1
    have hmap_sum : ((schmidtCoeffs ψ).map (fun x => x * Real.logb 2 x)).sum =
        ((schmidtCoeffs ψ : Multiset ℝ).map (fun x => x * Real.logb 2 x)).sum := rfl
    rw [hmap_sum, hms]
    have hfilt : (((Finset.univ.val.map hH.eigenvalues).filter (· ≠ 0)).map
        (fun x => x * Real.logb 2 x)).sum =
        ((Finset.univ.val.map hH.eigenvalues).map (fun x => x * Real.logb 2 x)).sum := by
      have hsplit := Multiset.filter_add_not (· ≠ 0) (Finset.univ.val.map hH.eigenvalues)
      conv_rhs => rw [← hsplit, Multiset.map_add, Multiset.sum_add]
      have h0 : (((Finset.univ.val.map hH.eigenvalues).filter (fun x => ¬ x ≠ 0)).map
          (fun x => x * Real.logb 2 x)).sum = 0 := by
        apply Multiset.sum_eq_zero
        intro y hy
        rw [Multiset.mem_map] at hy
        rcases hy with ⟨x, hx, rfl⟩
        rw [Multiset.mem_filter] at hx
        rw [not_not.mp hx.2, zero_mul]
      rw [h0, add_zero]
    rw [hfilt, Multiset.map_map]
    rfl
private lemma shannon_supergrad {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    (- x * Real.logb 2 x) - (- y * Real.logb 2 y) ≤
      (-(Real.log y + 1) / Real.log 2) * (x - y) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [Real.logb, Real.logb]
  have heq : (- x * (Real.log x / Real.log 2)) - (- y * (Real.log y / Real.log 2)) ≤
      (-(Real.log y + 1) / Real.log 2) * (x - y) ↔
      (- x * Real.log x + y * Real.log y) / Real.log 2 ≤
      (-(Real.log y + 1) * (x - y)) / Real.log 2 := by
    constructor <;> intro h <;> linarith [show (- x * (Real.log x / Real.log 2)) - (- y * (Real.log y / Real.log 2)) =
      (- x * Real.log x + y * Real.log y) / Real.log 2 by ring,
      show (-(Real.log y + 1) / Real.log 2) * (x - y) = (-(Real.log y + 1) * (x - y)) / Real.log 2 by ring]
  rw [heq, div_le_div_iff_of_pos_right hlog2]
  by_cases hx0 : x = 0
  · subst hx0; simp; linarith
  · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hy hxpos)
    rw [Real.log_div (ne_of_gt hy) (ne_of_gt hxpos)] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hxpos)
    have h1 : x * (y / x - 1) = y - x := by field_simp [ne_of_gt hxpos]
    rw [h1] at hmul
    linarith
private lemma shannon_schur_concave {q p : List ℝ}
    (hq_pos : ∀ x ∈ q, 0 < x) (hp_pos : ∀ x ∈ p, 0 < x)
    (hq_sum : q.sum = 1) (hp_sum : p.sum = 1)
    (hp_anti : p.Pairwise (· ≥ ·))
    (hmaj : Majorizes q p) :
    - (q.map (fun x => x * Real.logb 2 x)).sum ≤ - (p.map (fun x => x * Real.logb 2 x)).sum := by
  have hlen : q.length ≤ p.length := by
    by_contra hlt
    push Not at hlt
    have htake := hmaj p.length (by simp [le_of_lt hlt])
    rw [List.take_length, hp_sum] at htake
    have hsplit : q = q.take p.length ++ q.drop p.length := (List.take_append_drop p.length q).symm
    have hdrop_ne : q.drop p.length ≠ [] := by
      intro hemp
      have := congr_arg List.length hemp
      simp at this; omega
    obtain ⟨z, zs, hdrop⟩ := List.exists_cons_of_ne_nil hdrop_ne
    have hz_pos : 0 < z := hq_pos z (by rw [hsplit, hdrop]; simp)
    have hzs_nn : 0 ≤ zs.sum := List.sum_nonneg fun x hx => le_of_lt (hq_pos x (by rw [hsplit, hdrop]; simp [hx]))
    have hq_eq : q.sum = (q.take p.length).sum + z + zs.sum := by
      conv_lhs => rw [hsplit, List.sum_append, hdrop, List.sum_cons]
      ring
    linarith
  let M := p.length
  have hM_pos : 0 < M := by
    by_contra h0; push Not at h0
    have : p = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h0)
    subst this; simp at hp_sum
  let pf : Fin M → ℝ := fun i => p[i.val]
  let qf : Fin M → ℝ := fun i => if h : i.val < q.length then q[i.val] else 0
  have hpf_pos : ∀ i : Fin M, 0 < pf i := fun i => hp_pos _ (List.getElem_mem i.isLt)
  have hqf_nn : ∀ i : Fin M, 0 ≤ qf i := fun i => by
    simp only [qf]; split_ifs with h
    · exact le_of_lt (hq_pos _ (List.getElem_mem h))
    · exact le_refl 0
  have hpf_anti : Antitone pf := by
    intro i j hij
    by_cases hEq : i = j
    · subst hEq; exact le_refl _
    · have hlt : i.val < j.val := lt_of_le_of_ne hij (fun h => hEq (Fin.ext h))
      exact List.pairwise_iff_getElem.mp hp_anti i.val j.val i.isLt j.isLt hlt
  let c : Fin M → ℝ := fun i => -(Real.log (pf i) + 1) / Real.log 2
  have hc_mono : Monotone c := by
    intro i j hij
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    simp only [c]
    apply div_le_div_of_nonneg_right _ (le_of_lt hlog2)
    have hlog_le : Real.log (pf j) ≤ Real.log (pf i) :=
      Real.log_le_log (hpf_pos j) (hpf_anti hij)
    linarith
  have htake_p : ∀ k ≤ M, (p.take k).sum = ∑ i : Fin M, if i.val < k then pf i else 0 := by
    intro k hk
    have hp_ofFn : p = List.ofFn pf := by
      apply List.ext_getElem
      · simp [M]
      · intro i h1 h2; simp [pf]
    conv_lhs => rw [hp_ofFn]
    have htake : (List.ofFn pf).take k = List.ofFn (fun i : Fin k => pf ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) := by
      apply List.ext_getElem
      · simp [Nat.min_eq_left hk]
      · intro i h1 h2; simp
    rw [htake, List.sum_ofFn, ← Finset.sum_filter]
    let f_emb : Fin k ↪ Fin M :=
      ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hk⟩, fun a b h => Fin.ext (by simpa using h)⟩
    have hfilt : Finset.univ.filter (fun i : Fin M => i.val < k) = Finset.univ.map f_emb := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f_emb]
      exact ⟨fun hi => ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
    rw [hfilt, Finset.sum_map]
    rfl
  have htake_q : ∀ k ≤ M, (q.take k).sum = ∑ i : Fin M, if i.val < k then qf i else 0 := by
    intro k hk
    let m := min k q.length
    have hm_le_q : m ≤ q.length := min_le_right _ _
    have hm_le_k : m ≤ k := min_le_left _ _
    have hm_le_M : m ≤ M := le_trans hm_le_q hlen
    have hq_take : (q.take k).sum = ∑ i : Fin m, q[i.val]'(lt_of_lt_of_le i.isLt hm_le_q) := by
      have h1 : q.take k = List.ofFn (fun i : Fin m => q[i.val]'(lt_of_lt_of_le i.isLt hm_le_q)) := by
        apply List.ext_getElem
        · simp [m]
        · intro i h1 h2; simp
      rw [h1, List.sum_ofFn]
    rw [hq_take]
    have hsplit : ∑ i : Fin M, (if i.val < k then qf i else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < m), qf i := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [qf]
      by_cases h1 : i.val < k <;> by_cases h2 : i.val < q.length
      · have hm : i.val < m := lt_min h1 h2
        simp [h1, h2, hm]
      · have hm : ¬ i.val < m := fun h => h2 (lt_of_lt_of_le h hm_le_q)
        simp [h1, h2, hm]
      · have hm : ¬ i.val < m := fun h => h1 (lt_of_lt_of_le h hm_le_k)
        simp [h1, hm]
      · have hm : ¬ i.val < m := fun h => h1 (lt_of_lt_of_le h hm_le_k)
        simp [h1, hm]
    rw [hsplit]
    let f_emb : Fin m ↪ Fin M :=
      ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hm_le_M⟩, fun a b h => Fin.ext (by simpa using h)⟩
    have hfilt : Finset.univ.filter (fun i : Fin M => i.val < m) = Finset.univ.map f_emb := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f_emb]
      exact ⟨fun hi => ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
    rw [hfilt, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hval : (f_emb i).val = i.val := rfl
    have hlt : i.val < q.length := lt_of_lt_of_le i.isLt hm_le_q
    simp only [qf, hval, dif_pos hlt]
  let D : ℕ → ℝ := fun k => ∑ i : Fin M, if i.val < k then (qf i - pf i) else 0
  have hD_nn : ∀ k ≤ M, 0 ≤ D k := by
    intro k hk
    have hDeq : D k = (q.take k).sum - (p.take k).sum := by
      simp only [D, htake_q k hk, htake_p k hk, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    rw [hDeq, sub_nonneg]
    by_cases hkq : k ≤ q.length
    · exact hmaj k (le_min hk hkq)
    · push Not at hkq
      rw [List.take_of_length_le (le_of_lt hkq), hq_sum]
      calc (p.take k).sum ≤ (p.take k).sum + (p.drop k).sum := by
            have : 0 ≤ (p.drop k).sum := List.sum_nonneg fun x hx =>
              le_of_lt (hp_pos x (List.mem_of_mem_drop hx))
            linarith
        _ = p.sum := by rw [← List.sum_append, List.take_append_drop]
        _ = 1 := hp_sum
  have hD0 : D 0 = 0 := by simp [D]
  have hDM : D M = 0 := by
    have hDeq : D M = (q.take M).sum - (p.take M).sum := by
      simp only [D, htake_q M (le_refl M), htake_p M (le_refl M), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    rw [hDeq, List.take_of_length_le hlen, List.take_of_length_le (le_refl M), hq_sum, hp_sum, sub_self]
  have hD_step : ∀ i : Fin M, qf i - pf i = D (i.val + 1) - D i.val := by
    intro i
    simp only [D, ← Finset.sum_sub_distrib]
    have hterm : ∀ j : Fin M, (if j.val < i.val + 1 then qf j - pf j else 0) -
        (if j.val < i.val then qf j - pf j else 0) = if j = i then qf i - pf i else 0 := by
      intro j
      by_cases hj : j = i
      · subst hj; simp
      · have hne : j.val ≠ i.val := fun h => hj (Fin.ext h)
        by_cases hlt : j.val < i.val
        · have hlt1 : j.val < i.val + 1 := Nat.lt_succ_of_lt hlt
          simp [hj, hlt, hlt1]
        · have hlt1 : ¬ j.val < i.val + 1 := by omega
          simp [hj, hlt, hlt1]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have habel : ∑ i : Fin M, c i * (qf i - pf i) ≤ 0 := by
    have hsum_eq : ∑ i : Fin M, c i * (qf i - pf i) =
        c ⟨M - 1, Nat.sub_lt hM_pos zero_lt_one⟩ * D M - c ⟨0, hM_pos⟩ * D 0 +
          ∑ k : Fin (M - 1), (c ⟨k.val, by omega⟩ - c ⟨k.val + 1, by omega⟩) * D (k.val + 1) := by
      have h1 : ∑ i : Fin M, c i * (qf i - pf i) =
          (∑ i : Fin M, c i * D (i.val + 1)) - (∑ i : Fin M, c i * D i.val) := by
        simp_rw [hD_step, mul_sub, Finset.sum_sub_distrib]
      rw [h1]
      have hsplit1 : ∑ i : Fin M, c i * D (i.val + 1) =
          c ⟨M - 1, Nat.sub_lt hM_pos zero_lt_one⟩ * D M +
            ∑ k : Fin (M - 1), c ⟨k.val, by omega⟩ * D (k.val + 1) := by
        have hM1 : M - 1 + 1 = M := Nat.sub_add_cancel hM_pos
        let eqv : Fin M ≃ Option (Fin (M - 1)) :=
          { toFun := fun i => if h : i.val < M - 1 then some ⟨i.val, h⟩ else none
            invFun := fun o => match o with
              | none => ⟨M - 1, Nat.sub_lt hM_pos zero_lt_one⟩
              | some k => ⟨k.val, by omega⟩
            left_inv := fun i => by
              have hi := i.isLt
              by_cases h : i.val < M - 1
              · simp [h]
              · simp only [h, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
            right_inv := fun o => by
              cases o with
              | none => simp
              | some k => simp [k.isLt] }
        rw [← eqv.symm.sum_comp, Fintype.sum_option]
        simp only [eqv, Equiv.coe_fn_symm_mk, hM1]
      have hsplit2 : ∑ i : Fin M, c i * D i.val =
          c ⟨0, hM_pos⟩ * D 0 +
            ∑ k : Fin (M - 1), c ⟨k.val + 1, by omega⟩ * D (k.val + 1) := by
        let eqv : Fin M ≃ Option (Fin (M - 1)) :=
          { toFun := fun i => if h : 0 < i.val then some ⟨i.val - 1, by omega⟩ else none
            invFun := fun o => match o with
              | none => ⟨0, hM_pos⟩
              | some k => ⟨k.val + 1, by omega⟩
            left_inv := fun i => by
              have hi := i.isLt
              by_cases h : 0 < i.val
              · simp only [h, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
              · simp only [h, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
            right_inv := fun o => by
              cases o with
              | none => simp
              | some k => simp }
        rw [← eqv.symm.sum_comp, Fintype.sum_option]
        simp only [eqv, Equiv.coe_fn_symm_mk]
      rw [hsplit1, hsplit2]
      have hsub_sum : (∑ k : Fin (M - 1), c ⟨k.val, by omega⟩ * D (k.val + 1)) -
          (∑ k : Fin (M - 1), c ⟨k.val + 1, by omega⟩ * D (k.val + 1)) =
          ∑ k : Fin (M - 1), (c ⟨k.val, by omega⟩ - c ⟨k.val + 1, by omega⟩) * D (k.val + 1) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      linarith
    rw [hsum_eq, hDM, hD0, mul_zero, mul_zero, sub_zero, zero_add]
    refine Finset.sum_nonpos fun k _ => ?_
    have hc_le : c ⟨k.val, by omega⟩ ≤ c ⟨k.val + 1, by omega⟩ :=
      hc_mono (show (⟨k.val, by omega⟩ : Fin M) ≤ ⟨k.val + 1, by omega⟩ from Nat.le_succ _)
    have hDk : 0 ≤ D (k.val + 1) := hD_nn (k.val + 1) (by omega)
    nlinarith
  have hdiff : (∑ i : Fin M, (- qf i * Real.logb 2 (qf i))) -
      (∑ i : Fin M, (- pf i * Real.logb 2 (pf i))) ≤ 0 := by
    rw [← Finset.sum_sub_distrib]
    exact le_trans (Finset.sum_le_sum fun i _ => shannon_supergrad (hqf_nn i) (hpf_pos i)) habel
  have hsum_p_ent : - (p.map (fun x => x * Real.logb 2 x)).sum =
      ∑ i : Fin M, (- pf i * Real.logb 2 (pf i)) := by
    have hp_ofFn : p = List.ofFn pf := by
      apply List.ext_getElem
      · simp [M]
      · intro i h1 h2; simp [pf]
    rw [hp_ofFn, List.map_ofFn, List.sum_ofFn, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by simp [neg_mul]
  have hsum_q_ent : - (q.map (fun x => x * Real.logb 2 x)).sum =
      ∑ i : Fin M, (- qf i * Real.logb 2 (qf i)) := by
    have hsplit : ∑ i : Fin M, (- qf i * Real.logb 2 (qf i)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < q.length), (- qf i * Real.logb 2 (qf i)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [qf]; split_ifs <;> simp
    rw [hsplit]
    let f_emb : Fin q.length ↪ Fin M :=
      ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hlen⟩, fun a b h => Fin.ext (by simpa using h)⟩
    have hfilt : Finset.univ.filter (fun i : Fin M => i.val < q.length) = Finset.univ.map f_emb := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f_emb]
      exact ⟨fun hi => ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
    rw [hfilt, Finset.sum_map]
    have hq_ofFn : q = List.ofFn (fun i : Fin q.length => q[i.val]) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2; simp
    conv_lhs => rw [hq_ofFn, List.map_ofFn, List.sum_ofFn, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hval : (f_emb i).val = i.val := rfl
    simp only [Function.comp_def, qf, hval, dif_pos i.isLt, neg_mul]
  linarith
private lemma entEntropy_eq_of_isSchmidtDecomp {ι a b : Type} [Fintype ι] [DecidableEq ι]
    [Fintype a] [DecidableEq a] [Fintype b] {ψ : a × b → ℂ} {p : ι → ℝ}
    {e : ι → a → ℂ} {f : ι → b → ℂ} (hψ : IsUnitVec ψ) (hS : IsSchmidtDecomp ψ p e f) :
    entEntropy ψ = - ∑ i : ι, p i * Real.logb 2 (p i) := by
  rcases hS with ⟨hp_nn, he, hf, hψ_eq⟩
  let Emat : Matrix a ι ℂ := Matrix.of (fun x i => (Real.sqrt (p i) : ℂ) * e i x)
  have hEEh : Emat * Ematᴴ = partialTraceRight (pureState ψ) := by
    ext x₁ x₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Emat, Matrix.of_apply,
      partialTraceRight, pureState, Matrix.vecMulVec_apply, Pi.star_apply]
    have hRHS : ∑ y : b, ψ (x₁, y) * star (ψ (x₂, y)) =
        ∑ i : ι, ∑ j : ι, ((Real.sqrt (p i) : ℂ) * e i x₁) *
          star ((Real.sqrt (p j) : ℂ) * e j x₂) * ∑ y : b, f i y * star (f j y) := by
      have h1 : ∀ y : b, ψ (x₁, y) * star (ψ (x₂, y)) =
          ∑ i : ι, ∑ j : ι, ((Real.sqrt (p i) : ℂ) * e i x₁) *
            star ((Real.sqrt (p j) : ℂ) * e j x₂) * (f i y * star (f j y)) := by
        intro y
        rw [hψ_eq x₁ y, hψ_eq x₂ y, star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [star_mul']; ring
      simp_rw [h1]
      trans ∑ i : ι, ∑ y : b, ∑ j : ι,
          ((Real.sqrt (p i) : ℂ) * e i x₁) * star ((Real.sqrt (p j) : ℂ) * e j x₂) *
            (f i y * star (f j y))
      · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
    rw [hRHS]
    have hf' : ∀ i j : ι, ∑ y : b, f i y * star (f j y) = if j = i then 1 else 0 := by
      intro i j
      have hcomm : ∀ y : b, f i y * star (f j y) = star (f j y) * f i y := fun _ => mul_comm _ _
      simp_rw [hcomm]
      exact hf j i
    simp_rw [hf']
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hEhE : Ematᴴ * Emat = Matrix.diagonal (fun i => (p i : ℂ)) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Emat, Matrix.of_apply,
      Matrix.diagonal_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
    simp only [← Complex.star_def]
    have hpull : ∀ x : a, (Real.sqrt (p i) : ℂ) * star (e i x) * ((Real.sqrt (p j) : ℂ) * e j x) =
        ((Real.sqrt (p i) : ℂ) * (Real.sqrt (p j) : ℂ)) * (star (e i x) * e j x) := fun _ => by ring
    simp_rw [hpull, ← Finset.mul_sum, he i j]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp_nn i)]
    · simp [hij]

  let B₁ : Matrix (a ⊕ ι) (a ⊕ ι) ℂ := Matrix.fromBlocks 0 Emat 0 0
  let B₂ : Matrix (a ⊕ ι) (a ⊕ ι) ℂ := Matrix.fromBlocks 0 0 Ematᴴ 0
  have hB12 : B₁ * B₂ = Matrix.fromBlocks (partialTraceRight (pureState ψ)) 0 0 0 := by
    simp [B₁, B₂, Matrix.fromBlocks_multiply, hEEh]
  have hB21 : B₂ * B₁ = Matrix.fromBlocks 0 0 0 (Matrix.diagonal (fun i => (p i : ℂ))) := by
    simp [B₁, B₂, Matrix.fromBlocks_multiply, hEhE]
  have hcp_eq : (Matrix.fromBlocks (partialTraceRight (pureState ψ)) (0 : Matrix a ι ℂ) 0 0).charpoly =
      (Matrix.fromBlocks (0 : Matrix a a ℂ) 0 0 (Matrix.diagonal (fun i => (p i : ℂ)))).charpoly := by
    rw [← hB12, ← hB21]
    exact Matrix.charpoly_mul_comm B₁ B₂
  have hcp_L : (Matrix.fromBlocks (partialTraceRight (pureState ψ)) (0 : Matrix a ι ℂ) 0 0).charpoly =
      (partialTraceRight (pureState ψ)).charpoly * (0 : Matrix ι ι ℂ).charpoly := by
    unfold Matrix.charpoly Matrix.charmatrix
    have hblk : Matrix.scalar (a ⊕ ι) Polynomial.X -
        Polynomial.C.mapMatrix (Matrix.fromBlocks (partialTraceRight (pureState ψ)) (0 : Matrix a ι ℂ) 0 0) =
        Matrix.fromBlocks
          (Matrix.scalar a Polynomial.X - Polynomial.C.mapMatrix (partialTraceRight (pureState ψ)))
          0 0
          (Matrix.scalar ι Polynomial.X - Polynomial.C.mapMatrix (0 : Matrix ι ι ℂ)) := by
      apply Matrix.ext; rintro (x | i) (y | j)
      · by_cases h : x = y
        · subst h; simp [Matrix.scalar_apply, RingHom.mapMatrix_apply]
        · simp [Matrix.scalar_apply, RingHom.mapMatrix_apply, h]
      · simp [Matrix.scalar_apply, RingHom.mapMatrix_apply]
      · simp [Matrix.scalar_apply, RingHom.mapMatrix_apply]
      · by_cases h : i = j
        · subst h; simp [Matrix.scalar_apply, RingHom.mapMatrix_apply]
        · simp [Matrix.scalar_apply, RingHom.mapMatrix_apply, h]
    rw [hblk, Matrix.det_fromBlocks_zero₁₂]
  have hcp_R : (Matrix.fromBlocks (0 : Matrix a a ℂ) 0 0 (Matrix.diagonal (fun i => (p i : ℂ)))).charpoly =
      (0 : Matrix a a ℂ).charpoly * (Matrix.diagonal (fun i => (p i : ℂ))).charpoly := by
    unfold Matrix.charpoly Matrix.charmatrix
    have hblk : Matrix.scalar (a ⊕ ι) Polynomial.X -
        Polynomial.C.mapMatrix (Matrix.fromBlocks (0 : Matrix a a ℂ) 0 0 (Matrix.diagonal (fun i => (p i : ℂ)))) =
        Matrix.fromBlocks
          (Matrix.scalar a Polynomial.X - Polynomial.C.mapMatrix (0 : Matrix a a ℂ))
          0 0
          (Matrix.scalar ι Polynomial.X - Polynomial.C.mapMatrix (Matrix.diagonal (fun i => (p i : ℂ)))) := by
      apply Matrix.ext; rintro (x | i) (y | j)
      · by_cases h : x = y
        · subst h; simp [Matrix.scalar_apply, RingHom.mapMatrix_apply]
        · simp [Matrix.scalar_apply, RingHom.mapMatrix_apply, h]
      · simp [Matrix.scalar_apply, RingHom.mapMatrix_apply]
      · simp [Matrix.scalar_apply, RingHom.mapMatrix_apply]
      · by_cases h : i = j
        · subst h; simp [Matrix.scalar_apply, RingHom.mapMatrix_apply]
        · simp [Matrix.scalar_apply, RingHom.mapMatrix_apply, h]
    rw [hblk, Matrix.det_fromBlocks_zero₁₂]
  rw [hcp_L, hcp_R] at hcp_eq
  have hzero_cp : ∀ (m : Type) [Fintype m] [DecidableEq m],
      (0 : Matrix m m ℂ).charpoly = Polynomial.X ^ Fintype.card m := by
    intro m _ _
    have h0 : (0 : Matrix m m ℂ) = Matrix.diagonal (fun _ : m => (0 : ℂ)) := by
      ext i j; by_cases h : i = j <;> simp [h]
    rw [h0, charpoly_diagonal_eq]
    simp
  rw [hzero_cp ι, hzero_cp a, charpoly_diagonal_eq] at hcp_eq
  have hroots_eq := congr_arg (fun P : Polynomial ℂ => (P.roots.map Complex.re).filter (· ≠ 0)) hcp_eq
  have hne_L : (partialTraceRight (pureState ψ)).charpoly * Polynomial.X ^ Fintype.card ι ≠ 0 :=
    mul_ne_zero (Matrix.charpoly_monic _).ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
  have hne_R : Polynomial.X ^ Fintype.card a * ∏ i : ι, (Polynomial.X - Polynomial.C (p i : ℂ)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
      (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _)
  rw [Polynomial.roots_mul hne_L, Polynomial.roots_mul hne_R] at hroots_eq
  have hzero_filt : ∀ k : ℕ, ((k • ({0} : Multiset ℂ)).map Complex.re).filter (· ≠ 0) = 0 := by
    intro k
    rw [Multiset.filter_eq_nil]
    intro x hx
    rw [Multiset.mem_map] at hx
    rcases hx with ⟨z, hz, rfl⟩
    rw [Multiset.mem_nsmul] at hz
    simp [Multiset.mem_singleton.mp hz.2]
  simp only [Multiset.map_add, Multiset.filter_add, Polynomial.roots_X_pow, hzero_filt,
    add_zero, zero_add] at hroots_eq
  have hne_prod : (∏ i : ι, (Polynomial.X - Polynomial.C (p i : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
  rw [Polynomial.roots_prod (fun i => Polynomial.X - Polynomial.C (p i : ℂ)) Finset.univ hne_prod] at hroots_eq
  have hprod_roots : (Finset.univ.val.bind (fun i => (Polynomial.X - Polynomial.C (p i : ℂ)).roots)).map Complex.re =
      Finset.univ.val.map p := by
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Multiset.map_map]
    simp
  rw [hprod_roots] at hroots_eq
  have hsc : (schmidtCoeffs ψ : Multiset ℝ) = (Finset.univ.val.map p).filter (· ≠ 0) := by
    classical
    unfold schmidtCoeffs
    rw [Multiset.sort_eq, hroots_eq]
  rw [(schmidtCoeffs_props ψ hψ).2.2.2]
  congr 1
  have hmap : ((schmidtCoeffs ψ).map (fun x => x * Real.logb 2 x)).sum =
      ((schmidtCoeffs ψ : Multiset ℝ).map (fun x => x * Real.logb 2 x)).sum := rfl
  rw [hmap, hsc]
  have hfilt : (((Finset.univ.val.map p).filter (· ≠ 0)).map (fun x => x * Real.logb 2 x)).sum =
      ((Finset.univ.val.map p).map (fun x => x * Real.logb 2 x)).sum := by
    have hsplit := Multiset.filter_add_not (· ≠ 0) (Finset.univ.val.map p)
    conv_rhs => rw [← hsplit, Multiset.map_add, Multiset.sum_add]
    have h0 : (((Finset.univ.val.map p).filter (fun x => ¬ x ≠ 0)).map (fun x => x * Real.logb 2 x)).sum = 0 := by
      apply Multiset.sum_eq_zero
      intro y hy
      rw [Multiset.mem_map] at hy
      rcases hy with ⟨x, hx, rfl⟩
      rw [Multiset.mem_filter] at hx
      rw [not_not.mp hx.2, zero_mul]
    rw [h0, add_zero]
  rw [hfilt, Multiset.map_map]
  rfl
private lemma exists_schmidtDecomp_pos {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ψ : a × b → ℂ} (hψ : IsUnitVec ψ) :
    ∃ (r : ℕ) (q : Fin r → ℝ) (u : Fin r → a → ℂ) (v : Fin r → b → ℂ),
      (∀ k, 0 < q k) ∧ (∑ k, q k = 1) ∧ IsSchmidtDecomp ψ q u v := by
  have hρ := partialTraceRight_pureState_isDensityOperator hψ
  have hH := hρ.1.isHermitian
  let U : Matrix a a ℂ := (hH.eigenvectorUnitary : Matrix a a ℂ)
  let lam : a → ℝ := hH.eigenvalues
  have hUhU : Uᴴ * U = 1 := unitary_conjTranspose_mul hH.eigenvectorUnitary
  have hUUh : U * Uᴴ = 1 := unitary_mul_conjTranspose hH.eigenvectorUnitary
  let w : a → b → ℂ := fun i y => ∑ x : a, star (U x i) * ψ (x, y)
  have hw_inner : ∀ i j : a, ∑ y : b, star (w i y) * w j y = if i = j then (lam i : ℂ) else 0 := by
    intro i j
    have h1 : ∑ y : b, star (w i y) * w j y =
        (Uᴴ * partialTraceRight (pureState ψ) * U) j i := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, partialTraceRight, Matrix.of_apply,
        pureState, Matrix.vecMulVec_apply, Pi.star_apply, w, star_sum, star_mul', star_star]
      trans ∑ x₁ : a, ∑ x₂ : a, ∑ y : b,
          star (U x₂ j) * (ψ (x₂, y) * star (ψ (x₁, y))) * U x₁ i
      · trans ∑ y : b, ∑ x₁ : a, ∑ x₂ : a,
            star (U x₂ j) * (ψ (x₂, y) * star (ψ (x₁, y))) * U x₁ i
        · refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₂ _ => by ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_comm
      · refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x₂ _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    rw [h1]
    have hspec : partialTraceRight (pureState ψ) = U * Matrix.diagonal (fun k => (lam k : ℂ)) * Uᴴ :=
      spectral_decomp hH
    have hdiag : Uᴴ * partialTraceRight (pureState ψ) * U = Matrix.diagonal (fun k => (lam k : ℂ)) := by
      conv_lhs => rw [hspec]
      calc Uᴴ * (U * Matrix.diagonal (fun k => (lam k : ℂ)) * Uᴴ) * U
        _ = (Uᴴ * U) * Matrix.diagonal (fun k => (lam k : ℂ)) * (Uᴴ * U) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun k => (lam k : ℂ)) := by rw [hUhU, Matrix.one_mul, Matrix.mul_one]
    rw [hdiag, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  let Spos : Finset a := Finset.univ.filter (fun i : a => 0 < lam i)
  let r := Spos.card
  let eqv : Fin r ≃ { i : a // i ∈ Spos } := (Fintype.equivFinOfCardEq (Fintype.card_coe Spos)).symm
  let q : Fin r → ℝ := fun k => lam (eqv k).1
  let u : Fin r → a → ℂ := fun k x => U x (eqv k).1
  let v : Fin r → b → ℂ := fun k y => (((Real.sqrt (q k))⁻¹ : ℝ) : ℂ) * w (eqv k).1 y
  have hq_pos : ∀ k : Fin r, 0 < q k := fun k => (Finset.mem_filter.mp (eqv k).2).2
  refine ⟨r, q, u, v, hq_pos, ?_, fun k => le_of_lt (hq_pos k), ?_, ?_, ?_⟩
  · have htr := hH.trace_eq_sum_eigenvalues
    rw [hρ.2] at htr
    have hre := congr_arg Complex.re htr
    simp only [Complex.one_re, Complex.re_sum] at hre
    have hsum_pos : ∑ k : Fin r, q k = ∑ i ∈ Spos, lam i := by
      rw [← Finset.sum_coe_sort Spos lam, ← eqv.sum_comp]
    rw [hsum_pos]
    have hsplit : ∑ i : a, lam i = ∑ i ∈ Spos, lam i := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : 0 < lam i
      · simp [hi]
      · have h0 : lam i = 0 := le_antisymm (not_lt.mp hi) (hρ.1.eigenvalues_nonneg i)
        simp [h0]
    rw [← hsplit]
    exact hre.symm
  · intro i j
    have h := congr_fun (congr_fun hUhU (eqv i).1) (eqv j).1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
    have hiff : (eqv i).1 = (eqv j).1 ↔ i = j := by
      constructor
      · intro h'; exact eqv.injective (Subtype.ext h')
      · intro h'; subst h'; rfl
    simpa [u, hiff] using h
  · intro i j
    simp only [v]
    have hpull : ∀ y : b,
        star ((((Real.sqrt (q i))⁻¹ : ℝ) : ℂ) * w (eqv i).1 y) *
          ((((Real.sqrt (q j))⁻¹ : ℝ) : ℂ) * w (eqv j).1 y) =
        ((((Real.sqrt (q i))⁻¹ * (Real.sqrt (q j))⁻¹ : ℝ) : ℂ)) *
          (star (w (eqv i).1 y) * w (eqv j).1 y) := by
      intro y; simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]; ring
    simp_rw [hpull, ← Finset.mul_sum, hw_inner (eqv i).1 (eqv j).1]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      change (((Real.sqrt (q i))⁻¹ * (Real.sqrt (q i))⁻¹ : ℝ) : ℂ) * (q i : ℂ) = 1
      rw [← Complex.ofReal_mul]
      norm_cast
      rw [← mul_inv, Real.mul_self_sqrt (le_of_lt (hq_pos i)), inv_mul_cancel₀ (ne_of_gt (hq_pos i))]
    · have hne : (eqv i).1 ≠ (eqv j).1 := fun h => hij (eqv.injective (Subtype.ext h))
      simp [hij, hne]
  · intro x y
    have hexpand : ψ (x, y) = ∑ i : a, U x i * w i y := by
      simp only [w, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ x' : a, ∑ i : a, U x i * (star (U x' i) * ψ (x', y)) =
          (∑ i : a, U x i * star (U x' i)) * ψ (x', y) := fun x' => by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      simp_rw [hinner]
      have hUU : ∀ x' : a, ∑ i : a, U x i * star (U x' i) = if x = x' then 1 else 0 := fun x' => by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
          congr_fun (congr_fun hUUh x) x'
      simp_rw [hUU]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hexpand]
    have hw_zero : ∀ i : a, ¬ 0 < lam i → w i y = 0 := by
      intro i hi
      have h0 : lam i = 0 := le_antisymm (not_lt.mp hi) (hρ.1.eigenvalues_nonneg i)
      have hnorm := hw_inner i i
      simp only [↓reduceIte, h0, Complex.ofReal_zero] at hnorm
      have h1 : ∀ y' : b, star (w i y') * w i y' = ((‖w i y'‖ ^ 2 : ℝ) : ℂ) := fun y' => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [h1, ← Complex.ofReal_sum] at hnorm
      have hsum0 : ∑ y' : b, ‖w i y'‖ ^ 2 = 0 := by exact_mod_cast hnorm
      have hle : ‖w i y‖ ^ 2 ≤ 0 := by
        calc ‖w i y‖ ^ 2 ≤ ∑ y' : b, ‖w i y'‖ ^ 2 :=
              Finset.single_le_sum (f := fun y' => ‖w i y'‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ y)
          _ = 0 := hsum0
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
    have hsplit : ∑ i : a, U x i * w i y = ∑ i ∈ Spos, U x i * w i y := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : 0 < lam i
      · simp [hi]
      · simp [hi, hw_zero i hi]
    rw [hsplit, ← Finset.sum_coe_sort Spos (fun i => U x i * w i y), ← eqv.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [u, v]
    have hsqrt_ne : (Real.sqrt (q k) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (hq_pos k)))
    have hinv : (Real.sqrt (q k) : ℂ) * (((Real.sqrt (q k))⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hq_pos k))),
        Complex.ofReal_one]
    calc U x (eqv k).1 * w (eqv k).1 y
      _ = 1 * (U x (eqv k).1 * w (eqv k).1 y) := (one_mul _).symm
      _ = ((Real.sqrt (q k) : ℂ) * (((Real.sqrt (q k))⁻¹ : ℝ) : ℂ)) *
            (U x (eqv k).1 * w (eqv k).1 y) := by rw [hinv]
      _ = (Real.sqrt (q k) : ℂ) * U x (eqv k).1 * ((((Real.sqrt (q k))⁻¹ : ℝ) : ℂ) * w (eqv k).1 y) := by
            ring
private lemma tensorPowVec_schmidtDecomp {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {r : ℕ} {ψ : a × b → ℂ} {q : Fin r → ℝ}
    {u : Fin r → a → ℂ} {v : Fin r → b → ℂ} (hS : IsSchmidtDecomp ψ q u v) (n : ℕ) :
    IsSchmidtDecomp (tensorPowVec ψ n)
      (fun w : Fin n → Fin r => ∏ t : Fin n, q (w t))
      (fun w x => ∏ t : Fin n, u (w t) (x t))
      (fun w y => ∏ t : Fin n, v (w t) (y t)) := by
  rcases hS with ⟨hq_nn, hu, hv, hψ_eq⟩
  refine ⟨fun w => Finset.prod_nonneg fun t _ => hq_nn (w t), ?_, ?_, ?_⟩
  · intro w₁ w₂
    have hprod : ∀ x : Fin n → a,
        star (∏ t : Fin n, u (w₁ t) (x t)) * (∏ t : Fin n, u (w₂ t) (x t)) =
          ∏ t : Fin n, (star (u (w₁ t) (x t)) * u (w₂ t) (x t)) := by
      intro x; rw [star_prod, ← Finset.prod_mul_distrib]
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun (t : Fin n) (x : a) => star (u (w₁ t) x) * u (w₂ t) x)]
    simp_rw [hu _ _]
    by_cases hEq : w₁ = w₂
    · subst hEq; simp
    · rw [if_neg hEq]
      have hne : ∃ t : Fin n, w₁ t ≠ w₂ t := by
        by_contra hall; push Not at hall; exact hEq (funext hall)
      rcases hne with ⟨t, ht⟩
      exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])
  · intro w₁ w₂
    have hprod : ∀ y : Fin n → b,
        star (∏ t : Fin n, v (w₁ t) (y t)) * (∏ t : Fin n, v (w₂ t) (y t)) =
          ∏ t : Fin n, (star (v (w₁ t) (y t)) * v (w₂ t) (y t)) := by
      intro y; rw [star_prod, ← Finset.prod_mul_distrib]
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun (t : Fin n) (y : b) => star (v (w₁ t) y) * v (w₂ t) y)]
    simp_rw [hv _ _]
    by_cases hEq : w₁ = w₂
    · subst hEq; simp
    · rw [if_neg hEq]
      have hne : ∃ t : Fin n, w₁ t ≠ w₂ t := by
        by_contra hall; push Not at hall; exact hEq (funext hall)
      rcases hne with ⟨t, ht⟩
      exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])
  · intro x y
    unfold tensorPowVec
    have h1 : ∀ t : Fin n, ψ (x t, y t) = ∑ k : Fin r, (Real.sqrt (q k) : ℂ) * u k (x t) * v k (y t) :=
      fun t => hψ_eq (x t) (y t)
    simp_rw [h1]
    rw [Fintype.prod_sum (fun (t : Fin n) (k : Fin r) => (Real.sqrt (q k) : ℂ) * u k (x t) * v k (y t))]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hsqrt : (Real.sqrt (∏ t : Fin n, q (w t)) : ℂ) = ∏ t : Fin n, (Real.sqrt (q (w t)) : ℂ) := by
      rw [← Complex.ofReal_prod]
      congr 1
      have hsq : (∏ t : Fin n, Real.sqrt (q (w t))) ^ 2 = ∏ t : Fin n, q (w t) := by
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun t _ => Real.sq_sqrt (hq_nn (w t))
      exact (Real.sqrt_eq_iff_eq_sq (Finset.prod_nonneg fun t _ => hq_nn (w t))
        (Finset.prod_nonneg fun t _ => Real.sqrt_nonneg _)).mpr hsq.symm
    rw [hsqrt, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
private lemma entEntropy_satisfies_all (E : BipartiteFunctional)
    (hE : ∀ ⦃a b : Type⦄ [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (ψ : a × b → ℂ),
      IsUnitVec ψ → E (pureState ψ) = entEntropy ψ) :
    P0 E ∧ P1 E ∧ P2 E ∧ P3 E ∧ P4 E := by
  have hP2 : P2 E := by
    rw [KEpf.P2iff.solution]
    refine ⟨?_, ?_⟩
    · intro a b a' b' _ _ _ _ _ _ _ _ ψ φ hψ hφ hsc
      rw [hE ψ hψ, hE φ hφ, (schmidtCoeffs_props ψ hψ).2.2.2,
        (schmidtCoeffs_props φ hφ).2.2.2, hsc]
    · intro a b a' b' _ _ _ _ _ _ _ _ ψ φ hψ hφ hmaj
      rw [hE ψ hψ, hE φ hφ, (schmidtCoeffs_props ψ hψ).2.2.2,
        (schmidtCoeffs_props φ hφ).2.2.2]
      have hp1 := schmidtCoeffs_props ψ hψ
      have hp2 := schmidtCoeffs_props φ hφ
      exact shannon_schur_concave hp1.1 hp2.1 hp1.2.1 hp2.2.1 hp2.2.2.1 hmaj
  have hP4 : P4 E := by
    intro a b _ _ _ _ ψ n hn hψ
    rw [hE (tensorPowVec ψ n) (isUnitVec_tensorPowVec hψ n), hE ψ hψ]
    rcases exists_schmidtDecomp_pos hψ with ⟨r, q, u, v, hq_pos, hq_sum, hS⟩
    have hEntψ : entEntropy ψ = - ∑ k : Fin r, q k * Real.logb 2 (q k) :=
      entEntropy_eq_of_isSchmidtDecomp hψ hS
    have hSn := tensorPowVec_schmidtDecomp hS n
    have hEntn : entEntropy (tensorPowVec ψ n) =
        - ∑ w : Fin n → Fin r, (∏ t : Fin n, q (w t)) * Real.logb 2 (∏ t : Fin n, q (w t)) :=
      entEntropy_eq_of_isSchmidtDecomp (isUnitVec_tensorPowVec hψ n) hSn
    have hlog_prod : ∀ w : Fin n → Fin r,
        Real.logb 2 (∏ t : Fin n, q (w t)) = ∑ s : Fin n, Real.logb 2 (q (w s)) := by
      intro w
      rw [Real.logb, Real.log_prod (fun t _ => ne_of_gt (hq_pos (w t))), Finset.sum_div]
      rfl
    have hcalc : ∑ w : Fin n → Fin r, (∏ t : Fin n, q (w t)) * Real.logb 2 (∏ t : Fin n, q (w t)) =
        (n : ℝ) * ∑ k : Fin r, q k * Real.logb 2 (q k) := by
      simp_rw [hlog_prod, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hcoord : ∀ s : Fin n,
          ∑ w : Fin n → Fin r, (∏ t : Fin n, q (w t)) * Real.logb 2 (q (w s)) =
            ∑ k : Fin r, q k * Real.logb 2 (q k) := by
        intro s
        have hterm : ∀ w : Fin n → Fin r,
            (∏ t : Fin n, q (w t)) * Real.logb 2 (q (w s)) =
              ∏ t : Fin n, (if t = s then q (w t) * Real.logb 2 (q (w t)) else q (w t)) := by
          intro w
          rw [← Finset.mul_prod_erase Finset.univ (fun t => q (w t)) (Finset.mem_univ s)]
          conv_rhs =>
            rw [← Finset.mul_prod_erase Finset.univ
              (fun t => if t = s then q (w t) * Real.logb 2 (q (w t)) else q (w t)) (Finset.mem_univ s)]
          simp only [↓reduceIte]
          have herase : ∏ t ∈ Finset.univ.erase s,
              (if t = s then q (w t) * Real.logb 2 (q (w t)) else q (w t)) =
              ∏ t ∈ Finset.univ.erase s, q (w t) := by
            refine Finset.prod_congr rfl fun t ht => by simp [(Finset.mem_erase.mp ht).1]
          rw [herase]; ring
        simp_rw [hterm]
        rw [← Fintype.prod_sum (fun (t : Fin n) (k : Fin r) =>
          if t = s then q k * Real.logb 2 (q k) else q k)]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
        simp only [↓reduceIte]
        have hrest : ∏ t ∈ Finset.univ.erase s,
            ∑ k : Fin r, (if t = s then q k * Real.logb 2 (q k) else q k) = 1 := by
          refine Finset.prod_eq_one fun t ht => ?_
          simp only [(Finset.mem_erase.mp ht).1, ↓reduceIte, hq_sum]
        rw [hrest, mul_one]
      simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
    rw [hEntn, hcalc, hEntψ]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  have hP1prime : P1prime E := by
    unfold P1prime
    have hrep : IsMaxEntRep 2 (psiPlus 2) := by
      refine ⟨by norm_num, fun i x => if x = i then 1 else 0, fun i y => if y = i then 1 else 0,
        fun _ => by positivity, ?_, ?_, ?_⟩
      · intro i j; by_cases h : i = j
        · subst h; simp
        · simp [h, Ne.symm h]
      · intro i j; by_cases h : i = j
        · subst h; simp
        · simp [h, Ne.symm h]
      · intro x y
        simp only [psiPlus, mul_ite, mul_one, mul_zero, one_div, Real.sqrt_inv]
        by_cases h : x = y
        · subst h; simp
        · simp [h]
    have hunit : IsUnitVec (psiPlus 2) := by
      unfold IsUnitVec psiPlus
      rw [Fintype.sum_prod_type]
      simp [Fin.sum_univ_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [hE (psiPlus 2) hunit]
    rcases hrep with ⟨_, e, f, hS⟩
    rw [entEntropy_eq_of_isSchmidtDecomp hunit hS]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
    norm_num
  have h01 := (KEpf.L11.solution E hP1prime hP2 hP4).1
  have hP3 : P3 E := by
    intro a b _ _ _ _ ψ φ hψ hφ htn
    have hfn : (fun n => (E (pureState (ψ n)) - E (pureState (φ n))) /
        (1 + Real.logb 2 ((Fintype.card (a n) : ℝ) * (Fintype.card (b n) : ℝ)))) =
        (fun n => (entEntropy (ψ n) - entEntropy (φ n)) /
          (1 + Real.logb 2 ((Fintype.card (a n) : ℝ) * (Fintype.card (b n) : ℝ)))) := by
      ext n; rw [hE (ψ n) (hψ n), hE (φ n) (hφ n)]
    rw [hfn]
    let t : ℕ → ℝ := fun n =>
      traceNorm (partialTraceRight (pureState (ψ n)) - partialTraceRight (pureState (φ n)))
    have ht_nonneg : ∀ n, 0 ≤ t n := fun n => by
      have hH : (partialTraceRight (pureState (ψ n)) - partialTraceRight (pureState (φ n))).IsHermitian :=
        ((partialTraceRight_pureState_isDensityOperator (hψ n)).1.isHermitian.sub
          (partialTraceRight_pureState_isDensityOperator (hφ n)).1.isHermitian)
      unfold t traceNorm
      have hpsd : (CFC.sqrt ((partialTraceRight (pureState (ψ n)) - partialTraceRight (pureState (φ n)))ᴴ *
          (partialTraceRight (pureState (ψ n)) - partialTraceRight (pureState (φ n))))).PosSemidef :=
        Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
      have htr := hpsd.isHermitian.trace_eq_sum_eigenvalues
      rw [htr, Complex.re_sum]
      exact Finset.sum_nonneg fun i _ => by simpa using hpsd.eigenvalues_nonneg i
    have ht_le : ∀ n, t n ≤ traceNorm (pureState (ψ n) - pureState (φ n)) := fun n =>
      KEpf.PTr.solution (pureState (ψ n)) (pureState (φ n))
        (pureState_isDensityOperator (hψ n)) (pureState_isDensityOperator (hφ n))
    have ht_tend : Tendsto t atTop (𝓝 0) :=
      squeeze_zero ht_nonneg ht_le htn
    have hneg_tend : Tendsto (fun n => t n + Real.negMulLog (t n)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n => Real.negMulLog (t n)) atTop (𝓝 (Real.negMulLog 0)) :=
        (Real.continuous_negMulLog.tendsto 0).comp ht_tend
      rw [Real.negMulLog_zero] at h2
      simpa using ht_tend.add h2
    refine squeeze_zero_norm' ?_ hneg_tend
    have hev : ∀ᶠ n in atTop, t n ≤ 1 / 3 :=
      ht_tend.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))
    filter_upwards [hev] with n hclose
    have ha_pos : 1 ≤ Fintype.card (a n) := by
      by_contra h0; push Not at h0
      have hcard0 : Fintype.card (a n) = 0 := by omega
      have : IsEmpty (a n) := Fintype.card_eq_zero_iff.mp hcard0
      have hsum0 : ∑ z : a n × b n, ‖ψ n z‖ ^ 2 = 0 := by
        rw [Fintype.sum_prod_type]; simp
      have := hψ n; unfold IsUnitVec at this; linarith
    have hb_pos : 1 ≤ Fintype.card (b n) := by
      by_contra h0; push Not at h0
      have hcard0 : Fintype.card (b n) = 0 := by omega
      have : IsEmpty (b n) := Fintype.card_eq_zero_iff.mp hcard0
      have hsum0 : ∑ z : a n × b n, ‖ψ n z‖ ^ 2 = 0 := by
        rw [Fintype.sum_prod_type]; simp
      have := hψ n; unfold IsUnitVec at this; linarith
    have hlog_a_nn : 0 ≤ Real.logb 2 (Fintype.card (a n) : ℝ) :=
      Real.logb_nonneg one_lt_two (by exact_mod_cast ha_pos)
    have hlog_ab_ge : Real.logb 2 (Fintype.card (a n) : ℝ) ≤
        Real.logb 2 ((Fintype.card (a n) : ℝ) * (Fintype.card (b n) : ℝ)) := by
      apply Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast ha_pos)
      have hb1 : (1 : ℝ) ≤ Fintype.card (b n) := by exact_mod_cast hb_pos
      have ha0 : (0 : ℝ) ≤ Fintype.card (a n) := Nat.cast_nonneg _
      nlinarith
    have hden_ge_one : 1 ≤ 1 + Real.logb 2 ((Fintype.card (a n) : ℝ) * (Fintype.card (b n) : ℝ)) := by
      linarith
    have hden_pos : 0 < 1 + Real.logb 2 ((Fintype.card (a n) : ℝ) * (Fintype.card (b n) : ℝ)) := by
      linarith
    have hfannes := KEpf.Fannes.solution (partialTraceRight (pureState (ψ n)))
      (partialTraceRight (pureState (φ n)))
      (partialTraceRight_pureState_isDensityOperator (hψ n))
      (partialTraceRight_pureState_isDensityOperator (hφ n)) hclose
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    have h1 : t n * Real.logb 2 (Fintype.card (a n) : ℝ) ≤
        t n * (1 + Real.logb 2 ((Fintype.card (a n) : ℝ) * (Fintype.card (b n) : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) (ht_nonneg n)
    have hneg_nn : 0 ≤ Real.negMulLog (t n) :=
      Real.negMulLog_nonneg (ht_nonneg n) (by linarith)
    have h2 : Real.negMulLog (t n) ≤
        Real.negMulLog (t n) * (1 + Real.logb 2 ((Fintype.card (a n) : ℝ) * (Fintype.card (b n) : ℝ))) :=
      le_mul_of_one_le_right hneg_nn hden_ge_one
    change |vonNeumann (partialTraceRight (pureState (ψ n))) -
      vonNeumann (partialTraceRight (pureState (φ n)))| ≤ _
    linarith
  exact ⟨h01.1, h01.2, hP2, hP3, hP4⟩
private lemma exists_typical_set {r : ℕ} (q : Fin r → ℝ) (hq_pos : ∀ k, 0 < q k)
    (hq_sum : ∑ k : Fin r, q k = 1) (ε : ℝ) (hε : 0 < ε) :
    let S : ℝ := - ∑ k : Fin r, q k * Real.logb 2 (q k)
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n, N ≤ n →
      let p : (Fin n → Fin r) → ℝ := fun w => ∏ t : Fin n, q (w t)
      let TYP : Finset (Fin n → Fin r) := Finset.univ.filter fun w =>
        (2 : ℝ) ^ (-((n : ℝ) * (S + ε))) ≤ p w ∧ p w ≤ (2 : ℝ) ^ (-((n : ℝ) * (S - ε)))
      (∀ w ∈ TYP, (2 : ℝ) ^ (-((n : ℝ) * (S + ε))) ≤ p w ∧ p w ≤ (2 : ℝ) ^ (-((n : ℝ) * (S - ε)))) ∧
      1 - ε ≤ ∑ w ∈ TYP, p w ∧
      (TYP.card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (S + ε)) := by
  intro S
  let X : Fin r → ℝ := fun k => - Real.logb 2 (q k) - S
  have hEX : ∑ k : Fin r, q k * X k = 0 := by
    simp only [X, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq_sum, one_mul, S]
    simp only [mul_neg, Finset.sum_neg_distrib, sub_self]
  let V : ℝ := ∑ k : Fin r, q k * (X k) ^ 2
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun k _ => mul_nonneg (le_of_lt (hq_pos k)) (sq_nonneg _)
  refine ⟨max 1 (Nat.ceil (V / ε ^ 3)), le_max_left _ _, ?_⟩
  intro n hn p TYP
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hp_pos : ∀ w : Fin n → Fin r, 0 < p w := fun w =>
    Finset.prod_pos fun t _ => hq_pos (w t)
  have hp_sum : ∑ w : Fin n → Fin r, p w = 1 := by
    simp only [p]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (k : Fin r) => q k)]
    simp [hq_sum]
  refine ⟨fun w hw => (Finset.mem_filter.mp hw).2, ?_, ?_⟩
  · 
    have hvar : ∑ w : Fin n → Fin r, p w * (∑ t : Fin n, X (w t)) ^ 2 = (n : ℝ) * V := by
      have hsq : ∀ w : Fin n → Fin r,
          p w * (∑ t : Fin n, X (w t)) ^ 2 =
            ∑ s : Fin n, ∑ t : Fin n, p w * (X (w s) * X (w t)) := by
        intro w
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
      simp_rw [hsq]
      trans ∑ s : Fin n, ∑ t : Fin n, ∑ w : Fin n → Fin r, p w * (X (w s) * X (w t))
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
      · have hpair : ∀ s t : Fin n,
            ∑ w : Fin n → Fin r, p w * (X (w s) * X (w t)) = if s = t then V else 0 := by
          intro s t
          by_cases hst : s = t
          · subst hst
            simp only [↓reduceIte]
            have hfact : ∀ w : Fin n → Fin r,
                p w * (X (w s) * X (w s)) =
                  ∏ j : Fin n, (if j = s then q (w j) * (X (w j)) ^ 2 else q (w j)) := by
              intro w
              simp only [p]
              rw [← Finset.mul_prod_erase Finset.univ (fun j => q (w j)) (Finset.mem_univ s)]
              conv_rhs =>
                rw [← Finset.mul_prod_erase Finset.univ
                  (fun j => if j = s then q (w j) * (X (w j)) ^ 2 else q (w j)) (Finset.mem_univ s)]
              simp only [↓reduceIte]
              have her : ∏ j ∈ Finset.univ.erase s,
                  (if j = s then q (w j) * (X (w j)) ^ 2 else q (w j)) =
                  ∏ j ∈ Finset.univ.erase s, q (w j) :=
                Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
              rw [her]; ring
            simp_rw [hfact]
            rw [← Fintype.prod_sum (fun (j : Fin n) (k : Fin r) =>
              if j = s then q k * (X k) ^ 2 else q k)]
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
            simp only [↓reduceIte]
            have hrest : ∏ j ∈ Finset.univ.erase s,
                ∑ k : Fin r, (if j = s then q k * (X k) ^ 2 else q k) = 1 :=
              Finset.prod_eq_one fun j hj => by simp [(Finset.mem_erase.mp hj).1, hq_sum]
            rw [hrest, mul_one]
          · simp only [hst, ↓reduceIte]
            have hfact : ∀ w : Fin n → Fin r,
                p w * (X (w s) * X (w t)) =
                  ∏ j : Fin n, (if j = s then q (w j) * X (w j) else
                    if j = t then q (w j) * X (w j) else q (w j)) := by
              intro w
              simp only [p]
              have ht_mem : t ∈ Finset.univ.erase s := Finset.mem_erase.mpr ⟨Ne.symm hst, Finset.mem_univ t⟩
              rw [← Finset.mul_prod_erase Finset.univ (fun j => q (w j)) (Finset.mem_univ s),
                ← Finset.mul_prod_erase (Finset.univ.erase s) (fun j => q (w j)) ht_mem]
              conv_rhs =>
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s),
                  ← Finset.mul_prod_erase (Finset.univ.erase s) _ ht_mem]
              simp only [↓reduceIte, Ne.symm hst]
              have her : ∏ j ∈ (Finset.univ.erase s).erase t,
                  (if j = s then q (w j) * X (w j) else if j = t then q (w j) * X (w j) else q (w j)) =
                  ∏ j ∈ (Finset.univ.erase s).erase t, q (w j) := by
                refine Finset.prod_congr rfl fun j hj => ?_
                have hjt := (Finset.mem_erase.mp hj).1
                have hjs := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
                simp [hjs, hjt]
              rw [her]; ring
            simp_rw [hfact]
            rw [← Fintype.prod_sum (fun (j : Fin n) (k : Fin r) =>
              if j = s then q k * X k else if j = t then q k * X k else q k)]
            exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hEX])
        simp_rw [hpair]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

    have hnotTYP : ∀ w ∈ TYPᶜ, ((n : ℝ) * ε) ^ 2 ≤ (∑ t : Fin n, X (w t)) ^ 2 := by
      intro w hw
      have hnot : ¬ ((2 : ℝ) ^ (-((n : ℝ) * (S + ε))) ≤ p w ∧ p w ≤ (2 : ℝ) ^ (-((n : ℝ) * (S - ε)))) := by
        simpa [TYP] using hw
      have hlogp : ∑ t : Fin n, X (w t) = - Real.logb 2 (p w) - (n : ℝ) * S := by
        simp only [X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Finset.sum_neg_distrib, p, Real.logb,
          Real.log_prod (fun t _ => ne_of_gt (hq_pos (w t))), Finset.sum_div]
      have habs : (n : ℝ) * ε < |∑ t : Fin n, X (w t)| := by
        by_contra hle
        push Not at hle
        rw [abs_le, hlogp] at hle
        apply hnot
        have h1 : -((n : ℝ) * (S + ε)) ≤ Real.logb 2 (p w) := by linarith
        have h2 : Real.logb 2 (p w) ≤ -((n : ℝ) * (S - ε)) := by linarith
        constructor
        · calc (2 : ℝ) ^ (-((n : ℝ) * (S + ε))) ≤ (2 : ℝ) ^ Real.logb 2 (p w) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
            _ = p w := Real.rpow_logb two_pos (by norm_num) (hp_pos w)
        · calc p w = (2 : ℝ) ^ Real.logb 2 (p w) := (Real.rpow_logb two_pos (by norm_num) (hp_pos w)).symm
            _ ≤ (2 : ℝ) ^ (-((n : ℝ) * (S - ε))) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
      have hsq_lt : ((n : ℝ) * ε) ^ 2 ≤ |∑ t : Fin n, X (w t)| ^ 2 := by
        nlinarith [mul_pos hn_pos hε, abs_nonneg (∑ t : Fin n, X (w t))]
      rwa [sq_abs] at hsq_lt
    have hmarkov : ((n : ℝ) * ε) ^ 2 * ∑ w ∈ TYPᶜ, p w ≤ (n : ℝ) * V := by
      calc ((n : ℝ) * ε) ^ 2 * ∑ w ∈ TYPᶜ, p w
        _ = ∑ w ∈ TYPᶜ, p w * ((n : ℝ) * ε) ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => mul_comm _ _
        _ ≤ ∑ w ∈ TYPᶜ, p w * (∑ t : Fin n, X (w t)) ^ 2 :=
              Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (hnotTYP w hw) (le_of_lt (hp_pos w))
        _ ≤ ∑ w : Fin n → Fin r, p w * (∑ t : Fin n, X (w t)) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun w => mul_nonneg (le_of_lt (hp_pos w)) (sq_nonneg _)
        _ = (n : ℝ) * V := hvar
    have hcomp_le : ∑ w ∈ TYPᶜ, p w ≤ ε := by
      have hn_ceil : V / ε ^ 3 ≤ (n : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hn)
      have hε3_pos : 0 < ε ^ 3 := pow_pos hε 3
      have hV_le : V ≤ (n : ℝ) * ε ^ 3 := (div_le_iff₀ hε3_pos).mp hn_ceil
      have hnε2_pos : 0 < ((n : ℝ) * ε) ^ 2 := sq_pos_of_pos (mul_pos hn_pos hε)
      have hle : ((n : ℝ) * ε) ^ 2 * ∑ w ∈ TYPᶜ, p w ≤ ((n : ℝ) * ε) ^ 2 * ε := by
        calc ((n : ℝ) * ε) ^ 2 * ∑ w ∈ TYPᶜ, p w ≤ (n : ℝ) * V := hmarkov
          _ ≤ (n : ℝ) * ((n : ℝ) * ε ^ 3) := mul_le_mul_of_nonneg_left hV_le (le_of_lt hn_pos)
          _ = ((n : ℝ) * ε) ^ 2 * ε := by ring
      exact le_of_mul_le_mul_left hle hnε2_pos
    have hsum_split : ∑ w ∈ TYP, p w + ∑ w ∈ TYPᶜ, p w = 1 := by
      rw [Finset.sum_add_sum_compl, hp_sum]
    linarith
  · 
    have hlow : (TYP.card : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * (S + ε))) ≤ 1 := by
      calc (TYP.card : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * (S + ε)))
        _ = ∑ _w ∈ TYP, (2 : ℝ) ^ (-((n : ℝ) * (S + ε))) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ w ∈ TYP, p w := Finset.sum_le_sum fun w hw => (Finset.mem_filter.mp hw).2.1
        _ ≤ ∑ w : Fin n → Fin r, p w := Finset.sum_le_univ_sum_of_nonneg fun w => le_of_lt (hp_pos w)
        _ = 1 := hp_sum
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * (S + ε)) := Real.rpow_pos_of_pos two_pos _
    have hmul := mul_le_mul_of_nonneg_right hlow (le_of_lt hpow_pos)
    rw [mul_assoc, ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, mul_one, one_mul] at hmul
    exact hmul
private lemma truncatedState_overlap_and_unit {ι a b : Type} [Fintype ι] [DecidableEq ι]
    [Fintype a] [Fintype b] {ψ : a × b → ℂ} {p : ι → ℝ} {e : ι → a → ℂ} {f : ι → b → ℂ}
    {TYP : Finset ι} (hS : IsSchmidtDecomp ψ p e f) (hp_pos : 0 < ∑ i ∈ TYP, p i) :
    IsUnitVec (truncatedState TYP p e f) ∧
    ‖∑ z : a × b, star (ψ z) * truncatedState TYP p e f z‖ ^ 2 = ∑ i ∈ TYP, p i := by
  rcases hS with ⟨hp_nn, he, hf, hψ_eq⟩
  set p_tot := ∑ i ∈ TYP, p i
  have hinner_gen : ∀ (c₁ c₂ : ι → ℂ),
      ∑ z : a × b, star (∑ i : ι, c₁ i * e i z.1 * f i z.2) *
          (∑ j : ι, c₂ j * e j z.1 * f j z.2) =
        ∑ i : ι, star (c₁ i) * c₂ i := by
    intro c₁ c₂
    rw [Fintype.sum_prod_type]
    have h1 : ∀ x y, star (∑ i : ι, c₁ i * e i x * f i y) * (∑ j : ι, c₂ j * e j x * f j y) =
        ∑ i : ι, ∑ j : ι, (star (c₁ i) * c₂ j) * (star (e i x) * e j x) * (star (f i y) * f j y) := by
      intro x y
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by simp only [star_mul']; ring
    simp_rw [h1]
    trans ∑ i : ι, ∑ j : ι, (star (c₁ i) * c₂ j) *
        (∑ x : a, star (e i x) * e j x) * (∑ y : b, star (f i y) * f j y)
    · trans ∑ x : a, ∑ i : ι, ∑ j : ι, ∑ y : b,
          (star (c₁ i) * c₂ j) * (star (e i x) * e j x) * (star (f i y) * f j y)
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    · simp_rw [he _ _, hf _ _]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hterm : ∀ j : ι, (star (c₁ i) * c₂ j) * (if i = j then (1 : ℂ) else 0) *
          (if i = j then (1 : ℂ) else 0) = if j = i then star (c₁ i) * c₂ i else 0 := by
        intro j; by_cases hij : j = i
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  let cψ : ι → ℂ := fun i => (Real.sqrt (p i) : ℂ)
  let cφ : ι → ℂ := fun i => if i ∈ TYP then (((Real.sqrt p_tot)⁻¹ : ℝ) : ℂ) * (Real.sqrt (p i) : ℂ) else 0
  have hψ_form : ∀ z : a × b, ψ z = ∑ i : ι, cψ i * e i z.1 * f i z.2 := fun ⟨x, y⟩ => hψ_eq x y
  have hφ_form : ∀ z : a × b, truncatedState TYP p e f z = ∑ i : ι, cφ i * e i z.1 * f i z.2 := by
    intro ⟨x, y⟩
    simp only [truncatedState, cφ, Finset.mul_sum]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ TYP)]
    · refine Finset.sum_congr rfl fun i hi => by simp only [hi, ↓reduceIte, p_tot]; ring
    · intro i _ hi; simp [hi]
  constructor
  · have hsum : ∑ z : a × b, star (truncatedState TYP p e f z) * truncatedState TYP p e f z = 1 := by
      simp_rw [hφ_form]
      rw [hinner_gen cφ cφ]
      have hterm : ∀ i : ι, star (cφ i) * cφ i = if i ∈ TYP then ((p i / p_tot : ℝ) : ℂ) else 0 := by
        intro i; simp only [cφ]
        by_cases hi : i ∈ TYP
        · simp only [hi, ↓reduceIte, star_mul', Complex.star_def, Complex.conj_ofReal]
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
          congr 1
          have h1 : (Real.sqrt p_tot)⁻¹ * (Real.sqrt p_tot)⁻¹ = p_tot⁻¹ := by
            rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hp_pos)]
          have h2 : Real.sqrt (p i) * Real.sqrt (p i) = p i := Real.mul_self_sqrt (hp_nn i)
          calc (Real.sqrt p_tot)⁻¹ * Real.sqrt (p i) * ((Real.sqrt p_tot)⁻¹ * Real.sqrt (p i))
            _ = ((Real.sqrt p_tot)⁻¹ * (Real.sqrt p_tot)⁻¹) * (Real.sqrt (p i) * Real.sqrt (p i)) := by ring
            _ = p_tot⁻¹ * p i := by rw [h1, h2]
            _ = p i / p_tot := by rw [div_eq_inv_mul]
        · simp [hi]
      simp_rw [hterm, ← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun i : ι => i ∈ TYP) = TYP := by ext i; simp
      rw [hfilt, ← Complex.ofReal_sum, ← Finset.sum_div, div_self (ne_of_gt hp_pos), Complex.ofReal_one]
    unfold IsUnitVec
    have h1 : ∀ z : a × b, star (truncatedState TYP p e f z) * truncatedState TYP p e f z =
        ((‖truncatedState TYP p e f z‖ ^ 2 : ℝ) : ℂ) := fun z => by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [h1, ← Complex.ofReal_sum] at hsum
    exact_mod_cast hsum
  · simp_rw [hψ_form, hφ_form]
    rw [hinner_gen cψ cφ]
    have hterm : ∀ i : ι, star (cψ i) * cφ i = if i ∈ TYP then (((Real.sqrt p_tot)⁻¹ * p i : ℝ) : ℂ) else 0 := by
      intro i; simp only [cψ, cφ]
      by_cases hi : i ∈ TYP
      · simp only [hi, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
        congr 1
        calc Real.sqrt (p i) * ((Real.sqrt p_tot)⁻¹ * Real.sqrt (p i))
          _ = (Real.sqrt p_tot)⁻¹ * (Real.sqrt (p i) * Real.sqrt (p i)) := by ring
          _ = (Real.sqrt p_tot)⁻¹ * p i := by rw [Real.mul_self_sqrt (hp_nn i)]
      · simp [hi]
    simp_rw [hterm, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun i : ι => i ∈ TYP) = TYP := by ext i; simp
    rw [hfilt, ← Complex.ofReal_sum, ← Finset.mul_sum, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, mul_pow, inv_pow, Real.sq_sqrt (le_of_lt hp_pos)]
    field_simp [ne_of_gt hp_pos]
    rfl
private lemma tendsto_entEntropy_of_axioms (E : BipartiteFunctional)
    (h0 : P0 E) (h1 : P1 E) (h2 : P2 E) (h3 : P3 E)
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψ : a × b → ℂ) (hψ : IsUnitVec ψ) :
    Tendsto (fun n : ℕ => E (pureState (tensorPowVec ψ n)) / (n : ℝ)) atTop (𝓝 (entEntropy ψ)) := by
  set S := entEntropy ψ
  rcases exists_schmidtDecomp_pos hψ with ⟨r, q, u, v, hq_pos, hq_sum, hS⟩
  have hS_eq : S = - ∑ k : Fin r, q k * Real.logb 2 (q k) :=
    entEntropy_eq_of_isSchmidtDecomp hψ hS
  have hq_le_one : ∀ k : Fin r, q k ≤ 1 := fun k => by
    calc q k ≤ ∑ j : Fin r, q j :=
          Finset.single_le_sum (f := q) (fun j _ => le_of_lt (hq_pos j)) (Finset.mem_univ k)
      _ = 1 := hq_sum
  have hS_nn : 0 ≤ S := by
    rw [hS_eq, ← Finset.sum_neg_distrib]
    refine Finset.sum_nonneg fun k _ => ?_
    have hlog : Real.logb 2 (q k) ≤ 0 := Real.logb_nonpos one_lt_two (le_of_lt (hq_pos k)) (hq_le_one k)
    nlinarith [hq_pos k]
  by_cases hS0 : S = 0
  · 
    rw [hS0]
    have hq_eq_one : ∀ k : Fin r, q k = 1 := by
      intro k
      by_contra hne
      have hlt : q k < 1 := lt_of_le_of_ne (hq_le_one k) hne
      have hterm_pos : 0 < -(q k * Real.logb 2 (q k)) := by
        have hlog : Real.logb 2 (q k) < 0 := Real.logb_neg one_lt_two (hq_pos k) hlt
        nlinarith [hq_pos k]
      have hle : -(q k * Real.logb 2 (q k)) ≤ S := by
        rw [hS_eq, ← Finset.sum_neg_distrib]
        exact Finset.single_le_sum (f := fun j => -(q j * Real.logb 2 (q j)))
          (fun j _ => by
            have := Real.logb_nonpos one_lt_two (le_of_lt (hq_pos j)) (hq_le_one j)
            nlinarith [hq_pos j]) (Finset.mem_univ k)
      linarith
    have hr1 : r = 1 := by
      have : (r : ℝ) = 1 := by
        calc (r : ℝ) = ∑ _k : Fin r, (1 : ℝ) := by simp
          _ = ∑ k : Fin r, q k := Finset.sum_congr rfl fun k _ => (hq_eq_one k).symm
          _ = 1 := hq_sum
      exact_mod_cast this
    have hr_pos : 0 < r := by omega
    let k0 : Fin r := ⟨0, hr_pos⟩
    have hψ_prod : ∀ x y, ψ (x, y) = u k0 x * v k0 y := by
      intro x y
      rw [hS.2.2.2 x y]
      have huniv : (Finset.univ : Finset (Fin r)) = {k0} := by
        ext k; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Fin.ext (by omega)
      rw [huniv, Finset.sum_singleton, hq_eq_one k0, Real.sqrt_one, Complex.ofReal_one, one_mul]
    have hpow_sep : ∀ n : ℕ, IsSeparable (pureState (tensorPowVec ψ n)) := by
      intro n
      let un : (Fin n → a) → ℂ := fun x => ∏ t : Fin n, u k0 (x t)
      let vn : (Fin n → b) → ℂ := fun y => ∏ t : Fin n, v k0 (y t)
      have hun : IsUnitVec un := by
        have h1 := (tensorPowVec_schmidtDecomp hS n).2.1 (fun _ => k0) (fun _ => k0)
        simp only [↓reduceIte] at h1
        change ∑ x : Fin n → a, star (un x) * un x = 1 at h1
        unfold IsUnitVec
        have h2 : ∀ x : Fin n → a, star (un x) * un x = ((‖un x‖ ^ 2 : ℝ) : ℂ) := fun x => by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp_rw [h2, ← Complex.ofReal_sum] at h1
        exact_mod_cast h1
      have hvn : IsUnitVec vn := by
        have h1 := (tensorPowVec_schmidtDecomp hS n).2.2.1 (fun _ => k0) (fun _ => k0)
        simp only [↓reduceIte] at h1
        change ∑ y : Fin n → b, star (vn y) * vn y = 1 at h1
        unfold IsUnitVec
        have h2 : ∀ y : Fin n → b, star (vn y) * vn y = ((‖vn y‖ ^ 2 : ℝ) : ℂ) := fun y => by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp_rw [h2, ← Complex.ofReal_sum] at h1
        exact_mod_cast h1
      have hpeq : tensorPowVec ψ n = fun z => un z.1 * vn z.2 := by
        ext ⟨x, y⟩
        simp only [tensorPowVec, hψ_prod, Finset.prod_mul_distrib, un, vn]
      rw [hpeq]
      refine ⟨pureState_isDensityOperator (isUnitVec_prod hun hvn),
        Unit, inferInstance, fun _ => 1, fun _ => pureState un, fun _ => pureState vn,
        fun _ => zero_lt_one, fun _ => pureState_isDensityOperator hun,
        fun _ => pureState_isDensityOperator hvn, ?_⟩
      have hkron : pureState (fun z : (Fin n → a) × (Fin n → b) => un z.1 * vn z.2) =
          pureState un ⊗ₖ pureState vn := by
        ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
        simp only [pureState, Matrix.vecMulVec_apply, Matrix.kroneckerMap_apply, Pi.star_apply,
          star_mul']; ring
      rw [hkron]
      simp [hasSum_unique]
    have hE0 : ∀ n : ℕ, E (pureState (tensorPowVec ψ n)) / (n : ℝ) = 0 := fun n => by
      rw [h0 _ (isUnitVec_tensorPowVec hψ n) (hpow_sep n), zero_div]
    simp_rw [hE0]
    exact tendsto_const_nhds
  · 
    classical
    have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    let ε0 : ℝ := min (S / 4) (1 / 4)
    have hε0_pos : 0 < ε0 := lt_min (by linarith) (by norm_num)
    let εseq : ℕ → ℝ := fun m => ε0 / ((m : ℝ) + 1)
    have hεseq_pos : ∀ m, 0 < εseq m := fun m => div_pos hε0_pos (by positivity)
    have hεseq_lt : ∀ m, εseq m < min (S / 2) (1 / 2) := fun m => by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hle : εseq m ≤ ε0 := div_le_self (le_of_lt hε0_pos) hm1
      have hlt : ε0 < min (S / 2) (1 / 2) := lt_min
        (lt_of_le_of_lt (min_le_left _ _) (by linarith))
        (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
      exact lt_of_le_of_lt hle hlt
    have hεseq_tend : Tendsto εseq atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [εseq, div_eq_mul_inv] using tendsto_const_nhds.mul h1

    have hN1_ex : ∀ m : ℕ, ∃ N : ℕ, 1 ≤ N ∧ ∀ n, N ≤ n →
        let p : (Fin n → Fin r) → ℝ := fun w => ∏ t : Fin n, q (w t)
        let TYP : Finset (Fin n → Fin r) := Finset.univ.filter fun w =>
          (2 : ℝ) ^ (-((n : ℝ) * (S + εseq m))) ≤ p w ∧ p w ≤ (2 : ℝ) ^ (-((n : ℝ) * (S - εseq m)))
        (∀ w ∈ TYP, (2 : ℝ) ^ (-((n : ℝ) * (S + εseq m))) ≤ p w ∧ p w ≤ (2 : ℝ) ^ (-((n : ℝ) * (S - εseq m)))) ∧
        1 - εseq m ≤ ∑ w ∈ TYP, p w ∧
        (TYP.card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (S + εseq m)) := fun m => by
      simpa [← hS_eq] using exists_typical_set q hq_pos hq_sum (εseq m) (hεseq_pos m)
    choose N1 hN1_ge1 hN1 using hN1_ex
    have hN2_ex : ∀ m : ℕ, ∃ N : ℕ, ∀ n, N ≤ n → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
        (e : ι → (Fin n → a) → ℂ) (f : ι → (Fin n → b) → ℂ) (TYP : Finset ι),
        IsSchmidtDecomp (tensorPowVec ψ n) p e f →
        (∀ i ∈ TYP, (2 : ℝ) ^ (-((n : ℝ) * (S + εseq m))) ≤ p i ∧
          p i ≤ (2 : ℝ) ^ (-((n : ℝ) * (S - εseq m)))) →
        1 - εseq m ≤ ∑ i ∈ TYP, p i →
        (TYP.card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (S + εseq m)) →
        ∃ (da db : ℕ) (Pa Pb : (Fin n → a) × (Fin n → b) → ℂ)
          (Λ Λ' : Matrix ((Fin n → a) × (Fin n → b)) ((Fin n → a) × (Fin n → b)) ℂ →
            Matrix ((Fin n → a) × (Fin n → b)) ((Fin n → a) × (Fin n → b)) ℂ),
          IsMaxEntRep da Pa ∧ IsMaxEntRep db Pb ∧ IsLQCC Λ ∧ IsLQCC Λ' ∧
          Λ (pureState (truncatedState TYP p e f)) = pureState Pa ∧
          |Real.logb 2 da / n - S| < εseq m + 2 / n ∧
          Λ' (pureState Pb) = pureState (truncatedState TYP p e f) ∧
          |Real.logb 2 db / n - S| < εseq m + 1 / n := fun m =>
      KEpf.Conc.solution ψ hψ (εseq m) (hεseq_pos m) (hεseq_lt m)
    choose N2 hN2 using hN2_ex

    let M : ℕ → ℕ := Nat.rec (max (N1 0) (N2 0)) (fun m prev => max (prev + 1) (max (N1 (m + 1)) (N2 (m + 1))))
    have hM_strict : StrictMono M := strictMono_nat_of_lt_succ fun m =>
      lt_of_lt_of_le (Nat.lt_succ_self (M m)) (le_max_left _ _)
    have hM_ge_N1 : ∀ m, N1 m ≤ M m := by
      intro m; cases m with
      | zero => exact le_max_left _ _
      | succ m => exact le_trans (le_max_left _ _) (le_max_right _ _)
    have hM_ge_N2 : ∀ m, N2 m ≤ M m := by
      intro m; cases m with
      | zero => exact le_max_right _ _
      | succ m => exact le_trans (le_max_right _ _) (le_max_right _ _)
    have hM_ge_id : ∀ m, m ≤ M m := hM_strict.id_le

    let aux : ℕ → ℕ → ℕ := fun n k =>
      Nat.rec 0 (fun m prev => if M (m + 1) ≤ n then m + 1 else prev) k
    let mOf : ℕ → ℕ := fun n => aux n n
    have haux_le : ∀ n k, M 0 ≤ n → M (aux n k) ≤ n := by
      intro n k hn
      induction k with
      | zero => exact hn
      | succ k ih =>
        change M (if M (k + 1) ≤ n then k + 1 else aux n k) ≤ n
        by_cases h : M (k + 1) ≤ n
        · rw [if_pos h]; exact h
        · rw [if_neg h]; exact ih
    have hmOf_le : ∀ n, M 0 ≤ n → M (mOf n) ≤ n := fun n hn => haux_le n n hn
    have haux_ge : ∀ n k m, m ≤ k → M m ≤ n → m ≤ aux n k := by
      intro n k
      induction k with
      | zero => intro m hm _; omega
      | succ k ih =>
        intro m hm hMm
        change m ≤ if M (k + 1) ≤ n then k + 1 else aux n k
        by_cases h : M (k + 1) ≤ n
        · rw [if_pos h]; exact hm
        · rw [if_neg h]
          have hne : m ≠ k + 1 := fun heq => h (heq ▸ hMm)
          exact ih m (by omega) hMm
    have hmOf_tend : Tendsto mOf atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro m
      refine ⟨M m, fun n hn => ?_⟩
      exact haux_ge n n m (le_trans (hM_ge_id m) hn) hn

    let pn : ∀ n : ℕ, (Fin n → Fin r) → ℝ := fun n w => ∏ t : Fin n, q (w t)
    let en : ∀ n : ℕ, (Fin n → Fin r) → (Fin n → a) → ℂ := fun n w x => ∏ t : Fin n, u (w t) (x t)
    let fn : ∀ n : ℕ, (Fin n → Fin r) → (Fin n → b) → ℂ := fun n w y => ∏ t : Fin n, v (w t) (y t)
    let TYPn : ∀ n : ℕ, Finset (Fin n → Fin r) := fun n =>
      Finset.univ.filter fun w =>
        (2 : ℝ) ^ (-((n : ℝ) * (S + εseq (mOf n)))) ≤ pn n w ∧
          pn n w ≤ (2 : ℝ) ^ (-((n : ℝ) * (S - εseq (mOf n))))
    let φn : ∀ n : ℕ, (Fin n → a) × (Fin n → b) → ℂ := fun n =>
      @ite ((Fin n → a) × (Fin n → b) → ℂ) (M 0 ≤ n) (Nat.decLe (M 0) n)
        (truncatedState (TYPn n) (pn n) (en n) (fn n)) (tensorPowVec ψ n)
    have hφn_unit : ∀ n, IsUnitVec (φn n) := by
      intro n
      simp only [φn]
      rcases le_or_gt (M 0) n with hn | hn
      · rw [if_pos hn]
        have h1 := hN1 (mOf n) n (le_trans (hM_ge_N1 (mOf n)) (hmOf_le n hn))
        have hε_half : εseq (mOf n) < 1 / 2 := (lt_min_iff.mp (hεseq_lt (mOf n))).2
        have hp_pos : 0 < ∑ w ∈ TYPn n, pn n w := by linarith [h1.2.1]
        exact (truncatedState_overlap_and_unit (tensorPowVec_schmidtDecomp hS n) hp_pos).1
      · rw [if_neg (not_le.mpr hn)]
        exact isUnitVec_tensorPowVec hψ n

    have htn_tend : Tendsto (fun n => traceNorm (pureState (tensorPowVec ψ n) - pureState (φn n)))
        atTop (𝓝 0) := by
      have hbound_tend : Tendsto (fun n => 2 * Real.sqrt (εseq (mOf n))) atTop (𝓝 0) := by
        have hcomp : Tendsto (fun n => εseq (mOf n)) atTop (𝓝 0) := hεseq_tend.comp hmOf_tend
        have hsq : Tendsto (fun n => Real.sqrt (εseq (mOf n))) atTop (𝓝 (Real.sqrt 0)) :=
          (Real.continuous_sqrt.tendsto 0).comp hcomp
        rw [Real.sqrt_zero] at hsq
        simpa using hsq.const_mul 2
      refine squeeze_zero_norm' ?_ hbound_tend
      filter_upwards [Filter.eventually_ge_atTop (M 0)] with n hn
      have h1 := hN1 (mOf n) n (le_trans (hM_ge_N1 (mOf n)) (hmOf_le n hn))
      have hε_half : εseq (mOf n) < 1 / 2 := (lt_min_iff.mp (hεseq_lt (mOf n))).2
      have hp_pos : 0 < ∑ w ∈ TYPn n, pn n w := by linarith [h1.2.1]
      have hov := truncatedState_overlap_and_unit (tensorPowVec_schmidtDecomp hS n) hp_pos
      have hφeq : φn n = truncatedState (TYPn n) (pn n) (en n) (fn n) := if_pos hn
      rw [hφeq]
      have hM8 := KEpf.PSub.solution (tensorPowVec ψ n)
        (truncatedState (TYPn n) (pn n) (en n) (fn n))
        (isUnitVec_tensorPowVec hψ n) hov.1 (εseq (mOf n)) (by rw [hov.2]; exact h1.2.1)
      rw [Real.norm_eq_abs, hM8.1, abs_of_nonneg (mul_nonneg two_pos.le (Real.sqrt_nonneg _))]
      exact hM8.2

    have hP3_app := h3 (fun n => Fin n → a) (fun n => Fin n → b)
      (fun n => tensorPowVec ψ n) φn (fun n => isUnitVec_tensorPowVec hψ n) hφn_unit htn_tend
    have hdiff_tend : Tendsto (fun n : ℕ => (E (pureState (tensorPowVec ψ n)) - E (pureState (φn n))) / (n : ℝ))
        atTop (𝓝 0) := by
      let c_ab : ℝ := Real.logb 2 ((Fintype.card a : ℝ) * (Fintype.card b : ℝ))
      have ha_pos : 1 ≤ Fintype.card a := by
        by_contra h0; push Not at h0
        have : IsEmpty a := Fintype.card_eq_zero_iff.mp (by omega)
        have hsum0 : ∑ z : a × b, ‖ψ z‖ ^ 2 = 0 := by rw [Fintype.sum_prod_type]; simp
        unfold IsUnitVec at hψ; linarith
      have hb_pos : 1 ≤ Fintype.card b := by
        by_contra h0; push Not at h0
        have : IsEmpty b := Fintype.card_eq_zero_iff.mp (by omega)
        have hsum0 : ∑ z : a × b, ‖ψ z‖ ^ 2 = 0 := by rw [Fintype.sum_prod_type]; simp
        unfold IsUnitVec at hψ; linarith
      have hratio_tend : Tendsto (fun n : ℕ =>
          (1 + Real.logb 2 ((Fintype.card (Fin n → a) : ℝ) * (Fintype.card (Fin n → b) : ℝ))) / (n : ℝ))
          atTop (𝓝 c_ab) := by
        have hsimp : ∀ n : ℕ, 1 ≤ n →
            (1 + Real.logb 2 ((Fintype.card (Fin n → a) : ℝ) * (Fintype.card (Fin n → b) : ℝ))) / (n : ℝ) =
              1 / (n : ℝ) + c_ab := by
          intro n hn1
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hcard_eq : (Fintype.card (Fin n → a) : ℝ) * (Fintype.card (Fin n → b) : ℝ) =
              ((Fintype.card a : ℝ) * (Fintype.card b : ℝ)) ^ n := by
            simp [mul_pow]
          rw [hcard_eq, Real.logb_pow]
          dsimp only [c_ab]
          field_simp [hn0]
        have hinv : Tendsto (fun n : ℕ => 1 / (n : ℝ) + c_ab) atTop (𝓝 (0 + c_ab)) :=
          (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).add tendsto_const_nhds
        rw [zero_add] at hinv
        refine hinv.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
        exact (hsimp n hn1).symm
      have hmul := hP3_app.mul hratio_tend
      rw [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
      have hcard_eq : (Fintype.card (Fin n → a) : ℝ) * (Fintype.card (Fin n → b) : ℝ) =
          ((Fintype.card a : ℝ) * (Fintype.card b : ℝ)) ^ n := by
        simp [mul_pow]
      have hden_pos : 0 < 1 + Real.logb 2 ((Fintype.card (Fin n → a) : ℝ) * (Fintype.card (Fin n → b) : ℝ)) := by
        rw [hcard_eq, Real.logb_pow]
        have hab1 : (1 : ℝ) ≤ (Fintype.card a : ℝ) * (Fintype.card b : ℝ) := by
          have ha1 : (1 : ℝ) ≤ Fintype.card a := by exact_mod_cast ha_pos
          have hb1 : (1 : ℝ) ≤ Fintype.card b := by exact_mod_cast hb_pos
          nlinarith
        have hlog_nn : 0 ≤ Real.logb 2 ((Fintype.card a : ℝ) * (Fintype.card b : ℝ)) :=
          Real.logb_nonneg one_lt_two hab1
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      field_simp [ne_of_gt hden_pos]

    have hφ_tend : Tendsto (fun n : ℕ => E (pureState (φn n)) / (n : ℝ)) atTop (𝓝 S) := by
      have herr_tend : Tendsto (fun n : ℕ => εseq (mOf n) + 2 / (n : ℝ)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n => εseq (mOf n)) atTop (𝓝 0) := hεseq_tend.comp hmOf_tend
        have h2 : Tendsto (fun n : ℕ => 2 / (n : ℝ)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2 : ℝ)
        simpa using h1.add h2
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero_norm' ?_ herr_tend
      filter_upwards [Filter.eventually_ge_atTop (max 1 (M 0))] with n hn
      have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
      have hnM0 : M 0 ≤ n := le_trans (le_max_right _ _) hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hAEP := hN1 (mOf n) n (le_trans (hM_ge_N1 (mOf n)) (hmOf_le n hnM0))
      rcases hN2 (mOf n) n (le_trans (hM_ge_N2 (mOf n)) (hmOf_le n hnM0))
          (Fin n → Fin r) (pn n) (en n) (fn n) (TYPn n)
          (tensorPowVec_schmidtDecomp hS n) hAEP.1 hAEP.2.1 hAEP.2.2 with
        ⟨da, db, Pa, Pb, Λ, Λ', hPa, hPb, hΛ, hΛ', hΛ_eq, hda_b, hΛ'_eq, hdb_b⟩
      have hφeq : φn n = truncatedState (TYPn n) (pn n) (en n) (fn n) := if_pos hnM0
      have hunit_of_maxEnt : ∀ (d : ℕ) (P : (Fin n → a) × (Fin n → b) → ℂ), IsMaxEntRep d P → IsUnitVec P := by
        rintro d P ⟨hd, eP, fP, _, heP, hfP, hP_eq⟩
        have hsum : ∑ _i : Fin d, (1 / (d : ℝ)) = 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]
          exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd))
        have htr : (partialTraceRight (pureState P)).trace = 1 := by
          simp only [Matrix.trace, Matrix.diag, partialTraceRight, Matrix.of_apply, pureState,
            Matrix.vecMulVec_apply, Pi.star_apply]
          have h1 : ∀ x y, P (x, y) * star (P (x, y)) =
              ∑ i : Fin d, ∑ j : Fin d, ((1 / (d : ℝ) : ℝ) : ℂ) *
                (eP i x * star (eP j x)) * (fP i y * star (fP j y)) := by
            intro x y
            rw [hP_eq x y, star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
            simp only [← Complex.star_def]
            have hsq : (Real.sqrt (1 / (d : ℝ)) : ℂ) * (Real.sqrt (1 / (d : ℝ)) : ℂ) =
                ((1 / (d : ℝ) : ℝ) : ℂ) := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
            calc (Real.sqrt (1 / (d : ℝ)) : ℂ) * eP i x * fP i y *
                  ((Real.sqrt (1 / (d : ℝ)) : ℂ) * star (eP j x) * star (fP j y))
              _ = ((Real.sqrt (1 / (d : ℝ)) : ℂ) * (Real.sqrt (1 / (d : ℝ)) : ℂ)) *
                    (eP i x * star (eP j x)) * (fP i y * star (fP j y)) := by ring
              _ = _ := by rw [hsq]
          simp_rw [h1]
          trans ∑ i : Fin d, ∑ j : Fin d, ((1 / (d : ℝ) : ℝ) : ℂ) *
              (∑ x, star (eP j x) * eP i x) * (∑ y, star (fP j y) * fP i y)
          · trans ∑ x, ∑ i : Fin d, ∑ j : Fin d, ∑ y,
                ((1 / (d : ℝ) : ℝ) : ℂ) * (eP i x * star (eP j x)) * (fP i y * star (fP j y))
            · refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
            · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
              have hc : ∀ x y, ((1 / (d : ℝ) : ℝ) : ℂ) * (eP i x * star (eP j x)) * (fP i y * star (fP j y)) =
                  ((1 / (d : ℝ) : ℝ) : ℂ) * (star (eP j x) * eP i x) * (star (fP j y) * fP i y) := fun _ _ => by ring
              simp_rw [hc, ← Finset.mul_sum]
              rw [← Finset.sum_mul, ← Finset.mul_sum]
          · simp_rw [heP _ _, hfP _ _]
            have hdiag : ∀ i : Fin d,
                ∑ j : Fin d, ((1 / (d : ℝ) : ℝ) : ℂ) * (if j = i then (1 : ℂ) else 0) *
                  (if j = i then (1 : ℂ) else 0) = ((1 / (d : ℝ) : ℝ) : ℂ) := by
              intro i
              have : ∀ j : Fin d, ((1 / (d : ℝ) : ℝ) : ℂ) * (if j = i then (1 : ℂ) else 0) *
                  (if j = i then (1 : ℂ) else 0) = if j = i then ((1 / (d : ℝ) : ℝ) : ℂ) else 0 := by
                intro j; by_cases hij : j = i
                · subst hij; simp
                · simp [hij]
              simp_rw [this]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            simp_rw [hdiag, ← Complex.ofReal_sum, hsum, Complex.ofReal_one]
        unfold IsUnitVec
        simp only [Matrix.trace, Matrix.diag, partialTraceRight, Matrix.of_apply, pureState,
          Matrix.vecMulVec_apply, Pi.star_apply] at htr
        rw [Fintype.sum_prod_type]
        have h2 : ∀ x y, P (x, y) * star (P (x, y)) = ((‖P (x, y)‖ ^ 2 : ℝ) : ℂ) := fun x y => by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp_rw [h2, ← Complex.ofReal_sum] at htr
        exact_mod_cast htr
      have hPa_unit : IsUnitVec Pa := hunit_of_maxEnt da Pa hPa
      have hPb_unit : IsUnitVec Pb := hunit_of_maxEnt db Pb hPb
      have hlow : Real.logb 2 (da : ℝ) / (n : ℝ) ≤ E (pureState (φn n)) / (n : ℝ) := by
        rw [← h1 da Pa hPa]
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hn_pos)
        rw [hφeq]
        exact h2 Λ (truncatedState (TYPn n) (pn n) (en n) (fn n)) Pa hΛ (hφeq ▸ hφn_unit n) hPa_unit hΛ_eq
      have hup : E (pureState (φn n)) / (n : ℝ) ≤ Real.logb 2 (db : ℝ) / (n : ℝ) := by
        rw [← h1 db Pb hPb]
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hn_pos)
        rw [hφeq]
        exact h2 Λ' Pb (truncatedState (TYPn n) (pn n) (en n) (fn n)) hΛ' hPb_unit (hφeq ▸ hφn_unit n) hΛ'_eq
      rw [norm_norm, Real.norm_eq_abs, abs_le]
      rw [abs_lt] at hda_b hdb_b
      have h12 : 1 / (n : ℝ) ≤ 2 / (n : ℝ) := div_le_div_of_nonneg_right (by norm_num) (le_of_lt hn_pos)
      constructor <;> linarith

    have hsum := hdiff_tend.add hφ_tend
    rw [zero_add] at hsum
    refine hsum.congr fun n => ?_
    ring
private lemma exists_LQCC_relabel {a b a' b' : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b']
    (e : a ≃ a') (f : b ≃ b') :
    ∃ Λ : Matrix (a × b) (a × b) ℂ → Matrix (a' × b') (a' × b') ℂ,
      IsLQCC Λ ∧ ∀ σ, Λ σ = σ.submatrix (Prod.map e.symm f.symm) (Prod.map e.symm f.symm) := by
  let V : Unit → Fin 1 → Matrix a' a ℂ := fun _ _ => Matrix.of (fun x' x => if x' = e x then 1 else 0)
  let W : Unit × Fin 1 → Fin 1 → Matrix b' b ℂ := fun _ _ => Matrix.of (fun y' y => if y' = f y then 1 else 0)
  have hV : ∀ h : Unit, ∑ i : Fin 1, (V h i)ᴴ * V h i = 1 := by
    intro _
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, V]
    ext x₁ x₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    have h1 : ∀ x' : a', star (if x' = e x₁ then (1 : ℂ) else 0) * (if x' = e x₂ then 1 else 0) =
        if x' = e x₁ then (if x₁ = x₂ then 1 else 0) else 0 := by
      intro x'; by_cases hx : x' = e x₁
      · rw [hx]; by_cases h12 : x₁ = x₂
        · subst h12; simp
        · simp [h12, e.injective.ne h12]
      · simp [hx]
    simp_rw [h1]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hW : ∀ h : Unit × Fin 1, ∑ j : Fin 1, (W h j)ᴴ * W h j = 1 := by
    intro _
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, W]
    ext y₁ y₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    have h1 : ∀ y' : b', star (if y' = f y₁ then (1 : ℂ) else 0) * (if y' = f y₂ then 1 else 0) =
        if y' = f y₁ then (if y₁ = y₂ then 1 else 0) else 0 := by
      intro y'; by_cases hy : y' = f y₁
      · rw [hy]; by_cases h12 : y₁ = y₂
        · subst h12; simp
        · simp [h12, f.injective.ne h12]
      · simp [hy]
    simp_rw [h1]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  let K : (Unit × Fin 1) × Fin 1 → Matrix (a' × b') (a × b) ℂ :=
    fun t => ((1 : Matrix a' a' ℂ) ⊗ₖ W t.1 t.2) *
      ((V t.1.1 t.1.2 ⊗ₖ (1 : Matrix b b ℂ)) * (1 : Matrix (a × b) (a × b) ℂ))
  have hFam : LQCCFamily a b 1 a' b' ((Unit × Fin 1) × Fin 1) K :=
    LQCCFamily.round LQCCFamily.start 1 1 V W hV hW
  refine ⟨fun σ => ∑ t, K t * σ * (K t)ᴴ,
    ⟨1, (Unit × Fin 1) × Fin 1, inferInstance, K, Nat.zero_lt_one, hFam, fun _ => rfl⟩, ?_⟩
  have hK_e : ∀ (p : a' × b') (q : a × b),
      K (((), 0), 0) p q = if q = (e.symm p.1, f.symm p.2) then 1 else 0 := by
    intro p q
    simp only [K, Matrix.mul_one, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, V, W, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    simp only [mul_ite, mul_one, mul_zero, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']
    have hiff : (p.1 = e q.1 ∧ p.2 = f q.2) ↔ q = (e.symm p.1, f.symm p.2) := by
      constructor
      · rintro ⟨h1, h2⟩; exact Prod.ext (e.eq_symm_apply.mpr h1.symm) (f.eq_symm_apply.mpr h2.symm)
      · intro h; rw [h]; simp
    by_cases h1 : p.1 = e q.1 <;> by_cases h2 : p.2 = f q.2
    · rw [if_pos h1, if_pos h2, if_pos (hiff.mp ⟨h1, h2⟩)]
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 (hiff.mpr h).2)]
    · rw [if_neg h1, if_pos h2, if_neg (fun h => h1 (hiff.mpr h).1)]
    · rw [if_neg h1, if_neg h2, if_neg (fun h => h1 (hiff.mpr h).1)]
  intro σ
  dsimp only
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, Fin.default_eq_zero]
  ext p₁ p₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
    hK_e, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hstar : ∀ z : a × b,
      star (if z = (e.symm p₂.1, f.symm p₂.2) then (1 : ℂ) else 0) =
        if z = (e.symm p₂.1, f.symm p₂.2) then 1 else 0 := fun z => by split_ifs <;> simp
  simp_rw [hstar]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl
private lemma P4prime_to_P4_of_P2 (E : BipartiteFunctional) (h2 : P2 E) (h4p : P4prime E) : P4 E := by
  let E' : BipartiteFunctional := fun a b _ _ _ _ σ =>
    open Classical in if ∃ ψ : a × b → ℂ, IsUnitVec ψ ∧ σ = pureState ψ then E σ else 0
  have hE'_pure : ∀ ⦃a b : Type⦄ [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
      (ψ : a × b → ℂ), IsUnitVec ψ → E' (pureState ψ) = E (pureState ψ) := by
    intro a b _ _ _ _ ψ hψ
    classical
    simp only [E']
    exact if_pos ⟨ψ, hψ, rfl⟩
  have hLoc : LocallyInvariant E' := by
    intro a b a' b' _ _ _ _ _ _ _ _ e f ρ _
    classical
    let ρ' := ρ.submatrix (Prod.map e.symm f.symm) (Prod.map e.symm f.symm)
    have hiff : (∃ φ : a' × b' → ℂ, IsUnitVec φ ∧ ρ' = pureState φ) ↔
        (∃ ψ : a × b → ℂ, IsUnitVec ψ ∧ ρ = pureState ψ) := by
      constructor
      · rintro ⟨φ, hφ, hρ'⟩
        refine ⟨fun z => φ (e z.1, f z.2), ?_, ?_⟩
        · unfold IsUnitVec
          let eqv : a × b ≃ a' × b' := Equiv.prodCongr e f
          exact (eqv.sum_comp (fun z' => ‖φ z'‖ ^ 2)).trans hφ
        · ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
          have h := congr_fun (congr_fun hρ' (e x₁, f y₁)) (e x₂, f y₂)
          simpa [ρ', pureState, Matrix.vecMulVec_apply] using h
      · rintro ⟨ψ, hψ, hρ⟩
        refine ⟨fun z' => ψ (e.symm z'.1, f.symm z'.2), ?_, ?_⟩
        · unfold IsUnitVec
          let eqv : a' × b' ≃ a × b := Equiv.prodCongr e.symm f.symm
          exact (eqv.sum_comp (fun z => ‖ψ z‖ ^ 2)).trans hψ
        · ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
          simp [ρ', hρ, pureState, Matrix.vecMulVec_apply]
    by_cases hex : ∃ ψ : a × b → ℂ, IsUnitVec ψ ∧ ρ = pureState ψ
    · rcases hex with ⟨ψ, hψ, rfl⟩
      have hφ_unit : IsUnitVec (fun z' : a' × b' => ψ (e.symm z'.1, f.symm z'.2)) := by
        unfold IsUnitVec
        let eqv : a' × b' ≃ a × b := Equiv.prodCongr e.symm f.symm
        exact (eqv.sum_comp (fun z => ‖ψ z‖ ^ 2)).trans hψ
      have hρ'_eq : ρ' = pureState (fun z' : a' × b' => ψ (e.symm z'.1, f.symm z'.2)) := by
        ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩; simp [ρ', pureState, Matrix.vecMulVec_apply]
      change E' ρ' = E' (pureState ψ)
      rw [hρ'_eq, hE'_pure _ hφ_unit, hE'_pure _ hψ]
      rcases exists_LQCC_relabel e f with ⟨Λ₁, hΛ₁, hΛ₁_eq⟩
      rcases exists_LQCC_relabel e.symm f.symm with ⟨Λ₂, hΛ₂, hΛ₂_eq⟩
      have hle1 : E (pureState (fun z' : a' × b' => ψ (e.symm z'.1, f.symm z'.2))) ≤ E (pureState ψ) :=
        h2 Λ₁ ψ _ hΛ₁ hψ hφ_unit ((hΛ₁_eq (pureState ψ)).trans hρ'_eq)
      have hle2 : E (pureState ψ) ≤ E (pureState (fun z' : a' × b' => ψ (e.symm z'.1, f.symm z'.2))) := by
        refine h2 Λ₂ _ ψ hΛ₂ hφ_unit hψ ?_
        rw [hΛ₂_eq]
        ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩; simp [pureState, Matrix.vecMulVec_apply]
      exact le_antisymm hle1 hle2
    · have hnot' : ¬ ∃ φ : a' × b' → ℂ, IsUnitVec φ ∧ ρ' = pureState φ := fun h => hex (hiff.mp h)
      change E' ρ' = E' ρ
      simp only [E', if_neg hnot', if_neg hex]
  have h4p' : P4prime E' := by
    intro a b _ _ _ _ ψ ε hε hψ
    rcases h4p ψ ε hε hψ with ⟨N, hN, hbound⟩
    refine ⟨N, hN, fun n hn => ?_⟩
    rw [hE'_pure _ (isUnitVec_tensorPowVec hψ n), hE'_pure _ hψ]
    exact hbound n hn
  have h4' : P4 E' := (KEpf.L10.solution E' hLoc).2.mp h4p'
  intro a b _ _ _ _ ψ n hn hψ
  have h := h4' ψ n hn hψ
  rwa [hE'_pure _ (isUnitVec_tensorPowVec hψ n), hE'_pure _ hψ] at h
theorem solution (E : BipartiteFunctional) :
    ((P1prime E ∧ P2 E ∧ P3 E ∧ P4prime E) ↔ (P0 E ∧ P1 E ∧ P2 E ∧ P3 E ∧ P4 E)) ∧
    ((P0 E ∧ P1 E ∧ P2 E ∧ P3 E ∧ P4 E) ↔
      ∀ ⦃a b : Type⦄ [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (ψ : a × b → ℂ),
        IsUnitVec ψ → E (pureState ψ) = entEntropy ψ) ∧
    (P0 E ∧ P1 E ∧ P2 E ∧ P3 E →
      P5dprime E ∧
        ∀ ⦃a b : Type⦄ [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (ψ : a × b → ℂ),
          IsUnitVec ψ →
          Tendsto (fun n : ℕ => E (pureState (tensorPowVec ψ n)) / n) atTop
            (𝓝 (entEntropy ψ))) := by
  have hPart3 : P0 E ∧ P1 E ∧ P2 E ∧ P3 E →
      P5dprime E ∧
        ∀ ⦃a b : Type⦄ [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (ψ : a × b → ℂ),
          IsUnitVec ψ →
          Tendsto (fun n : ℕ => E (pureState (tensorPowVec ψ n)) / n) atTop
            (𝓝 (entEntropy ψ)) := by
    rintro ⟨h0, h1, h2, h3⟩
    have htend : ∀ ⦃a b : Type⦄ [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
        (ψ : a × b → ℂ), IsUnitVec ψ →
        Tendsto (fun n : ℕ => E (pureState (tensorPowVec ψ n)) / n) atTop (𝓝 (entEntropy ψ)) :=
      fun a b _ _ _ _ ψ hψ => tendsto_entEntropy_of_axioms E h0 h1 h2 h3 ψ hψ
    exact ⟨fun a b _ _ _ _ ψ hψ => ⟨entEntropy ψ, htend ψ hψ⟩, htend⟩
  refine ⟨?_, ?_, hPart3⟩
  · 
    constructor
    · rintro ⟨h1p, h2, h3, h4p⟩
      have h4 : P4 E := P4prime_to_P4_of_P2 E h2 h4p
      have h01 := (KEpf.L11.solution E h1p h2 h4).1
      exact ⟨h01.1, h01.2, h2, h3, h4⟩
    · rintro ⟨_, h1, h2, h3, h4⟩
      refine ⟨?_, h2, h3, ?_⟩
      · unfold P1prime
        have hrep : IsMaxEntRep 2 (psiPlus 2) := by
          refine ⟨by norm_num, fun i x => if x = i then 1 else 0, fun i y => if y = i then 1 else 0,
            fun _ => by positivity, ?_, ?_, ?_⟩
          · intro i j; by_cases h : i = j
            · subst h; simp
            · simp [h, Ne.symm h]
          · intro i j; by_cases h : i = j
            · subst h; simp
            · simp [h, Ne.symm h]
          · intro x y
            simp only [psiPlus, mul_ite, mul_one, mul_zero, one_div, Real.sqrt_inv]
            by_cases h : x = y
            · subst h; simp
            · simp [h]
        rw [h1 2 (psiPlus 2) hrep]
        norm_num
      · intro a b _ _ _ _ ψ ε hε hψ
        refine ⟨1, zero_lt_one, fun n hn => ?_⟩
        rw [h4 ψ n hn hψ]
        constructor <;> linarith
  · 
    constructor
    · rintro ⟨h0, h1, h2, h3, h4⟩ a b _ _ _ _ ψ hψ
      have htend := (hPart3 ⟨h0, h1, h2, h3⟩).2 ψ hψ
      have hconst : Tendsto (fun n : ℕ => E (pureState (tensorPowVec ψ n)) / (n : ℝ))
          atTop (𝓝 (E (pureState ψ))) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        exact (h4 ψ n hn hψ).symm
      exact tendsto_nhds_unique hconst htend
    · intro hE
      exact entEntropy_satisfies_all E hE
end KEpf.Uniq


open scoped Kronecker Matrix ComplexOrder MatrixOrder
open Filter Topology
open KeylQIT.EntMeasures


namespace KE
open WildeQIT WildeQIT.EntManip

lemma tr_conj {m n : Type} [Fintype m] [Fintype n] (K : Matrix m n ℂ) (ρ : Matrix n n ℂ) :
    (K * ρ * Kᴴ).trace = (Kᴴ * K * ρ).trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]

lemma dens_kraus {m n ι : Type} [Fintype m] [Fintype n] [DecidableEq n] [Fintype ι]
    (K : ι → Matrix m n ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1) {ρ : Matrix n n ℂ}
    (hρ : IsDensityOperator ρ) : IsDensityOperator (∑ i, K i * ρ * (K i)ᴴ) := by
  refine ⟨Matrix.posSemidef_sum _ fun i _ => hρ.1.mul_mul_conjTranspose_same _, ?_⟩
  rw [Matrix.trace_sum]
  simp_rw [tr_conj]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, hK, one_mul, hρ.2]

lemma kr_complete {a b a' b' : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype a'] [Fintype b'] {ι : Type} [Fintype ι] {κ : ι → Type} [∀ i, Fintype (κ i)]
    (F : ι → Matrix a' a ℂ) (G : ∀ i, κ i → Matrix b' b ℂ) (hF : ∑ i, (F i)ᴴ * F i = 1)
    (hG : ∀ i, ∑ j, (G i j)ᴴ * G i j = 1) :
    ∑ i, ∑ j, (F i ⊗ₖ G i j)ᴴ * (F i ⊗ₖ G i j) = 1 := by
  simp_rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  have : ∀ i, ∑ j, ((F i)ᴴ * F i) ⊗ₖ ((G i j)ᴴ * G i j) = ((F i)ᴴ * F i) ⊗ₖ (1 : Matrix b b ℂ) := by
    intro i
    rw [← hG i]
    ext p q
    simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
  simp_rw [this]
  rw [← Matrix.one_kronecker_one, ← hF]
  ext p q
  simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

lemma kr_complete' {a b a' b' : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype a'] [Fintype b'] {ι : Type} [Fintype ι] {κ : ι → Type} [∀ i, Fintype (κ i)]
    (F : ι → Matrix b' b ℂ) (G : ∀ i, κ i → Matrix a' a ℂ) (hF : ∑ i, (F i)ᴴ * F i = 1)
    (hG : ∀ i, ∑ j, (G i j)ᴴ * G i j = 1) :
    ∑ i, ∑ j, (G i j ⊗ₖ F i)ᴴ * (G i j ⊗ₖ F i) = 1 := by
  simp_rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  have : ∀ i, ∑ j, ((G i j)ᴴ * G i j) ⊗ₖ ((F i)ᴴ * F i) = (1 : Matrix a a ℂ) ⊗ₖ ((F i)ᴴ * F i) := by
    intro i
    rw [← hG i]
    ext p q
    simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
  simp_rw [this]
  rw [← Matrix.one_kronecker_one, ← hF]
  ext p q
  simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

lemma locc_fin {a b a' b' : Type} {Λ : Matrix (a × b) (a × b) ℂ → Matrix (a' × b') (a' × b') ℂ}
    (h : IsLOCC Λ) : Finite a ∧ Finite b ∧ Finite a' ∧ Finite b' := by
  induction h with
  | oneWayAB h => exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  | oneWayBA h => exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  | comp _ _ h1 h2 => exact ⟨h1.1, h1.2.1, h2.2.2.1, h2.2.2.2⟩

lemma locc_dens {a b a' b' : Type} {Λ : Matrix (a × b) (a × b) ℂ → Matrix (a' × b') (a' × b') ℂ}
    (h : IsLOCC Λ) : ∀ [Fintype a] [Fintype b] [Fintype a'] [Fintype b']
      (ρ : Matrix (a × b) (a × b) ℂ), IsDensityOperator ρ → IsDensityOperator (Λ ρ) := by
  induction h with
  | @oneWayAB a b a' b' i1 _ i2 _ i3 i4 Λ h =>
    intro j1 j2 j3 j4 ρ hρ
    obtain rfl := Subsingleton.elim i1 j1
    obtain rfl := Subsingleton.elim i2 j2
    obtain rfl := Subsingleton.elim i3 j3
    obtain rfl := Subsingleton.elim i4 j4
    obtain ⟨X, _, κ, _, F, G, hF, hΛ⟩ := h
    rw [hΛ]
    have := dens_kraus (ι := Σ p : X × κ, (G p.1).ι) (fun q => F q.1.1 q.1.2 ⊗ₖ (G q.1.1).K q.2)
      (by
        rw [Fintype.sum_sigma]
        exact kr_complete (fun p : X × κ => F p.1 p.2) (fun p => (G p.1).K)
          (by rw [Fintype.sum_prod_type]; exact hF) (fun p => (G p.1).complete)) hρ
    rwa [Fintype.sum_sigma, Fintype.sum_prod_type] at this
  | @oneWayBA a b a' b' i1 _ i2 _ i3 i4 Λ h =>
    intro j1 j2 j3 j4 ρ hρ
    obtain rfl := Subsingleton.elim i1 j1
    obtain rfl := Subsingleton.elim i2 j2
    obtain rfl := Subsingleton.elim i3 j3
    obtain rfl := Subsingleton.elim i4 j4
    obtain ⟨X, _, κ, _, F, G, hF, hΛ⟩ := h
    rw [hΛ]
    have := dens_kraus (ι := Σ p : X × κ, (G p.1).ι) (fun q => (G q.1.1).K q.2 ⊗ₖ F q.1.1 q.1.2)
      (by
        rw [Fintype.sum_sigma]
        exact kr_complete' (fun p : X × κ => F p.1 p.2) (fun p => (G p.1).K)
          (by rw [Fintype.sum_prod_type]; exact hF) (fun p => (G p.1).complete)) hρ
    rwa [Fintype.sum_sigma, Fintype.sum_prod_type] at this
  | @comp a b a' b' a'' b'' Λ₁ Λ₂ h₁ h₂ ih1 ih2 =>
    intro j1 j2 j3 j4 ρ hρ
    haveI := (locc_fin h₁).2.2.1
    haveI := (locc_fin h₁).2.2.2
    letI := Fintype.ofFinite a'
    letI := Fintype.ofFinite b'
    exact ih2 _ (ih1 ρ hρ)

/-! ### local isometries -/

noncomputable def prodMap {a b a' b' : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype a'] [Fintype b'] (C : QChannel a a') (D : QChannel b b')
    (ρ : Matrix (a × b) (a × b) ℂ) : Matrix (a' × b') (a' × b') ℂ :=
  ∑ k, ∑ l, (C.K k ⊗ₖ D.K l) * ρ * (C.K k ⊗ₖ D.K l)ᴴ

lemma prodMap_locc {a b a' b' : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype a'] [Fintype b'] (C : QChannel a a') (D : QChannel b b') : IsLOCC (prodMap C D) :=
  .oneWayAB ⟨Unit, inferInstance, C.ι, inferInstance, fun _ => C.K, fun _ => D,
    by simpa using C.complete, by intro ρ; simp [prodMap]⟩

noncomputable def emb {a a' : Type} [DecidableEq a'] (f : a → a') : Matrix a' a ℂ :=
  Matrix.of fun x' x => if f x = x' then 1 else 0

lemma emb_iso {a a' : Type} [Fintype a'] [DecidableEq a] [DecidableEq a'] {f : a → a'}
    (hf : Function.Injective f) : (emb f)ᴴ * emb f = 1 := by
  ext x y
  simp only [emb, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · have : f x ≠ f y := fun e => h (hf e)
    simp [h, this, Ne.symm this]

def isoChan {a a' : Type} [Fintype a] [DecidableEq a] [Fintype a'] (A : Matrix a' a ℂ)
    (h : Aᴴ * A = 1) : QChannel a a' where
  ι := Unit
  K := fun _ => A
  complete := by simpa using h

noncomputable def prj {a a' : Type} [Fintype a] [DecidableEq a'] (A : Matrix a' a ℂ) :
    Matrix a' a' ℂ := 1 - A * Aᴴ

noncomputable def ket {a a' : Type} [DecidableEq a] [DecidableEq a'] (a0 : a) (j : a') :
    Matrix a a' ℂ := Matrix.single a0 j 1

lemma prj_mul {a a' : Type} [Fintype a] [DecidableEq a] [Fintype a'] [DecidableEq a']
    {A : Matrix a' a ℂ} (h : Aᴴ * A = 1) : prj A * A = 0 := by
  unfold prj
  rw [Matrix.sub_mul, Matrix.mul_assoc, h]; simp

lemma prj_herm {a a' : Type} [Fintype a] [DecidableEq a'] (A : Matrix a' a ℂ) :
    (prj A)ᴴ = prj A := by
  simp [prj, Matrix.conjTranspose_mul]

lemma prj_prj {a a' : Type} [Fintype a] [DecidableEq a] [Fintype a'] [DecidableEq a']
    {A : Matrix a' a ℂ} (h : Aᴴ * A = 1) : prj A * prj A = prj A := by
  have h1 : prj A * prj A = prj A * 1 - prj A * (A * Aᴴ) := by
    rw [← Matrix.mul_sub]; rfl
  rw [h1, ← Matrix.mul_assoc, prj_mul h]; simp

lemma ket_ket {a a' : Type} [Fintype a] [DecidableEq a] [Fintype a'] [DecidableEq a']
    (a0 : a) : ∑ j : a', (ket a0 j)ᴴ * ket a0 j = 1 := by
  ext x y
  simp [ket, Matrix.conjTranspose_single, Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply,
    ite_and]

noncomputable def kp {a a' : Type} [Fintype a] [DecidableEq a] [Fintype a'] [DecidableEq a']
    (A : Matrix a' a ℂ) (a0 : a) (j : a') : Matrix a a' ℂ := ket a0 j * prj A

lemma kp_mul {a a' : Type} [Fintype a] [DecidableEq a] [Fintype a'] [DecidableEq a']
    {A : Matrix a' a ℂ} (h : Aᴴ * A = 1) (a0 : a) (j : a') : kp A a0 j * A = 0 := by
  unfold kp
  rw [Matrix.mul_assoc, prj_mul h, Matrix.mul_zero]

noncomputable def revChan {a a' : Type} [Fintype a] [DecidableEq a] [Fintype a'] [DecidableEq a']
    (A : Matrix a' a ℂ) (h : Aᴴ * A = 1) (a0 : a) : QChannel a' a where
  ι := Option a'
  K := fun o => o.elim Aᴴ (fun j => kp A a0 j)
  complete := by
    rw [Fintype.sum_option]
    simp only [Option.elim]
    have h1 : ∀ j : a', (kp A a0 j)ᴴ * (kp A a0 j) =
        prj A * ((ket a0 j)ᴴ * ket a0 j) * prj A := by
      intro j
      unfold kp
      rw [Matrix.conjTranspose_mul, prj_herm]
      simp only [Matrix.mul_assoc]
    simp_rw [h1]
    rw [← Finset.sum_mul, ← Finset.mul_sum, ket_ket, Matrix.mul_one, prj_prj h]
    simp [prj]

lemma locc_iso {a b a' b' : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype a'] [Fintype b'] (A : Matrix a' a ℂ) (B : Matrix b' b ℂ)
    (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    ∃ T : Matrix (a × b) (a × b) ℂ → Matrix (a' × b') (a' × b') ℂ, IsLOCC T ∧
      ∀ ρ, T ρ = (A ⊗ₖ B) * ρ * (A ⊗ₖ B)ᴴ :=
  ⟨_, prodMap_locc (isoChan A hA) (isoChan B hB), fun ρ => by
    change ∑ _k : Unit, ∑ _l : Unit, (A ⊗ₖ B) * ρ * (A ⊗ₖ B)ᴴ = _
    simp⟩

lemma locc_rev {a b a' b' : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype a'] [Fintype b'] [DecidableEq a'] [DecidableEq b']
    [Nonempty a] [Nonempty b] (A : Matrix a' a ℂ) (B : Matrix b' b ℂ)
    (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    ∃ T : Matrix (a' × b') (a' × b') ℂ → Matrix (a × b) (a × b) ℂ, IsLOCC T ∧
      ∀ ρ, T ((A ⊗ₖ B) * ρ * (A ⊗ₖ B)ᴴ) = ρ := by
  obtain ⟨a0⟩ := ‹Nonempty a›
  obtain ⟨b0⟩ := ‹Nonempty b›
  refine ⟨_, prodMap_locc (revChan A hA a0) (revChan B hB b0), fun ρ => ?_⟩
  have key : ∀ (k : Option a') (l : Option b'),
      ((revChan A hA a0).K k ⊗ₖ (revChan B hB b0).K l) * ((A ⊗ₖ B) * ρ * (A ⊗ₖ B)ᴴ) *
        ((revChan A hA a0).K k ⊗ₖ (revChan B hB b0).K l)ᴴ =
      if k = none ∧ l = none then ρ else 0 := by
    intro k l
    have e : ∀ X : Matrix (a × b) (a' × b') ℂ, X * ((A ⊗ₖ B) * ρ * (A ⊗ₖ B)ᴴ) * Xᴴ =
        (X * (A ⊗ₖ B)) * ρ * (X * (A ⊗ₖ B))ᴴ := by
      intro X; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [e, ← Matrix.mul_kronecker_mul]
    rcases k with _ | k <;> rcases l with _ | l <;>
      simp [revChan, hA, hB, kp_mul hA, kp_mul hB]
  unfold prodMap
  have : ∀ (k : (revChan A hA a0).ι) (l : (revChan B hB b0).ι), _ := key
  simp_rw [this]
  change ∑ k : Option a', ∑ l : Option b', _ = _
  simp [Fintype.sum_option]

lemma traceNorm_iso {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (J : Matrix m n ℂ) (hJ : Jᴴ * J = 1) (X : Matrix n n ℂ) :
    traceNorm (J * X * Jᴴ) = traceNorm X := by
  unfold traceNorm
  have h1 : (J * X * Jᴴ)ᴴ * (J * X * Jᴴ) = J * (Xᴴ * X) * Jᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Jᴴ J, hJ, Matrix.one_mul]
  have hp : 0 ≤ Xᴴ * X := (Matrix.posSemidef_conjTranspose_mul_self X).nonneg
  have h2 : CFC.sqrt (J * (Xᴴ * X) * Jᴴ) = J * CFC.sqrt (Xᴴ * X) * Jᴴ := by
    apply CFC.sqrt_unique
    · have : J * CFC.sqrt (Xᴴ * X) * Jᴴ * (J * CFC.sqrt (Xᴴ * X) * Jᴴ) =
          J * (CFC.sqrt (Xᴴ * X) * CFC.sqrt (Xᴴ * X)) * Jᴴ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Jᴴ J, hJ, Matrix.one_mul]
      rw [this, CFC.sqrt_mul_sqrt_self _ hp]
    · exact ((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).mul_mul_conjTranspose_same J).nonneg
  rw [h1, h2, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hJ, Matrix.one_mul]

lemma kron_iso {a b a' b' : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype a'] [Fintype b'] (A : Matrix a' a ℂ) (B : Matrix b' b ℂ)
    (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) : (A ⊗ₖ B)ᴴ * (A ⊗ₖ B) = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hA, hB, Matrix.one_kronecker_one]

end KE

namespace KE
open WildeQIT WildeQIT.EntManip DHRUniq

/-! ### LOCC ⟹ LQCC -/

lemma fam_comp {x y : Type} [Fintype x] [DecidableEq x] [Fintype y] [DecidableEq y]
    {m : ℕ} {x' y' κ : Type} [Fintype x'] [DecidableEq x'] [Fintype y'] [DecidableEq y']
    {L : κ → Matrix (x' × y') (x × y) ℂ} (hL : LQCCFamily x y m x' y' κ L)
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {n : ℕ} {ι : Type}
    {K : ι → Matrix (x × y) (a × b) ℂ} (hK : LQCCFamily a b n x y ι K) :
    ∃ (ι' : Type) (e : ι' ≃ ι × κ) (K' : ι' → Matrix (x' × y') (a × b) ℂ),
      LQCCFamily a b (n + m) x' y' ι' K' ∧ ∀ t, K' t = L (e t).2 * K (e t).1 := by
  induction hL with
  | start => exact ⟨ι, (Equiv.prodPUnit ι).symm, K, hK, fun t => by simp⟩
  | @round m x1 y1 κ1 x2 y2 _ _ _ _ _ _ _ _ L1 hL1 KA KB V W hV hW ih =>
    obtain ⟨ι', e, K', hK', hE⟩ := ih
    refine ⟨(ι' × Fin KA) × Fin KB,
      ⟨fun t => ((e t.1.1).1, (((e t.1.1).2, t.1.2), t.2)),
       fun s => ((e.symm (s.1, s.2.1.1), s.2.1.2), s.2.2), fun t => by simp, fun s => by simp⟩, _,
      LQCCFamily.round hK' KA KB (fun t => V (e t).2) (fun s => W ((e s.1).2, s.2))
        (fun h => hV _) (fun h => hW _), fun t => ?_⟩
    simp only [Equiv.coe_fn_mk, hE, Matrix.mul_assoc]

lemma fam_fin {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {n : ℕ} {x y ι : Type} [Fintype x] [DecidableEq x] [Fintype y] [DecidableEq y]
    {K : ι → Matrix (x × y) (a × b) ℂ} (hK : LQCCFamily a b n x y ι K) : Finite ι := by
  induction hK with
  | start => infer_instance
  | round hK KA KB V W hV hW ih => haveI := ih; infer_instance

lemma lqcc_comp {a b a' b' a'' b'' : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b']
    [Fintype a''] [DecidableEq a''] [Fintype b''] [DecidableEq b'']
    {Λ₁ : Matrix (a × b) (a × b) ℂ → Matrix (a' × b') (a' × b') ℂ}
    {Λ₂ : Matrix (a' × b') (a' × b') ℂ → Matrix (a'' × b'') (a'' × b'') ℂ}
    (h₁ : IsLQCC Λ₁) (h₂ : IsLQCC Λ₂) : IsLQCC (Λ₂ ∘ Λ₁) := by
  obtain ⟨n, ι, _, K, hn, hK, h1⟩ := h₁
  obtain ⟨m, κ, _, L, hm, hL, h2⟩ := h₂
  obtain ⟨ι', e, K', hK', hE⟩ := fam_comp hL hK
  letI : Fintype ι' := Fintype.ofEquiv _ e.symm
  refine ⟨n + m, ι', inferInstance, K', by omega, hK', fun σ => ?_⟩
  simp only [Function.comp, h1, h2, hE]
  rw [e.sum_comp (fun p : ι × κ => L p.2 * K p.1 * σ * (L p.2 * K p.1)ᴴ), Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

lemma fam_round {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {n : ℕ} {x y ι x' y' : Type} [Fintype x] [DecidableEq x] [Fintype y] [DecidableEq y]
    [Fintype x'] [DecidableEq x'] [Fintype y'] [DecidableEq y']
    {K : ι → Matrix (x × y) (a × b) ℂ} (hK : LQCCFamily a b n x y ι K)
    {IA IB : Type} [Fintype IA] [Fintype IB]
    (V : ι → IA → Matrix x' x ℂ) (W : ι → IA → IB → Matrix y' y ℂ)
    (hV : ∀ h, ∑ i, (V h i)ᴴ * V h i = 1) (hW : ∀ h i, ∑ j, (W h i j)ᴴ * W h i j = 1) :
    ∃ (ι' : Type) (e : ι' ≃ (ι × IA) × IB) (K' : ι' → Matrix (x' × y') (a × b) ℂ),
      LQCCFamily a b (n + 1) x' y' ι' K' ∧
      ∀ t, K' t = (V (e t).1.1 (e t).1.2 ⊗ₖ W (e t).1.1 (e t).1.2 (e t).2) * K (e t).1.1 := by
  let eA := Fintype.equivFin IA
  let eB := Fintype.equivFin IB
  refine ⟨_, Equiv.prodCongr (Equiv.prodCongr (Equiv.refl ι) eA.symm) eB.symm, _,
    LQCCFamily.round hK _ _ (fun h i => V h (eA.symm i)) (fun s j => W s.1 (eA.symm s.2) (eB.symm j))
      (fun h => by rw [eA.symm.sum_comp (fun i => (V h i)ᴴ * V h i)]; exact hV h)
      (fun h => by
        rw [eB.symm.sum_comp (fun j => (W h.1 (eA.symm h.2) j)ᴴ * W h.1 (eA.symm h.2) j)]
        exact hW _ _), fun t => ?_⟩
  simp only [Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]
  rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- Pad channels `G x` to a common Kraus index type. -/
noncomputable def pad {X b b' : Type} [Fintype b] [Fintype b'] [DecidableEq b]
    (G : X → QChannel b b') (x : X) (s : Σ x, (G x).ι) : Matrix b' b ℂ :=
  open Classical in if s.1 = x then (G s.1).K s.2 else 0

lemma pad_sum {X b b' : Type} [Fintype X] [Fintype b] [Fintype b'] [DecidableEq b]
    (G : X → QChannel b b') (x : X) {M : Type} [AddCommMonoid M] (f : Matrix b' b ℂ → M)
    (hf : f 0 = 0) : ∑ s, f (pad G x s) = ∑ l, f ((G x).K l) := by
  classical
  rw [Fintype.sum_sigma, Finset.sum_eq_single x]
  · simp [pad]
  · intro y _ hy; simp [pad, hy, hf]
  · simp

lemma locc_lqcc {a b a' b' : Type} {Λ : Matrix (a × b) (a × b) ℂ → Matrix (a' × b') (a' × b') ℂ}
    (h : IsLOCC Λ) : ∀ [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
      [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b'], IsLQCC Λ := by
  induction h with
  | @oneWayAB a b a' b' i1 d1 i2 d2 i3 i4 Λ h =>
    intro j1 e1 j2 e2 j3 e3 j4 e4
    obtain rfl := Subsingleton.elim i1 j1
    obtain rfl := Subsingleton.elim i2 j2
    obtain rfl := Subsingleton.elim i3 j3
    obtain rfl := Subsingleton.elim i4 j4
    obtain rfl := Subsingleton.elim d1 e1
    obtain rfl := Subsingleton.elim d2 e2
    obtain ⟨X, _, κ, _, F, G, hF, hΛ⟩ := h
    obtain ⟨ι', e, K', hK', hE⟩ := fam_round (LQCCFamily.start (a := a) (b := b))
      (IA := X × κ) (IB := Σ x, (G x).ι) (fun _ p => F p.1 p.2) (fun _ p s => pad G p.1 s)
      (fun _ => by rw [Fintype.sum_prod_type]; exact hF)
      (fun _ p => by
        rw [pad_sum G p.1 (fun M => Mᴴ * M) (by simp)]; exact (G p.1).complete)
    letI : Fintype ι' := Fintype.ofEquiv _ e.symm
    refine ⟨_, ι', inferInstance, K', by omega, hK', fun σ => ?_⟩
    simp only [hΛ, hE, Matrix.mul_one]
    rw [e.sum_comp (fun p : (Unit × X × κ) × (Σ x, (G x).ι) =>
      (F p.1.2.1 p.1.2.2 ⊗ₖ pad G p.1.2.1 p.2) * σ * (F p.1.2.1 p.1.2.2 ⊗ₖ pad G p.1.2.1 p.2)ᴴ)]
    simp only [Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => ?_
    rw [pad_sum G x (fun M => (F x k ⊗ₖ M) * σ * (F x k ⊗ₖ M)ᴴ) (by simp)]
  | @oneWayBA a b a' b' i1 d1 i2 d2 i3 i4 Λ h =>
    intro j1 e1 j2 e2 j3 e3 j4 e4
    obtain rfl := Subsingleton.elim i1 j1
    obtain rfl := Subsingleton.elim i2 j2
    obtain rfl := Subsingleton.elim i3 j3
    obtain rfl := Subsingleton.elim i4 j4
    obtain rfl := Subsingleton.elim d1 e1
    obtain rfl := Subsingleton.elim d2 e2
    obtain ⟨X, _, κ, _, F, G, hF, hΛ⟩ := h
    obtain ⟨ι₁, e, K₁, hK₁, hE⟩ := fam_round (LQCCFamily.start (a := a) (b := b))
      (IA := Unit) (IB := X × κ) (fun _ _ => (1 : Matrix a a ℂ)) (fun _ _ p => F p.1 p.2)
      (fun _ => by simp) (fun _ _ => by rw [Fintype.sum_prod_type]; exact hF)
    obtain ⟨ι', e', K', hK', hE'⟩ := fam_round hK₁
      (IA := Σ x, (G x).ι) (IB := Unit) (fun t s => pad G (e t).2.1 s)
      (fun _ _ _ => (1 : Matrix b' b' ℂ))
      (fun t => by
        rw [pad_sum G (e t).2.1 (fun M => Mᴴ * M) (by simp)]; exact (G (e t).2.1).complete)
      (fun _ _ => by simp)
    letI : Fintype ι₁ := Fintype.ofEquiv _ e.symm
    letI : Fintype ι' := Fintype.ofEquiv _ e'.symm
    refine ⟨_, ι', inferInstance, K', by omega, hK', fun σ => ?_⟩
    simp only [hΛ, hE', hE, Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    rw [e'.sum_comp (fun p : (ι₁ × (Σ x, (G x).ι)) × Unit =>
      (pad G (e p.1.1).2.1 p.1.2 ⊗ₖ F (e p.1.1).2.1 (e p.1.1).2.2) * σ *
        (pad G (e p.1.1).2.1 p.1.2 ⊗ₖ F (e p.1.1).2.1 (e p.1.1).2.2)ᴴ)]
    simp only [Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
    rw [e.sum_comp (fun q : (Unit × Unit) × X × κ => ∑ s : Σ x, (G x).ι,
      (pad G q.2.1 s ⊗ₖ F q.2.1 q.2.2) * σ * (pad G q.2.1 s ⊗ₖ F q.2.1 q.2.2)ᴴ)]
    simp only [Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => ?_
    rw [pad_sum G x (fun M => (M ⊗ₖ F x k) * σ * (M ⊗ₖ F x k)ᴴ) (by simp)]
  | @comp a b a' b' a'' b'' Λ₁ Λ₂ h₁ h₂ ih1 ih2 =>
    intro j1 e1 j2 e2 j3 e3 j4 e4
    haveI := (locc_fin h₁).2.2.1
    haveI := (locc_fin h₁).2.2.2
    letI := Fintype.ofFinite a'
    letI := Fintype.ofFinite b'
    letI := Classical.decEq a'
    letI := Classical.decEq b'
    exact lqcc_comp ih1 ih2

/-! ### LQCC ⟹ LOCC, carrying the history in classical registers -/

lemma reg_mul {x x' σ ρ' : Type} [Fintype x] [DecidableEq x] [Fintype σ] [DecidableEq σ]
    [Fintype x'] [DecidableEq x'] [DecidableEq ρ']
    (M : Matrix x' x ℂ) (r : ρ') (s h : σ) :
    (M ⊗ₖ Matrix.single r s (1:ℂ)) * emb (fun u : x => (u, h)) =
      if s = h then emb (fun u : x' => (u, r)) * M else 0 := by
  ext ⟨p, q⟩ u
  by_cases hs : s = h
  · subst hs
    by_cases hq : r = q <;>
      simp [Matrix.mul_apply, emb, Matrix.single_apply, Fintype.sum_prod_type, ite_and, hq]
  · simp [Matrix.mul_apply, emb, Matrix.single_apply, Fintype.sum_prod_type, ite_and, hs]

lemma reg_complete {x σ ρ' : Type} [Fintype x] [DecidableEq x] [Fintype σ] [DecidableEq σ]
    [Fintype ρ'] [DecidableEq ρ'] (r : ρ') :
    ∑ s : σ, ((1 : Matrix x x ℂ) ⊗ₖ Matrix.single r s (1:ℂ))ᴴ *
      ((1 : Matrix x x ℂ) ⊗ₖ Matrix.single r s (1:ℂ)) = 1 := by
  simp_rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_single]
  ext ⟨p, q⟩ ⟨p', q'⟩
  simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.one_apply, ite_and]
  split_ifs <;> simp_all

lemma meas_complete {x x' σ ρ' I : Type} [Fintype x] [DecidableEq x] [Fintype σ] [DecidableEq σ]
    [Fintype x'] [Fintype ρ'] [DecidableEq ρ'] [Fintype I]
    (V : σ → I → Matrix x' x ℂ) (hV : ∀ s, ∑ i, (V s i)ᴴ * V s i = 1) (r : σ → I → ρ') :
    ∑ p : σ × I, (V p.1 p.2 ⊗ₖ Matrix.single (r p.1 p.2) p.1 (1:ℂ))ᴴ *
      (V p.1 p.2 ⊗ₖ Matrix.single (r p.1 p.2) p.1 (1:ℂ)) = 1 := by
  simp_rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_single]
  rw [Fintype.sum_prod_type]
  have : ∀ s, ∑ i, ((V s i)ᴴ * V s i) ⊗ₖ (Matrix.single s (r s i) (star (1:ℂ)) *
      Matrix.single (r s i) s (1:ℂ)) = (1 : Matrix x x ℂ) ⊗ₖ Matrix.single s s (1:ℂ) := by
    intro s
    rw [← hV s]
    ext p q
    simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
  simp_rw [this]
  ext ⟨p, q⟩ ⟨p', q'⟩
  simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.one_apply, ite_and]
  split_ifs <;> simp_all

/-- the operator `K` followed by writing the history `h` to both registers -/
noncomputable def lift {x y ι m : Type} [Fintype x] [Fintype y] [DecidableEq x] [DecidableEq y]
    [DecidableEq ι] (h : ι) (K : Matrix (x × y) m ℂ) : Matrix ((x × ι) × (y × ι)) m ℂ :=
  (emb (fun u : x => (u, h)) ⊗ₖ emb (fun u : y => (u, h))) * K

lemma kraus_comp {m n k I J : Type} [Fintype n] [Fintype m] [Fintype I] [Fintype J]
    (A : I → Matrix k n ℂ) (B : J → Matrix n m ℂ) (σ : Matrix m m ℂ) :
    ∑ i, A i * (∑ j, B j * σ * (B j)ᴴ) * (A i)ᴴ =
      ∑ j, ∑ i, (A i * B j) * σ * (A i * B j)ᴴ := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

def regChan (x : Type) {σ ρ' : Type} [Fintype x] [DecidableEq x] [Fintype σ] [DecidableEq σ]
    [Fintype ρ'] [DecidableEq ρ'] (r : ρ') : QChannel (x × σ) (x × ρ') where
  ι := σ
  K := fun s => (1 : Matrix x x ℂ) ⊗ₖ Matrix.single r s (1:ℂ)
  complete := reg_complete r

lemma stepA {x y x' σ I m : Type} [Fintype x] [DecidableEq x] [Fintype y] [DecidableEq y]
    [Fintype x'] [DecidableEq x'] [Fintype σ] [DecidableEq σ] [Fintype I] [DecidableEq I]
    [Fintype m] (V : σ → I → Matrix x' x ℂ) (hV : ∀ s, ∑ i, (V s i)ᴴ * V s i = 1) :
    ∃ S : Matrix ((x × σ) × (y × σ)) ((x × σ) × (y × σ)) ℂ →
        Matrix ((x' × (σ × I)) × (y × (σ × I))) ((x' × (σ × I)) × (y × (σ × I))) ℂ, IsLOCC S ∧
      ∀ (K : σ → Matrix (x × y) m ℂ) (ρ : Matrix m m ℂ),
        S (∑ h, lift h (K h) * ρ * (lift h (K h))ᴴ) =
          ∑ p : σ × I, lift p ((V p.1 p.2 ⊗ₖ (1 : Matrix y y ℂ)) * K p.1) * ρ *
            (lift p ((V p.1 p.2 ⊗ₖ (1 : Matrix y y ℂ)) * K p.1))ᴴ := by
  refine ⟨fun ρ => ∑ p : σ × I, ∑ _k : Unit, ∑ s : σ,
      ((V p.1 p.2 ⊗ₖ Matrix.single p p.1 (1:ℂ)) ⊗ₖ ((1 : Matrix y y ℂ) ⊗ₖ Matrix.single p s (1:ℂ)))
        * ρ * ((V p.1 p.2 ⊗ₖ Matrix.single p p.1 (1:ℂ)) ⊗ₖ
          ((1 : Matrix y y ℂ) ⊗ₖ Matrix.single p s (1:ℂ)))ᴴ,
    .oneWayAB ⟨σ × I, inferInstance, Unit, inferInstance,
      fun p _ => V p.1 p.2 ⊗ₖ Matrix.single p p.1 (1:ℂ), fun p => regChan y p, ?_, fun _ => rfl⟩, ?_⟩
  · simpa using meas_complete V hV (fun s i => (s, i))
  · intro K ρ
    simp only [Finset.univ_unique, Finset.sum_singleton]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [kraus_comp, Finset.sum_eq_single p.1]
    · rw [Finset.sum_eq_single p.1]
      · have : (V p.1 p.2 ⊗ₖ Matrix.single p p.1 (1:ℂ)) ⊗ₖ ((1 : Matrix y y ℂ) ⊗ₖ
            Matrix.single p p.1 (1:ℂ)) * lift p.1 (K p.1) =
            lift p ((V p.1 p.2 ⊗ₖ (1 : Matrix y y ℂ)) * K p.1) := by
          rw [lift, lift, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, reg_mul, reg_mul,
            if_pos rfl, if_pos rfl, Matrix.mul_kronecker_mul, Matrix.mul_assoc]
        rw [this]
      · intro s _ hs
        rw [lift, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, reg_mul, reg_mul,
          if_neg hs]
        simp
      · simp
    · intro h _ hh
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [lift, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, reg_mul, reg_mul,
        if_neg (Ne.symm hh)]
      simp
    · simp

lemma stepB {x y y' σ I m : Type} [Fintype x] [DecidableEq x] [Fintype y] [DecidableEq y]
    [Fintype y'] [DecidableEq y'] [Fintype σ] [DecidableEq σ] [Fintype I] [DecidableEq I]
    [Fintype m] (V : σ → I → Matrix y' y ℂ) (hV : ∀ s, ∑ i, (V s i)ᴴ * V s i = 1) :
    ∃ S : Matrix ((x × σ) × (y × σ)) ((x × σ) × (y × σ)) ℂ →
        Matrix ((x × (σ × I)) × (y' × (σ × I))) ((x × (σ × I)) × (y' × (σ × I))) ℂ, IsLOCC S ∧
      ∀ (K : σ → Matrix (x × y) m ℂ) (ρ : Matrix m m ℂ),
        S (∑ h, lift h (K h) * ρ * (lift h (K h))ᴴ) =
          ∑ p : σ × I, lift p (((1 : Matrix x x ℂ) ⊗ₖ V p.1 p.2) * K p.1) * ρ *
            (lift p (((1 : Matrix x x ℂ) ⊗ₖ V p.1 p.2) * K p.1))ᴴ := by
  refine ⟨fun ρ => ∑ p : σ × I, ∑ _k : Unit, ∑ s : σ,
      (((1 : Matrix x x ℂ) ⊗ₖ Matrix.single p s (1:ℂ)) ⊗ₖ (V p.1 p.2 ⊗ₖ Matrix.single p p.1 (1:ℂ)))
        * ρ * (((1 : Matrix x x ℂ) ⊗ₖ Matrix.single p s (1:ℂ)) ⊗ₖ
          (V p.1 p.2 ⊗ₖ Matrix.single p p.1 (1:ℂ)))ᴴ,
    .oneWayBA ⟨σ × I, inferInstance, Unit, inferInstance,
      fun p _ => V p.1 p.2 ⊗ₖ Matrix.single p p.1 (1:ℂ), fun p => regChan x p, ?_, fun _ => rfl⟩, ?_⟩
  · simpa using meas_complete V hV (fun s i => (s, i))
  · intro K ρ
    simp only [Finset.univ_unique, Finset.sum_singleton]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [kraus_comp, Finset.sum_eq_single p.1]
    · rw [Finset.sum_eq_single p.1]
      · have : ((1 : Matrix x x ℂ) ⊗ₖ Matrix.single p p.1 (1:ℂ)) ⊗ₖ (V p.1 p.2 ⊗ₖ
            Matrix.single p p.1 (1:ℂ)) * lift p.1 (K p.1) =
            lift p (((1 : Matrix x x ℂ) ⊗ₖ V p.1 p.2) * K p.1) := by
          rw [lift, lift, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, reg_mul, reg_mul,
            if_pos rfl, if_pos rfl, Matrix.mul_kronecker_mul, Matrix.mul_assoc]
        rw [this]
      · intro s _ hs
        rw [lift, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, reg_mul, reg_mul,
          if_neg hs]
        simp
      · simp
    · intro h _ hh
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [lift, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, reg_mul, reg_mul,
        if_neg (Ne.symm hh)]
      simp
    · simp

lemma fam_locc {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {n : ℕ} {x y ι : Type} [Fintype x] [DecidableEq x] [Fintype y] [DecidableEq y]
    {K : ι → Matrix (x × y) (a × b) ℂ} (hK : LQCCFamily a b n x y ι K) :
    ∀ [Fintype ι] [DecidableEq ι],
    ∃ T : Matrix (a × b) (a × b) ℂ → Matrix ((x × ι) × (y × ι)) ((x × ι) × (y × ι)) ℂ,
      IsLOCC T ∧ ∀ ρ, T ρ = ∑ h, lift h (K h) * ρ * (lift h (K h))ᴴ := by
  induction hK with
  | start =>
    intro i1 i2
    obtain ⟨T, hT, hTe⟩ := locc_iso (emb (fun u : a => (u, ()))) (emb (fun u : b => (u, ())))
      (emb_iso (fun u v h => (Prod.mk.inj h).1)) (emb_iso (fun u v h => (Prod.mk.inj h).1))
    refine ⟨T, hT, fun ρ => ?_⟩
    rw [hTe]
    simp only [Finset.univ_unique, Finset.sum_singleton, lift, Matrix.mul_one]
  | @round n x y ι x' y' _ _ _ _ _ _ _ _ K hK KA KB V W hV hW ih =>
    intro i1 i2
    haveI := fam_fin hK
    letI := Fintype.ofFinite ι
    letI := Classical.decEq ι
    obtain rfl : i1 = instFintypeProd (ι × Fin KA) (Fin KB) := Subsingleton.elim _ _
    obtain rfl : i2 = instDecidableEqProd := Subsingleton.elim _ _
    obtain ⟨T, hT, hTe⟩ := ih
    obtain ⟨S1, h1, e1⟩ := stepA (y := y) (m := a × b) V hV
    obtain ⟨S2, h2, e2⟩ := stepB (x := x') (m := a × b) (fun s j => W s j) hW
    refine ⟨S2 ∘ (S1 ∘ T), (hT.comp h1).comp h2, fun ρ => ?_⟩
    simp only [Function.comp, hTe]
    rw [e1, e2 (fun p : ι × Fin KA => (V p.1 p.2 ⊗ₖ (1 : Matrix y y ℂ)) * K p.1)]

lemma lqcc_locc {a b a' b' : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b']
    {Λ : Matrix (a × b) (a × b) ℂ → Matrix (a' × b') (a' × b') ℂ} (h : IsLQCC Λ) : IsLOCC Λ := by
  classical
  obtain ⟨n, ι, _, K, -, hK, hΛ⟩ := h
  obtain ⟨T, hT, hTe⟩ := fam_locc hK
  let C : ∀ (x : Type) [Fintype x] [DecidableEq x], QChannel (x × ι) x := fun x _ _ =>
    { ι := ι
      K := fun s => (emb (fun u : x => (u, s)))ᴴ
      complete := by
        ext ⟨p, q⟩ ⟨p', q'⟩
        simp [Matrix.sum_apply, Matrix.mul_apply, emb, Matrix.one_apply, ite_and]
        split_ifs <;> simp_all }
  have hdel : ∀ (x : Type) [Fintype x] [DecidableEq x] (s h : ι),
      (emb (fun u : x => (u, s)))ᴴ * emb (fun u : x => (u, h)) =
        if s = h then (1 : Matrix x x ℂ) else 0 := by
    intro x _ _ s h
    ext p q
    by_cases hs : s = h <;> by_cases hp : p = q <;>
      simp_all [Matrix.mul_apply, emb, Matrix.one_apply, eq_comm]
  have : Λ = prodMap (C a') (C b') ∘ T := by
    funext σ
    simp only [Function.comp, prodMap, hTe, hΛ]
    change _ = ∑ k : ι, ∑ l : ι, ((emb (fun u : a' => (u, k)))ᴴ ⊗ₖ (emb (fun u : b' => (u, l)))ᴴ) * _ *
      ((emb (fun u : a' => (u, k)))ᴴ ⊗ₖ (emb (fun u : b' => (u, l)))ᴴ)ᴴ
    have key : ∀ k l h : ι, ((emb (fun u : a' => (u, k)))ᴴ ⊗ₖ (emb (fun u : b' => (u, l)))ᴴ) *
        lift h (K h) = if k = h ∧ l = h then K h else 0 := by
      intro k l h
      rw [lift, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hdel, hdel]
      by_cases hk : k = h <;> by_cases hl : l = h <;> simp [hk, hl]
    simp_rw [kraus_comp, key]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k, Finset.sum_eq_single k]
    · simp
    · intro l _ hl; simp [hl]
    · simp
    · intro h _ hh
      refine Finset.sum_eq_zero fun l _ => ?_
      simp [Ne.symm hh]
    · simp
  rw [this]
  exact hT.comp (prodMap_locc _ _)

end KE

namespace KE
open WildeQIT WildeQIT.EntManip

lemma tpow_dens {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : Matrix (a × b) (a × b) ℂ} (hρ : IsDensityOperator ρ) (N : ℕ) :
    IsDensityOperator (DHRUniq.tensorPowMat ρ N) := by
  constructor
  · obtain ⟨B, hB⟩ : ∃ B : Matrix (a × b) (a × b) ℂ, ρ = Bᴴ * B := by
      refine ⟨CFC.sqrt ρ, ?_⟩
      have h1 : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).1
      rw [h1, CFC.sqrt_mul_sqrt_self ρ hρ.1.nonneg]
    let P : Matrix (Fin N → a × b) ((Fin N → a) × (Fin N → b)) ℂ :=
      Matrix.of fun k z => ∏ i, B (k i) (z.1 i, z.2 i)
    have : DHRUniq.tensorPowMat ρ N = Pᴴ * P := by
      ext z w
      simp only [DHRUniq.tensorPowMat, Matrix.of_apply, Matrix.mul_apply, P,
        Matrix.conjTranspose_apply, star_prod, ← Finset.prod_mul_distrib]
      rw [hB]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    rw [this]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  · have h1 : ∑ z : a × b, ρ z z = 1 := hρ.2
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, DHRUniq.tensorPowMat, Matrix.of_apply]
    rw [← (Equiv.arrowProdEquivProdArrow (Fin N) (fun _ => a) (fun _ => b)).sum_comp]
    simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_mk, Prod.mk.eta]
    have := Finset.prod_univ_sum (fun _ : Fin N => (Finset.univ : Finset (a × b)))
      (fun _ z => ρ z z)
    rw [Fintype.piFinset_univ] at this
    rw [← this, h1]; simp

lemma pure_dens {ι : Type} [Fintype ι] {ψ : ι → ℂ} (h : DHRUniq.IsUnitVec ψ) :
    IsDensityOperator (ObliviousRSP.pureState ψ) := by
  refine ⟨Matrix.posSemidef_vecMulVec_self_star ψ, ?_⟩
  unfold ObliviousRSP.pureState
  rw [Matrix.trace_vecMulVec, dotProduct]
  have : ((∑ z, ‖ψ z‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [h]; simp
  rw [← this]
  push_cast
  refine Finset.sum_congr rfl fun z _ => ?_
  simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]

end KE

namespace KE
open WildeQIT WildeQIT.EntManip DHRUniq
open ObliviousRSP (pureState)

/-! ### von Neumann entropy of a diagonalized matrix -/

lemma cfc_poly {n : Type} [Fintype n] [DecidableEq n] (f : ℝ → ℝ) (A : Matrix n n ℂ)
    (hA : A.IsHermitian) (P : Polynomial ℝ) (hP : ∀ x ∈ spectrum ℝ A, P.eval x = f x) :
    cfc f A = Polynomial.aeval A P := by
  rw [← cfc_polynomial P A hA]
  exact cfc_congr fun x hx => (hP x hx).symm

lemma exists_poly (f : ℝ → ℝ) (S : Set ℝ) (hS : S.Finite) :
    ∃ P : Polynomial ℝ, ∀ x ∈ S, P.eval x = f x := by
  classical
  refine ⟨Lagrange.interpolate hS.toFinset id f, fun x hx => ?_⟩
  exact Lagrange.eval_interpolate_at_node f (v := id) (fun _ _ _ _ h => h) (hS.mem_toFinset.mpr hx)

lemma aeval_diag {n : Type} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ) (hU : Uᴴ * U = 1)
    (p : n → ℝ) (P : Polynomial ℝ) :
    Polynomial.aeval (U * Matrix.diagonal (fun i => (p i : ℂ)) * Uᴴ) P =
      U * Matrix.diagonal (fun i => ((P.eval (p i) : ℝ) : ℂ)) * Uᴴ := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
    simp
  | monomial k c =>
    have hpow : ∀ k : ℕ, (U * Matrix.diagonal (fun i => (p i : ℂ)) * Uᴴ) ^ k =
        U * Matrix.diagonal (fun i => (p i : ℂ) ^ k) * Uᴴ := by
      intro k
      induction k with
      | zero => simp [hU']
      | succ k ih =>
        rw [pow_succ, ih]
        have : U * Matrix.diagonal (fun i => (p i : ℂ) ^ k) * Uᴴ *
            (U * Matrix.diagonal (fun i => (p i : ℂ)) * Uᴴ) =
            U * (Matrix.diagonal (fun i => (p i : ℂ) ^ k) * (Uᴴ * U) *
              Matrix.diagonal (fun i => (p i : ℂ))) * Uᴴ := by
          simp only [Matrix.mul_assoc]
        rw [this, hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        simp only [pow_succ]
    rw [Polynomial.aeval_monomial, hpow, ← Algebra.smul_def]
    have : (fun i => ((((Polynomial.monomial k) c).eval (p i) : ℝ) : ℂ)) =
        c • (fun i => (p i : ℂ) ^ k) := by
      funext i; simp
    rw [this, Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]

lemma vN_diag {n : Type} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ) (hU : Uᴴ * U = 1)
    (p : n → ℝ) :
    QMemory.vonNeumann (U * Matrix.diagonal (fun i => (p i : ℂ)) * Uᴴ) =
      -∑ i, p i * Real.logb 2 (p i) := by
  set A := U * Matrix.diagonal (fun i => (p i : ℂ)) * Uᴴ with hA
  have hH : A.IsHermitian := by
    rw [Matrix.IsHermitian, hA]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 3
    funext i; simp
  obtain ⟨P, hP⟩ := exists_poly (Real.logb 2) (spectrum ℝ A ∪ Set.range p)
    ((Matrix.finite_real_spectrum (A := A)).union (Set.finite_range p))
  unfold QMemory.vonNeumann
  rw [cfc_poly _ A hH P (fun x hx => hP x (Or.inl hx)), hA, aeval_diag U hU p P]
  have : U * Matrix.diagonal (fun i => (p i : ℂ)) * Uᴴ *
      (U * Matrix.diagonal (fun i => ((P.eval (p i) : ℝ) : ℂ)) * Uᴴ) =
      U * (Matrix.diagonal (fun i => (p i : ℂ)) * (Uᴴ * U) *
        Matrix.diagonal (fun i => ((P.eval (p i) : ℝ) : ℂ))) * Uᴴ := by
    simp only [Matrix.mul_assoc]
  rw [this, hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.trace_diagonal]
  simp_rw [fun i => hP (p i) (Or.inr ⟨i, rfl⟩), ← Complex.ofReal_mul]
  rw [← Complex.ofReal_sum, Complex.ofReal_re]

/-- Diagonalization of a density operator. -/
lemma dens_diag {n : Type} [Fintype n] [DecidableEq n] {ρ : Matrix n n ℂ}
    (h : IsDensityOperator ρ) : ∃ (U : Matrix n n ℂ) (p : n → ℝ), Uᴴ * U = 1 ∧ (∀ i, 0 ≤ p i) ∧
      ∑ i, p i = 1 ∧ ρ = U * Matrix.diagonal (fun i => (p i : ℂ)) * Uᴴ := by
  have hU : ((h.1.1.eigenvectorUnitary : Matrix n n ℂ))ᴴ * (h.1.1.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self h.1.1.eigenvectorUnitary
  have hs : ρ = (h.1.1.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i => (h.1.1.eigenvalues i : ℂ)) *
        (h.1.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
    have := h.1.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  refine ⟨_, h.1.1.eigenvalues, hU, h.1.eigenvalues_nonneg, ?_, hs⟩
  have h1 := h.1.1.trace_eq_sum_eigenvalues.symm.trans h.2
  have h3 : ((∑ i, h.1.1.eigenvalues i : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
    push_cast; simpa using h1
  exact_mod_cast h3

lemma vN_nonneg {n : Type} [Fintype n] [DecidableEq n] {ρ : Matrix n n ℂ}
    (h : IsDensityOperator ρ) : 0 ≤ QMemory.vonNeumann ρ := by
  obtain ⟨U, p, hU, hp, hs, rfl⟩ := dens_diag h
  rw [vN_diag U hU, neg_nonneg]
  refine Finset.sum_nonpos fun i _ => ?_
  have : p i ≤ 1 := by rw [← hs]; exact Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
  exact mul_nonpos_of_nonneg_of_nonpos (hp i) (Real.logb_nonpos (by norm_num) (hp i) this)

lemma vN_kron {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {ρ : Matrix m m ℂ} {σ : Matrix n n ℂ} (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) :
    QMemory.vonNeumann (ρ ⊗ₖ σ) = QMemory.vonNeumann ρ + QMemory.vonNeumann σ := by
  obtain ⟨U, p, hU, hp, hps, rfl⟩ := dens_diag hρ
  obtain ⟨V, q, hV, hq, hqs, rfl⟩ := dens_diag hσ
  have h1 : (U * Matrix.diagonal (fun i => (p i : ℂ)) * Uᴴ) ⊗ₖ
      (V * Matrix.diagonal (fun i => (q i : ℂ)) * Vᴴ) =
      (U ⊗ₖ V) * Matrix.diagonal (fun z : m × n => ((p z.1 * q z.2 : ℝ) : ℂ)) * (U ⊗ₖ V)ᴴ := by
    rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul, Matrix.diagonal_kronecker_diagonal,
      Matrix.conjTranspose_kronecker]
    simp
  rw [h1, vN_diag (U ⊗ₖ V) (kron_iso U V hU hV), vN_diag U hU, vN_diag V hV]
  have h2 : ∀ x : m × n, (p x.1 * q x.2) * Real.logb 2 (p x.1 * q x.2) =
      (p x.1 * Real.logb 2 (p x.1)) * q x.2 + p x.1 * (q x.2 * Real.logb 2 (q x.2)) := by
    intro x
    by_cases ha : p x.1 = 0
    · simp [ha]
    by_cases hb : q x.2 = 0
    · simp [hb]
    rw [Real.logb_mul ha hb]; ring
  simp_rw [h2]
  rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hqs]
  rw [hps]
  ring

/-! ### the two reductions of a pure state have the same entropy -/

lemma intertwine {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) (P : Polynomial ℝ) :
    Mᴴ * Polynomial.aeval (M * Mᴴ) P = Polynomial.aeval (Mᴴ * M) P * Mᴴ := by
  have hp : ∀ k : ℕ, Mᴴ * (M * Mᴴ) ^ k = (Mᴴ * M) ^ k * Mᴴ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mul_assoc, ih, pow_succ]; simp only [Matrix.mul_assoc]
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, hp]

lemma aeval_transpose {n : Type} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) (P : Polynomial ℝ) :
    Polynomial.aeval Xᵀ P = (Polynomial.aeval X P)ᵀ := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.transpose_smul, Matrix.transpose_pow]

lemma vN_sym {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) : QMemory.vonNeumann (Mᵀ * Mᵀᴴ) = QMemory.vonNeumann (M * Mᴴ) := by
  obtain ⟨P, hP⟩ := exists_poly (Real.logb 2) (spectrum ℝ (Mᵀ * Mᵀᴴ) ∪ spectrum ℝ (M * Mᴴ))
    ((Matrix.finite_real_spectrum (A := Mᵀ * Mᵀᴴ)).union
      (Matrix.finite_real_spectrum (A := M * Mᴴ)))
  unfold QMemory.vonNeumann
  rw [cfc_poly _ _ (Matrix.isHermitian_mul_conjTranspose_self _) P (fun x hx => hP x (Or.inl hx)),
    cfc_poly _ _ (Matrix.isHermitian_mul_conjTranspose_self _) P (fun x hx => hP x (Or.inr hx))]
  have h1 : Mᵀ * Mᵀᴴ = (Mᴴ * M)ᵀ := by
    rw [Matrix.transpose_mul]; rfl
  rw [h1, aeval_transpose, ← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.mul_assoc,
    intertwine, Matrix.trace_mul_comm M, Matrix.mul_assoc]

lemma pt_right {a b : Type} [Fintype a] [Fintype b] (ψ : a × b → ℂ) :
    partialTraceRight (pureState ψ) =
      (Matrix.of fun x y => ψ (x, y)) * (Matrix.of fun x y => ψ (x, y))ᴴ := by
  ext i j
  simp [partialTraceRight, pureState, Matrix.vecMulVec_apply, Matrix.mul_apply]

lemma pt_left {a b : Type} [Fintype a] [Fintype b] (ψ : a × b → ℂ) :
    partialTraceLeft (pureState ψ) =
      (Matrix.of fun x y => ψ (x, y))ᵀ * (Matrix.of fun x y => ψ (x, y))ᵀᴴ := by
  ext i j
  simp [partialTraceLeft, pureState, Matrix.vecMulVec_apply, Matrix.mul_apply]

lemma evN_eq {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψ : a × b → ℂ) : EvN (pureState ψ) = entEntropy ψ := by
  change QMemory.vonNeumann _ = QMemory.vonNeumann _
  rw [pt_left, pt_right, vN_sym]

lemma unit_iff {ι : Type} [Fintype ι] (ψ : ι → ℂ) :
    IsUnitVec ψ ↔ (pureState ψ).trace = 1 := by
  have : (pureState ψ).trace = ((∑ z, ‖ψ z‖ ^ 2 : ℝ) : ℂ) := by
    unfold ObliviousRSP.pureState
    rw [Matrix.trace_vecMulVec, dotProduct]
    push_cast
    refine Finset.sum_congr rfl fun z _ => ?_
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [this, IsUnitVec]
  exact_mod_cast Iff.rfl

lemma ptl_dens {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ψ : a × b → ℂ} (h : IsUnitVec ψ) : IsDensityOperator (partialTraceLeft (pureState ψ)) := by
  constructor
  · rw [pt_left]; exact Matrix.posSemidef_self_mul_conjTranspose _
  · rw [← (unit_iff ψ).1 h]
    simp only [Matrix.trace, partialTraceLeft, Matrix.diag_apply, Matrix.of_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]

lemma conj_pure {m n : Type} [Fintype n] (M : Matrix m n ℂ) (w : n → ℂ) :
    M * pureState w * Mᴴ = pureState (M *ᵥ w) := by
  unfold ObliviousRSP.pureState
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

lemma nonempty_of_unit {a b : Type} [Fintype a] [Fintype b] {ψ : a × b → ℂ}
    (h : IsUnitVec ψ) : Nonempty (a × b) := by
  by_contra h0
  rw [not_nonempty_iff] at h0
  simp [IsUnitVec] at h

lemma P2_of {E : BipartiteFunctional} (h : PureAxiomE2 E) : P2 E := by
  intro a b a' b' _ _ _ _ _ _ _ _ Λ ψ φ hΛ h1 h2 h3
  exact h Λ ψ φ (lqcc_locc hΛ) h1 h2 h3

lemma E_inv {E : BipartiteFunctional} (hE2 : PureAxiomE2 E) {a b a' b' : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype a'] [Fintype b'] [DecidableEq a'] [DecidableEq b']
    (A : Matrix a' a ℂ) (B : Matrix b' b ℂ)
    (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) {ψ : a × b → ℂ} (hψ : IsUnitVec ψ) :
    IsUnitVec ((A ⊗ₖ B) *ᵥ ψ) ∧ E (pureState ((A ⊗ₖ B) *ᵥ ψ)) = E (pureState ψ) := by
  obtain ⟨a0, b0⟩ := nonempty_of_unit hψ
  haveI : Nonempty a := ⟨a0⟩
  haveI : Nonempty b := ⟨b0⟩
  obtain ⟨T, hT, hTe⟩ := locc_iso A B hA hB
  obtain ⟨R, hR, hRe⟩ := locc_rev A B hA hB
  have hd : IsUnitVec ((A ⊗ₖ B) *ᵥ ψ) := by
    rw [unit_iff, ← conj_pure, ← hTe]
    exact (locc_dens hT _ (pure_dens hψ)).2
  refine ⟨hd, le_antisymm ?_ ?_⟩
  · exact hE2 T ψ _ hT hψ hd (by rw [hTe, conj_pure])
  · exact hE2 R _ ψ hR hd hψ (by rw [← conj_pure, hRe])

lemma emb_vec {a b a' b' : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [DecidableEq a'] [DecidableEq b'] {f : a → a'} {g : b → b'} (hf : Function.Injective f)
    (hg : Function.Injective g) (ψ : a × b → ℂ) (φ : a' × b' → ℂ)
    (h1 : ∀ x y, φ (f x, g y) = ψ (x, y))
    (h2 : ∀ u v, φ (u, v) ≠ 0 → (∃ x, f x = u) ∧ ∃ y, g y = v) :
    (emb f ⊗ₖ emb g) *ᵥ ψ = φ := by
  funext ⟨u, v⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, emb,
    Matrix.of_apply]
  by_cases hφ : φ (u, v) = 0
  · rw [hφ]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    by_cases hx : f x = u
    · by_cases hy : g y = v
      · subst hx hy; rw [← h1, hφ, mul_zero]
      · simp [hy]
    · simp [hx]
  · obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ := h2 u v hφ
    rw [h1, Finset.sum_eq_single x, Finset.sum_eq_single y]
    · simp
    · intro y' _ hy'; simp [hg.ne hy']
    · simp
    · intro x' _ hx'; simp [hf.ne hx']
    · simp

lemma pure_tpow {a b : Type} (ψ : a × b → ℂ) (n : ℕ) :
    pureState (tensorPowVec ψ n) = tensorPowMat (pureState ψ) n := by
  ext z w
  simp [pureState, tensorPowVec, tensorPowMat, Matrix.vecMulVec_apply, Finset.prod_mul_distrib]

lemma tpow_unit {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ψ : a × b → ℂ} (h : IsUnitVec ψ) (n : ℕ) : IsUnitVec (tensorPowVec ψ n) := by
  rw [unit_iff, pure_tpow]; exact (tpow_dens (pure_dens h) n).2

lemma bip_pure {a b a' b' : Type} (φ : a × b → ℂ) (ψ : a' × b' → ℂ) :
    bipTensor (pureState φ) (pureState ψ) =
      pureState (fun z : (a × a') × (b × b') => φ (z.1.1, z.2.1) * ψ (z.1.2, z.2.2)) := by
  ext z w
  simp only [bipTensor, pureState, Matrix.vecMulVec_apply, Matrix.of_apply, Pi.star_apply, star_mul']
  ring

lemma E_pow {E : BipartiteFunctional} (hE2 : PureAxiomE2 E) (hE5 : PureAxiomE5 E) {a b : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {ψ : a × b → ℂ} (hψ : IsUnitVec ψ)
    (n : ℕ) : E (pureState (tensorPowVec ψ (n + 1))) = (n + 1 : ℕ) * E (pureState ψ) := by
  induction n with
  | zero =>
    have hf : Function.Injective (fun (x : a) (_ : Fin (0 + 1)) => x) := fun x y h => congrFun h 0
    have hg : Function.Injective (fun (x : b) (_ : Fin (0 + 1)) => x) := fun x y h => congrFun h 0
    have hc : ∀ {c : Type} (u : Fin (0 + 1) → c), (fun _ => u 0) = u := by
      intro c u; funext i; obtain ⟨i, hi⟩ := i; obtain rfl : i = 0 := by omega
      rfl
    have := emb_vec hf hg ψ (tensorPowVec ψ (0 + 1)) (fun x y => by simp [tensorPowVec])
      (fun u v _ => ⟨⟨u 0, hc u⟩, ⟨v 0, hc v⟩⟩)
    rw [← this, (E_inv hE2 _ _ (emb_iso hf) (emb_iso hg) hψ).2]
    simp
  | succ n ih =>
    obtain ⟨a0, b0⟩ := nonempty_of_unit hψ
    let α := (Fin (n + 1) → a) × a
    let β := (Fin (n + 1) → b) × b
    let ca : Fin (n + 1) → a := fun _ => a0
    let cb : Fin (n + 1) → b := fun _ => b0
    let φ₁ : α × β → ℂ := fun z =>
      if z.1.2 = a0 ∧ z.2.2 = b0 then tensorPowVec ψ (n + 1) (z.1.1, z.2.1) else 0
    let φ₂ : α × β → ℂ := fun z =>
      if z.1.1 = ca ∧ z.2.1 = cb then ψ (z.1.2, z.2.2) else 0
    have hf1 : Function.Injective (fun x : Fin (n + 1) → a => ((x, a0) : α)) :=
      fun x y h => (Prod.mk.inj h).1
    have hg1 : Function.Injective (fun x : Fin (n + 1) → b => ((x, b0) : β)) :=
      fun x y h => (Prod.mk.inj h).1
    have hf2 : Function.Injective (fun x : a => ((ca, x) : α)) := fun x y h => (Prod.mk.inj h).2
    have hg2 : Function.Injective (fun x : b => ((cb, x) : β)) := fun x y h => (Prod.mk.inj h).2
    have e1 := emb_vec hf1 hg1 (tensorPowVec ψ (n + 1)) φ₁ (fun x y => by simp [φ₁]) (by
      rintro ⟨u, s⟩ ⟨v, t⟩ h
      by_cases hh : s = a0 ∧ t = b0
      · obtain ⟨rfl, rfl⟩ := hh; exact ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩
      · exact absurd (if_neg hh) h)
    have e2 := emb_vec hf2 hg2 ψ φ₂ (fun x y => by simp [φ₂]) (by
      rintro ⟨u, s⟩ ⟨v, t⟩ h
      by_cases hh : u = ca ∧ v = cb
      · obtain ⟨rfl, rfl⟩ := hh; exact ⟨⟨s, rfl⟩, ⟨t, rfl⟩⟩
      · exact absurd (if_neg hh) h)
    have i1 := E_inv hE2 _ _ (emb_iso hf1) (emb_iso hg1) (tpow_unit hψ (n + 1))
    have i2 := E_inv hE2 _ _ (emb_iso hf2) (emb_iso hg2) hψ
    rw [e1] at i1
    rw [e2] at i2
    have h5 := hE5 φ₁ φ₂ i1.1 i2.1
    rw [bip_pure, i1.2, i2.2, ih] at h5
    have hsplit : ∀ {c : Type} {x y : Fin (n + 1 + 1) → c}, Fin.init x = Fin.init y →
        x (Fin.last _) = y (Fin.last _) → x = y := by
      intro c x y h h'
      rw [← Fin.snoc_init_self x, ← Fin.snoc_init_self y, h, h']
    have hf3 : Function.Injective (fun x : Fin (n + 1 + 1) → a =>
        (((Fin.init x, a0), (ca, x (Fin.last _))) : α × α)) := by
      intro x y h
      exact hsplit (Prod.mk.inj (Prod.mk.inj h).1).1 (Prod.mk.inj (Prod.mk.inj h).2).2
    have hg3 : Function.Injective (fun x : Fin (n + 1 + 1) → b =>
        (((Fin.init x, b0), (cb, x (Fin.last _))) : β × β)) := by
      intro x y h
      exact hsplit (Prod.mk.inj (Prod.mk.inj h).1).1 (Prod.mk.inj (Prod.mk.inj h).2).2
    have e3 := emb_vec hf3 hg3 (tensorPowVec ψ (n + 1 + 1))
      (fun z : (α × α) × (β × β) => φ₁ (z.1.1, z.2.1) * φ₂ (z.1.2, z.2.2))
      (fun x y => by
        simp only [φ₁, φ₂, and_self, if_true, tensorPowVec, Fin.init]
        rw [Fin.prod_univ_castSucc (n := n + 1)]) (by
      rintro ⟨⟨u, s⟩, ⟨u', s'⟩⟩ ⟨⟨v, t⟩, ⟨v', t'⟩⟩ h
      by_cases hh : s = a0 ∧ t = b0
      · by_cases hh' : u' = ca ∧ v' = cb
        · obtain ⟨rfl, rfl⟩ := hh
          obtain ⟨rfl, rfl⟩ := hh'
          exact ⟨⟨Fin.snoc u s', by simp⟩, ⟨Fin.snoc v t', by simp⟩⟩
        · exact absurd (mul_eq_zero_of_right _ (if_neg hh')) h
      · exact absurd (mul_eq_zero_of_left (if_neg hh) _) h)
    have i3 := E_inv hE2 _ _ (emb_iso hf3) (emb_iso hg3) (tpow_unit hψ (n + 1 + 1))
    rw [e3] at i3
    rw [← i3.2, h5]
    push_cast; ring

lemma P3_of {E : BipartiteFunctional} (hE2 : PureAxiomE2 E) (hE4 : PureAxiomE4 E) : P3 E := by
  intro a b _ _ _ _ ψ φ hψ hφ hlim
  have hne := fun n => nonempty_of_unit (hψ n)
  have c := fun n => Classical.choice (hne n)
  have hf : ∀ n, Function.Injective (fun x : a n => ((x, (c n).2) : a n × b n)) :=
    fun n x y h => (Prod.mk.inj h).1
  have hg : ∀ n, Function.Injective (fun y : b n => (((c n).1, y) : a n × b n)) :=
    fun n x y h => (Prod.mk.inj h).2
  have i1 := fun n => E_inv hE2 _ _ (emb_iso (hf n)) (emb_iso (hg n)) (hψ n)
  have i2 := fun n => E_inv hE2 _ _ (emb_iso (hf n)) (emb_iso (hg n)) (hφ n)
  have := hE4 (fun n => a n × b n) _ _ (fun n => (i1 n).1) (fun n => (i2 n).1) (by
    refine hlim.congr fun n => ?_
    rw [← conj_pure, ← conj_pure, ← Matrix.sub_mul, ← Matrix.mul_sub, traceNorm_iso _
      (kron_iso _ _ (emb_iso (hf n)) (emb_iso (hg n)))])
  refine this.congr fun n => ?_
  rw [(i1 n).2, (i2 n).2, Fintype.card_prod]
  push_cast; rfl

lemma psi_max : IsMaxEntVec (psiPlus 2) := by
  constructor
  · simp [IsUnitVec, psiPlus, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  · refine ⟨1, 1, one_mem _, one_mem _, fun x y => ?_⟩
    fin_cases x <;> fin_cases y <;> simp [psiPlus, Matrix.one_apply, Fin.sum_univ_two]

lemma uniq {E : BipartiteFunctional} (h : PureAxiomsE0toE5 E) ⦃a b : Type⦄ [Fintype a]
    [DecidableEq a] [Fintype b] [DecidableEq b] (ψ : a × b → ℂ) (hψ : IsUnitVec ψ) :
    E (pureState ψ) = EvN (pureState ψ) := by
  obtain ⟨-, h1, h2, -, h4, h5⟩ := h
  rw [evN_eq]
  have U := KEpf.Uniq.solution E
  refine U.2.1.1 (U.1.1 ⟨?_, P2_of h2, P3_of h2 h4, ?_⟩) ψ hψ
  · have := (h1.2 (psiPlus 2) _ psi_max psi_max.1).2
    unfold P1prime
    rw [this]; simp
  · intro a b _ _ _ _ ψ ε hε hψ
    refine ⟨1, one_pos, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [E_pow h2 h5 hψ m, mul_div_assoc, mul_div_cancel₀]
    · constructor <;> linarith
    · positivity

/-! ### `E_vN` satisfies the axioms -/

lemma max_rep {a : Type} [Fintype a] [DecidableEq a] {Ω : a × a → ℂ} (h : IsMaxEntVec Ω) :
    IsMaxEntRep (Fintype.card a) Ω := by
  obtain ⟨a0, -⟩ := nonempty_of_unit h.1
  obtain ⟨hu, U, V, hU, hV, hΩ⟩ := h
  have ort : ∀ W : Matrix a a ℂ, W ∈ Matrix.unitaryGroup a ℂ →
      IsOrthonormalFamily (fun (i : Fin (Fintype.card a)) x => W x ((Fintype.equivFin a).symm i)) := by
    intro W hW i j
    have := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hW) ((Fintype.equivFin a).symm i))
      ((Fintype.equivFin a).symm j)
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at this
    rw [this]
    simp
  refine ⟨Fintype.card_pos_iff.mpr ⟨a0⟩, _, _, fun i => by positivity, ort U hU, ort V hV, ?_⟩
  intro x y
  rw [hΩ, Finset.mul_sum, ← (Fintype.equivFin a).symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_div, Real.sqrt_inv]
  push_cast; ring

lemma overlap {ι : Type} [Fintype ι] {χ ψ : ι → ℂ} (hχ : IsUnitVec χ) (hψ : IsUnitVec ψ) :
    ∑ z, ‖ψ z - (∑ w, star (χ w) * ψ w) * χ z‖ ^ 2 = 1 - ‖∑ w, star (χ w) * ψ w‖ ^ 2 := by
  set c := ∑ w, star (χ w) * ψ w with hc
  have h1 : ∑ z, χ z * star (χ z) = 1 := by
    have := (unit_iff χ).1 hχ
    simpa [Matrix.trace, pureState, Matrix.vecMulVec_apply] using this
  have h2 : ∑ z, ψ z * star (ψ z) = 1 := by
    have := (unit_iff ψ).1 hψ
    simpa [Matrix.trace, pureState, Matrix.vecMulVec_apply] using this
  have h3 : ∑ w, χ w * star (ψ w) = star c := by
    rw [hc, star_sum]; refine Finset.sum_congr rfl fun w _ => by simp
  have e : ∀ x : ℂ, ((‖x‖ ^ 2 : ℝ) : ℂ) = x * star x := by
    intro x; rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; rfl
  have : ((∑ z, ‖ψ z - c * χ z‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_sub, e c]
    simp_rw [e]
    have : ∀ z, (ψ z - c * χ z) * star (ψ z - c * χ z) =
        ψ z * star (ψ z) - star c * (star (χ z) * ψ z) - c * (χ z * star (ψ z)) +
          c * star c * (χ z * star (χ z)) := by
      intro z; rw [star_sub, star_mul']; ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, h1, h2, h3, ← hc]
    push_cast; ring
  exact_mod_cast this

lemma pure_of_overlap {ι : Type} [Fintype ι] {χ ψ : ι → ℂ} (hχ : IsUnitVec χ) (hψ : IsUnitVec ψ)
    (h : ‖∑ w, star (χ w) * ψ w‖ ^ 2 = 1) : pureState ψ = pureState χ := by
  have h0 := overlap hχ hψ
  set c := ∑ w, star (χ w) * ψ w
  rw [h, sub_self, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)] at h0
  have h1 : ∀ z, ψ z = c * χ z := by
    intro z
    have := h0 z (Finset.mem_univ z)
    rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at this
    exact this
  have hcc : c * star c = 1 := by
    have : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; rfl
    rw [this, h]; simp
  ext z w
  simp only [pureState, Matrix.vecMulVec_apply, Pi.star_apply, h1, star_mul']
  linear_combination (χ z * star (χ w)) * hcc

lemma overlap_pure {ι : Type} [Fintype ι] (χ ψ : ι → ℂ) :
    (star χ) ⬝ᵥ (pureState ψ *ᵥ χ) = ((‖∑ w, star (χ w) * ψ w‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  unfold ObliviousRSP.pureState
  rw [Matrix.vecMulVec_mulVec]
  simp only [dotProduct, Pi.star_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, map_sum, map_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [mul_comm]

lemma extremal {ι : Type} [Fintype ι] {ψ φ χ : ι → ℂ} (hψ : IsUnitVec ψ) (hφ : IsUnitVec φ)
    (hχ : IsUnitVec χ) {t : ℝ} (h0 : 0 < t) (h1 : t < 1)
    (h : pureState χ = (t : ℂ) • pureState ψ + ((1 - t : ℝ) : ℂ) • pureState φ) :
    pureState ψ = pureState χ ∧ pureState φ = pureState χ := by
  have e := congrArg (fun M => (star χ) ⬝ᵥ (M *ᵥ χ)) h
  simp only [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
    overlap_pure, smul_eq_mul] at e
  have hself : ∑ w, star (χ w) * χ w = 1 := by
    have := (unit_iff χ).1 hχ
    simpa [Matrix.trace, pureState, Matrix.vecMulVec_apply, mul_comm] using this
  rw [hself] at e
  have e' : ‖(1:ℂ)‖ ^ 2 = t * ‖∑ w, star (χ w) * ψ w‖ ^ 2 +
      (1 - t) * ‖∑ w, star (χ w) * φ w‖ ^ 2 := by exact_mod_cast e
  rw [norm_one, one_pow] at e'
  have b1 : ‖∑ w, star (χ w) * ψ w‖ ^ 2 ≤ 1 := by
    have := overlap hχ hψ
    have h2 : 0 ≤ ∑ z, ‖ψ z - (∑ w, star (χ w) * ψ w) * χ z‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => by positivity
    linarith
  have b2 : ‖∑ w, star (χ w) * φ w‖ ^ 2 ≤ 1 := by
    have := overlap hχ hφ
    have h2 : 0 ≤ ∑ z, ‖φ z - (∑ w, star (χ w) * φ w) * χ z‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => by positivity
    linarith
  refine ⟨pure_of_overlap hχ hψ ?_, pure_of_overlap hχ hφ ?_⟩ <;> nlinarith

lemma evn_axioms : PureAxiomsE0toE5 EvNFunctional := by
  have U := KEpf.Uniq.solution EvNFunctional
  obtain ⟨p0, p1, p2, p3, p4⟩ := U.2.1.2 (fun a b _ _ _ _ ψ _ => evN_eq ψ)
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro a b _ _ _ _ ψ hψ
    exact vN_nonneg (ptl_dens hψ)
  · intro a b _ _ _ _ ψ hψ hsep
    refine p0 ψ hψ ⟨hsep.1, ?_⟩
    obtain ⟨-, r, w, ρA, ρB, h1, h2, h3, h4⟩ := hsep
    refine ⟨Fin r, inferInstance, w, ρA, ρB, h1, h2, h3, ?_⟩
    rw [h4]; exact hasSum_fintype _
  · intro a _ _ Ω ψ hΩ hψ
    refine ⟨?_, p1 _ _ (max_rep hΩ)⟩
    obtain ⟨a0, -⟩ := nonempty_of_unit hψ
    have hs : IsUnitVec (Pi.single a0 (1:ℂ) : a → ℂ) := by
      unfold IsUnitVec
      rw [Finset.sum_eq_single a0]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    obtain ⟨-, Λ, -, hΛ, -, hΛe⟩ := KEpf.L15.solution (Fintype.card a) rfl (pureState ψ) (pure_dens hψ)
      _ _ hs hs Ω (max_rep hΩ)
    exact p2 Λ Ω ψ hΛ hΩ.1 hψ hΛe
  · intro a b a' b' _ _ _ _ _ _ _ _ T ψ φ hT h1 h2 h3
    exact p2 T ψ φ (locc_lqcc hT) h1 h2 h3
  · intro a b _ _ _ _ ψ φ χ t hψ hφ hχ h0 h1 h
    rcases h0.eq_or_lt with rfl | h0'
    · have : pureState χ = pureState φ := by rw [h]; simp
      rw [this]; simp
    rcases h1.eq_or_lt with rfl | h1'
    · have : pureState χ = pureState ψ := by rw [h]; simp
      rw [this]; simp
    · obtain ⟨e1, e2⟩ := extremal hψ hφ hχ h0' h1' h
      rw [e1, e2]; apply le_of_eq; ring
  · intro h _ _ ψ φ hψ hφ hlim
    have h3 := p3 h h ψ φ hψ hφ hlim
    have h4 : Tendsto (fun N => 2 * |(EvNFunctional (pureState (ψ N)) -
        EvNFunctional (pureState (φ N))) / (1 + Real.logb 2 ((Fintype.card (h N) : ℝ) *
          (Fintype.card (h N) : ℝ)))|) atTop (𝓝 0) := by simpa using h3.abs.const_mul 2
    refine squeeze_zero_norm (fun N => ?_) h4
    obtain ⟨a0, -⟩ := nonempty_of_unit (hψ N)
    have hc : (1:ℝ) ≤ Fintype.card (h N) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨a0⟩
    have hL : 0 ≤ Real.logb 2 (Fintype.card (h N)) := Real.logb_nonneg (by norm_num) hc
    rw [Real.logb_mul (by positivity) (by positivity), Real.norm_eq_abs, abs_div, abs_div]
    set L := Real.logb 2 (Fintype.card (h N) : ℝ)
    rw [abs_of_pos (show 0 < 1 + L by positivity), abs_of_pos (show 0 < 1 + (L + L) by positivity),
      ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have := abs_nonneg (EvNFunctional (pureState (ψ N)) - EvNFunctional (pureState (φ N)))
    nlinarith [mul_nonneg this hL]
  · intro a b _ _ _ _ φ ψ hφ hψ
    have : partialTraceLeft (bipTensor (pureState φ) (pureState ψ)) =
        partialTraceLeft (pureState φ) ⊗ₖ partialTraceLeft (pureState ψ) := by
      ext ⟨i, i'⟩ ⟨j, j'⟩
      simp only [partialTraceLeft, bipTensor, Matrix.of_apply, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type, Finset.sum_mul_sum]
    change QMemory.vonNeumann _ = QMemory.vonNeumann _ + QMemory.vonNeumann _
    rw [this, vN_kron (ptl_dens hφ) (ptl_dens hψ)]

end KE

theorem solution :
    PureAxiomsE0toE5 EvNFunctional ∧
      ∀ E : DHRUniq.BipartiteFunctional, PureAxiomsE0toE5 E →
        ∀ ⦃a b : Type⦄ [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (ψ : a × b → ℂ),
          DHRUniq.IsUnitVec ψ → E (ObliviousRSP.pureState ψ) = EvN (ObliviousRSP.pureState ψ) :=
  ⟨KE.evn_axioms, fun _ h => KE.uniq h⟩
