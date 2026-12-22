import Mathlib
import Definitions.Def_DHRUniq_IsUnitVec
import Definitions.Def_DHRUniq_schmidtCoeffs
import Definitions.Def_DHRUniq_Majorizes
import Definitions.Def_WildeQIT_EntManip_IsLOCC
import Definitions.Def_ObliviousRSP_pureState
import Definitions.Def_WildeQIT_IsDensityOperator
import Definitions.Def_WildeQIT_traceNorm
import Definitions.Def_DHRUniq_IsSchmidtDecomp
import Definitions.Def_DHRUniq_IsLQCC
import Definitions.Def_DHRUniq_BipartiteFunctional
import Definitions.Def_DHRUniq_P2
import Definitions.Def_DHRUniq_P2prime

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


open scoped Kronecker Matrix ComplexOrder MatrixOrder
open Filter Topology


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
open WildeQIT WildeQIT.EntManip DHRUniq

lemma pt_eq {a b : Type} [Fintype a] [Fintype b] (ψ : a × b → ℂ) :
    partialTraceRight (ObliviousRSP.pureState ψ) =
      (Matrix.of fun x y => ψ (x, y)) * (Matrix.of fun x y => ψ (x, y))ᴴ := by
  ext i j
  simp [partialTraceRight, ObliviousRSP.pureState, Matrix.vecMulVec_apply, Matrix.mul_apply]

lemma schmidt_facts {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] (ψ : a × b → ℂ)
    (hψ : IsUnitVec ψ) : (∀ x ∈ schmidtCoeffs ψ, 0 < x) ∧ (schmidtCoeffs ψ).sum = 1 := by
  classical
  have hP : (partialTraceRight (ObliviousRSP.pureState ψ)).PosSemidef := by
    rw [pt_eq]; exact Matrix.posSemidef_self_mul_conjTranspose _
  have hr : (partialTraceRight (ObliviousRSP.pureState ψ)).charpoly.roots.map Complex.re =
      Finset.univ.val.map hP.1.eigenvalues := by
    rw [hP.1.roots_charpoly_eq_eigenvalues, Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ => by simp
  have htr : ∑ i, hP.1.eigenvalues i = 1 := by
    have h1 := hP.1.trace_eq_sum_eigenvalues
    have h2 : (partialTraceRight (ObliviousRSP.pureState ψ)).trace = 1 := by
      have : ((∑ z, ‖ψ z‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [hψ]; simp
      rw [← this, Fintype.sum_prod_type]
      push_cast
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      simp [ObliviousRSP.pureState, Matrix.vecMulVec_apply, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    rw [h2] at h1
    have h3 : ((∑ i, hP.1.eigenvalues i : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      push_cast; simpa using h1.symm
    exact_mod_cast h3
  constructor
  · intro x hx
    unfold schmidtCoeffs at hx
    rw [Multiset.mem_sort, Multiset.mem_filter, hr, Multiset.mem_map] at hx
    obtain ⟨⟨i, -, rfl⟩, hne⟩ := hx
    exact lt_of_le_of_ne (hP.eigenvalues_nonneg i) (Ne.symm hne)
  · unfold schmidtCoeffs
    rw [← Multiset.sum_coe, Multiset.sort_eq, hr]
    have h4 := congrArg Multiset.sum (Multiset.filter_add_not (fun x : ℝ => x ≠ 0)
      (Finset.univ.val.map hP.1.eigenvalues))
    rw [Multiset.sum_add] at h4
    have h5 : (Multiset.filter (fun x : ℝ => ¬ x ≠ 0)
        (Finset.univ.val.map hP.1.eigenvalues)).sum = 0 := by
      refine Multiset.sum_eq_zero fun x hx => ?_
      simpa using (Multiset.mem_filter.mp hx).2
    rw [h5, add_zero] at h4
    rw [← htr]
    convert h4
    rfl

lemma maj_len {q p : List ℝ} (hq : ∀ x ∈ q, 0 < x) (hqs : q.sum = 1) (hps : p.sum = 1)
    (h : Majorizes q p) : q.length ≤ p.length := by
  by_contra hlt
  push Not at hlt
  have h1 := h p.length (by simp [hlt.le])
  rw [List.take_length, hps] at h1
  have h2 : (q.take p.length).sum + (q.drop p.length).sum = 1 := by
    rw [← List.sum_append, List.take_append_drop, hqs]
  have h3 : 0 < (q.drop p.length).sum := by
    refine List.sum_pos _ (fun x hx => hq x (List.mem_of_mem_drop hx)) ?_
    intro h0
    have := congrArg List.length h0
    simp at this; omega
  linarith

lemma maj_trans {r q p : List ℝ} (hr : ∀ x ∈ r, 0 < x) (hrs : r.sum = 1) (hqs : q.sum = 1)
    (h1 : Majorizes r q) (h2 : Majorizes q p) : Majorizes r p := by
  intro k hk
  have := maj_len hr hrs hqs h1
  exact (h2 k (by omega)).trans (h1 k (by omega))

end KE

open KE DHRUniq in
theorem solution {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψ φ : a × b → ℂ) (hψ : DHRUniq.IsUnitVec ψ) (hφ : DHRUniq.IsUnitVec φ) :
    (∃ T : Matrix (a × b) (a × b) ℂ → Matrix (a × b) (a × b) ℂ,
        WildeQIT.EntManip.IsLOCC T ∧ T (ObliviousRSP.pureState ψ) = ObliviousRSP.pureState φ) ↔
      DHRUniq.Majorizes (DHRUniq.schmidtCoeffs φ) (DHRUniq.schmidtCoeffs ψ) := by
  classical
  have hsc : ∀ {a' b' : Type} [Fintype a'] [DecidableEq a'] [Fintype b'] {χ χ' : a' × b' → ℂ},
      ObliviousRSP.pureState χ = ObliviousRSP.pureState χ' → schmidtCoeffs χ = schmidtCoeffs χ' := by
    intro a' b' _ _ _ χ χ' h
    unfold schmidtCoeffs; rw [h]
  constructor
  · rintro ⟨T, hT, hTe⟩
    let E : BipartiteFunctional := fun ⦃a' b' : Type⦄ _ _ _ _ ρ =>
      if ∃ χ : a' × b' → ℂ, IsUnitVec χ ∧ ρ = ObliviousRSP.pureState χ ∧
        Majorizes (schmidtCoeffs χ) (schmidtCoeffs ψ) then 0 else 1
    have hE0 : ∀ {a' b' : Type} [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b']
        (χ : a' × b' → ℂ), IsUnitVec χ → Majorizes (schmidtCoeffs χ) (schmidtCoeffs ψ) →
        E (ObliviousRSP.pureState χ) = 0 := by
      intro a' b' _ _ _ _ χ h1 h2
      exact if_pos ⟨χ, h1, rfl, h2⟩
    have hE1 : ∀ {a' b' : Type} [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b']
        (χ : a' × b' → ℂ), ¬ Majorizes (schmidtCoeffs χ) (schmidtCoeffs ψ) →
        E (ObliviousRSP.pureState χ) = 1 := by
      intro a' b' _ _ _ _ χ h2
      refine if_neg ?_
      rintro ⟨χ', -, h3, h4⟩
      exact h2 (by rw [hsc h3]; exact h4)
    have hP2 : P2 E := by
      rw [KEpf.P2iff.solution]
      constructor
      · intro a1 b1 a2 b2 _ _ _ _ _ _ _ _ χ χ' h1 h2 h3
        by_cases h : Majorizes (schmidtCoeffs χ) (schmidtCoeffs ψ)
        · rw [hE0 χ h1 h, hE0 χ' h2 (h3 ▸ h)]
        · rw [hE1 χ h, hE1 χ' (h3 ▸ h)]
      · intro a1 b1 a2 b2 _ _ _ _ _ _ _ _ χ χ' h1 h2 h3
        by_cases h : Majorizes (schmidtCoeffs χ') (schmidtCoeffs ψ)
        · rw [hE0 χ' h2 h, hE0 χ h1 (maj_trans (schmidt_facts χ h1).1 (schmidt_facts χ h1).2
            (schmidt_facts χ' h2).2 h3 h)]
        · rw [hE1 χ' h]
          by_cases h' : Majorizes (schmidtCoeffs χ) (schmidtCoeffs ψ)
          · rw [hE0 χ h1 h']; norm_num
          · rw [hE1 χ h']
    have := hP2 T ψ φ (locc_lqcc hT) hψ hφ hTe
    rw [hE0 ψ hψ (fun k _ => le_refl _)] at this
    by_contra h
    rw [hE1 φ h] at this
    norm_num at this
  · intro hmaj
    let E : BipartiteFunctional := fun ⦃a' b' : Type⦄ _ _ _ _ ρ =>
      if ∃ T : Matrix (a × b) (a × b) ℂ → Matrix (a' × b') (a' × b') ℂ,
        IsLQCC T ∧ T (ObliviousRSP.pureState ψ) = ρ then 0 else 1
    have hP2 : P2 E := by
      intro a1 b1 a2 b2 _ _ _ _ _ _ _ _ Λ χ χ' hΛ h1 h2 h3
      by_cases h : ∃ T : Matrix (a × b) (a × b) ℂ → Matrix (a1 × b1) (a1 × b1) ℂ,
        IsLQCC T ∧ T (ObliviousRSP.pureState ψ) = ObliviousRSP.pureState χ
      · have h' : ∃ T : Matrix (a × b) (a × b) ℂ → Matrix (a2 × b2) (a2 × b2) ℂ,
            IsLQCC T ∧ T (ObliviousRSP.pureState ψ) = ObliviousRSP.pureState χ' := by
          obtain ⟨T, hT, hTe⟩ := h
          exact ⟨Λ ∘ T, lqcc_comp hT hΛ, by simp only [Function.comp, hTe, h3]⟩
        change ite _ _ _ ≤ ite _ _ _
        rw [if_pos h, if_pos h']
      · change ite _ _ _ ≤ ite _ _ _
        rw [if_neg h]
        split_ifs <;> norm_num
    have := ((KEpf.P2iff.solution E).1 hP2).2 φ ψ hφ hψ hmaj
    have hid : IsLQCC (id : Matrix (a × b) (a × b) ℂ → Matrix (a × b) (a × b) ℂ) := by
      obtain ⟨T, hT, hTe⟩ := locc_iso (1 : Matrix a a ℂ) (1 : Matrix b b ℂ) (by simp) (by simp)
      have : T = id := by funext ρ; simp [hTe]
      rw [← this]; exact locc_lqcc hT
    by_contra hno
    have h0 : E (ObliviousRSP.pureState ψ) = 0 := if_pos ⟨id, hid, rfl⟩
    have h1 : E (ObliviousRSP.pureState φ) = 1 := by
      refine if_neg ?_
      rintro ⟨T, hT, hTe⟩
      exact hno ⟨T, lqcc_locc hT, hTe⟩
    rw [h0, h1] at this
    norm_num at this
