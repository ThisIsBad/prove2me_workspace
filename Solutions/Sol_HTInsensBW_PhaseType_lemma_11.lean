import Mathlib
import Definitions.Def_HTInsensBW_PhaseType_Model
import Definitions.Def_HTInsensBW_PhaseType_InnerProduct


namespace HTInsensBW.PhaseType
open Matrix

noncomputable def shiftM (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => if (j : ℕ) = i + 1 then 1 else 0

lemma shiftM_pow (m n : ℕ) (i j : Fin m) :
    (shiftM m ^ n) i j = if (j : ℕ) = i + n then 1 else 0 := by
  induction n generalizing j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, add_zero]
    by_cases h : i = j
    · subst h; simp
    · have : (j:ℕ) ≠ i := fun h' => h (Fin.ext h'.symm)
      simp [h, this]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, shiftM, Matrix.of_apply]
    by_cases h : (i:ℕ) + n < m
    · rw [Finset.sum_eq_single (⟨(i:ℕ) + n, h⟩ : Fin m)]
      · simp only [if_true, one_mul]
        by_cases hj : (j:ℕ) = i + n + 1
        · rw [if_pos hj, if_pos (by omega)]
        · rw [if_neg hj, if_neg (by omega)]
      · intro k _ hk
        have : (k:ℕ) ≠ i + n := fun h' => hk (Fin.ext h')
        simp [this]
      · simp
    · have h1 : (j:ℕ) ≠ i + (n+1) := by omega
      rw [if_neg h1]
      apply Finset.sum_eq_zero
      intro k _
      have : (k:ℕ) ≠ i + n := by omega
      simp [this]

lemma exp_smul_shiftM (m : ℕ) (c : ℝ) (i j : Fin m) :
    (NormedSpace.exp (c • shiftM m)) i j =
      if (i:ℕ) ≤ j then c ^ ((j:ℕ) - i) / ((j:ℕ) - i).factorial else 0 := by
  rw [NormedSpace.exp_eq_tsum_rat]
  beta_reduce
  rw [tsum_eq_sum (s := Finset.range m)]
  · rw [Matrix.sum_apply]
    simp_rw [smul_pow, Matrix.smul_apply, shiftM_pow, Rat.smul_def, smul_eq_mul]
    by_cases hij : (i:ℕ) ≤ j
    · rw [if_pos hij, Finset.sum_eq_single ((j:ℕ) - i)]
      · rw [if_pos (by omega)]; push_cast; field_simp
      · intro n _ hn
        rw [if_neg (by omega)]; simp
      · intro hn; simp at hn; omega
    · rw [if_neg hij]
      apply Finset.sum_eq_zero
      intro n _
      rw [if_neg (by omega)]; simp
  · intro n hn
    simp only [Finset.mem_range, not_lt] at hn
    have : shiftM m ^ n = 0 := by
      ext i j
      rw [shiftM_pow]; simp only [Matrix.zero_apply]
      rw [if_neg (by omega)]
    rw [smul_pow, this]; simp

lemma exp_smul_one' (m : ℕ) (c : ℝ) :
    NormedSpace.exp (c • (1 : Matrix (Fin m) (Fin m) ℝ)) = Real.exp c • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  rw [Matrix.smul_one_eq_diagonal, Matrix.exp_diagonal, Matrix.smul_one_eq_diagonal]
  congr 1
  rw [Pi.exp_def]
  simp [Real.exp_eq_exp_ℝ]

lemma exp_block (m : ℕ) (c : ℝ) (i j : Fin m) :
    NormedSpace.exp (c • (shiftM m - 1)) i j =
      Real.exp (-c) * (if (i:ℕ) ≤ j then c ^ ((j:ℕ) - i) / ((j:ℕ) - i).factorial else 0) := by
  have h : c • (shiftM m - 1) = c • shiftM m + (-c) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    rw [smul_sub, neg_smul, sub_eq_add_neg]
  rw [h, Matrix.exp_add_of_commute _ _ (((Commute.one_right (shiftM m)).smul_left c).smul_right (-c)),
    exp_smul_one', Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, exp_smul_shiftM, smul_eq_mul]

lemma smul_subgen_eq (D : PhaseTypeD) (σ : ℝ) :
    σ • subgen D = blockDiagonal' (fun b => (σ * D.rate b) • (shiftM (D.len b) - 1)) := by
  ext ⟨b, i⟩ ⟨b', j⟩
  rw [Matrix.smul_apply, blockDiagonal'_apply']
  by_cases h : b = b'
  · subst h
    simp only [dite_true, cast_eq, subgen, Matrix.of_apply, shiftM, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, true_and]
    by_cases h1 : (j:ℕ) = i
    · have : i = j := Fin.ext h1.symm
      subst this; simp
    · have hne : i ≠ j := fun h => h1 (h ▸ rfl)
      by_cases h2 : (j:ℕ) = i + 1
      · simp [h2, hne]
      · simp [h1, h2, hne]
  · simp [h, subgen]

set_option backward.isDefEq.respectTransparency false in
lemma pi_exp_apply {B : ℕ} (len : Fin B → ℕ) (v : ∀ b, Matrix (Fin (len b)) (Fin (len b)) ℝ) (b : Fin B) :
    (NormedSpace.exp v) b = NormedSpace.exp (v b) := by
  open scoped Norms.Operator in exact Pi.coe_exp v b

/-- the Erlang survival function: `e^{-μσ} Σ_{n<m} (μσ)^n/n!` -/
noncomputable def erl (μ : ℝ) (m : ℕ) (σ : ℝ) : ℝ :=
  Real.exp (-(μ * σ)) * ∑ n ∈ Finset.range m, (μ * σ) ^ n / n.factorial

lemma sum_fin_ite_ge (m i : ℕ) (hi : i < m) (g : ℕ → ℝ) :
    ∑ j : Fin m, (if i ≤ (j:ℕ) then g ((j:ℕ) - i) else 0) = ∑ n ∈ Finset.range (m - i), g n := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if i ≤ j then g (j - i) else 0)]
  obtain ⟨d, rfl⟩ : ∃ d, m = i + d := ⟨m - i, by omega⟩
  rw [Finset.sum_range_add]
  have h1 : ∑ x ∈ Finset.range i, (if i ≤ x then g (x - i) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro x hx; simp at hx; rw [if_neg (by omega)]
  rw [h1, zero_add, show i + d - i = d by omega]
  apply Finset.sum_congr rfl; intro x _
  rw [if_pos (by omega), show i + x - i = x by omega]

lemma Pvec_eq (D : PhaseTypeD) (σ : ℝ) (k : Phase D) :
    Pvec D σ k = erl (D.rate k.1) (D.len k.1 - k.2) σ := by
  obtain ⟨b, i⟩ := k
  simp only [Pvec, smul_subgen_eq, Matrix.exp_blockDiagonal', Matrix.mulVec, dotProduct, mul_one]
  rw [Fintype.sum_sigma, Finset.sum_eq_single b]
  · simp only [blockDiagonal'_apply_eq, pi_exp_apply, exp_block]
    rw [← Finset.mul_sum, erl, sum_fin_ite_ge _ _ i.2 (fun n => (σ * D.rate b) ^ n / n.factorial)]
    rw [mul_comm σ]
  · intro b' _ hb
    apply Finset.sum_eq_zero; intro j _
    rw [blockDiagonal'_apply_ne _ _ _ (Ne.symm hb)]
  · simp

end HTInsensBW.PhaseType



namespace HTInsensBW.PhaseType
open Real Filter Topology MeasureTheory Set

noncomputable def eterm (μ : ℝ) (n : ℕ) (σ : ℝ) : ℝ :=
  Real.exp (-(μ * σ)) * ((μ * σ) ^ n / n.factorial)

lemma erl_succ (μ : ℝ) (m : ℕ) (σ : ℝ) : erl μ (m+1) σ = erl μ m σ + eterm μ m σ := by
  simp [erl, eterm, Finset.sum_range_succ, mul_add]

lemma erl_zero (μ σ : ℝ) : erl μ 0 σ = 0 := by simp [erl]

lemma erl_eq_sum (μ : ℝ) (m : ℕ) (σ : ℝ) : erl μ m σ = ∑ n ∈ Finset.range m, eterm μ n σ := by
  simp [erl, eterm, Finset.mul_sum]

lemma erl_at_zero (μ : ℝ) (m : ℕ) : erl μ (m+1) 0 = 1 := by
  induction m with
  | zero => simp [erl]
  | succ m ih => rw [erl_succ, ih]; simp [eterm]

lemma hasDerivAt_exp_neg_mul (μ σ : ℝ) :
    HasDerivAt (fun σ => Real.exp (-(μ * σ))) (Real.exp (-(μ * σ)) * (-μ)) σ := by
  have := ((hasDerivAt_id' σ).const_mul (-μ)).exp
  simp only [neg_mul, mul_one] at this
  exact this

lemma hasDerivAt_eterm0 (μ σ : ℝ) : HasDerivAt (eterm μ 0) (-μ * eterm μ 0 σ) σ := by
  have : eterm μ 0 = fun σ => Real.exp (-(μ * σ)) := funext fun σ => by simp [eterm]
  rw [this]
  exact (hasDerivAt_exp_neg_mul μ σ).congr_deriv (by ring)

lemma hasDerivAt_eterm (μ : ℝ) (n : ℕ) (σ : ℝ) :
    HasDerivAt (eterm μ (n+1)) (-μ * eterm μ (n+1) σ + μ * eterm μ n σ) σ := by
  have e : eterm μ (n+1) = fun σ => Real.exp (-(μ * σ)) *
      (μ ^ (n+1) / ((n+1).factorial : ℝ) * σ ^ (n+1)) := by
    funext σ; simp only [eterm]; rw [mul_pow]; ring
  rw [e]
  have h := (hasDerivAt_exp_neg_mul μ σ).mul ((hasDerivAt_pow (n+1) σ).const_mul
    (μ ^ (n+1) / ((n+1).factorial : ℝ)))
  refine h.congr_deriv ?_
  simp only [eterm, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, mul_pow]
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  push_cast; ring

lemma hasDerivAt_erl (μ : ℝ) (m : ℕ) (σ : ℝ) :
    HasDerivAt (erl μ (m+1)) (-μ * eterm μ m σ) σ := by
  induction m with
  | zero =>
    have : erl μ 1 = eterm μ 0 := funext fun σ => by simp [erl, eterm]
    rw [this]; exact hasDerivAt_eterm0 μ σ
  | succ m ih =>
    have e : erl μ (m+2) = fun σ => erl μ (m+1) σ + eterm μ (m+1) σ :=
      funext fun σ => erl_succ μ (m+1) σ
    rw [e]
    exact (ih.add (hasDerivAt_eterm μ m σ)).congr_deriv (by ring)

lemma eterm_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (n : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) : 0 ≤ eterm μ n σ := by
  unfold eterm; positivity

lemma erl_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (m : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) : 0 ≤ erl μ m σ := by
  rw [erl_eq_sum]; exact Finset.sum_nonneg fun n _ => eterm_nonneg hμ n hσ

lemma erl_mono {μ : ℝ} (hμ : 0 ≤ μ) {m m' : ℕ} (h : m ≤ m') {σ : ℝ} (hσ : 0 ≤ σ) :
    erl μ m σ ≤ erl μ m' σ := by
  rw [erl_eq_sum, erl_eq_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    (fun n _ _ => eterm_nonneg hμ n hσ)

lemma erl_pos {μ : ℝ} (hμ : 0 ≤ μ) {m : ℕ} (hm : 0 < m) {σ : ℝ} (hσ : 0 ≤ σ) : 0 < erl μ m σ := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h1 := erl_mono hμ (Nat.succ_le_succ (Nat.zero_le m')) hσ
  have h2 : erl μ 1 σ = Real.exp (-(μ * σ)) := by simp [erl]
  rw [h2] at h1
  exact lt_of_lt_of_le (Real.exp_pos _) h1

lemma continuous_eterm (μ : ℝ) (n : ℕ) : Continuous (eterm μ n) := by
  unfold eterm; fun_prop

lemma continuous_erl (μ : ℝ) (m : ℕ) : Continuous (erl μ m) := by
  unfold erl; fun_prop

lemma tendsto_eterm {μ : ℝ} (hμ : 0 < μ) (n : ℕ) : Tendsto (eterm μ n) atTop (𝓝 0) := by
  have h1 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp (tendsto_id.const_mul_atTop hμ)
  have h2 := h1.div_const (n.factorial : ℝ)
  rw [zero_div] at h2
  refine h2.congr fun σ => ?_
  simp only [Function.comp, id, eterm]; ring

lemma tendsto_erl {μ : ℝ} (hμ : 0 < μ) (m : ℕ) : Tendsto (erl μ m) atTop (𝓝 0) := by
  have : erl μ m = fun σ => ∑ n ∈ Finset.range m, eterm μ n σ := funext fun σ => erl_eq_sum μ m σ
  rw [this]
  have := tendsto_finsetSum (Finset.range m) (fun n _ => tendsto_eterm hμ n)
  simpa using this

lemma eterm_integral {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    IntegrableOn (eterm μ n) (Ioi 0) ∧ ∫ σ in Ioi (0:ℝ), eterm μ n σ = 1 / μ := by
  have hd : ∀ x ∈ Ici (0:ℝ), HasDerivAt (fun σ => -(1/μ) * erl μ (n+1) σ) (eterm μ n x) x := by
    intro x _
    refine ((hasDerivAt_erl μ n x).const_mul (-(1/μ))).congr_deriv ?_
    field_simp
  have hpos : ∀ x ∈ Ioi (0:ℝ), 0 ≤ eterm μ n x := fun x hx => eterm_nonneg hμ.le n (le_of_lt hx)
  have ht : Tendsto (fun σ => -(1/μ) * erl μ (n+1) σ) atTop (𝓝 (-(1/μ) * 0)) :=
    (tendsto_erl hμ (n+1)).const_mul _
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hpos ht, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos ht, erl_at_zero]
  ring

lemma erl_integrableOn {μ : ℝ} (hμ : 0 < μ) (m : ℕ) : IntegrableOn (erl μ m) (Ioi 0) := by
  have : erl μ m = fun σ => ∑ n ∈ Finset.range m, eterm μ n σ := funext fun σ => erl_eq_sum μ m σ
  rw [this]
  exact integrable_finsetSum _ fun n _ => (eterm_integral hμ n).1

lemma erl_integral {μ : ℝ} (hμ : 0 < μ) (m : ℕ) : ∫ σ in Ioi (0:ℝ), erl μ m σ = m / μ := by
  simp_rw [erl_eq_sum]
  rw [integral_finsetSum _ fun n _ => (eterm_integral hμ n).1]
  simp_rw [fun n => (eterm_integral hμ n).2]
  simp [div_eq_mul_inv]

end HTInsensBW.PhaseType



namespace HTInsensBW.PhaseType
open Matrix Real Filter Topology MeasureTheory Set

noncomputable def upperOnes (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => if (i:ℕ) ≤ j then 1 else 0

lemma one_sub_shiftM_mul_upperOnes (m : ℕ) : (1 - shiftM m) * upperOnes m = 1 := by
  ext i j
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply]
  simp only [shiftM, upperOnes, Matrix.of_apply]
  by_cases h : (i:ℕ) + 1 < m
  · rw [Finset.sum_eq_single (⟨(i:ℕ)+1, h⟩ : Fin m)]
    · simp only [if_true, one_mul]
      rw [Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have : (i:ℕ) ≠ j := fun h => hij (Fin.ext h)
        by_cases h2 : (i:ℕ) ≤ j
        · rw [if_pos h2, if_pos (show (i:ℕ) + 1 ≤ j by omega), if_neg hij]; ring
        · rw [if_neg h2, if_neg (show ¬ (i:ℕ) + 1 ≤ j by omega), if_neg hij]; ring
    · intro k _ hk
      have : (k:ℕ) ≠ i + 1 := fun h' => hk (Fin.ext h')
      simp [this]
    · simp
  · rw [Finset.sum_eq_zero (fun k _ => by
      have : (k:ℕ) ≠ i + 1 := by omega
      simp [this])]
    rw [Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have : ¬ (i:ℕ) ≤ j := by
        have := j.2; have : (i:ℕ) ≠ j := fun h => hij (Fin.ext h); omega
      simp [this, hij]

lemma neg_subgen_eq (D : PhaseTypeD) :
    -subgen D = blockDiagonal' (fun b => D.rate b • (1 - shiftM (D.len b))) := by
  rw [← neg_one_smul ℝ (subgen D), smul_subgen_eq]
  congr 1; funext b; rw [neg_one_mul, neg_smul, ← smul_neg, neg_sub]

noncomputable def Ginv (D : PhaseTypeD) : Matrix (Phase D) (Phase D) ℝ :=
  blockDiagonal' (fun b => (D.rate b)⁻¹ • upperOnes (D.len b))

lemma neg_subgen_mul_Ginv (D : PhaseTypeD) : -subgen D * Ginv D = 1 := by
  rw [neg_subgen_eq, Ginv, ← blockDiagonal'_mul, ← blockDiagonal'_one]
  congr 1; funext b
  rw [Matrix.smul_mul, Matrix.mul_smul, one_sub_shiftM_mul_upperOnes, smul_smul,
    mul_inv_cancel₀ (D.rate_pos b).ne', one_smul, Pi.one_apply]

lemma inv_neg_subgen (D : PhaseTypeD) : (-subgen D)⁻¹ = Ginv D :=
  Matrix.inv_eq_right_inv (neg_subgen_mul_Ginv D)

lemma blockDiagonal'_mulVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → Type*}
    [∀ i, Fintype (n i)] (A : ∀ i, Matrix (n i) (n i) ℝ) (v : (Σ i, n i) → ℝ) (r : ι) (k : n r) :
    (blockDiagonal' A *ᵥ v) ⟨r, k⟩ = (A r *ᵥ fun k' => v ⟨r, k'⟩) k := by
  simp only [mulVec, dotProduct]
  rw [Fintype.sum_sigma, Finset.sum_eq_single r]
  · simp [blockDiagonal'_apply_eq]
  · intro r' _ hr
    apply Finset.sum_eq_zero; intro j _
    rw [blockDiagonal'_apply_ne _ _ _ (Ne.symm hr), zero_mul]
  · simp

lemma blockDiagonal'_vecMul_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → Type*}
    [∀ i, Fintype (n i)] (A : ∀ i, Matrix (n i) (n i) ℝ) (v : (Σ i, n i) → ℝ) (r : ι) (k : n r) :
    (v ᵥ* blockDiagonal' A) ⟨r, k⟩ = ((fun k' => v ⟨r, k'⟩) ᵥ* A r) k := by
  simp only [vecMul, dotProduct]
  rw [Fintype.sum_sigma, Finset.sum_eq_single r]
  · simp [blockDiagonal'_apply_eq]
  · intro r' _ hr
    apply Finset.sum_eq_zero; intro j _
    rw [blockDiagonal'_apply_ne _ _ _ hr, mul_zero]
  · simp

lemma Ginv_mulVec (D : PhaseTypeD) (v : Phase D → ℝ) (b : Fin D.B) (i : Fin (D.len b)) :
    (Ginv D *ᵥ v) ⟨b, i⟩ =
      (D.rate b)⁻¹ * ∑ j : Fin (D.len b), if (i:ℕ) ≤ j then v ⟨b, j⟩ else 0 := by
  rw [Ginv, blockDiagonal'_mulVec_apply, smul_mulVec, Pi.smul_apply, smul_eq_mul]
  congr 1
  simp only [mulVec, dotProduct, upperOnes, Matrix.of_apply]
  apply Finset.sum_congr rfl; intro j _
  split_ifs <;> simp

lemma Ginv_mulVec_nonneg (D : PhaseTypeD) {v : Phase D → ℝ} (hv : ∀ k, 0 ≤ v k) (k : Phase D) :
    0 ≤ (Ginv D *ᵥ v) k := by
  obtain ⟨b, i⟩ := k
  rw [Ginv_mulVec]
  apply mul_nonneg (inv_nonneg.mpr (D.rate_pos b).le)
  apply Finset.sum_nonneg; intro j _; split_ifs; exacts [hv _, le_rfl]

lemma Ginv_mulVec_ge (D : PhaseTypeD) {v : Phase D → ℝ} (hv : ∀ k, 0 ≤ v k) (b : Fin D.B) :
    (D.rate b)⁻¹ * v ⟨b, ⟨0, D.len_pos b⟩⟩ ≤ (Ginv D *ᵥ v) ⟨b, ⟨0, D.len_pos b⟩⟩ := by
  rw [Ginv_mulVec]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (D.rate_pos b).le)
  have := Finset.single_le_sum (f := fun j : Fin (D.len b) =>
      if ((⟨0, D.len_pos b⟩ : Fin (D.len b)) : ℕ) ≤ j then v ⟨b, j⟩ else 0)
    (fun j _ => by dsimp only; split_ifs; exacts [hv _, le_rfl]) (Finset.mem_univ ⟨0, D.len_pos b⟩)
  simpa using this

lemma Ginv_mulVec_one (D : PhaseTypeD) (b : Fin D.B) (i : Fin (D.len b)) :
    (Ginv D *ᵥ fun _ => (1:ℝ)) ⟨b, i⟩ = ((D.len b - i : ℕ) : ℝ) / D.rate b := by
  rw [Ginv_mulVec, sum_fin_ite_ge _ _ i.2 (fun _ => (1:ℝ))]
  simp [div_eq_inv_mul]

lemma denom_eq (D : PhaseTypeD) (σ : ℝ) :
    denom D σ = ∑ k, D.init k * (Ginv D *ᵥ Pvec D σ) k := by
  rw [denom, inv_neg_subgen]; rfl

lemma Pvec_nonneg (D : PhaseTypeD) {σ : ℝ} (hσ : 0 ≤ σ) (k : Phase D) : 0 ≤ Pvec D σ k := by
  rw [Pvec_eq]; exact erl_nonneg (D.rate_pos _).le _ hσ

lemma Pvec_le_first (D : PhaseTypeD) {σ : ℝ} (hσ : 0 ≤ σ) (b : Fin D.B) (i : Fin (D.len b)) :
    Pvec D σ ⟨b, i⟩ ≤ Pvec D σ ⟨b, ⟨0, D.len_pos b⟩⟩ := by
  rw [Pvec_eq, Pvec_eq]
  exact erl_mono (D.rate_pos _).le (by simp) hσ

lemma Pvec_first_pos (D : PhaseTypeD) {σ : ℝ} (hσ : 0 ≤ σ) (b : Fin D.B) :
    0 < Pvec D σ ⟨b, ⟨0, D.len_pos b⟩⟩ := by
  rw [Pvec_eq]; exact erl_pos (D.rate_pos _).le (by simpa using D.len_pos b) hσ

lemma denom_ge (D : PhaseTypeD) {σ : ℝ} (hσ : 0 ≤ σ) (b : Fin D.B) :
    D.init ⟨b, ⟨0, D.len_pos b⟩⟩ * ((D.rate b)⁻¹ * Pvec D σ ⟨b, ⟨0, D.len_pos b⟩⟩) ≤ denom D σ := by
  rw [denom_eq]
  have hnn : ∀ k, 0 ≤ D.init k * (Ginv D *ᵥ Pvec D σ) k := fun k =>
    mul_nonneg (D.init_nonneg k) (Ginv_mulVec_nonneg D (Pvec_nonneg D hσ) k)
  calc _ ≤ D.init ⟨b, ⟨0, D.len_pos b⟩⟩ * (Ginv D *ᵥ Pvec D σ) ⟨b, ⟨0, D.len_pos b⟩⟩ :=
        mul_le_mul_of_nonneg_left (Ginv_mulVec_ge D (Pvec_nonneg D hσ) b) (D.init_nonneg _)
    _ ≤ _ := Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ _)

lemma phase_nonempty (D : PhaseTypeD) : Nonempty (Phase D) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := D.init_sum
  rw [Finset.univ_eq_empty, Finset.sum_empty] at this
  exact zero_ne_one this

lemma denom_pos (D : PhaseTypeD) {σ : ℝ} (hσ : 0 ≤ σ) : 0 < denom D σ := by
  obtain ⟨⟨b, _⟩⟩ := phase_nonempty D
  refine lt_of_lt_of_le ?_ (denom_ge D hσ b)
  exact mul_pos (D.init_first_pos b) (mul_pos (inv_pos.mpr (D.rate_pos b)) (Pvec_first_pos D hσ b))

lemma Pvec_le_denom (D : PhaseTypeD) {σ : ℝ} (hσ : 0 ≤ σ) (k : Phase D) :
    Pvec D σ k ≤ D.rate k.1 / D.init ⟨k.1, ⟨0, D.len_pos k.1⟩⟩ * denom D σ := by
  obtain ⟨b, i⟩ := k
  have h1 := Pvec_le_first D hσ b i
  have h2 := denom_ge D hσ b
  have hi := D.init_first_pos b
  have hr := D.rate_pos b
  dsimp only
  rw [div_mul_eq_mul_div, le_div_iff₀ hi]
  calc Pvec D σ ⟨b, i⟩ * D.init ⟨b, ⟨0, D.len_pos b⟩⟩
      ≤ Pvec D σ ⟨b, ⟨0, D.len_pos b⟩⟩ * D.init ⟨b, ⟨0, D.len_pos b⟩⟩ :=
        mul_le_mul_of_nonneg_right h1 hi.le
    _ = D.rate b * (D.init ⟨b, ⟨0, D.len_pos b⟩⟩ * ((D.rate b)⁻¹ * Pvec D σ ⟨b, ⟨0, D.len_pos b⟩⟩)) := by
        field_simp
    _ ≤ D.rate b * denom D σ := mul_le_mul_of_nonneg_left h2 hr.le

lemma continuous_Pvec (D : PhaseTypeD) (k : Phase D) : Continuous fun σ => Pvec D σ k := by
  simp_rw [Pvec_eq]; exact continuous_erl _ _

lemma continuous_denom (D : PhaseTypeD) : Continuous (denom D) := by
  have : denom D = fun σ => ∑ k, D.init k * ∑ k', Ginv D k k' * Pvec D σ k' := by
    funext σ; rw [denom_eq]; rfl
  rw [this]
  exact continuous_finsetSum _ fun k _ => continuous_const.mul
    (continuous_finsetSum _ fun k' _ => continuous_const.mul (continuous_Pvec D k'))

lemma Pvec_integrableOn (D : PhaseTypeD) (k : Phase D) :
    IntegrableOn (fun σ => Pvec D σ k) (Ioi 0) := by
  simp_rw [Pvec_eq]; exact erl_integrableOn (D.rate_pos _) _

lemma Pvec_integral (D : PhaseTypeD) (k : Phase D) :
    ∫ σ in Ioi (0:ℝ), Pvec D σ k = (Ginv D *ᵥ fun _ => (1:ℝ)) k := by
  obtain ⟨b, i⟩ := k
  simp_rw [Pvec_eq]
  rw [erl_integral (D.rate_pos _), Ginv_mulVec_one]

lemma continuousOn_Mintegrand (D : PhaseTypeD) (k₁ k₂ : Phase D) :
    ContinuousOn (Mintegrand D k₁ k₂) (Ici 0) := by
  unfold Mintegrand
  exact (((continuous_Pvec D k₁).mul (continuous_Pvec D k₂)).continuousOn).div
    (continuous_denom D).continuousOn (fun σ hσ => (denom_pos D hσ).ne')

lemma Mintegrand_integrableOn (D : PhaseTypeD) (k₁ k₂ : Phase D) :
    IntegrableOn (Mintegrand D k₁ k₂) (Ioi 0) := by
  have hg := (Pvec_integrableOn D k₂).const_mul (D.rate k₁.1 / D.init ⟨k₁.1, ⟨0, D.len_pos k₁.1⟩⟩)
  refine hg.mono' ((continuousOn_Mintegrand D k₁ k₂).mono Ioi_subset_Ici_self
    |>.aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun σ hσ => ?_)
  have hσ' : (0:ℝ) ≤ σ := le_of_lt hσ
  have hd := denom_pos D hσ'
  have h1 := Pvec_le_denom D hσ' k₁
  have p1 := Pvec_nonneg D hσ' k₁
  have p2 := Pvec_nonneg D hσ' k₂
  rw [Real.norm_eq_abs, abs_of_nonneg (by unfold Mintegrand; positivity)]
  unfold Mintegrand
  rw [div_le_iff₀ hd]
  calc Pvec D σ k₁ * Pvec D σ k₂ ≤ (D.rate k₁.1 / D.init ⟨k₁.1, ⟨0, D.len_pos k₁.1⟩⟩ * denom D σ)
      * Pvec D σ k₂ := mul_le_mul_of_nonneg_right h1 p2
    _ = _ := by ring

lemma rho_dot_Pvec (D : PhaseTypeD) (lam σ : ℝ) :
    phaseLoad D lam ⬝ᵥ Pvec D σ = lam * denom D σ := by
  rw [phaseLoad, smul_dotProduct, ← dotProduct_mulVec, smul_eq_mul]; rfl

lemma rho_vecMul_Mr {L R : ℕ} (N : BWNetwork L R) (hlam0 : ∀ r, 0 < N.lam0 r) (r : Fin R) :
    phaseLoad (N.D r) (N.lam0 r) ᵥ* Mr N r = N.κ r • (Ginv (N.D r) *ᵥ fun _ => (1:ℝ)) := by
  funext k₂
  simp only [vecMul, dotProduct, Mr, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  have hint : ∀ k₁, Integrable (fun σ => phaseLoad (N.D r) (N.lam0 r) k₁ * Mintegrand (N.D r) k₁ k₂ σ)
      (volume.restrict (Ioi 0)) := fun k₁ => (Mintegrand_integrableOn (N.D r) k₁ k₂).const_mul _
  have e1 : ∑ k₁, phaseLoad (N.D r) (N.lam0 r) k₁ *
      (N.κ r / N.lam0 r * ∫ σ in Ioi 0, Mintegrand (N.D r) k₁ k₂ σ)
      = N.κ r / N.lam0 r * ∫ σ in Ioi 0, ∑ k₁, phaseLoad (N.D r) (N.lam0 r) k₁ *
          Mintegrand (N.D r) k₁ k₂ σ := by
    rw [integral_finsetSum _ fun k₁ _ => hint k₁, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k₁ _
    rw [integral_const_mul]; ring
  have e2 : ∫ σ in Ioi 0, ∑ k₁, phaseLoad (N.D r) (N.lam0 r) k₁ * Mintegrand (N.D r) k₁ k₂ σ
      = ∫ σ in Ioi 0, N.lam0 r * Pvec (N.D r) σ k₂ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun σ hσ => ?_
    have hd := (denom_pos (N.D r) (le_of_lt hσ)).ne'
    have := rho_dot_Pvec (N.D r) (N.lam0 r) σ
    simp only [dotProduct] at this
    simp only [Mintegrand]
    calc ∑ k₁, phaseLoad (N.D r) (N.lam0 r) k₁ * (Pvec (N.D r) σ k₁ * Pvec (N.D r) σ k₂ / denom (N.D r) σ)
        = (∑ k₁, phaseLoad (N.D r) (N.lam0 r) k₁ * Pvec (N.D r) σ k₁) * Pvec (N.D r) σ k₂
            / denom (N.D r) σ := by
          rw [Finset.sum_mul, Finset.sum_div]
          apply Finset.sum_congr rfl; intro k₁ _; ring
      _ = _ := by rw [this]; field_simp
  rw [e1, e2, integral_const_mul, Pvec_integral]
  have := (hlam0 r).ne'
  field_simp

theorem lemma_5_proof {L R : ℕ} (N : BWNetwork L R)
    (hκ : ∀ r, 0 < N.κ r) (hlam0 : ∀ r, 0 < N.lam0 r) :
    ∀ r, (1 / N.κ r) • (phaseLoad (N.D r) (N.lam0 r) ᵥ* (Mr N r * (-subgen (N.D r))ᵀ)) =
      fun _ => (1 : ℝ) := by
  intro r
  rw [← vecMul_vecMul, rho_vecMul_Mr N hlam0 r, vecMul_transpose, mulVec_smul, mulVec_mulVec,
    neg_subgen_mul_Ginv, one_mulVec, smul_smul, one_div, inv_mul_cancel₀ (hκ r).ne', one_smul]

end HTInsensBW.PhaseType



namespace HTInsensBW.PhaseType
open Matrix Real Filter Topology MeasureTheory Set

lemma Mfull_mul_negSfullT {L R : ℕ} (N : BWNetwork L R) :
    Mfull N * (-Sfull N)ᵀ = blockDiagonal' (fun r => Mr N r * (-subgen (N.D r))ᵀ) := by
  rw [Mfull, Sfull, ← blockDiagonal'_neg, blockDiagonal'_transpose, ← blockDiagonal'_mul]
  rfl

lemma sum_phaseLoad (D : PhaseTypeD) (lam : ℝ) : ∑ k, phaseLoad D lam k = lam * meanSize D := by
  rw [← dotProduct_one, phaseLoad, smul_dotProduct, meanSize, dotProduct_mulVec, smul_eq_mul]
  rfl

lemma mInner_blockDiag {L R : ℕ} (N : BWNetwork L R) (y v : Idx N → ℝ) :
    y ⬝ᵥ (blockDiagonal' (fun r => Mr N r * (-subgen (N.D r))ᵀ) *ᵥ v) =
      ∑ r, ∑ k, ((fun k' => y ⟨r, k'⟩) ᵥ* (Mr N r * (-subgen (N.D r))ᵀ)) k * v ⟨r, k⟩ := by
  rw [dotProduct_mulVec, dotProduct, Fintype.sum_sigma]
  apply Finset.sum_congr rfl; intro r _
  apply Finset.sum_congr rfl; intro k _
  rw [blockDiagonal'_vecMul_apply]

theorem prop_P1_proof {L R : ℕ} (N : BWNetwork L R)
    (hκ : ∀ r, 0 < N.κ r) (hlam0 : ∀ r, 0 < N.lam0 r) (x : (Fin R → ℕ) → Fin R → ℝ) :
    ∀ (n : State N) (ℓ : Fin L),
      mInner N (bvec N ℓ) ((-Sfull N)ᵀ *ᵥ (rho0 N - nx N x n)) = unused N x n ℓ - slack N ℓ := by
  intro n ℓ
  have h5 := lemma_5_proof N hκ hlam0
  rw [mInner, mulVec_mulVec, Mfull_mul_negSfullT, mInner_blockDiag]
  have hb : ∀ r, (fun k' => bvec N ℓ ⟨r, k'⟩) ᵥ* (Mr N r * (-subgen (N.D r))ᵀ) =
      fun _ => N.H ℓ r := by
    intro r
    have : (fun k' => bvec N ℓ ⟨r, k'⟩) = N.H ℓ r • ((1 / N.κ r) • phaseLoad (N.D r) (N.lam0 r)) := by
      funext k'; simp only [bvec, rho0, Pi.smul_apply, smul_eq_mul]; ring
    rw [this, smul_vecMul, smul_vecMul, h5 r]
    funext k; simp
  simp_rw [hb]
  simp only [unused, slack, rho0, nx, Pi.sub_apply, routeCount]
  have e : ∀ r, ∑ k : Phase (N.D r), N.H ℓ r * (phaseLoad (N.D r) (N.lam0 r) k -
      (n ⟨r, k⟩ : ℝ) * x (routeCount N n) r) =
      N.H ℓ r * routeLoad0 N r - N.H ℓ r * ((∑ k, n ⟨r, k⟩ : ℕ) : ℝ) * x (routeCount N n) r := by
    intro r
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_phaseLoad, ← Finset.sum_mul, routeLoad0]
    push_cast; ring
  simp_rw [e]
  rw [Finset.sum_sub_distrib]
  ring

end HTInsensBW.PhaseType



namespace HTInsensBW.PhaseType
open Matrix Real Filter Topology MeasureTheory Set

lemma shiftM_mulVec (m : ℕ) (v : Fin m → ℝ) (i : Fin m) :
    (shiftM m *ᵥ v) i = if h : (i:ℕ) + 1 < m then v ⟨i+1, h⟩ else 0 := by
  simp only [mulVec, dotProduct, shiftM, Matrix.of_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨(i:ℕ)+1, h⟩]
    · simp
    · intro j _ hj
      have : (j:ℕ) ≠ i + 1 := fun h' => hj (Fin.ext h')
      simp [this]
    · simp
  · apply Finset.sum_eq_zero; intro j _
    have : (j:ℕ) ≠ i + 1 := by omega
    simp [this]

lemma negS_mulVec_Pvec (D : PhaseTypeD) (σ : ℝ) (b : Fin D.B) (i : Fin (D.len b)) :
    (-subgen D *ᵥ Pvec D σ) ⟨b, i⟩ = D.rate b * eterm (D.rate b) (D.len b - i - 1) σ := by
  rw [neg_subgen_eq, blockDiagonal'_mulVec_apply, smul_mulVec, Pi.smul_apply, smul_eq_mul,
    sub_mulVec, one_mulVec, Pi.sub_apply, shiftM_mulVec]
  congr 1
  simp only [Pvec_eq]
  have hi := i.2
  split_ifs with h
  · rw [show D.len b - ((i:ℕ) + 1) = D.len b - i - 1 by omega]
    have key : erl (D.rate b) (D.len b - i) σ =
        erl (D.rate b) (D.len b - i - 1) σ + eterm (D.rate b) (D.len b - i - 1) σ := by
      rw [← erl_succ]; congr 1; omega
    rw [key]; ring
  · have key : erl (D.rate b) (D.len b - i) σ = eterm (D.rate b) (D.len b - i - 1) σ := by
      rw [show D.len b - (i:ℕ) - 1 = 0 by omega, show D.len b - (i:ℕ) = 0 + 1 by omega, erl_succ,
        erl_zero, zero_add]
    rw [key]; ring

lemma hasDerivAt_Pvec (D : PhaseTypeD) (σ : ℝ) (k : Phase D) :
    HasDerivAt (fun σ => Pvec D σ k) ((subgen D *ᵥ Pvec D σ) k) σ := by
  obtain ⟨b, i⟩ := k
  have h := hasDerivAt_erl (D.rate b) (D.len b - i - 1) σ
  have e : D.len b - (i:ℕ) - 1 + 1 = D.len b - i := by have := i.2; omega
  rw [e] at h
  have e2 : (subgen D *ᵥ Pvec D σ) ⟨b, i⟩ = -(D.rate b * eterm (D.rate b) (D.len b - i - 1) σ) := by
    rw [← negS_mulVec_Pvec, neg_mulVec, Pi.neg_apply, neg_neg]
  rw [e2]
  simp_rw [Pvec_eq]
  exact h.congr_deriv (by ring)

lemma hasDerivAt_dot_Pvec (D : PhaseTypeD) (w : Phase D → ℝ) (σ : ℝ) :
    HasDerivAt (fun σ => w ⬝ᵥ Pvec D σ) (w ⬝ᵥ (subgen D *ᵥ Pvec D σ)) σ := by
  simp only [dotProduct]
  exact HasDerivAt.fun_sum fun k _ => (hasDerivAt_Pvec D σ k).const_mul (w k)

lemma Ginv_mul_negS (D : PhaseTypeD) : Ginv D * -subgen D = 1 :=
  mul_eq_one_comm.mp (neg_subgen_mul_Ginv D)

lemma hasDerivAt_denom (D : PhaseTypeD) (σ : ℝ) :
    HasDerivAt (denom D) (-(D.init ⬝ᵥ Pvec D σ)) σ := by
  have e : denom D = fun σ => (D.init ᵥ* Ginv D) ⬝ᵥ Pvec D σ := by
    funext σ; rw [denom, inv_neg_subgen, dotProduct_mulVec]
  rw [e]
  refine (hasDerivAt_dot_Pvec D _ σ).congr_deriv ?_
  have hGS : Ginv D * subgen D = -1 := by
    have := Ginv_mul_negS D
    rw [Matrix.mul_neg] at this
    rw [← neg_neg (Ginv D * subgen D), this]
  rw [← dotProduct_mulVec, mulVec_mulVec, hGS, neg_mulVec, one_mulVec, dotProduct_neg]

lemma Ginv_P_le (D : PhaseTypeD) {σ : ℝ} (hσ : 0 ≤ σ) (b : Fin D.B) (i : Fin (D.len b)) :
    (Ginv D *ᵥ Pvec D σ) ⟨b, i⟩ ≤ (D.len b / D.rate b) * Pvec D σ ⟨b, i⟩ := by
  rw [Ginv_mulVec]
  have hr := D.rate_pos b
  calc (D.rate b)⁻¹ * ∑ j : Fin (D.len b), (if (i:ℕ) ≤ j then Pvec D σ ⟨b, j⟩ else 0)
      ≤ (D.rate b)⁻¹ * ∑ j : Fin (D.len b), Pvec D σ ⟨b, i⟩ := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hr.le)
        apply Finset.sum_le_sum; intro j _
        split_ifs with h
        · rw [Pvec_eq, Pvec_eq]; exact erl_mono hr.le (by simp; omega) hσ
        · exact Pvec_nonneg D hσ _
    _ = _ := by simp [div_eq_mul_inv]; ring

noncomputable def Kc (D : PhaseTypeD) : ℝ := ∑ b, (D.len b : ℝ) / D.rate b

lemma Kc_ge (D : PhaseTypeD) (b : Fin D.B) : (D.len b : ℝ) / D.rate b ≤ Kc D :=
  Finset.single_le_sum (f := fun b => (D.len b : ℝ) / D.rate b)
    (fun b _ => div_nonneg (Nat.cast_nonneg _) (D.rate_pos b).le) (Finset.mem_univ b)

lemma Kc_pos (D : PhaseTypeD) : 0 < Kc D := by
  obtain ⟨⟨b, _⟩⟩ := phase_nonempty D
  exact lt_of_lt_of_le (div_pos (by exact_mod_cast D.len_pos b) (D.rate_pos b)) (Kc_ge D b)

lemma denom_le_Kc (D : PhaseTypeD) {σ : ℝ} (hσ : 0 ≤ σ) :
    denom D σ ≤ Kc D * (D.init ⬝ᵥ Pvec D σ) := by
  rw [denom_eq, dotProduct, Finset.mul_sum]
  apply Finset.sum_le_sum; intro k _
  obtain ⟨b, i⟩ := k
  have h1 := Ginv_P_le D hσ b i
  have h2 := Kc_ge D b
  have p := Pvec_nonneg D hσ ⟨b, i⟩
  have hi := D.init_nonneg ⟨b, i⟩
  calc D.init ⟨b, i⟩ * (Ginv D *ᵥ Pvec D σ) ⟨b, i⟩
      ≤ D.init ⟨b, i⟩ * ((D.len b / D.rate b) * Pvec D σ ⟨b, i⟩) := mul_le_mul_of_nonneg_left h1 hi
    _ ≤ D.init ⟨b, i⟩ * (Kc D * Pvec D σ ⟨b, i⟩) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 p) hi
    _ = _ := by ring

/-- constant with `|w ⬝ P| ≤ cw * denom` -/
noncomputable def cw (D : PhaseTypeD) (w : Phase D → ℝ) : ℝ :=
  ∑ k, |w k| * (D.rate k.1 / D.init ⟨k.1, ⟨0, D.len_pos k.1⟩⟩)

lemma abs_dot_le (D : PhaseTypeD) (w : Phase D → ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    |w ⬝ᵥ Pvec D σ| ≤ cw D w * denom D σ := by
  rw [dotProduct, cw, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul, abs_of_nonneg (Pvec_nonneg D hσ k), mul_assoc]
  exact mul_le_mul_of_nonneg_left (Pvec_le_denom D hσ k) (abs_nonneg _)

lemma integrableOn_bil (D : PhaseTypeD) (u v : Phase D → ℝ) :
    IntegrableOn (fun σ => (u ⬝ᵥ Pvec D σ) * (v ⬝ᵥ Pvec D σ) / denom D σ) (Ioi 0) := by
  have e : (fun σ => (u ⬝ᵥ Pvec D σ) * (v ⬝ᵥ Pvec D σ) / denom D σ) =
      fun σ => ∑ k₁, ∑ k₂, u k₁ * v k₂ * Mintegrand D k₁ k₂ σ := by
    funext σ
    simp only [dotProduct, Mintegrand, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k₁ _
    apply Finset.sum_congr rfl; intro k₂ _
    ring
  rw [e]
  exact integrable_finsetSum _ fun k₁ _ => integrable_finsetSum _ fun k₂ _ =>
    (Mintegrand_integrableOn D k₁ k₂).const_mul _

lemma dot_Mr_mulVec {L R : ℕ} (N : BWNetwork L R) (r : Fin R) (u v : Phase (N.D r) → ℝ) :
    u ⬝ᵥ (Mr N r *ᵥ v) = N.κ r / N.lam0 r *
      ∫ σ in Ioi 0, (u ⬝ᵥ Pvec (N.D r) σ) * (v ⬝ᵥ Pvec (N.D r) σ) / denom (N.D r) σ := by
  have e : (fun σ => (u ⬝ᵥ Pvec (N.D r) σ) * (v ⬝ᵥ Pvec (N.D r) σ) / denom (N.D r) σ) =
      fun σ => ∑ k₁, ∑ k₂, u k₁ * v k₂ * Mintegrand (N.D r) k₁ k₂ σ := by
    funext σ
    simp only [dotProduct, Mintegrand, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k₁ _
    apply Finset.sum_congr rfl; intro k₂ _
    ring
  rw [e, integral_finsetSum _ fun k₁ _ => integrable_finsetSum _ fun k₂ _ =>
    (Mintegrand_integrableOn (N.D r) k₁ k₂).const_mul _]
  simp_rw [integral_finsetSum _ fun k₂ _ => (Mintegrand_integrableOn (N.D r) _ k₂).const_mul _,
    integral_const_mul]
  simp only [dotProduct, mulVec, Mr, Matrix.of_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k₁ _
  apply Finset.sum_congr rfl; intro k₂ _
  ring

lemma tendsto_dot_Pvec (D : PhaseTypeD) (w : Phase D → ℝ) :
    Tendsto (fun σ => w ⬝ᵥ Pvec D σ) atTop (𝓝 0) := by
  simp only [dotProduct]
  have := tendsto_finsetSum (Finset.univ : Finset (Phase D)) fun k _ =>
    ((tendsto_erl (D.rate_pos k.1) (D.len k.1 - k.2)).const_mul (w k))
  simp only [mul_zero, Finset.sum_const_zero] at this
  refine this.congr fun σ => ?_
  apply Finset.sum_congr rfl; intro k _; rw [Pvec_eq]

/-- the integration by parts identity -/
lemma ibp (D : PhaseTypeD) (y : Phase D → ℝ) :
    ∫ σ in Ioi 0, (y ⬝ᵥ Pvec D σ) * (-(y ⬝ᵥ (subgen D *ᵥ Pvec D σ))) / denom D σ =
      (1/2) * ((y ⬝ᵥ Pvec D 0) ^ 2 / denom D 0) +
      (1/2) * ∫ σ in Ioi 0, (y ⬝ᵥ Pvec D σ) ^ 2 * (D.init ⬝ᵥ Pvec D σ) / denom D σ ^ 2 := by
  set g := fun σ => y ⬝ᵥ Pvec D σ with hg
  set g' := fun σ => y ⬝ᵥ (subgen D *ᵥ Pvec D σ) with hg'
  set q := fun σ => D.init ⬝ᵥ Pvec D σ with hq
  set d := denom D with hd
  have hdpos : ∀ σ, 0 ≤ σ → 0 < d σ := fun σ hσ => denom_pos D hσ
  -- derivative of h = g^2/d
  have hderiv : ∀ σ ∈ Ici (0:ℝ), HasDerivAt (fun σ => g σ * g σ / d σ)
      (2 * (g σ * g' σ / d σ) + g σ ^ 2 * q σ / d σ ^ 2) σ := by
    intro σ hσ
    have h1 := hasDerivAt_dot_Pvec D y σ
    have h2 := ((h1.mul h1).div (hasDerivAt_denom D σ) (hdpos σ hσ).ne')
    refine h2.congr_deriv ?_
    have := (hdpos σ hσ).ne'
    simp only [hg, hg', hq, hd, Pi.mul_apply]
    field_simp
    ring
  -- integrability
  have i1 : IntegrableOn (fun σ => g σ * g' σ / d σ) (Ioi 0) := by
    have := integrableOn_bil D y (y ᵥ* subgen D)
    refine this.congr_fun (fun σ _ => ?_) measurableSet_Ioi
    simp only [hg, hg', hd, dotProduct_mulVec]
  have i0 : IntegrableOn (fun σ => g σ ^ 2 / d σ) (Ioi 0) := by
    have := integrableOn_bil D y y
    refine this.congr_fun (fun σ _ => ?_) measurableSet_Ioi
    simp only [hg, hd, sq]
  have cq := cw D D.init
  have i2 : IntegrableOn (fun σ => g σ ^ 2 * q σ / d σ ^ 2) (Ioi 0) := by
    refine (i0.const_mul (cw D D.init)).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      have cg : Continuous g := by
        simp only [hg, dotProduct]
        exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_Pvec D k)
      have cqq : Continuous q := by
        simp only [hq, dotProduct]
        exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_Pvec D k)
      exact ((cg.pow 2).mul cqq).continuousOn.div ((continuous_denom D).pow 2).continuousOn
        (fun σ hσ => (pow_pos (hdpos σ (le_of_lt hσ)) 2).ne')
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun σ hσ => ?_)
      have hσ' : (0:ℝ) ≤ σ := le_of_lt hσ
      have hdp := hdpos σ hσ'
      have hql := abs_dot_le D D.init hσ'
      have hqn : 0 ≤ q σ := by
        simp only [hq, dotProduct]
        exact Finset.sum_nonneg fun k _ => mul_nonneg (D.init_nonneg k) (Pvec_nonneg D hσ' k)
      rw [abs_of_nonneg hqn] at hql
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [div_le_iff₀ (by positivity)]
      calc g σ ^ 2 * q σ ≤ g σ ^ 2 * (cw D D.init * d σ) :=
            mul_le_mul_of_nonneg_left hql (sq_nonneg _)
        _ = cw D D.init * (g σ ^ 2 / d σ) * d σ ^ 2 := by field_simp
  have ih' : IntegrableOn (fun σ => 2 * (g σ * g' σ / d σ) + g σ ^ 2 * q σ / d σ ^ 2) (Ioi 0) :=
    (i1.const_mul 2).add i2
  -- limit
  have hlim : Tendsto (fun σ => g σ * g σ / d σ) atTop (𝓝 0) := by
    have hg0 : Tendsto g atTop (𝓝 0) := tendsto_dot_Pvec D y
    have : Tendsto (fun σ => cw D y * |g σ|) atTop (𝓝 0) := by
      have := (hg0.abs).const_mul (cw D y)
      simpa using this
    refine squeeze_zero_norm' ?_ this
    filter_upwards [eventually_ge_atTop (0:ℝ)] with σ hσ
    have hdp := hdpos σ hσ
    have hgl := abs_dot_le D y hσ
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hdp, div_le_iff₀ hdp]
    calc |g σ| * |g σ| ≤ |g σ| * (cw D y * d σ) := mul_le_mul_of_nonneg_left hgl (abs_nonneg _)
      _ = _ := by ring
  have hmain := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv ih' hlim
  rw [integral_add (i1.const_mul 2) i2, integral_const_mul] at hmain
  have e3 : (fun σ => g σ * -g' σ / d σ) = fun σ => -(g σ * g' σ / d σ) := by
    funext σ; ring
  show ∫ σ in Ioi 0, g σ * -g' σ / d σ = _
  rw [e3, integral_neg]
  have : g 0 * g 0 / d 0 = g 0 ^ 2 / d 0 := by ring
  rw [this] at hmain
  linarith

theorem lemma_6_proof {L R : ℕ} (N : BWNetwork L R)
    (hκ : ∀ r, 0 < N.κ r) (hlam0 : ∀ r, 0 < N.lam0 r) :
    ∀ r, ∃ η : ℝ, 0 < η ∧
      ((1 / 2 : ℝ) • (Mr N r * (-subgen (N.D r))ᵀ) + (1 / 2 : ℝ) • ((-subgen (N.D r)) * Mr N r)
        - η • Mr N r).PosSemidef := by
  intro r
  set D := N.D r with hD
  refine ⟨1 / (2 * Kc D), by have := Kc_pos D; positivity, ?_⟩
  have hsym : (Mr N r)ᵀ = Mr N r := by
    ext k₁ k₂; simp only [transpose_apply, Mr, Matrix.of_apply, Mintegrand, mul_comm]
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    simp only [transpose_sub, transpose_add, transpose_smul, transpose_mul, transpose_transpose,
      hsym]
    abel
  · intro y
    rw [star_trivial]
    simp only [sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub, dotProduct_add,
      dotProduct_smul, smul_eq_mul, ← mulVec_mulVec]
    -- both cross terms equal y ⬝ (-S) M y
    have c1 : y ⬝ᵥ (Mr N r *ᵥ ((-subgen D)ᵀ *ᵥ y)) = N.κ r / N.lam0 r *
        ∫ σ in Ioi 0, (y ⬝ᵥ Pvec D σ) * (-(y ⬝ᵥ (subgen D *ᵥ Pvec D σ))) / denom D σ := by
      rw [dot_Mr_mulVec]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun σ _ => ?_
      rw [mulVec_transpose, ← dotProduct_mulVec, neg_mulVec, dotProduct_neg]
    have c2 : y ⬝ᵥ ((-subgen D) *ᵥ (Mr N r *ᵥ y)) = N.κ r / N.lam0 r *
        ∫ σ in Ioi 0, (y ⬝ᵥ Pvec D σ) * (-(y ⬝ᵥ (subgen D *ᵥ Pvec D σ))) / denom D σ := by
      rw [dotProduct_mulVec, ← mulVec_transpose, dot_Mr_mulVec]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun σ _ => ?_
      rw [mulVec_transpose, ← dotProduct_mulVec, neg_mulVec, dotProduct_neg]
      ring
    have c3 : y ⬝ᵥ (Mr N r *ᵥ y) = N.κ r / N.lam0 r *
        ∫ σ in Ioi 0, (y ⬝ᵥ Pvec D σ) ^ 2 / denom D σ := by
      rw [dot_Mr_mulVec]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun σ _ => ?_
      ring
    rw [c1, c2, c3, ibp]
    -- lower bound
    have hK := Kc_pos D
    have hcoef : 0 < N.κ r / N.lam0 r := div_pos (hκ r) (hlam0 r)
    have i0 : IntegrableOn (fun σ => (y ⬝ᵥ Pvec D σ) ^ 2 / denom D σ) (Ioi 0) := by
      have := integrableOn_bil D y y
      refine this.congr_fun (fun σ _ => ?_) measurableSet_Ioi
      simp only [sq]
    have i2 : IntegrableOn (fun σ => (y ⬝ᵥ Pvec D σ) ^ 2 * (D.init ⬝ᵥ Pvec D σ) / denom D σ ^ 2)
        (Ioi 0) := by
      have := ibp D y  -- just to reuse nothing
      refine (i0.const_mul (cw D D.init)).mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        have cg : Continuous fun σ => y ⬝ᵥ Pvec D σ := by
          simp only [dotProduct]
          exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_Pvec D k)
        have cqq : Continuous fun σ => D.init ⬝ᵥ Pvec D σ := by
          simp only [dotProduct]
          exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_Pvec D k)
        exact ((cg.pow 2).mul cqq).continuousOn.div ((continuous_denom D).pow 2).continuousOn
          (fun σ hσ => (pow_pos (denom_pos D (le_of_lt hσ)) 2).ne')
      · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun σ hσ => ?_)
        have hσ' : (0:ℝ) ≤ σ := le_of_lt hσ
        have hdp := denom_pos D hσ'
        have hql := abs_dot_le D D.init hσ'
        have hqn : 0 ≤ D.init ⬝ᵥ Pvec D σ := by
          simp only [dotProduct]
          exact Finset.sum_nonneg fun k _ => mul_nonneg (D.init_nonneg k) (Pvec_nonneg D hσ' k)
        rw [abs_of_nonneg hqn] at hql
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        rw [div_le_iff₀ (by positivity)]
        calc (y ⬝ᵥ Pvec D σ) ^ 2 * (D.init ⬝ᵥ Pvec D σ)
            ≤ (y ⬝ᵥ Pvec D σ) ^ 2 * (cw D D.init * denom D σ) :=
              mul_le_mul_of_nonneg_left hql (sq_nonneg _)
          _ = cw D D.init * ((y ⬝ᵥ Pvec D σ) ^ 2 / denom D σ) * denom D σ ^ 2 := by field_simp
    have hmono : (1 / Kc D) * ∫ σ in Ioi 0, (y ⬝ᵥ Pvec D σ) ^ 2 / denom D σ ≤
        ∫ σ in Ioi 0, (y ⬝ᵥ Pvec D σ) ^ 2 * (D.init ⬝ᵥ Pvec D σ) / denom D σ ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (i0.const_mul _) i2 measurableSet_Ioi fun σ hσ => ?_
      have hσ' : (0:ℝ) ≤ σ := le_of_lt hσ
      have hdp := denom_pos D hσ'
      have hle := denom_le_Kc D hσ'
      have hq : denom D σ / Kc D ≤ D.init ⬝ᵥ Pvec D σ := by rw [div_le_iff₀ hK]; linarith
      calc 1 / Kc D * ((y ⬝ᵥ Pvec D σ) ^ 2 / denom D σ)
          = (y ⬝ᵥ Pvec D σ) ^ 2 * (denom D σ / Kc D) / denom D σ ^ 2 := by field_simp
        _ ≤ _ := by gcongr
    have h0 : 0 ≤ (y ⬝ᵥ Pvec D 0) ^ 2 / denom D 0 := by
      have := denom_pos D (le_refl 0); positivity
    have : 0 ≤ N.κ r / N.lam0 r * ((1/2) * ((y ⬝ᵥ Pvec D 0) ^ 2 / denom D 0) + (1/2) *
        ∫ σ in Ioi 0, (y ⬝ᵥ Pvec D σ) ^ 2 * (D.init ⬝ᵥ Pvec D σ) / denom D σ ^ 2) -
        1 / (2 * Kc D) * (N.κ r / N.lam0 r * ∫ σ in Ioi 0, (y ⬝ᵥ Pvec D σ) ^ 2 / denom D σ) := by
      have e : 1 / (2 * Kc D) * (N.κ r / N.lam0 r * ∫ σ in Ioi 0, (y ⬝ᵥ Pvec D σ) ^ 2 / denom D σ)
          = N.κ r / N.lam0 r * ((1/2) * ((1 / Kc D) * ∫ σ in Ioi 0, (y ⬝ᵥ Pvec D σ) ^ 2 / denom D σ)) := by
        field_simp
      rw [e, ← mul_sub]
      apply mul_nonneg hcoef.le
      nlinarith
    linarith

end HTInsensBW.PhaseType



namespace HTInsensBW.PhaseType
open Matrix Real Filter Topology MeasureTheory Set

lemma Mr_quad_nonneg {L R : ℕ} (N : BWNetwork L R) (hκ : ∀ r, 0 < N.κ r)
    (hlam0 : ∀ r, 0 < N.lam0 r) (r : Fin R) (y : Phase (N.D r) → ℝ) :
    0 ≤ y ⬝ᵥ (Mr N r *ᵥ y) := by
  rw [dot_Mr_mulVec]
  apply mul_nonneg (div_pos (hκ r) (hlam0 r)).le
  refine setIntegral_nonneg measurableSet_Ioi fun σ hσ => ?_
  have := denom_pos (N.D r) (le_of_lt hσ)
  have : 0 ≤ (y ⬝ᵥ Pvec (N.D r) σ) * (y ⬝ᵥ Pvec (N.D r) σ) := mul_self_nonneg _
  positivity

lemma key6 {L R : ℕ} (N : BWNetwork L R) (hκ : ∀ r, 0 < N.κ r)
    (hlam0 : ∀ r, 0 < N.lam0 r) (r : Fin R) (y : Phase (N.D r) → ℝ) :
    (1 / (2 * Kc (N.D r))) * (y ⬝ᵥ (Mr N r *ᵥ y)) ≤
      y ⬝ᵥ (Mr N r *ᵥ ((-subgen (N.D r))ᵀ *ᵥ y)) := by
  have c1 : y ⬝ᵥ (Mr N r *ᵥ ((-subgen (N.D r))ᵀ *ᵥ y)) = N.κ r / N.lam0 r *
      ∫ σ in Ioi 0, (y ⬝ᵥ Pvec (N.D r) σ) * (-(y ⬝ᵥ (subgen (N.D r) *ᵥ Pvec (N.D r) σ))) / denom (N.D r) σ := by
    rw [dot_Mr_mulVec]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun σ _ => ?_
    rw [mulVec_transpose, ← dotProduct_mulVec, neg_mulVec, dotProduct_neg]
  have c3 : y ⬝ᵥ (Mr N r *ᵥ y) = N.κ r / N.lam0 r *
      ∫ σ in Ioi 0, (y ⬝ᵥ Pvec (N.D r) σ) ^ 2 / denom (N.D r) σ := by
    rw [dot_Mr_mulVec]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun σ _ => ?_
    ring
  rw [c1, c3, ibp]
  have hK := Kc_pos (N.D r)
  have hcoef : 0 < N.κ r / N.lam0 r := div_pos (hκ r) (hlam0 r)
  have i0 : IntegrableOn (fun σ => (y ⬝ᵥ Pvec (N.D r) σ) ^ 2 / denom (N.D r) σ) (Ioi 0) := by
    have := integrableOn_bil (N.D r) y y
    refine this.congr_fun (fun σ _ => ?_) measurableSet_Ioi
    simp only [sq]
  have i2 : IntegrableOn (fun σ => (y ⬝ᵥ Pvec (N.D r) σ) ^ 2 * ((N.D r).init ⬝ᵥ Pvec (N.D r) σ) / denom (N.D r) σ ^ 2)
      (Ioi 0) := by
    refine (i0.const_mul (cw (N.D r) (N.D r).init)).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      have cg : Continuous fun σ => y ⬝ᵥ Pvec (N.D r) σ := by
        simp only [dotProduct]
        exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_Pvec (N.D r) k)
      have cqq : Continuous fun σ => (N.D r).init ⬝ᵥ Pvec (N.D r) σ := by
        simp only [dotProduct]
        exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_Pvec (N.D r) k)
      exact ((cg.pow 2).mul cqq).continuousOn.div ((continuous_denom (N.D r)).pow 2).continuousOn
        (fun σ hσ => (pow_pos (denom_pos (N.D r) (le_of_lt hσ)) 2).ne')
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun σ hσ => ?_)
      have hσ' : (0:ℝ) ≤ σ := le_of_lt hσ
      have hdp := denom_pos (N.D r) hσ'
      have hql := abs_dot_le (N.D r) (N.D r).init hσ'
      have hqn : 0 ≤ (N.D r).init ⬝ᵥ Pvec (N.D r) σ := by
        simp only [dotProduct]
        exact Finset.sum_nonneg fun k _ => mul_nonneg ((N.D r).init_nonneg k) (Pvec_nonneg (N.D r) hσ' k)
      rw [abs_of_nonneg hqn] at hql
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [div_le_iff₀ (by positivity)]
      calc (y ⬝ᵥ Pvec (N.D r) σ) ^ 2 * ((N.D r).init ⬝ᵥ Pvec (N.D r) σ)
          ≤ (y ⬝ᵥ Pvec (N.D r) σ) ^ 2 * (cw (N.D r) (N.D r).init * denom (N.D r) σ) :=
            mul_le_mul_of_nonneg_left hql (sq_nonneg _)
        _ = cw (N.D r) (N.D r).init * ((y ⬝ᵥ Pvec (N.D r) σ) ^ 2 / denom (N.D r) σ) * denom (N.D r) σ ^ 2 := by field_simp
  have hmono : (1 / Kc (N.D r)) * ∫ σ in Ioi 0, (y ⬝ᵥ Pvec (N.D r) σ) ^ 2 / denom (N.D r) σ ≤
      ∫ σ in Ioi 0, (y ⬝ᵥ Pvec (N.D r) σ) ^ 2 * ((N.D r).init ⬝ᵥ Pvec (N.D r) σ) / denom (N.D r) σ ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (i0.const_mul _) i2 measurableSet_Ioi fun σ hσ => ?_
    have hσ' : (0:ℝ) ≤ σ := le_of_lt hσ
    have hdp := denom_pos (N.D r) hσ'
    have hle := denom_le_Kc (N.D r) hσ'
    have hq : denom (N.D r) σ / Kc (N.D r) ≤ (N.D r).init ⬝ᵥ Pvec (N.D r) σ := by rw [div_le_iff₀ hK]; linarith
    calc 1 / Kc (N.D r) * ((y ⬝ᵥ Pvec (N.D r) σ) ^ 2 / denom (N.D r) σ)
        = (y ⬝ᵥ Pvec (N.D r) σ) ^ 2 * (denom (N.D r) σ / Kc (N.D r)) / denom (N.D r) σ ^ 2 := by field_simp
      _ ≤ _ := by gcongr
  have h0 : 0 ≤ (y ⬝ᵥ Pvec (N.D r) 0) ^ 2 / denom (N.D r) 0 := by
    have := denom_pos (N.D r) (le_refl 0); positivity
  have e : 1 / (2 * Kc (N.D r)) * (N.κ r / N.lam0 r * ∫ σ in Ioi 0, (y ⬝ᵥ Pvec (N.D r) σ) ^ 2 / denom (N.D r) σ)
      = N.κ r / N.lam0 r * ((1/2) * ((1 / Kc (N.D r)) * ∫ σ in Ioi 0, (y ⬝ᵥ Pvec (N.D r) σ) ^ 2 / denom (N.D r) σ)) := by
    field_simp
  rw [e]
  apply mul_le_mul_of_nonneg_left _ hcoef.le
  linarith

lemma dot_blockDiag {L R : ℕ} (N : BWNetwork L R) (A : ∀ r, Matrix (Phase (N.D r)) (Phase (N.D r)) ℝ)
    (y z : Idx N → ℝ) :
    y ⬝ᵥ (blockDiagonal' A *ᵥ z) = ∑ r, (fun k => y ⟨r, k⟩) ⬝ᵥ (A r *ᵥ fun k => z ⟨r, k⟩) := by
  rw [dotProduct, Fintype.sum_sigma]
  apply Finset.sum_congr rfl; intro r _
  rw [dotProduct]
  apply Finset.sum_congr rfl; intro k _
  rw [blockDiagonal'_mulVec_apply]

theorem prop_P2_proof {L R : ℕ} (N : BWNetwork L R)
    (hH01 : ∀ ℓ r, N.H ℓ r = 0 ∨ N.H ℓ r = 1)
    (hκ : ∀ r, 0 < N.κ r) (hlam0 : ∀ r, 0 < N.lam0 r) (x : (Fin R → ℕ) → Fin R → ℝ) :
    ∃ ηmin : ℝ, 0 < ηmin ∧ ∀ (n : State N) (ℓ : Fin L),
      kappaMin N * ηmin * msq N (bvec N ℓ - bhat N x n ℓ) ≤
        mInner N (bvec N ℓ - bhat N x n ℓ) ((-Sfull N)ᵀ *ᵥ (rho0 N - nx N x n)) := by
  set K := ∑ r, Kc (N.D r) + 1 with hK
  have hKr : ∀ r, Kc (N.D r) ≤ K := fun r => by
    have := Finset.single_le_sum (f := fun r => Kc (N.D r)) (fun r _ => (Kc_pos (N.D r)).le)
      (Finset.mem_univ r)
    linarith
  have hKpos : 0 < K := by
    have := Finset.sum_nonneg (fun r (_ : r ∈ Finset.univ) => (Kc_pos (N.D r)).le); linarith
  refine ⟨1 / (2 * K), by positivity, ?_⟩
  intro n ℓ
  set v := rho0 N - nx N x n with hv
  have hw : bvec N ℓ - bhat N x n ℓ = fun i => (N.H ℓ i.1 / N.κ i.1) * v i := by
    funext i; simp only [hv, bvec, bhat, Pi.sub_apply]; ring
  rw [hw, msq, mInner, mInner, mulVec_mulVec, Mfull_mul_negSfullT, Mfull, dot_blockDiag,
    dot_blockDiag, Finset.mul_sum]
  apply Finset.sum_le_sum; intro r _
  set vr : Phase (N.D r) → ℝ := fun k => v ⟨r, k⟩ with hvr
  have e1 : (fun k => N.H ℓ (⟨r, k⟩ : Idx N).1 / N.κ (⟨r, k⟩ : Idx N).1 * v ⟨r, k⟩) =
      (N.H ℓ r / N.κ r) • vr := by
    funext k; simp [hvr]
  simp only [e1, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, ← mulVec_mulVec]
  have k6 := key6 N hκ hlam0 r vr
  have q0 := Mr_quad_nonneg N hκ hlam0 r vr
  have hkr := hκ r
  have hkmin : kappaMin N ≤ N.κ r := ciInf_le (Finite.bddBelow_range _) r
  have hη : 1 / (2 * K) ≤ 1 / (2 * Kc (N.D r)) := by
    have := Kc_pos (N.D r)
    apply one_div_le_one_div_of_le (by positivity); linarith [hKr r]
  rcases hH01 ℓ r with h | h
  · rw [h]; simp
  · rw [h]
    have hk1 : kappaMin N * (1 / (2 * K)) ≤ N.κ r * (1 / (2 * Kc (N.D r))) := by
      calc kappaMin N * (1 / (2 * K)) ≤ N.κ r * (1 / (2 * K)) :=
            mul_le_mul_of_nonneg_right hkmin (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left hη hkr.le
    have : kappaMin N * (1 / (2 * K)) * (1 / N.κ r * (1 / N.κ r * (vr ⬝ᵥ (Mr N r *ᵥ vr)))) ≤
        1 / N.κ r * ((1 / (2 * Kc (N.D r))) * (vr ⬝ᵥ (Mr N r *ᵥ vr))) := by
      have e : kappaMin N * (1 / (2 * K)) * (1 / N.κ r * (1 / N.κ r * (vr ⬝ᵥ (Mr N r *ᵥ vr)))) =
          (1 / N.κ r) * ((kappaMin N * (1 / (2 * K))) / N.κ r * (vr ⬝ᵥ (Mr N r *ᵥ vr))) := by ring
      rw [e]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ q0
      rw [div_le_iff₀ hkr]; linarith
    calc _ ≤ 1 / N.κ r * ((1 / (2 * Kc (N.D r))) * (vr ⬝ᵥ (Mr N r *ᵥ vr))) := this
      _ ≤ _ := mul_le_mul_of_nonneg_left k6 (by positivity)

end HTInsensBW.PhaseType



namespace HTInsensBW.PhaseType
open Matrix Real Filter Topology MeasureTheory Set

lemma tendsto_pow_exp_neg' {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Tendsto (fun σ : ℝ => σ ^ n * Real.exp (-(a * σ))) atTop (𝓝 0) := by
  have h1 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp (tendsto_id.const_mul_atTop ha)
  have h2 := h1.const_mul ((a ^ n)⁻¹)
  rw [mul_zero] at h2
  refine h2.congr fun σ => ?_
  simp only [Function.comp, id, mul_pow]
  have : a ^ n ≠ 0 := pow_ne_zero _ ha.ne'
  field_simp

lemma exp_poly_indep {B : Type*} [Fintype B] (μ : B → ℝ) (hμ : Function.Injective μ)
    (s : B → Finset ℕ) (c : B → ℕ → ℝ)
    (h : ∀ σ : ℝ, 0 < σ → ∑ b, ∑ n ∈ s b, c b n * σ ^ n * Real.exp (-(μ b * σ)) = 0) :
    ∀ b, ∀ n ∈ s b, c b n = 0 := by
  classical
  by_contra hne
  push Not at hne
  set T := Finset.univ.filter (fun b => ∃ n ∈ s b, c b n ≠ 0) with hT
  have hTne : T.Nonempty := by
    obtain ⟨b, n, hn, hc⟩ := hne
    exact ⟨b, by simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨n, hn, hc⟩⟩
  obtain ⟨b0, hb0T, hb0min⟩ := T.exists_min_image μ hTne
  have hb0 : ((s b0).filter (fun n => c b0 n ≠ 0)).Nonempty := by
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hb0T
    obtain ⟨n, hn, hc⟩ := hb0T
    exact ⟨n, by simp [hn, hc]⟩
  set d := ((s b0).filter (fun n => c b0 n ≠ 0)).max' hb0 with hd
  have hdmem : d ∈ (s b0).filter (fun n => c b0 n ≠ 0) := Finset.max'_mem _ hb0
  simp only [Finset.mem_filter] at hdmem
  have hdmax : ∀ n ∈ s b0, c b0 n ≠ 0 → n ≤ d := fun n hn hc =>
    Finset.le_max' _ n (by simp [hn, hc])
  let F : ℝ → ℝ := fun σ => ∑ b, ∑ n ∈ s b,
    c b n * (σ ^ n * (σ⁻¹) ^ d * Real.exp (-((μ b - μ b0) * σ)))
  have hF0 : ∀ σ, 0 < σ → F σ = 0 := by
    intro σ hσ
    have h0 := h σ hσ
    have e : F σ = Real.exp (μ b0 * σ) * (σ⁻¹) ^ d *
        ∑ b, ∑ n ∈ s b, c b n * σ ^ n * Real.exp (-(μ b * σ)) := by
      simp only [F, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b _; apply Finset.sum_congr rfl; intro n _
      rw [show -((μ b - μ b0) * σ) = μ b0 * σ + -(μ b * σ) by ring, Real.exp_add]; ring
    rw [e, h0, mul_zero]
  have hFlim : Tendsto F atTop (𝓝 (c b0 d)) := by
    have hsum : c b0 d = ∑ b, ∑ n ∈ s b, (if b = b0 ∧ n = d then c b n else 0) := by
      rw [Finset.sum_eq_single b0]
      · rw [Finset.sum_eq_single d]
        · simp
        · intro n _ hn; simp [hn]
        · intro hd'; exact absurd hdmem.1 hd'
      · intro b _ hb; apply Finset.sum_eq_zero; intro n _; simp [hb]
      · simp
    rw [hsum]
    apply tendsto_finsetSum; intro b _
    apply tendsto_finsetSum; intro n hn
    by_cases hc : c b n = 0
    · simp only [hc, zero_mul, ite_self]
      exact tendsto_const_nhds
    · by_cases hb : b = b0
      · subst hb
        have hnd : n ≤ d := hdmax n hn hc
        simp only [sub_self, zero_mul, neg_zero, Real.exp_zero, mul_one]
        rcases lt_or_eq_of_le hnd with hlt | heq
        · rw [if_neg (by omega)]
          have h1 : Tendsto (fun σ : ℝ => c b n * (σ⁻¹) ^ (d - n)) atTop (𝓝 0) := by
            have := (tendsto_inv_atTop_zero.pow (d - n)).const_mul (c b n)
            rwa [zero_pow (by omega), mul_zero] at this
          refine h1.congr' ?_
          filter_upwards [eventually_gt_atTop (0:ℝ)] with σ hσ
          congr 1
          have : d = (d - n) + n := by omega
          rw [this, pow_add, show d - n + n - n = d - n by omega]
          rw [inv_pow σ n]
          field_simp
        · subst heq
          rw [if_pos (by simp)]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_gt_atTop (0:ℝ)] with σ hσ
          rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hσ.ne'), mul_one]
      · rw [if_neg (fun h => hb h.1)]
        have hbT : b ∈ T := by
          simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨n, hn, hc⟩
        have hle := hb0min b hbT
        have hne' : μ b ≠ μ b0 := fun h => hb (hμ h)
        have ha : 0 < μ b - μ b0 := by
          rcases lt_or_eq_of_le hle with h' | h'
          · linarith
          · exact absurd h'.symm hne'
        have h1 := (tendsto_pow_exp_neg' ha n).mul (tendsto_inv_atTop_zero.pow d)
        rw [zero_mul] at h1
        have h2 := h1.const_mul (c b n)
        rw [mul_zero] at h2
        refine h2.congr fun σ => ?_
        ring
  have hev : F =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [eventually_gt_atTop 0] with σ hσ using hF0 σ hσ
  have := tendsto_nhds_unique (hFlim.congr' hev) tendsto_const_nhds
  exact hdmem.2 this

lemma dot_Pvec_eq (D : PhaseTypeD) (y : Phase D → ℝ) (σ : ℝ) :
    y ⬝ᵥ Pvec D σ = ∑ b, ∑ n ∈ Finset.range (D.len b),
      ((∑ i : Fin (D.len b), if n < D.len b - i then y ⟨b, i⟩ else 0) *
        (D.rate b) ^ n / n.factorial) * σ ^ n * Real.exp (-(D.rate b * σ)) := by
  rw [dotProduct, Fintype.sum_sigma]
  apply Finset.sum_congr rfl; intro b _
  simp only [Pvec_eq, erl]
  have hr : ∀ i : Fin (D.len b), ∑ n ∈ Finset.range (D.len b - i),
      (D.rate b * σ) ^ n / (n.factorial : ℝ) = ∑ n ∈ Finset.range (D.len b),
        if n < D.len b - i then (D.rate b * σ) ^ n / (n.factorial : ℝ) else 0 := by
    intro i; rw [← Finset.sum_filter]; congr 1; ext n; simp; omega
  simp_rw [hr, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro n _
  rw [Finset.sum_div, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  split_ifs
  · rw [mul_pow]; ring
  · simp

lemma vec_zero_of_sums (m : ℕ) (y : Fin m → ℝ)
    (h : ∀ n < m, (∑ i : Fin m, if n < m - i then y i else 0) = 0) : y = 0 := by
  have key : ∀ k : ℕ, ∀ i : Fin m, (i:ℕ) = k → y i = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hik
      have hi := i.2
      have hs := h (m - 1 - i) (by omega)
      rw [Finset.sum_eq_single i] at hs
      · rwa [if_pos (by omega)] at hs
      · intro i' _ hi'
        split_ifs with hc
        · have : (i':ℕ) < i := by
            have : (i':ℕ) ≠ i := fun h => hi' (Fin.ext h)
            omega
          exact ih i' (by omega) i' rfl
        · rfl
      · simp
  funext i; exact key i i rfl

lemma dot_Pvec_ne_zero (D : PhaseTypeD) {y : Phase D → ℝ} (hy : y ≠ 0) :
    ∃ σ, 0 < σ ∧ y ⬝ᵥ Pvec D σ ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply hy
  have hc := exp_poly_indep D.rate D.rate_inj (fun b => Finset.range (D.len b))
    (fun b n => (∑ i : Fin (D.len b), if n < D.len b - i then y ⟨b, i⟩ else 0) *
        (D.rate b) ^ n / n.factorial)
    (fun σ hσ => by rw [← dot_Pvec_eq]; exact hcon σ hσ)
  funext ⟨b, i⟩
  have hb := vec_zero_of_sums (D.len b) (fun i => y ⟨b, i⟩) (fun n hn => by
    have := hc b n (Finset.mem_range.mpr hn)
    have hμ : (D.rate b) ^ n / (n.factorial : ℝ) ≠ 0 := by
      have := D.rate_pos b; positivity
    rw [mul_div_assoc] at this
    exact (mul_eq_zero.mp this).resolve_right hμ)
  exact congrFun hb i

lemma integral_sq_pos (D : PhaseTypeD) {y : Phase D → ℝ} (hy : y ≠ 0) :
    0 < ∫ σ in Ioi 0, (y ⬝ᵥ Pvec D σ) * (y ⬝ᵥ Pvec D σ) / denom D σ := by
  obtain ⟨σ0, hσ0, hg0⟩ := dot_Pvec_ne_zero D hy
  have cg : Continuous fun σ => y ⬝ᵥ Pvec D σ := by
    simp only [dotProduct]
    exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_Pvec D k)
  have hint := integrableOn_bil D y y
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint]
  · set U := Ioi (0:ℝ) ∩ (fun σ => y ⬝ᵥ Pvec D σ) ⁻¹' {0}ᶜ with hU
    have hUo : IsOpen U := isOpen_Ioi.inter (isOpen_compl_singleton.preimage cg)
    have hUne : U.Nonempty := ⟨σ0, hσ0, hg0⟩
    have hsub : U ⊆ Function.support (fun σ => (y ⬝ᵥ Pvec D σ) * (y ⬝ᵥ Pvec D σ) / denom D σ) ∩ Ioi 0 := by
      intro σ ⟨h1, h2⟩
      refine ⟨?_, h1⟩
      simp only [Function.mem_support]
      have := (denom_pos D (le_of_lt h1)).ne'
      simp only [mem_preimage, mem_compl_iff, mem_singleton_iff] at h2
      exact div_ne_zero (mul_ne_zero h2 h2) this
    exact lt_of_lt_of_le (hUo.measure_pos volume hUne) (measure_mono hsub)
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun σ hσ => ?_)
    have := denom_pos D (le_of_lt hσ)
    have := mul_self_nonneg (y ⬝ᵥ Pvec D σ)
    simp only [Pi.zero_apply]
    positivity

lemma Mr_isHermitian {L R : ℕ} (N : BWNetwork L R) (r : Fin R) : (Mr N r).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  ext k₁ k₂; simp only [transpose_apply, Mr, Matrix.of_apply, Mintegrand, mul_comm]

lemma Mr_posDef {L R : ℕ} (N : BWNetwork L R) (hκ : ∀ r, 0 < N.κ r)
    (hlam0 : ∀ r, 0 < N.lam0 r) (r : Fin R) : (Mr N r).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (Mr_isHermitian N r) fun y hy => ?_
  rw [star_trivial, dot_Mr_mulVec]
  exact mul_pos (div_pos (hκ r) (hlam0 r)) (integral_sq_pos (N.D r) hy)

theorem lemma_11_proof {L R : ℕ} (N : BWNetwork L R)
    (hκ : ∀ r, 0 < N.κ r) (hlam0 : ∀ r, 0 < N.lam0 r) :
    (∀ r, (∀ k₁ k₂ : Phase (N.D r),
        IntegrableOn (Mintegrand (N.D r) k₁ k₂) (Set.Ioi (0 : ℝ))) ∧ (Mr N r).PosDef) ∧
      (Mfull N).PosDef := by
  refine ⟨fun r => ⟨fun k₁ k₂ => Mintegrand_integrableOn (N.D r) k₁ k₂, Mr_posDef N hκ hlam0 r⟩, ?_⟩
  have hH : (Mfull N).IsHermitian := by
    rw [IsHermitian, Mfull, blockDiagonal'_conjTranspose]
    congr 1; funext r; exact Mr_isHermitian N r
  refine PosDef.of_dotProduct_mulVec_pos hH fun y hy => ?_
  rw [star_trivial, Mfull, dot_blockDiag]
  have : ∃ r, (fun k => y ⟨r, k⟩) ≠ 0 := by
    by_contra hc; push Not at hc
    apply hy; funext ⟨r, k⟩; exact congrFun (hc r) k
  obtain ⟨r0, hr0⟩ := this
  have hpos : 0 < (fun k => y ⟨r0, k⟩) ⬝ᵥ (Mr N r0 *ᵥ fun k => y ⟨r0, k⟩) := by
    have := (Mr_posDef N hκ hlam0 r0).dotProduct_mulVec_pos hr0
    rwa [star_trivial] at this
  calc (0:ℝ) < (fun k => y ⟨r0, k⟩) ⬝ᵥ (Mr N r0 *ᵥ fun k => y ⟨r0, k⟩) := hpos
    _ ≤ _ := Finset.single_le_sum (f := fun r => (fun k => y ⟨r, k⟩) ⬝ᵥ (Mr N r *ᵥ fun k => y ⟨r, k⟩))
        (fun r _ => Mr_quad_nonneg N hκ hlam0 r _) (Finset.mem_univ r0)

end HTInsensBW.PhaseType


open HTInsensBW.PhaseType Matrix MeasureTheory

theorem solution {L R : ℕ} (N : BWNetwork L R)
    (hκ : ∀ r, 0 < N.κ r) (hlam0 : ∀ r, 0 < N.lam0 r) :
    (∀ r, (∀ k₁ k₂ : Phase (N.D r),
        IntegrableOn (Mintegrand (N.D r) k₁ k₂) (Set.Ioi (0 : ℝ))) ∧ (Mr N r).PosDef) ∧
      (Mfull N).PosDef := by
  exact lemma_11_proof N hκ hlam0
