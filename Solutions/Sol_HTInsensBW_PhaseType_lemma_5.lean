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


open HTInsensBW.PhaseType Matrix MeasureTheory

theorem solution {L R : ℕ} (N : BWNetwork L R)
    (hκ : ∀ r, 0 < N.κ r) (hlam0 : ∀ r, 0 < N.lam0 r) :
    ∀ r, (1 / N.κ r) • (phaseLoad (N.D r) (N.lam0 r) ᵥ* (Mr N r * (-subgen (N.D r))ᵀ)) =
      fun _ => (1 : ℝ) := by
  exact lemma_5_proof N hκ hlam0
