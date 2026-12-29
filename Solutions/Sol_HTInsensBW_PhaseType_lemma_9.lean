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



namespace HTInsensBW.PhaseType
open Filter Topology

section General
variable {S J : Type*} [Fintype J] [DecidableEq S]

lemma rep_fun_eq (t : J → S) (w : J → ℝ) (f : S → ℝ) :
    (fun s => (∑ j, if s = t j then w j else 0) * f s) =
      fun s => ∑ j, (if s = t j then w j * f (t j) else 0) := by
  funext s; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _
  split_ifs with h
  · rw [h]
  · simp

lemma summable_rep (t : J → S) (w : J → ℝ) (f : S → ℝ) :
    Summable (fun s => (∑ j, if s = t j then w j else 0) * f s) := by
  rw [rep_fun_eq]
  exact summable_sum fun j _ => (hasSum_ite_eq (t j) (w j * f (t j))).summable

lemma tsum_rep (t : J → S) (w : J → ℝ) (f : S → ℝ) :
    ∑' s, (∑ j, if s = t j then w j else 0) * f s = ∑ j, w j * f (t j) := by
  rw [rep_fun_eq, Summable.tsum_finsetSum (fun j _ => (hasSum_ite_eq (t j) _).summable)]
  apply Finset.sum_congr rfl; intro j _
  exact tsum_ite_eq (t j) (fun _ => w j * f (t j))

lemma stat_bounded (q : S → S → ℝ) (t : S → J → S) (w : S → J → ℝ)
    (hrep : ∀ s s', q s s' = ∑ j, if s' = t s j then w s j else 0)
    (hw : ∀ s j, 0 ≤ w s j) (Q : ℝ) (hQ : ∀ s, ∑ j, w s j ≤ Q)
    (π : S → ℝ) (hπ : IsStationary q π) (V : S → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hV : ∀ s, |V s| ≤ B) :
    ∑' s, π s * ∑ j, w s j * (V (t s j) - V s) = 0 := by
  obtain ⟨hπ0, hπ1, hbal⟩ := hπ
  have hπs : Summable π := hπ1.summable
  have hq0 : ∀ s s', 0 ≤ q s s' := fun s s' => by
    rw [hrep]; exact Finset.sum_nonneg fun j _ => by split_ifs; exacts [hw s j, le_rfl]
  have hout : ∀ s, ∑' s', q s s' = ∑ j, w s j := fun s => by
    have := tsum_rep (t s) (w s) (fun _ => 1)
    simp only [mul_one] at this
    simp_rw [hrep]; exact this
  have hV' : ∀ s, ∑' s', q s s' * V s' = ∑ j, w s j * V (t s j) := fun s => by
    simp_rw [hrep]; exact tsum_rep _ _ _
  have hP : Summable (fun p : S × S => π p.1 * q p.1 p.2) := by
    rw [summable_prod_of_nonneg (fun p => mul_nonneg (hπ0 _) (hq0 _ _))]
    refine ⟨fun s => ?_, ?_⟩
    · have := summable_rep (t s) (w s) (fun _ => 1)
      simp only [mul_one] at this
      simp_rw [hrep]; exact this.mul_left (π s)
    · simp_rw [tsum_mul_left, hout]
      exact Summable.of_nonneg_of_le
        (fun s => mul_nonneg (hπ0 s) (Finset.sum_nonneg fun j _ => hw s j))
        (fun s => mul_le_mul_of_nonneg_left (hQ s) (hπ0 s)) (hπs.mul_right Q)
  have hF : Summable (Function.uncurry fun s s' => π s * q s s' * V s') := by
    refine Summable.of_norm_bounded (hP.mul_right B) fun p => ?_
    simp only [Function.uncurry, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hπ0 _),
      abs_of_nonneg (hq0 _ _)]
    exact mul_le_mul_of_nonneg_left (hV _) (mul_nonneg (hπ0 _) (hq0 _ _))
  have e1 : ∑' s, π s * ∑ j, w s j * V (t s j) = ∑' s, π s * V s * ∑ j, w s j := by
    calc ∑' s, π s * ∑ j, w s j * V (t s j) = ∑' s, ∑' s', π s * q s s' * V s' := by
          congr 1; funext s; rw [← hV', ← tsum_mul_left]; congr 1; funext s'; ring
      _ = ∑' s', ∑' s, π s * q s s' * V s' := hF.tsum_comm.symm
      _ = ∑' s', V s' * (π s' * ∑' k, q s' k) := by
          congr 1; funext s'; rw [hbal s', ← tsum_mul_left]; congr 1; funext s; ring
      _ = ∑' s, π s * V s * ∑ j, w s j := by congr 1; funext s; rw [hout]; ring
  have hbd : ∀ s, |∑ j, w s j * V (t s j)| ≤ B * Q := fun s => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |w s j * V (t s j)| ≤ ∑ j, w s j * B := Finset.sum_le_sum fun j _ => by
          rw [abs_mul, abs_of_nonneg (hw s j)]; exact mul_le_mul_of_nonneg_left (hV _) (hw s j)
      _ = B * ∑ j, w s j := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
      _ ≤ B * Q := mul_le_mul_of_nonneg_left (hQ s) hB
  have s1 : Summable fun s => π s * ∑ j, w s j * V (t s j) := by
    refine Summable.of_norm_bounded (hπs.mul_right (B * Q)) fun s => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hπ0 s)]
    exact mul_le_mul_of_nonneg_left (hbd s) (hπ0 s)
  have s2 : Summable fun s => π s * V s * ∑ j, w s j := by
    refine Summable.of_norm_bounded (hπs.mul_right (B * Q)) fun s => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hπ0 s),
      abs_of_nonneg (Finset.sum_nonneg fun j _ => hw s j), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hV s) (hQ s)
      (Finset.sum_nonneg fun j _ => hw s j) hB) (hπ0 s)
  have e2 : (fun s => π s * ∑ j, w s j * (V (t s j) - V s)) =
      fun s => π s * ∑ j, w s j * V (t s j) - π s * V s * ∑ j, w s j := by
    funext s; rw [mul_assoc, ← mul_sub]; congr 1
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intros; ring
  rw [e2, s1.tsum_sub s2, e1, sub_self]

lemma clamp_lip (M a b : ℝ) : |max (-M) (min a M) - max (-M) (min b M)| ≤ |a - b| := by
  rcases le_total a b with h | h
  · rw [abs_sub_comm, abs_of_nonneg (by
      exact sub_nonneg.mpr (max_le_max le_rfl (min_le_min h le_rfl))), abs_sub_comm,
      abs_of_nonneg (by linarith)]
    rcases le_total b M with h1 | h1 <;> rcases le_total a M with h2 | h2 <;>
      simp only [min_eq_left, min_eq_right, h1, h2] <;>
      rcases le_total (-M) a with h3 | h3 <;> rcases le_total (-M) b with h4 | h4 <;>
      rcases le_total (-M) M with h5 | h5 <;>
      simp only [max_eq_left, max_eq_right, h3, h4, h5] <;> linarith
  · rw [abs_of_nonneg (by
      exact sub_nonneg.mpr (max_le_max le_rfl (min_le_min h le_rfl))),
      abs_of_nonneg (by linarith)]
    rcases le_total b M with h1 | h1 <;> rcases le_total a M with h2 | h2 <;>
      simp only [min_eq_left, min_eq_right, h1, h2] <;>
      rcases le_total (-M) a with h3 | h3 <;> rcases le_total (-M) b with h4 | h4 <;>
      rcases le_total (-M) M with h5 | h5 <;>
      simp only [max_eq_left, max_eq_right, h3, h4, h5] <;> linarith

lemma stat_drift_zero (q : S → S → ℝ) (t : S → J → S) (w : S → J → ℝ)
    (hrep : ∀ s s', q s s' = ∑ j, if s' = t s j then w s j else 0)
    (hw : ∀ s j, 0 ≤ w s j) (Q : ℝ) (hQ : ∀ s, ∑ j, w s j ≤ Q)
    (π : S → ℝ) (hπ : IsStationary q π) (V : S → ℝ) (A : ℝ) (hA0 : 0 ≤ A)
    (hA : ∀ s j, |V (t s j) - V s| ≤ A) :
    ∑' s, π s * ∑ j, w s j * (V (t s j) - V s) = 0 := by
  have hπs : Summable π := hπ.2.1.summable
  have hπ0 := hπ.1
  let VM : ℕ → S → ℝ := fun M s => max (-(M:ℝ)) (min (V s) M)
  have h0 : ∀ M : ℕ, ∑' s, π s * ∑ j, w s j * (VM M (t s j) - VM M s) = 0 := fun M =>
    stat_bounded q t w hrep hw Q hQ π hπ (VM M) M (Nat.cast_nonneg M) (fun s => by
      simp only [VM]
      rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by have := Nat.cast_nonneg (α := ℝ) M; linarith)
        (min_le_right _ _)⟩)
  have hVM : ∀ x : S, ∀ᶠ M : ℕ in atTop, VM M x = V x := fun x => by
    filter_upwards [eventually_ge_atTop (Nat.ceil |V x|)] with M hM
    have h1 : |V x| ≤ M := le_trans (Nat.le_ceil _) (by exact_mod_cast hM)
    rw [abs_le] at h1
    simp only [VM, min_eq_left h1.2, max_eq_right h1.1]
  have hlim : Tendsto (fun M : ℕ => ∑' s, π s * ∑ j, w s j * (VM M (t s j) - VM M s)) atTop
      (𝓝 (∑' s, π s * ∑ j, w s j * (V (t s j) - V s))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun s => π s * (Q * A))
      (hπs.mul_right _) (fun s => ?_) ?_
    · refine tendsto_const_nhds.congr' ?_
      have hall : ∀ᶠ M : ℕ in atTop, ∀ j, VM M (t s j) = V (t s j) :=
        Filter.eventually_all.mpr fun j => hVM (t s j)
      filter_upwards [hall, hVM s] with M h1 h2
      simp only [h1, h2]
    · refine Eventually.of_forall fun M s => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hπ0 s)]
      apply mul_le_mul_of_nonneg_left _ (hπ0 s)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j, |w s j * (VM M (t s j) - VM M s)| ≤ ∑ j, w s j * A :=
            Finset.sum_le_sum fun j _ => by
              rw [abs_mul, abs_of_nonneg (hw s j)]
              exact mul_le_mul_of_nonneg_left ((clamp_lip _ _ _).trans (hA s j)) (hw s j)
        _ = A * ∑ j, w s j := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
        _ ≤ A * Q := mul_le_mul_of_nonneg_left (hQ s) hA0
        _ = Q * A := by ring
  have := tendsto_nhds_unique (tendsto_const_nhds.congr fun M => (h0 M).symm) hlim
  exact this.symm

end General

end HTInsensBW.PhaseType



namespace HTInsensBW.PhaseType
open Matrix Filter Topology

variable {L R : ℕ}

abbrev JIdx (N : BWNetwork L R) : Type :=
  Idx N ⊕ ((Σ r : Fin R, Phase (N.D r) × Phase (N.D r)) ⊕ Idx N)

def tgt (N : BWNetwork L R) (n : State N) : JIdx N → State N
  | .inl i => addOne N n i
  | .inr (.inl ⟨r, k₁, k₂⟩) => addOne N (subOne N n ⟨r, k₁⟩) ⟨r, k₂⟩
  | .inr (.inr i) => subOne N n i

noncomputable def wgt (N : BWNetwork L R) (x : (Fin R → ℕ) → Fin R → ℝ) (ε : ℝ) (n : State N) :
    JIdx N → ℝ
  | .inl i => (1 - ε) * N.lam0 i.1 * (N.D i.1).init i.2
  | .inr (.inl ⟨r, k₁, k₂⟩) => if k₁ ≠ k₂ ∧ 0 < n ⟨r, k₁⟩ then
      (n ⟨r, k₁⟩ : ℝ) * x (routeCount N n) r * subgen (N.D r) k₁ k₂ else 0
  | .inr (.inr i) => if 0 < n i then (n i : ℝ) * x (routeCount N n) i.1 * exitRate (N.D i.1) i.2
      else 0

lemma addOne_ne (N : BWNetwork L R) (n : State N) (i : Idx N) : addOne N n i ≠ n := by
  intro h
  have := congrFun h i
  simp [addOne] at this

lemma subOne_ne (N : BWNetwork L R) (n : State N) (i : Idx N) (h : 0 < n i) : subOne N n i ≠ n := by
  intro h'
  have := congrFun h' i
  simp [subOne] at this; omega

lemma transfer_ne (N : BWNetwork L R) (n : State N) (i₁ i₂ : Idx N) (h12 : i₁ ≠ i₂)
    (h : 0 < n i₁) : addOne N (subOne N n i₁) i₂ ≠ n := by
  intro h'
  have := congrFun h' i₁
  simp [addOne, subOne, Function.update_apply, h12] at this; omega

lemma rates_rep (N : BWNetwork L R) (x : (Fin R → ℕ) → Fin R → ℝ) (ε : ℝ) (n n' : State N) :
    rates N x ε n n' = ∑ j, if n' = tgt N n j then wgt N x ε n j else 0 := by
  have hsplit : (∑ j, if n' = tgt N n j then wgt N x ε n j else 0) =
      (∑ i : Idx N, if n' = addOne N n i then (1 - ε) * N.lam0 i.1 * (N.D i.1).init i.2 else 0) +
      ((∑ r : Fin R, ∑ p : Phase (N.D r) × Phase (N.D r),
        if n' = addOne N (subOne N n ⟨r, p.1⟩) ⟨r, p.2⟩ then
          (if p.1 ≠ p.2 ∧ 0 < n ⟨r, p.1⟩ then
            (n ⟨r, p.1⟩ : ℝ) * x (routeCount N n) r * subgen (N.D r) p.1 p.2 else 0) else 0) +
      (∑ i : Idx N, if n' = subOne N n i then
        (if 0 < n i then (n i : ℝ) * x (routeCount N n) i.1 * exitRate (N.D i.1) i.2 else 0)
        else 0)) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) ?_ rfl)
    exact Fintype.sum_sigma _
  rw [hsplit]
  have hprod : ∀ r : Fin R, (∑ p : Phase (N.D r) × Phase (N.D r),
        if n' = addOne N (subOne N n ⟨r, p.1⟩) ⟨r, p.2⟩ then
          (if p.1 ≠ p.2 ∧ 0 < n ⟨r, p.1⟩ then
            (n ⟨r, p.1⟩ : ℝ) * x (routeCount N n) r * subgen (N.D r) p.1 p.2 else 0) else 0) =
      ∑ k₁ : Phase (N.D r), ∑ k₂ : Phase (N.D r),
        if n' = addOne N (subOne N n ⟨r, k₁⟩) ⟨r, k₂⟩ then
          (if k₁ ≠ k₂ ∧ 0 < n ⟨r, k₁⟩ then
            (n ⟨r, k₁⟩ : ℝ) * x (routeCount N n) r * subgen (N.D r) k₁ k₂ else 0) else 0 :=
    fun r => Fintype.sum_prod_type _
  simp only [hprod]
  have eB : ∀ r (k₁ k₂ : Phase (N.D r)),
      (if n' = addOne N (subOne N n ⟨r, k₁⟩) ⟨r, k₂⟩ then
        (if k₁ ≠ k₂ ∧ 0 < n ⟨r, k₁⟩ then
          (n ⟨r, k₁⟩ : ℝ) * x (routeCount N n) r * subgen (N.D r) k₁ k₂ else 0) else 0) =
      if k₁ ≠ k₂ ∧ 0 < n ⟨r, k₁⟩ ∧ n' = addOne N (subOne N n ⟨r, k₁⟩) ⟨r, k₂⟩ then
        (n ⟨r, k₁⟩ : ℝ) * x (routeCount N n) r * subgen (N.D r) k₁ k₂ else 0 := by
    intro r k₁ k₂; split_ifs <;> first | rfl | (exfalso; tauto)
  have eC : ∀ i : Idx N,
      (if n' = subOne N n i then
        (if 0 < n i then (n i : ℝ) * x (routeCount N n) i.1 * exitRate (N.D i.1) i.2 else 0)
        else 0) =
      if 0 < n i ∧ n' = subOne N n i then
        (n i : ℝ) * x (routeCount N n) i.1 * exitRate (N.D i.1) i.2 else 0 := by
    intro i; split_ifs <;> first | rfl | (exfalso; tauto)
  simp_rw [eB, eC]
  rw [rates]
  split_ifs with h
  · subst h
    have hA : ∀ i : Idx N, (if n' = addOne N n' i then (1 - ε) * N.lam0 i.1 * (N.D i.1).init i.2
        else 0) = 0 := fun i => if_neg (addOne_ne N n' i).symm
    have hB : ∀ r (k₁ k₂ : Phase (N.D r)), (if k₁ ≠ k₂ ∧ 0 < n' ⟨r, k₁⟩ ∧
        n' = addOne N (subOne N n' ⟨r, k₁⟩) ⟨r, k₂⟩ then
        (n' ⟨r, k₁⟩ : ℝ) * x (routeCount N n') r * subgen (N.D r) k₁ k₂ else 0) = 0 := by
      intro r k₁ k₂
      rw [if_neg]
      rintro ⟨h1, h2, h3⟩
      have h12 : (⟨r, k₁⟩ : Idx N) ≠ ⟨r, k₂⟩ := fun h => h1 (by
        simpa using h)
      exact transfer_ne N n' _ _ h12 h2 h3.symm
    have hC : ∀ i : Idx N, (if 0 < n' i ∧ n' = subOne N n' i then
        (n' i : ℝ) * x (routeCount N n') i.1 * exitRate (N.D i.1) i.2 else 0) = 0 := by
      intro i; rw [if_neg]; rintro ⟨h1, h2⟩; exact subOne_ne N n' i h1 h2.symm
    simp only [hA, hB, hC, Finset.sum_const_zero, add_zero]
  · rw [add_assoc]

lemma x_nonneg (N : BWNetwork L R) (x : (Fin R → ℕ) → Fin R → ℝ)
    (hx : ∀ m, IsWPFAllocation N m (x m)) (m : Fin R → ℕ) (r : Fin R) : 0 ≤ x m r := by
  rcases Nat.eq_zero_or_pos (m r) with h | h
  · rw [(hx m).1 r h]
  · exact ((hx m).2.1 r h).le

lemma subgen_nonneg_of_ne (D : PhaseTypeD) {k₁ k₂ : Phase D} (h : k₁ ≠ k₂) :
    0 ≤ subgen D k₁ k₂ := by
  obtain ⟨b₁, i₁⟩ := k₁
  obtain ⟨b₂, i₂⟩ := k₂
  simp only [subgen, Matrix.of_apply]
  split_ifs with h1 h2
  · obtain ⟨hb, hi⟩ := h1
    try simp only at hb hi
    subst hb
    exact absurd (congrArg (Sigma.mk b₁) (Fin.ext hi.symm)) h
  · exact (D.rate_pos _).le
  · exact le_rfl

lemma exitRate_eq (D : PhaseTypeD) (k : Phase D) :
    exitRate D k = ((-subgen D) *ᵥ fun _ => (1:ℝ)) k := by
  rw [exitRate]; simp only [mulVec, dotProduct, Matrix.neg_apply, mul_one]

lemma exitRate_nonneg (D : PhaseTypeD) (k : Phase D) : 0 ≤ exitRate D k := by
  obtain ⟨b, i⟩ := k
  rw [exitRate_eq, neg_subgen_eq, blockDiagonal'_mulVec_apply, smul_mulVec, Pi.smul_apply,
    smul_eq_mul, sub_mulVec, one_mulVec, Pi.sub_apply, shiftM_mulVec]
  apply mul_nonneg (D.rate_pos b).le
  split_ifs <;> norm_num

lemma wgt_nonneg (N : BWNetwork L R) (x : (Fin R → ℕ) → Fin R → ℝ)
    (hx : ∀ m, IsWPFAllocation N m (x m)) (hlam0 : ∀ r, 0 < N.lam0 r) {ε : ℝ} (hε1 : ε < 1)
    (n : State N) (j : JIdx N) : 0 ≤ wgt N x ε n j := by
  rcases j with i | ⟨r, k₁, k₂⟩ | i
  · simp only [wgt]
    exact mul_nonneg (mul_nonneg (by linarith) (hlam0 _).le) ((N.D i.1).init_nonneg _)
  · simp only [wgt]
    split_ifs with h
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (x_nonneg N x hx _ _))
        (subgen_nonneg_of_ne _ h.1)
    · exact le_rfl
  · simp only [wgt]
    split_ifs
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (x_nonneg N x hx _ _))
        (exitRate_nonneg _ _)
    · exact le_rfl

/-- the per-route bandwidth bound -/
lemma count_x_le (N : BWNetwork L R) (x : (Fin R → ℕ) → Fin R → ℝ)
    (hx : ∀ m, IsWPFAllocation N m (x m)) (hH01 : ∀ ℓ r, N.H ℓ r = 0 ∨ N.H ℓ r = 1)
    (hroute : ∀ r, ∃ ℓ, N.H ℓ r = 1) (hC : ∀ ℓ, 0 < N.C ℓ) (m : Fin R → ℕ) (r : Fin R) :
    (m r : ℝ) * x m r ≤ ∑ ℓ, N.C ℓ := by
  obtain ⟨ℓ, hℓ⟩ := hroute r
  have hfeas := (hx m).2.2.1 ℓ
  have hH0 : ∀ ℓ r, 0 ≤ N.H ℓ r := fun ℓ r => by rcases hH01 ℓ r with h | h <;> rw [h] <;> norm_num
  have h1 : N.H ℓ r * (m r : ℝ) * x m r ≤ ∑ r', N.H ℓ r' * (m r' : ℝ) * x m r' :=
    Finset.single_le_sum (f := fun r' => N.H ℓ r' * (m r' : ℝ) * x m r')
      (fun r' _ => mul_nonneg (mul_nonneg (hH0 _ _) (Nat.cast_nonneg _)) (x_nonneg N x hx _ _))
      (Finset.mem_univ r)
  rw [hℓ, one_mul] at h1
  have h2 : N.C ℓ ≤ ∑ ℓ, N.C ℓ :=
    Finset.single_le_sum (f := fun ℓ => N.C ℓ) (fun ℓ _ => (hC ℓ).le) (Finset.mem_univ ℓ)
  linarith

lemma coord_le_count (N : BWNetwork L R) (n : State N) (r : Fin R) (k : Phase (N.D r)) :
    n ⟨r, k⟩ ≤ routeCount N n r :=
  Finset.single_le_sum (f := fun k => n ⟨r, k⟩) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)

lemma wgt_sum_le (N : BWNetwork L R) (x : (Fin R → ℕ) → Fin R → ℝ)
    (hx : ∀ m, IsWPFAllocation N m (x m)) (hH01 : ∀ ℓ r, N.H ℓ r = 0 ∨ N.H ℓ r = 1)
    (hroute : ∀ r, ∃ ℓ, N.H ℓ r = 1) (hC : ∀ ℓ, 0 < N.C ℓ) (hlam0 : ∀ r, 0 < N.lam0 r)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ Q, ∀ n : State N, ∑ j, wgt N x ε n j ≤ Q := by
  set Cs := ∑ ℓ, N.C ℓ
  have hCs : 0 ≤ Cs := Finset.sum_nonneg fun ℓ _ => (hC ℓ).le
  refine ⟨∑ i : Idx N, N.lam0 i.1 * (N.D i.1).init i.2 +
    ((∑ p : (Σ r : Fin R, Phase (N.D r) × Phase (N.D r)), Cs * |subgen (N.D p.1) p.2.1 p.2.2|) +
    ∑ i : Idx N, Cs * |exitRate (N.D i.1) i.2|), fun n => ?_⟩
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hxle : ∀ (r : Fin R) (k : Phase (N.D r)), (n ⟨r, k⟩ : ℝ) * x (routeCount N n) r ≤ Cs := by
    intro r k
    have h1 := count_x_le N x hx hH01 hroute hC (routeCount N n) r
    have h2 : (n ⟨r, k⟩ : ℝ) ≤ routeCount N n r := by exact_mod_cast coord_le_count N n r k
    have := x_nonneg N x hx (routeCount N n) r
    nlinarith
  refine add_le_add (Finset.sum_le_sum fun i _ => ?_) (add_le_add (Finset.sum_le_sum fun p _ => ?_)
    (Finset.sum_le_sum fun i _ => ?_))
  · simp only [wgt]
    have := mul_nonneg (mul_nonneg hε0.le (hlam0 i.1).le) ((N.D i.1).init_nonneg i.2)
    have e : (1 - ε) * N.lam0 i.1 * (N.D i.1).init i.2 =
        N.lam0 i.1 * (N.D i.1).init i.2 - ε * N.lam0 i.1 * (N.D i.1).init i.2 := by ring
    linarith
  · obtain ⟨r, k₁, k₂⟩ := p
    simp only [wgt]
    split_ifs with h
    · rw [abs_of_nonneg (subgen_nonneg_of_ne _ h.1)]
      exact mul_le_mul_of_nonneg_right (hxle r k₁) (subgen_nonneg_of_ne _ h.1)
    · exact mul_nonneg hCs (abs_nonneg _)
  · simp only [wgt]
    split_ifs
    · rw [abs_of_nonneg (exitRate_nonneg _ _)]
      exact mul_le_mul_of_nonneg_right (hxle i.1 i.2) (exitRate_nonneg _ _)
    · exact mul_nonneg hCs (abs_nonneg _)

end HTInsensBW.PhaseType



namespace HTInsensBW.PhaseType
open Matrix Filter Topology

variable {L R : ℕ}

def linV (N : BWNetwork L R) (c : Idx N → ℝ) (n : State N) : ℝ := ∑ i, c i * (n i : ℝ)

lemma linV_addOne (N : BWNetwork L R) (c : Idx N → ℝ) (n : State N) (i : Idx N) :
    linV N c (addOne N n i) = linV N c n + c i := by
  have h : ∀ j, ((addOne N n i j : ℕ) : ℝ) = n j + if j = i then 1 else 0 := by
    intro j
    by_cases hj : j = i
    · subst hj; simp [addOne]
    · simp [addOne, Function.update_apply, hj]
  simp only [linV, h, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma linV_subOne (N : BWNetwork L R) (c : Idx N → ℝ) (n : State N) (i : Idx N) :
    linV N c (subOne N n i) = linV N c n - (if 0 < n i then c i else 0) := by
  have h : ∀ j, ((subOne N n i j : ℕ) : ℝ) = n j - if j = i then (if 0 < n i then 1 else 0)
      else 0 := by
    intro j
    by_cases hj : j = i
    · subst hj
      by_cases hp : 0 < n j
      · simp only [subOne, Function.update_self, if_true, hp]
        rw [Nat.cast_sub (by omega)]; simp
      · have : n j = 0 := by omega
        simp [subOne, this]
    · simp [subOne, Function.update_apply, hj]
  simp only [linV, h, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

noncomputable def gvec (N : BWNetwork L R) (r : Fin R) : Phase (N.D r) → ℝ :=
  Ginv (N.D r) *ᵥ fun _ => 1

noncomputable def cvec (N : BWNetwork L R) (ℓ : Fin L) : Idx N → ℝ :=
  fun i => N.H ℓ i.1 * gvec N i.1 i.2

lemma subgen_mulVec_G (D : PhaseTypeD) :
    subgen D *ᵥ (Ginv D *ᵥ fun _ => (1:ℝ)) = fun _ => -1 := by
  rw [mulVec_mulVec]
  have : subgen D * Ginv D = -1 := by
    rw [← neg_neg (subgen D), Matrix.neg_mul, neg_subgen_mul_Ginv]
  rw [this, Matrix.neg_mulVec, one_mulVec]
  rfl

lemma row_identity (D : PhaseTypeD) (g : Phase D → ℝ) (hg : subgen D *ᵥ g = fun _ => -1)
    (k₁ : Phase D) :
    ∑ k₂, subgen D k₁ k₂ * (g k₂ - g k₁) - exitRate D k₁ * g k₁ = -1 := by
  have e : ∑ k₂, subgen D k₁ k₂ * (g k₂ - g k₁) - exitRate D k₁ * g k₁ =
      ∑ k₂, subgen D k₁ k₂ * g k₂ := by
    rw [exitRate, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intros; ring
  rw [e]
  exact congrFun hg k₁

lemma meanSize_eq (D : PhaseTypeD) :
    meanSize D = D.init ⬝ᵥ (Ginv D *ᵥ fun _ => (1:ℝ)) := by
  rw [meanSize, inv_neg_subgen]

lemma drift_linV (N : BWNetwork L R) (x : (Fin R → ℕ) → Fin R → ℝ) (ε : ℝ) (n : State N)
    (ℓ : Fin L) (hℓ : ℓ ∈ critical N) :
    ∑ j, wgt N x ε n j * (linV N (cvec N ℓ) (tgt N n j) - linV N (cvec N ℓ) n) =
      unused N x n ℓ - ε * N.C ℓ := by
  set c := cvec N ℓ
  set V := linV N c n
  have hcrit : ∑ r, N.H ℓ r * routeLoad0 N r = N.C ℓ := (Finset.mem_filter.mp hℓ).2
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hA : ∑ i : Idx N, wgt N x ε n (Sum.inl i) * (linV N c (tgt N n (Sum.inl i)) - V) =
      (1 - ε) * ∑ r, N.H ℓ r * routeLoad0 N r := by
    simp only [wgt, tgt, linV_addOne, V, add_sub_cancel_left]
    rw [Fintype.sum_sigma, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r _
    rw [routeLoad0, meanSize_eq, dotProduct, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    simp only [c, cvec, gvec]; ring
  have hB : ∑ p : (Σ r : Fin R, Phase (N.D r) × Phase (N.D r)),
      wgt N x ε n (Sum.inr (Sum.inl p)) * (linV N c (tgt N n (Sum.inr (Sum.inl p))) - V) =
      ∑ r, x (routeCount N n) r * ∑ k₁ : Phase (N.D r), (n ⟨r, k₁⟩ : ℝ) *
        ∑ k₂ : Phase (N.D r), subgen (N.D r) k₁ k₂ * (c ⟨r, k₂⟩ - c ⟨r, k₁⟩) := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl; intro r _
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k₁ _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k₂ _
    simp only [wgt, tgt, linV_addOne, linV_subOne, V]
    by_cases h12 : k₁ = k₂
    · subst h12; simp
    by_cases hn : 0 < n ⟨r, k₁⟩
    · simp only [ne_eq, h12, not_false_eq_true, hn, and_self, if_true]; ring
    · have : n ⟨r, k₁⟩ = 0 := by omega
      simp [this]
  have hC : ∑ i : Idx N, wgt N x ε n (Sum.inr (Sum.inr i)) *
      (linV N c (tgt N n (Sum.inr (Sum.inr i))) - V) =
      ∑ r, x (routeCount N n) r * ∑ k₁ : Phase (N.D r), (n ⟨r, k₁⟩ : ℝ) *
        (-(exitRate (N.D r) k₁ * c ⟨r, k₁⟩)) := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl; intro r _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    simp only [wgt, tgt, linV_subOne, V]
    by_cases hn : 0 < n ⟨r, k⟩
    · simp only [hn, if_true]; ring
    · have : n ⟨r, k⟩ = 0 := by omega
      simp [this]
  rw [hA, hB, hC, ← Finset.sum_add_distrib]
  have hrow : ∀ r, x (routeCount N n) r * ∑ k₁ : Phase (N.D r), (n ⟨r, k₁⟩ : ℝ) *
        ∑ k₂ : Phase (N.D r), subgen (N.D r) k₁ k₂ * (c ⟨r, k₂⟩ - c ⟨r, k₁⟩) +
      x (routeCount N n) r * ∑ k₁ : Phase (N.D r), (n ⟨r, k₁⟩ : ℝ) *
        (-(exitRate (N.D r) k₁ * c ⟨r, k₁⟩)) =
      -(N.H ℓ r * (routeCount N n r : ℝ) * x (routeCount N n) r) := by
    intro r
    rw [← mul_add, ← Finset.sum_add_distrib]
    have hk : ∀ k₁ : Phase (N.D r), (n ⟨r, k₁⟩ : ℝ) *
        ∑ k₂ : Phase (N.D r), subgen (N.D r) k₁ k₂ * (c ⟨r, k₂⟩ - c ⟨r, k₁⟩) +
        (n ⟨r, k₁⟩ : ℝ) * (-(exitRate (N.D r) k₁ * c ⟨r, k₁⟩)) =
        (n ⟨r, k₁⟩ : ℝ) * (-(N.H ℓ r)) := by
      intro k₁
      rw [← mul_add]
      congr 1
      have := row_identity (N.D r) (gvec N r) (subgen_mulVec_G (N.D r)) k₁
      have e1 : ∑ k₂ : Phase (N.D r), subgen (N.D r) k₁ k₂ * (c ⟨r, k₂⟩ - c ⟨r, k₁⟩) =
          N.H ℓ r * ∑ k₂, subgen (N.D r) k₁ k₂ * (gvec N r k₂ - gvec N r k₁) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros
        simp only [c, cvec]; ring
      rw [e1]
      have e2 : c ⟨r, k₁⟩ = N.H ℓ r * gvec N r k₁ := rfl
      rw [e2]
      linear_combination (N.H ℓ r) * this
    simp_rw [hk]
    rw [routeCount, Nat.cast_sum, ← Finset.sum_mul]
    ring
  simp_rw [hrow]
  rw [unused, hcrit, Finset.sum_neg_distrib]
  ring

lemma linV_jump (N : BWNetwork L R) (c : Idx N → ℝ)
    (n : State N) (j : JIdx N) :
    |linV N c (tgt N n j) - linV N c n| ≤ 2 * ∑ i, |c i| := by
  have hs : ∀ i, |c i| ≤ ∑ i, |c i| := fun i =>
    Finset.single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hS : 0 ≤ ∑ i, |c i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hite : ∀ i, |(if 0 < n i then c i else 0)| ≤ ∑ i, |c i| := fun i => by
    split_ifs
    · exact hs i
    · simpa using hS
  rcases j with i | ⟨r, k₁, k₂⟩ | i
  · simp only [tgt, linV_addOne, add_sub_cancel_left]; linarith [hs i]
  · simp only [tgt, linV_addOne, linV_subOne]
    have e : linV N c n - (if 0 < n ⟨r, k₁⟩ then c ⟨r, k₁⟩ else 0) + c ⟨r, k₂⟩ - linV N c n =
        c ⟨r, k₂⟩ - (if 0 < n ⟨r, k₁⟩ then c ⟨r, k₁⟩ else 0) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    linarith [hs ⟨r, k₂⟩, hite ⟨r, k₁⟩]
  · simp only [tgt, linV_subOne, sub_sub_cancel_left, abs_neg]; linarith [hite i]

end HTInsensBW.PhaseType



namespace HTInsensBW.PhaseType
open Matrix Filter Topology

variable {L R : ℕ}

noncomputable def Gfull (N : BWNetwork L R) : Matrix (Idx N) (Idx N) ℝ :=
  blockDiagonal' fun r => Ginv (N.D r)

noncomputable def avec (N : BWNetwork L R) : Idx N → ℝ :=
  fun i => N.lam0 i.1 * (N.D i.1).init i.2

lemma row_gen (D : PhaseTypeD) (g : Phase D → ℝ) (k₁ : Phase D) :
    ∑ k₂, subgen D k₁ k₂ * (g k₂ - g k₁) - exitRate D k₁ * g k₁ = (subgen D *ᵥ g) k₁ := by
  rw [exitRate, Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp only [mulVec, dotProduct]
  apply Finset.sum_congr rfl; intros; ring

lemma drift_gen (N : BWNetwork L R) (x : (Fin R → ℕ) → Fin R → ℝ) (ε : ℝ) (n : State N)
    (c : Idx N → ℝ) :
    ∑ j, wgt N x ε n j * (linV N c (tgt N n j) - linV N c n) =
      (1 - ε) * (avec N ⬝ᵥ c) + nx N x n ⬝ᵥ (Sfull N *ᵥ c) := by
  set V := linV N c n
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hA : ∑ i : Idx N, wgt N x ε n (Sum.inl i) * (linV N c (tgt N n (Sum.inl i)) - V) =
      (1 - ε) * (avec N ⬝ᵥ c) := by
    simp only [wgt, tgt, linV_addOne, V, add_sub_cancel_left]
    rw [dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    simp only [avec]; ring
  have hB : ∑ p : (Σ r : Fin R, Phase (N.D r) × Phase (N.D r)),
      wgt N x ε n (Sum.inr (Sum.inl p)) * (linV N c (tgt N n (Sum.inr (Sum.inl p))) - V) =
      ∑ r, x (routeCount N n) r * ∑ k₁ : Phase (N.D r), (n ⟨r, k₁⟩ : ℝ) *
        ∑ k₂ : Phase (N.D r), subgen (N.D r) k₁ k₂ * (c ⟨r, k₂⟩ - c ⟨r, k₁⟩) := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl; intro r _
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k₁ _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k₂ _
    simp only [wgt, tgt, linV_addOne, linV_subOne, V]
    by_cases h12 : k₁ = k₂
    · subst h12; simp
    by_cases hn : 0 < n ⟨r, k₁⟩
    · simp only [ne_eq, h12, not_false_eq_true, hn, and_self, if_true]; ring
    · have : n ⟨r, k₁⟩ = 0 := by omega
      simp [this]
  have hC : ∑ i : Idx N, wgt N x ε n (Sum.inr (Sum.inr i)) *
      (linV N c (tgt N n (Sum.inr (Sum.inr i))) - V) =
      ∑ r, x (routeCount N n) r * ∑ k₁ : Phase (N.D r), (n ⟨r, k₁⟩ : ℝ) *
        (-(exitRate (N.D r) k₁ * c ⟨r, k₁⟩)) := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl; intro r _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    simp only [wgt, tgt, linV_subOne, V]
    by_cases hn : 0 < n ⟨r, k⟩
    · simp only [hn, if_true]; ring
    · have : n ⟨r, k⟩ = 0 := by omega
      simp [this]
  rw [hA, hB, hC, ← Finset.sum_add_distrib]
  congr 1
  rw [dotProduct, Fintype.sum_sigma]
  apply Finset.sum_congr rfl; intro r _
  rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k₁ _
  rw [← mul_add, Sfull, blockDiagonal'_mulVec_apply]
  have := row_gen (N.D r) (fun k => c ⟨r, k⟩) k₁
  simp only [nx]
  rw [← this]; ring

lemma Sfull_mul_Gfull (N : BWNetwork L R) : Sfull N * Gfull N = -1 := by
  rw [Sfull, Gfull, ← blockDiagonal'_mul, ← blockDiagonal'_one, ← blockDiagonal'_neg]
  congr 1; funext r
  have := neg_subgen_mul_Ginv (N.D r)
  rw [Matrix.neg_mul] at this
  rw [Pi.neg_apply, Pi.one_apply, ← this, neg_neg]

lemma avec_vecMul_Gfull (N : BWNetwork L R) : avec N ᵥ* Gfull N = rho0 N := by
  funext ⟨r, k⟩
  rw [Gfull, blockDiagonal'_vecMul_apply, rho0, phaseLoad, inv_neg_subgen]
  have : (fun k' => avec N ⟨r, k'⟩) = N.lam0 r • (N.D r).init := by
    funext k'; simp [avec]
  rw [this, smul_vecMul]

lemma nx_nonneg (N : BWNetwork L R) (x : (Fin R → ℕ) → Fin R → ℝ)
    (hx : ∀ m, IsWPFAllocation N m (x m)) (n : State N) (i : Idx N) : 0 ≤ nx N x n i :=
  mul_nonneg (Nat.cast_nonneg _) (x_nonneg N x hx _ _)

lemma nx_le (N : BWNetwork L R) (x : (Fin R → ℕ) → Fin R → ℝ)
    (hx : ∀ m, IsWPFAllocation N m (x m)) (hH01 : ∀ ℓ r, N.H ℓ r = 0 ∨ N.H ℓ r = 1)
    (hroute : ∀ r, ∃ ℓ, N.H ℓ r = 1) (hC : ∀ ℓ, 0 < N.C ℓ) (n : State N) (i : Idx N) :
    nx N x n i ≤ ∑ ℓ, N.C ℓ := by
  have h1 := count_x_le N x hx hH01 hroute hC (routeCount N n) i.1
  have h2 : (n i : ℝ) ≤ routeCount N n i.1 := by exact_mod_cast coord_le_count N n i.1 i.2
  have := x_nonneg N x hx (routeCount N n) i.1
  simp only [nx]
  nlinarith

theorem expect_nx (N : BWNetwork L R) (x : (Fin R → ℕ) → Fin R → ℝ)
    (hx : ∀ m, IsWPFAllocation N m (x m)) (hH01 : ∀ ℓ r, N.H ℓ r = 0 ∨ N.H ℓ r = 1)
    (hroute : ∀ r, ∃ ℓ, N.H ℓ r = 1) (hC : ∀ ℓ, 0 < N.C ℓ) (hlam0 : ∀ r, 0 < N.lam0 r)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (π : State N → ℝ) (hπ : IsStationary (rates N x ε) π)
    (i₀ : Idx N) :
    Summable (fun n => π n * nx N x n i₀) ∧ ∑' n, π n * nx N x n i₀ = (1 - ε) * rho0 N i₀ := by
  obtain ⟨Q, hQ⟩ := wgt_sum_le N x hx hH01 hroute hC hlam0 hε0 hε1
  have hπs : Summable π := hπ.2.1.summable
  have hπ0 := hπ.1
  have hS : Summable (fun n => π n * nx N x n i₀) := by
    refine Summable.of_norm_bounded (hπs.mul_right (∑ ℓ, N.C ℓ)) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hπ0 n), abs_of_nonneg (nx_nonneg N x hx n i₀)]
    exact mul_le_mul_of_nonneg_left (nx_le N x hx hH01 hroute hC n i₀) (hπ0 n)
  refine ⟨hS, ?_⟩
  set c := Gfull N *ᵥ Pi.single i₀ 1
  have h0 := stat_drift_zero (rates N x ε) (tgt N) (wgt N x ε) (rates_rep N x ε)
    (wgt_nonneg N x hx hlam0 hε1) Q hQ π hπ (linV N c) _
    (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    (fun s j => linV_jump N c s j)
  have hd : ∀ n, (1 - ε) * (avec N ⬝ᵥ c) + nx N x n ⬝ᵥ (Sfull N *ᵥ c) =
      (1 - ε) * rho0 N i₀ - nx N x n i₀ := by
    intro n
    simp only [c]
    rw [dotProduct_mulVec, avec_vecMul_Gfull, mulVec_mulVec, Sfull_mul_Gfull, neg_mulVec,
      one_mulVec, dotProduct_neg, dotProduct_single, dotProduct_single, mul_one, mul_one]
    ring
  simp_rw [drift_gen N x ε _ c, hd, mul_sub] at h0
  rw [(hπs.mul_right _).tsum_sub hS, tsum_mul_right, hπ.2.1.tsum_eq, one_mul] at h0
  linarith

end HTInsensBW.PhaseType



namespace HTInsensBW.PhaseType
open Matrix

variable {L R : ℕ}

noncomputable def Wm (N : BWNetwork L R) : Matrix (critical N) (critical N) ℝ :=
  Bs N * Mfull N * (Bs N)ᵀ

noncomputable def rhoR (N : BWNetwork L R) (r : Fin R) : Phase (N.D r) → ℝ :=
  phaseLoad (N.D r) (N.lam0 r)

noncomputable def phi (N : BWNetwork L R) (i : Idx N) : ℝ :=
  (rhoR N i.1 ᵥ* Mr N i.1) i.2 / N.κ i.1

def Hs (N : BWNetwork L R) : Matrix (critical N) (Fin R) ℝ := Matrix.of fun ℓ r => N.H ℓ.1 r

noncomputable def cR (N : BWNetwork L R) (r : Fin R) : ℝ :=
  ∑ k : Phase (N.D r), phi N ⟨r, k⟩ * rho0 N ⟨r, k⟩ / N.κ r

noncomputable def gam (N : BWNetwork L R) (r : Fin R) : ℝ :=
  ((Hs N)ᵀ * (Wm N)⁻¹ * Hs N) r r

lemma BsM_apply (N : BWNetwork L R) (ℓ : critical N) (i : Idx N) :
    (Bs N * Mfull N) ℓ i = phi N i * N.H ℓ.1 i.1 := by
  obtain ⟨r, k⟩ := i
  have e : (Bs N * Mfull N) ℓ ⟨r, k⟩ = (Bs N ℓ ᵥ* Mfull N) ⟨r, k⟩ := by
    simp only [Matrix.mul_apply, vecMul, dotProduct]
  rw [e, Mfull, blockDiagonal'_vecMul_apply]
  have hb : (fun k' => Bs N ℓ ⟨r, k'⟩) = (N.H ℓ.1 r / N.κ r) • rhoR N r := by
    funext k'; simp only [Bs, bvec, rho0, rhoR, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hb, smul_vecMul, Pi.smul_apply, smul_eq_mul, phi]
  ring

lemma BsM_single (N : BWNetwork L R) (i : Idx N) :
    Bs N *ᵥ (Mfull N *ᵥ unitVec N i) = phi N i • (Hs N *ᵥ Pi.single i.1 1) := by
  rw [mulVec_mulVec, unitVec, mulVec_single_one, mulVec_single_one]
  funext ℓ
  simp only [Matrix.col_apply, BsM_apply, Pi.smul_apply, smul_eq_mul, Hs, Matrix.of_apply]

lemma W_apply (N : BWNetwork L R) (ℓ ℓ' : critical N) :
    Wm N ℓ ℓ' = ∑ r, N.H ℓ.1 r * cR N r * N.H ℓ'.1 r := by
  rw [Wm, Matrix.mul_apply, Fintype.sum_sigma]
  apply Finset.sum_congr rfl; intro r _
  rw [cR, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro k _
  rw [BsM_apply, transpose_apply]
  simp only [Bs, bvec, Matrix.of_apply]
  field_simp

lemma W_eq (N : BWNetwork L R) :
    Wm N = ((Hs N)ᵀ)ᴴ * diagonal (cR N) * (Hs N)ᵀ := by
  ext ℓ ℓ'
  rw [W_apply, conjTranspose_eq_transpose_of_trivial, transpose_transpose, Matrix.mul_apply]
  apply Finset.sum_congr rfl; intro r _
  rw [mul_diagonal]
  simp [Hs]

lemma rhoR_ne_zero (N : BWNetwork L R) (hlam0 : ∀ r, 0 < N.lam0 r) (r : Fin R) :
    rhoR N r ≠ 0 := by
  intro h
  have hG : Ginv (N.D r) * (-subgen (N.D r)) = 1 :=
    mul_eq_one_comm.mp (neg_subgen_mul_Ginv (N.D r))
  have h2 : (N.D r).init ᵥ* Ginv (N.D r) = 0 := by
    have : N.lam0 r • ((N.D r).init ᵥ* Ginv (N.D r)) = 0 := by
      rw [← h, rhoR, phaseLoad, inv_neg_subgen]
    exact (smul_eq_zero.mp this).resolve_left (hlam0 r).ne'
  have h3 : (N.D r).init = 0 := by
    rw [← vecMul_one (N.D r).init, ← hG, ← vecMul_vecMul, h2, zero_vecMul]
  have := (N.D r).init_sum
  rw [h3] at this
  simp at this

lemma cR_pos (N : BWNetwork L R) (hκ : ∀ r, 0 < N.κ r) (hlam0 : ∀ r, 0 < N.lam0 r)
    (r : Fin R) : 0 < cR N r := by
  have e : cR N r = (rhoR N r ⬝ᵥ (Mr N r *ᵥ rhoR N r)) / N.κ r ^ 2 := by
    rw [cR, dotProduct_mulVec, dotProduct, Finset.sum_div]
    apply Finset.sum_congr rfl; intro k _
    simp only [phi, rho0, rhoR]
    field_simp
  rw [e]
  apply div_pos _ (pow_pos (hκ r) 2)
  have := (Mr_posDef N hκ hlam0 r).dotProduct_mulVec_pos (rhoR_ne_zero N hlam0 r)
  simpa using this

lemma Hs_inj (N : BWNetwork L R) (hrank : N.H.rank = L) :
    Function.Injective (Hs N)ᵀ.mulVec := by
  have hker : LinearMap.ker (N.H)ᵀ.mulVecLin = ⊥ := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (N.H)ᵀ.mulVecLin
    have h2 : Module.finrank ℝ (LinearMap.range (N.H)ᵀ.mulVecLin) = L := by
      have := rank_transpose N.H
      rw [Matrix.rank] at this
      rw [this, hrank]
    rw [h2, Module.finrank_fin_fun] at h1
    exact Submodule.finrank_eq_zero.mp (by omega)
  have key : ∀ v : critical N → ℝ, (Hs N)ᵀ *ᵥ v = 0 → v = 0 := by
    intro v hv
    let v' : Fin L → ℝ := fun ℓ => if h : ℓ ∈ critical N then v ⟨ℓ, h⟩ else 0
    have hv' : (N.H)ᵀ *ᵥ v' = 0 := by
      funext r
      have hr := congrFun hv r
      simp only [mulVec, dotProduct, transpose_apply, Hs, Matrix.of_apply, Pi.zero_apply] at hr ⊢
      rw [← hr]
      have e1 : ∑ x : critical N, N.H x.1 r * v x = ∑ x : critical N, N.H x.1 r * v' x.1 := by
        apply Finset.sum_congr rfl; intro x _
        simp only [v', dif_pos x.2]
      rw [e1, Finset.sum_coe_sort (critical N) (fun ℓ => N.H ℓ r * v' ℓ)]
      refine (Finset.sum_subset (Finset.subset_univ _) fun ℓ _ hℓ => ?_).symm
      simp only [v', dif_neg hℓ, mul_zero]
    have : v' ∈ LinearMap.ker (N.H)ᵀ.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply, hv']
    rw [hker, Submodule.mem_bot] at this
    funext ℓ
    have := congrFun this ℓ.1
    simpa [v', dif_pos ℓ.2] using this
  intro a b hab
  have : (Hs N)ᵀ *ᵥ (a - b) = 0 := by rw [mulVec_sub, hab, sub_self]
  exact sub_eq_zero.mp (key _ this)

lemma W_posDef (N : BWNetwork L R) (hrank : N.H.rank = L) (hκ : ∀ r, 0 < N.κ r)
    (hlam0 : ∀ r, 0 < N.lam0 r) : (Wm N).PosDef := by
  rw [W_eq]
  exact PosDef.conjTranspose_mul_mul_same
    (posDef_diagonal_iff.mpr fun r => cR_pos N hκ hlam0 r) (Hs_inj N hrank)

lemma W_mul_inv (N : BWNetwork L R) (hrank : N.H.rank = L) (hκ : ∀ r, 0 < N.κ r)
    (hlam0 : ∀ r, 0 < N.lam0 r) : Wm N * (Wm N)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (W_posDef N hrank hκ hlam0).isUnit)

lemma inv_mul_W (N : BWNetwork L R) (hrank : N.H.rank = L) (hκ : ∀ r, 0 < N.κ r)
    (hlam0 : ∀ r, 0 < N.lam0 r) : (Wm N)⁻¹ * Wm N = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (W_posDef N hrank hκ hlam0).isUnit)

lemma projS_unit (N : BWNetwork L R) (i : Idx N) :
    projS N (unitVec N i) =
      (Bs N)ᵀ *ᵥ ((Wm N)⁻¹ *ᵥ (phi N i • (Hs N *ᵥ Pi.single i.1 1))) := by
  rw [projS, alphaS, BsM_single]; rfl

lemma msq_BsT (N : BWNetwork L R) (hW : Wm N * (Wm N)⁻¹ = 1) (y : critical N → ℝ) :
    msq N ((Bs N)ᵀ *ᵥ ((Wm N)⁻¹ *ᵥ y)) = ((Wm N)⁻¹ *ᵥ y) ⬝ᵥ y := by
  rw [msq, mInner, mulVec_transpose, ← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
    mulVec_mulVec, mulVec_mulVec]
  have : Bs N * Mfull N * (Bs N)ᵀ * (Wm N)⁻¹ = 1 := hW
  rw [this, one_mulVec]

lemma gam_eq (N : BWNetwork L R) (r : Fin R) :
    ((Wm N)⁻¹ *ᵥ (Hs N *ᵥ Pi.single r 1)) ⬝ᵥ (Hs N *ᵥ Pi.single r 1) = gam N r := by
  calc ((Wm N)⁻¹ *ᵥ (Hs N *ᵥ Pi.single r 1)) ⬝ᵥ (Hs N *ᵥ Pi.single r 1)
      = (Hs N *ᵥ Pi.single r 1) ⬝ᵥ ((Wm N)⁻¹ *ᵥ (Hs N *ᵥ Pi.single r 1)) := dotProduct_comm _ _
    _ = (Pi.single r 1 ᵥ* (Hs N)ᵀ) ⬝ᵥ ((Wm N)⁻¹ *ᵥ (Hs N *ᵥ Pi.single r 1)) := by
        rw [vecMul_transpose]
    _ = Pi.single r 1 ⬝ᵥ ((Hs N)ᵀ *ᵥ ((Wm N)⁻¹ *ᵥ (Hs N *ᵥ Pi.single r 1))) :=
        (dotProduct_mulVec _ _ _).symm
    _ = Pi.single r 1 ⬝ᵥ (((Hs N)ᵀ * (Wm N)⁻¹ * Hs N) *ᵥ Pi.single r 1) := by
        rw [mulVec_mulVec, mulVec_mulVec]
    _ = gam N r := by
        rw [dotProduct_comm, dotProduct_single_one, mulVec_single_one]; rfl

lemma gam_nonneg (N : BWNetwork L R) (hrank : N.H.rank = L) (hκ : ∀ r, 0 < N.κ r)
    (hlam0 : ∀ r, 0 < N.lam0 r) (r : Fin R) : 0 ≤ gam N r := by
  rw [← gam_eq]
  have hP := (W_posDef N hrank hκ hlam0).inv.posSemidef
  have := hP.dotProduct_mulVec_nonneg (Hs N *ᵥ Pi.single r 1)
  rw [dotProduct_comm]
  simpa using this

lemma msq_P1 (N : BWNetwork L R) (hW : Wm N * (Wm N)⁻¹ = 1) (i : Idx N) :
    msq N (projS N (unitVec N i)) = phi N i ^ 2 * gam N i.1 := by
  rw [projS_unit, msq_BsT N hW, mulVec_smul, smul_dotProduct, dotProduct_smul, gam_eq]
  simp only [smul_eq_mul]; ring

lemma msq_P2 (N : BWNetwork L R) (hW : Wm N * (Wm N)⁻¹ = 1) (r : Fin R)
    (k₁ k₂ : Phase (N.D r)) :
    msq N (projS N (unitVec N ⟨r, k₂⟩) - projS N (unitVec N ⟨r, k₁⟩)) =
      (phi N ⟨r, k₂⟩ - phi N ⟨r, k₁⟩) ^ 2 * gam N r := by
  rw [projS_unit, projS_unit, ← mulVec_sub, ← mulVec_sub, ← sub_smul, msq_BsT N hW,
    mulVec_smul, smul_dotProduct, dotProduct_smul, gam_eq]
  simp only [smul_eq_mul]; ring

lemma sum_cR_gam (N : BWNetwork L R) (hrank : N.H.rank = L) (hκ : ∀ r, 0 < N.κ r)
    (hlam0 : ∀ r, 0 < N.lam0 r) :
    ∑ r, cR N r * gam N r = ((critical N).card : ℝ) := by
  have h1 : ∑ r, cR N r * gam N r = Matrix.trace (diagonal (cR N) * ((Hs N)ᵀ * (Wm N)⁻¹ * Hs N)) := by
    rw [Matrix.trace]
    apply Finset.sum_congr rfl; intro r _
    rw [Matrix.diag_apply, diagonal_mul, gam]
  have h2 : diagonal (cR N) * ((Hs N)ᵀ * (Wm N)⁻¹ * Hs N) =
      (diagonal (cR N) * (Hs N)ᵀ * (Wm N)⁻¹) * Hs N := by
    simp only [Matrix.mul_assoc]
  rw [h1, h2, Matrix.trace_mul_comm]
  have h3 : Hs N * (diagonal (cR N) * (Hs N)ᵀ * (Wm N)⁻¹) = Wm N * (Wm N)⁻¹ := by
    rw [W_eq, conjTranspose_eq_transpose_of_trivial, transpose_transpose]
    simp only [Matrix.mul_assoc]
  rw [h3, W_mul_inv N hrank hκ hlam0, Matrix.trace_one, Fintype.card_coe]

end HTInsensBW.PhaseType



namespace HTInsensBW.PhaseType
open Matrix

variable {L R : ℕ}

lemma route_bracket (D : PhaseTypeD) (lam : ℝ) (ρ φ : Phase D → ℝ)
    (hρ : ρ ᵥ* subgen D = -(lam • D.init)) (hφ : subgen D *ᵥ φ = fun _ => -1) :
    lam * ∑ k, D.init k * φ k ^ 2 + ∑ k₁, ρ k₁ * ((∑ k₂, if k₁ ≠ k₂ then
      subgen D k₁ k₂ * (φ k₂ - φ k₁) ^ 2 else 0) + exitRate D k₁ * φ k₁ ^ 2) =
      2 * ∑ k, ρ k * φ k := by
  have hite : ∀ k₁, (∑ k₂, if k₁ ≠ k₂ then subgen D k₁ k₂ * (φ k₂ - φ k₁) ^ 2 else 0) =
      ∑ k₂, subgen D k₁ k₂ * (φ k₂ - φ k₁) ^ 2 := by
    intro k₁; apply Finset.sum_congr rfl; intro k₂ _
    split_ifs with h
    · rfl
    · push Not at h; subst h; simp
  have hexp : ∀ k₁, ∑ k₂, subgen D k₁ k₂ * (φ k₂ - φ k₁) ^ 2 =
      ∑ k₂, subgen D k₁ k₂ * φ k₂ ^ 2 - 2 * (φ k₁ * ∑ k₂, subgen D k₁ k₂ * φ k₂) +
        φ k₁ ^ 2 * ∑ k₂, subgen D k₁ k₂ := by
    intro k₁
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intros; ring
  have hS1 : ∀ k₁, ∑ k₂, subgen D k₁ k₂ * φ k₂ = -1 := fun k₁ => congrFun hφ k₁
  have hS2 : ∀ k₁, ∑ k₂, subgen D k₁ k₂ = -exitRate D k₁ := by
    intro k₁; rw [exitRate, Finset.sum_neg_distrib, neg_neg]
  have hR : ∀ k₂, ∑ k₁, ρ k₁ * subgen D k₁ k₂ = -(lam * D.init k₂) := by
    intro k₂; have := congrFun hρ k₂
    simpa [vecMul, dotProduct] using this
  have e1 : ∑ k₁, ρ k₁ * ∑ k₂, subgen D k₁ k₂ * φ k₂ ^ 2 = -(lam * ∑ k, D.init k * φ k ^ 2) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro k₂ _
    calc ∑ k₁, ρ k₁ * (subgen D k₁ k₂ * φ k₂ ^ 2) = (∑ k₁, ρ k₁ * subgen D k₁ k₂) * φ k₂ ^ 2 := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intros; ring
      _ = -(lam * (D.init k₂ * φ k₂ ^ 2)) := by rw [hR k₂]; ring
  simp_rw [hite, hexp, hS1, hS2]
  have e2 : ∀ k₁, ρ k₁ * (∑ k₂, subgen D k₁ k₂ * φ k₂ ^ 2 - 2 * (φ k₁ * -1) +
      φ k₁ ^ 2 * -exitRate D k₁ + exitRate D k₁ * φ k₁ ^ 2) =
      ρ k₁ * ∑ k₂, subgen D k₁ k₂ * φ k₂ ^ 2 + 2 * (ρ k₁ * φ k₁) := by intro k₁; ring
  simp_rw [e2]
  rw [Finset.sum_add_distrib, e1, ← Finset.mul_sum]
  ring

lemma rhoR_vecMul_subgen (N : BWNetwork L R) (r : Fin R) :
    rhoR N r ᵥ* subgen (N.D r) = -(N.lam0 r • (N.D r).init) := by
  have hG : Ginv (N.D r) * (-subgen (N.D r)) = 1 :=
    mul_eq_one_comm.mp (neg_subgen_mul_Ginv (N.D r))
  rw [rhoR, phaseLoad, inv_neg_subgen, smul_vecMul, vecMul_vecMul]
  have : Ginv (N.D r) * subgen (N.D r) = -1 := by
    rw [← neg_neg (subgen (N.D r)), Matrix.mul_neg, hG]
  rw [this, vecMul_neg, vecMul_one, smul_neg]

lemma subgen_mulVec_phi (N : BWNetwork L R) (hκ : ∀ r, 0 < N.κ r) (hlam0 : ∀ r, 0 < N.lam0 r)
    (r : Fin R) : subgen (N.D r) *ᵥ (fun k => phi N ⟨r, k⟩) = fun _ => -1 := by
  have h5 := lemma_5_proof N hκ hlam0 r
  have e : (fun k => phi N ⟨r, k⟩) = (1 / N.κ r) • (rhoR N r ᵥ* Mr N r) := by
    funext k; simp only [phi, Pi.smul_apply, smul_eq_mul]; ring
  rw [e, mulVec_smul]
  conv_lhs => rw [← neg_neg (subgen (N.D r))]
  rw [neg_mulVec, ← vecMul_transpose, vecMul_vecMul, smul_neg]
  have h6 : (1 / N.κ r) • (rhoR N r ᵥ* (Mr N r * (-subgen (N.D r))ᵀ)) = fun _ => (1:ℝ) := h5
  rw [h6]; rfl

lemma sum_rho_phi (N : BWNetwork L R) (hκ : ∀ r, 0 < N.κ r) (r : Fin R) :
    ∑ k, rhoR N r k * phi N ⟨r, k⟩ = N.κ r * cR N r := by
  rw [cR, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  simp only [rho0, rhoR]
  field_simp [(hκ r).ne']

noncomputable def beta (N : BWNetwork L R) (i : Idx N) : ℝ :=
  gam N i.1 * ((∑ k₂ : Phase (N.D i.1), if i.2 ≠ k₂ then
      subgen (N.D i.1) i.2 k₂ * (phi N ⟨i.1, k₂⟩ - phi N i) ^ 2 else 0) +
    exitRate (N.D i.1) i.2 * phi N i ^ 2)

noncomputable def K0 (N : BWNetwork L R) (ε : ℝ) : ℝ :=
  ∑ r, gam N r * ((1 - ε) * N.lam0 r * ∑ k, (N.D r).init k * phi N ⟨r, k⟩ ^ 2)

lemma B1_eq (N : BWNetwork L R) (hW : Wm N * (Wm N)⁻¹ = 1) (x : (Fin R → ℕ) → Fin R → ℝ)
    (ε : ℝ) (n : State N) :
    B1 N x ε n = K0 N ε + ∑ i, nx N x n i * beta N i := by
  rw [B1, K0, Fintype.sum_sigma, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro r _
  simp only [msq_P1 N hW, msq_P2 N hW]
  have a1 : ∑ k, (1 - ε) * N.lam0 r * (N.D r).init k * (phi N ⟨r, k⟩ ^ 2 * gam N r) =
      gam N r * ((1 - ε) * N.lam0 r * ∑ k, (N.D r).init k * phi N ⟨r, k⟩ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
  have a2 : ∀ k₁ : Phase (N.D r), nx N x n ⟨r, k₁⟩ * beta N ⟨r, k₁⟩ =
      (∑ k₂, if k₁ ≠ k₂ then (n ⟨r, k₁⟩ : ℝ) * x (routeCount N n) r * subgen (N.D r) k₁ k₂ *
        ((phi N ⟨r, k₂⟩ - phi N ⟨r, k₁⟩) ^ 2 * gam N r) else 0) +
      (n ⟨r, k₁⟩ : ℝ) * x (routeCount N n) r * exitRate (N.D r) k₁ *
        (phi N ⟨r, k₁⟩ ^ 2 * gam N r) := by
    intro k₁
    simp only [beta, nx]
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl; intro k₂ _
      split_ifs <;> ring
    · ring
  simp only [a2, Finset.sum_add_distrib]
  rw [a1]; ring

lemma B1_summable (N : BWNetwork L R) (hW : Wm N * (Wm N)⁻¹ = 1)
    (x : (Fin R → ℕ) → Fin R → ℝ) (ε : ℝ) (π : State N → ℝ) (hπs : Summable π)
    (hnx : ∀ i, Summable (fun n => π n * nx N x n i)) :
    Summable (fun n => π n * B1 N x ε n) ∧
      ∑' n, π n * B1 N x ε n = (∑' n, π n) * K0 N ε +
        ∑ i, (∑' n, π n * nx N x n i) * beta N i := by
  have e : (fun n => π n * B1 N x ε n) =
      fun n => π n * K0 N ε + ∑ i, (π n * nx N x n i) * beta N i := by
    funext n; rw [B1_eq N hW, mul_add, Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intros; ring
  have hs2 : Summable (fun n => ∑ i, (π n * nx N x n i) * beta N i) :=
    summable_sum fun i _ => (hnx i).mul_right _
  rw [e]
  refine ⟨(hπs.mul_right _).add hs2, ?_⟩
  rw [(hπs.mul_right _).tsum_add hs2, tsum_mul_right,
    Summable.tsum_finsetSum fun i _ => (hnx i).mul_right _]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  rw [tsum_mul_right]

theorem eq_86_proof {L R : ℕ} (N : BWNetwork L R)
    (hH01 : ∀ ℓ r, N.H ℓ r = 0 ∨ N.H ℓ r = 1) (hrank : N.H.rank = L)
    (hroute : ∀ r, ∃ ℓ, N.H ℓ r = 1) (hC : ∀ ℓ, 0 < N.C ℓ)
    (hκ : ∀ r, 0 < N.κ r) (hlam0 : ∀ r, 0 < N.lam0 r)
    (hload : ∀ ℓ, ∑ r, N.H ℓ r * routeLoad0 N r ≤ N.C ℓ) (hLs : (critical N).Nonempty)
    (x : (Fin R → ℕ) → Fin R → ℝ) (hx : ∀ m, IsWPFAllocation N m (x m)) :
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ π : State N → ℝ, IsStationary (rates N x ε) π →
      Summable (fun n => π n * B1 N x ε n) ∧
      (1 - ε) * ((critical N).card : ℝ) * kappaMin N ≤ (1 / 2) * ∑' n, π n * B1 N x ε n ∧
      (1 / 2) * ∑' n, π n * B1 N x ε n ≤ (1 - ε) * ((critical N).card : ℝ) * kappaMax N := by
  intro ε hε0 hε1 π hπ
  have hW := W_mul_inv N hrank hκ hlam0
  have hnx := fun i => expect_nx N x hx hH01 hroute hC hlam0 hε0 hε1 π hπ i
  obtain ⟨hS, hE⟩ := B1_summable N hW x ε π hπ.2.1.summable fun i => (hnx i).1
  have hval : (1 / 2) * ∑' n, π n * B1 N x ε n = (1 - ε) * ∑ r, N.κ r * (cR N r * gam N r) := by
    rw [hE, hπ.2.1.tsum_eq, one_mul]
    simp_rw [fun i => (hnx i).2]
    rw [K0, Fintype.sum_sigma, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r _
    have hb := route_bracket (N.D r) (N.lam0 r) (rhoR N r) (fun k => phi N ⟨r, k⟩)
      (rhoR_vecMul_subgen N r) (subgen_mulVec_phi N hκ hlam0 r)
    rw [sum_rho_phi N hκ r] at hb
    have e : gam N r * ((1 - ε) * N.lam0 r * ∑ k, (N.D r).init k * phi N ⟨r, k⟩ ^ 2) +
        ∑ k, (1 - ε) * rho0 N ⟨r, k⟩ * beta N ⟨r, k⟩ =
        (1 - ε) * gam N r * (N.lam0 r * ∑ k, (N.D r).init k * phi N ⟨r, k⟩ ^ 2 +
          ∑ k₁, rhoR N r k₁ * ((∑ k₂, if k₁ ≠ k₂ then subgen (N.D r) k₁ k₂ *
            (phi N ⟨r, k₂⟩ - phi N ⟨r, k₁⟩) ^ 2 else 0) +
            exitRate (N.D r) k₁ * phi N ⟨r, k₁⟩ ^ 2)) := by
      rw [mul_add ((1 - ε) * gam N r)]
      congr 1
      · ring
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _
        simp only [beta, rho0, rhoR]; ring
    rw [e, hb]; ring
  have hq : ∀ r, 0 ≤ cR N r * gam N r := fun r =>
    mul_nonneg (cR_pos N hκ hlam0 r).le (gam_nonneg N hrank hκ hlam0 r)
  have hsum := sum_cR_gam N hrank hκ hlam0
  have h1ε : 0 ≤ 1 - ε := by linarith
  refine ⟨hS, ?_, ?_⟩
  · rw [hval, ← hsum, mul_assoc, Finset.sum_mul]
    apply mul_le_mul_of_nonneg_left _ h1ε
    apply Finset.sum_le_sum; intro r _
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (ciInf_le (Set.finite_range _).bddBelow r) (hq r)
  · rw [hval, ← hsum, mul_assoc, Finset.sum_mul]
    apply mul_le_mul_of_nonneg_left _ h1ε
    apply Finset.sum_le_sum; intro r _
    rw [mul_comm (cR N r * gam N r)]
    exact mul_le_mul_of_nonneg_right (le_ciSup (Set.finite_range _).bddAbove r) (hq r)

end HTInsensBW.PhaseType



namespace HTInsensBW.PhaseType
open Matrix Filter Topology MeasureTheory Set

section General
variable {S J : Type*} [Fintype J] [DecidableEq S]

/-- Glynn–Zeevi type bound for stationary distributions. -/
lemma gz_bound (q : S → S → ℝ) (t : S → J → S) (w : S → J → ℝ)
    (hrep : ∀ s s', q s s' = ∑ j, if s' = t s j then w s j else 0)
    (hw : ∀ s j, 0 ≤ w s j) (Q : ℝ) (hQ : ∀ s, ∑ j, w s j ≤ Q)
    (π : S → ℝ) (hπ : IsStationary q π) (V f : S → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hV0 : ∀ s, 0 ≤ V s) (hf0 : ∀ s, 0 ≤ f s)
    (hdrift : ∀ s, ∑ j, w s j * (V (t s j) - V s) ≤ b - f s) :
    Summable (fun s => π s * f s) ∧ ∑' s, π s * f s ≤ b := by
  have hπs : Summable π := hπ.2.1.summable
  have hπ0 := hπ.1
  -- truncated bound
  have key : ∀ M : ℝ, 0 ≤ M → Summable (fun s => π s * (if V s < M then f s else 0)) ∧
      ∑' s, π s * (if V s < M then f s else 0) ≤ b := by
    intro M hM
    let VM : S → ℝ := fun s => min (V s) M
    have hVM : ∀ s, |VM s| ≤ M := fun s => by
      rw [abs_le]; exact ⟨by linarith [le_min (hV0 s) hM], min_le_right _ _⟩
    have h0 := stat_bounded q t w hrep hw Q hQ π hπ VM M hM hVM
    let D : S → ℝ := fun s => ∑ j, w s j * (VM (t s j) - VM s)
    have hD : ∀ s, D s ≤ (if V s < M then b - f s else 0) := by
      intro s
      split_ifs with h
      · refine le_trans (Finset.sum_le_sum fun j _ => ?_) (hdrift s)
        apply mul_le_mul_of_nonneg_left _ (hw s j)
        have : VM s = V s := min_eq_left h.le
        rw [this]; linarith [min_le_left (V (t s j)) M]
      · push Not at h
        apply Finset.sum_nonpos; intro j _
        apply mul_nonpos_of_nonneg_of_nonpos (hw s j)
        have : VM s = M := min_eq_right h
        rw [this]; linarith [min_le_right (V (t s j)) M]
    have hDb : ∀ s, |D s| ≤ 2 * M * Q := fun s => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j, |w s j * (VM (t s j) - VM s)| ≤ ∑ j, w s j * (2 * M) :=
            Finset.sum_le_sum fun j _ => by
              rw [abs_mul, abs_of_nonneg (hw s j)]
              apply mul_le_mul_of_nonneg_left _ (hw s j)
              have := hVM (t s j); have := hVM s
              rw [abs_le] at *
              constructor <;> linarith
        _ = 2 * M * ∑ j, w s j := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
        _ ≤ 2 * M * Q := mul_le_mul_of_nonneg_left (hQ s) (by linarith)
    have sD : Summable fun s => π s * D s := by
      refine Summable.of_norm_bounded (hπs.mul_right (2 * M * Q)) fun s => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hπ0 s)]
      exact mul_le_mul_of_nonneg_left (hDb s) (hπ0 s)
    have sI : Summable fun s => π s * (if V s < M then b else 0) := by
      refine Summable.of_nonneg_of_le (fun s => ?_) (fun s => ?_) (hπs.mul_right b)
      · split_ifs <;> simp [mul_nonneg (hπ0 s) hb]
      · split_ifs <;> simp [mul_nonneg (hπ0 s) hb]
    have hle : ∀ s, π s * (if V s < M then f s else 0) ≤
        π s * (if V s < M then b else 0) - π s * D s := by
      intro s
      rw [← mul_sub]
      apply mul_le_mul_of_nonneg_left _ (hπ0 s)
      have := hD s
      split_ifs at this ⊢ with h <;> linarith
    have hnn : ∀ s, 0 ≤ π s * (if V s < M then f s else 0) := fun s => by
      split_ifs <;> simp [mul_nonneg (hπ0 s) (hf0 s)]
    have hS := Summable.of_nonneg_of_le hnn hle (sI.sub sD)
    refine ⟨hS, ?_⟩
    calc ∑' s, π s * (if V s < M then f s else 0)
        ≤ ∑' s, (π s * (if V s < M then b else 0) - π s * D s) :=
          Summable.tsum_le_tsum hle hS (sI.sub sD)
      _ = ∑' s, π s * (if V s < M then b else 0) := by
          rw [sI.tsum_sub sD]
          have : ∑' s, π s * D s = 0 := h0
          rw [this, sub_zero]
      _ ≤ ∑' s, π s * b := Summable.tsum_le_tsum (fun s => by
            split_ifs <;> simp [mul_nonneg (hπ0 s) hb]) sI (hπs.mul_right b)
      _ = b := by rw [tsum_mul_right, hπ.2.1.tsum_eq, one_mul]
  have hfin : ∀ F : Finset S, ∑ s ∈ F, π s * f s ≤ b := by
    intro F
    set M := 1 + ∑ s ∈ F, V s
    have hM : 0 ≤ M := by
      have := Finset.sum_nonneg fun s (_ : s ∈ F) => hV0 s
      linarith
    obtain ⟨hS, hb'⟩ := key M hM
    refine le_trans ?_ hb'
    have hlt : ∀ s ∈ F, V s < M := fun s hs => by
      have := Finset.single_le_sum (f := V) (fun s _ => hV0 s) hs
      linarith
    calc ∑ s ∈ F, π s * f s = ∑ s ∈ F, π s * (if V s < M then f s else 0) :=
          Finset.sum_congr rfl fun s hs => by rw [if_pos (hlt s hs)]
      _ ≤ ∑' s, π s * (if V s < M then f s else 0) :=
          hS.sum_le_tsum F fun s _ => by
            split_ifs <;> simp [mul_nonneg (hπ0 s) (hf0 s)]
  have hnn : ∀ s, 0 ≤ π s * f s := fun s => mul_nonneg (hπ0 s) (hf0 s)
  have hS : Summable fun s => π s * f s := summable_of_sum_le hnn hfin
  exact ⟨hS, hS.tsum_le_of_sum_le hfin⟩

/-- zero drift for functions with increments dominated by a `π`-integrable function -/
lemma stat_drift_zero' (q : S → S → ℝ) (t : S → J → S) (w : S → J → ℝ)
    (hrep : ∀ s s', q s s' = ∑ j, if s' = t s j then w s j else 0)
    (hw : ∀ s j, 0 ≤ w s j) (Q : ℝ) (hQ : ∀ s, ∑ j, w s j ≤ Q)
    (π : S → ℝ) (hπ : IsStationary q π) (V : S → ℝ) (A : S → ℝ)
    (hA0 : ∀ s, 0 ≤ A s)
    (hA : ∀ s j, |V (t s j) - V s| ≤ A s) (hAs : Summable fun s => π s * A s) :
    ∑' s, π s * ∑ j, w s j * (V (t s j) - V s) = 0 := by
  have hπs : Summable π := hπ.2.1.summable
  have hπ0 := hπ.1
  let VM : ℕ → S → ℝ := fun M s => max (-(M:ℝ)) (min (V s) M)
  have h0 : ∀ M : ℕ, ∑' s, π s * ∑ j, w s j * (VM M (t s j) - VM M s) = 0 := fun M =>
    stat_bounded q t w hrep hw Q hQ π hπ (VM M) M (Nat.cast_nonneg M) (fun s => by
      simp only [VM]
      rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by have := Nat.cast_nonneg (α := ℝ) M; linarith)
        (min_le_right _ _)⟩)
  have hVM : ∀ x : S, ∀ᶠ M : ℕ in atTop, VM M x = V x := fun x => by
    filter_upwards [eventually_ge_atTop (Nat.ceil |V x|)] with M hM
    have h1 : |V x| ≤ M := le_trans (Nat.le_ceil _) (by exact_mod_cast hM)
    rw [abs_le] at h1
    simp only [VM, min_eq_left h1.2, max_eq_right h1.1]
  have hQ0 : ∀ s, 0 ≤ ∑ j, w s j := fun s => Finset.sum_nonneg fun j _ => hw s j
  have hlim : Tendsto (fun M : ℕ => ∑' s, π s * ∑ j, w s j * (VM M (t s j) - VM M s)) atTop
      (𝓝 (∑' s, π s * ∑ j, w s j * (V (t s j) - V s))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun s => Q * (π s * A s))
      (hAs.mul_left _) (fun s => ?_) ?_
    · refine tendsto_const_nhds.congr' ?_
      have hall : ∀ᶠ M : ℕ in atTop, ∀ j, VM M (t s j) = V (t s j) :=
        Filter.eventually_all.mpr fun j => hVM (t s j)
      filter_upwards [hall, hVM s] with M h1 h2
      simp only [h1, h2]
    · refine Eventually.of_forall fun M s => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hπ0 s)]
      calc π s * |∑ j, w s j * (VM M (t s j) - VM M s)| ≤ π s * (Q * A s) := by
            apply mul_le_mul_of_nonneg_left _ (hπ0 s)
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc ∑ j, |w s j * (VM M (t s j) - VM M s)| ≤ ∑ j, w s j * A s :=
                  Finset.sum_le_sum fun j _ => by
                    rw [abs_mul, abs_of_nonneg (hw s j)]
                    exact mul_le_mul_of_nonneg_left ((clamp_lip _ _ _).trans (hA s j)) (hw s j)
              _ = A s * ∑ j, w s j := by
                  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
              _ ≤ A s * Q := mul_le_mul_of_nonneg_left (hQ s) (hA0 s)
              _ = Q * A s := by ring
        _ = Q * (π s * A s) := by ring
  have := tendsto_nhds_unique (tendsto_const_nhds.congr fun M => (h0 M).symm) hlim
  exact this.symm

end General

end HTInsensBW.PhaseType



namespace HTInsensBW.PhaseType
open Matrix Filter Topology MeasureTheory Set

variable {L R : ℕ}

/-- first-order optimality of the WPF allocation -/
lemma first_order (N : BWNetwork L R) (hκ : ∀ r, 0 < N.κ r) (m : Fin R → ℕ) (x : Fin R → ℝ)
    (hx : IsWPFAllocation N m x) (y : Fin R → ℝ) (hy : ∀ r, 0 < m r → 0 < y r)
    (hyf : ∀ ℓ, ∑ r, N.H ℓ r * (m r : ℝ) * y r ≤ N.C ℓ) :
    ∑ r, N.κ r * (m r : ℝ) * ((y r - x r) / x r) ≤ 0 := by
  obtain ⟨_, hpos, hfeas, hopt⟩ := hx
  set g : ℝ → ℝ := fun τ => ∑ r, N.κ r * (m r : ℝ) * ((y r - x r) / (x r + τ * (y r - x r)))
  have hg : ∀ τ, 0 < τ → τ ≤ 1 → g τ ≤ 0 := by
    intro τ hτ0 hτ1
    set z : Fin R → ℝ := fun r => x r + τ * (y r - x r)
    have hzpos : ∀ r, 0 < m r → 0 < z r := fun r hr => by
      simp only [z]; have := hpos r hr; have := hy r hr
      nlinarith
    have hzf : ∀ ℓ, ∑ r, N.H ℓ r * (m r : ℝ) * z r ≤ N.C ℓ := fun ℓ => by
      have e : ∑ r, N.H ℓ r * (m r : ℝ) * z r = (1 - τ) * ∑ r, N.H ℓ r * m r * x r +
          τ * ∑ r, N.H ℓ r * m r * y r := by
        simp only [z, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intros; ring
      rw [e]; have := hfeas ℓ; have := hyf ℓ; nlinarith
    have hlog := hopt z hzpos hzf
    have hterm : ∀ r, N.κ r * m r * (τ * ((y r - x r) / z r)) ≤
        N.κ r * m r * (Real.log (z r) - Real.log (x r)) := by
      intro r
      rcases Nat.eq_zero_or_pos (m r) with h | h
      · simp [h]
      · apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hκ r).le (Nat.cast_nonneg _))
        have hz := hzpos r h
        have hxr := hpos r h
        have h1 := Real.log_le_sub_one_of_pos (div_pos hxr hz)
        rw [Real.log_div hxr.ne' hz.ne'] at h1
        have e : τ * ((y r - x r) / z r) = 1 - x r / z r := by
          field_simp; simp only [z]; ring
        rw [e]; linarith
    have hsum : τ * g τ ≤ 0 := by
      have : τ * g τ = ∑ r, N.κ r * m r * (τ * ((y r - x r) / z r)) := by
        simp only [g, z, Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
      rw [this]
      refine (Finset.sum_le_sum fun r _ => hterm r).trans ?_
      have e2 : ∑ r, N.κ r * m r * (Real.log (z r) - Real.log (x r)) =
          ∑ r, N.κ r * m r * Real.log (z r) - ∑ r, N.κ r * m r * Real.log (x r) := by
        rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intros; ring
      rw [e2]; linarith
    by_contra hc
    push Not at hc
    have := mul_pos hτ0 hc
    linarith
  have hcont : Tendsto g (𝓝 0) (𝓝 (g 0)) := by
    refine tendsto_finsetSum _ fun r _ => ?_
    rcases Nat.eq_zero_or_pos (m r) with h | h
    · simp only [h, Nat.cast_zero, mul_zero, zero_mul]; exact tendsto_const_nhds
    · have hxr := hpos r h
      have hc : ContinuousAt (fun τ : ℝ =>
          N.κ r * (m r : ℝ) * ((y r - x r) / (x r + τ * (y r - x r)))) 0 := by
        apply ContinuousAt.mul continuousAt_const
        apply ContinuousAt.div continuousAt_const (by fun_prop)
        simp only [zero_mul, add_zero]; exact hxr.ne'
      exact hc.tendsto
  have h0 : g 0 ≤ 0 := by
    have ht : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := hcont.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with τ hτ
    exact hg τ hτ.1 hτ.2.le
  simpa [g] using h0

/-- quadratic forms -/
lemma qf_add {ι : Type*} [Fintype ι] (K : Matrix ι ι ℝ) (hK : Kᵀ = K) (v d : ι → ℝ) :
    (v + d) ⬝ᵥ (K *ᵥ (v + d)) - v ⬝ᵥ (K *ᵥ v) = 2 * ((K *ᵥ v) ⬝ᵥ d) + d ⬝ᵥ (K *ᵥ d) := by
  have e : d ⬝ᵥ (K *ᵥ v) = (K *ᵥ v) ⬝ᵥ d := dotProduct_comm _ _
  have e2 : v ⬝ᵥ (K *ᵥ d) = (K *ᵥ v) ⬝ᵥ d := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hK]
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, e, e2]
  ring

lemma qf_bound {ι : Type*} [Fintype ι] (K : Matrix ι ι ℝ) (v d : ι → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hd : ∀ a, |d a| ≤ c) :
    |v ⬝ᵥ (K *ᵥ d)| ≤ c * (∑ a, ∑ b, |K a b|) * ∑ a, |v a| := by
  have hrow : ∀ a, |(K *ᵥ d) a| ≤ c * ∑ a, ∑ b, |K a b| := by
    intro a
    simp only [mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ b, |K a b * d b| ≤ ∑ b, |K a b| * c := Finset.sum_le_sum fun b _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hd b) (abs_nonneg _)
      _ = c * ∑ b, |K a b| := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
      _ ≤ c * ∑ a, ∑ b, |K a b| := mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun a => ∑ b, |K a b|)
            (fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_univ a)) hc
  simp only [dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a, |v a * (K *ᵥ d) a| ≤ ∑ a, |v a| * (c * ∑ a, ∑ b, |K a b|) :=
        Finset.sum_le_sum fun a _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hrow a) (abs_nonneg _)
    _ = c * (∑ a, ∑ b, |K a b|) * ∑ a, |v a| := by
        rw [← Finset.sum_mul]; ring

lemma addOne_coord (N : BWNetwork L R) (n : State N) (i a : Idx N) :
    |((addOne N n i a : ℕ) : ℝ) - (n a : ℝ)| ≤ 1 := by
  by_cases h : a = i
  · subst h; simp [addOne]
  · simp [addOne, Function.update_apply, h]

lemma subOne_coord (N : BWNetwork L R) (n : State N) (i a : Idx N) :
    |((subOne N n i a : ℕ) : ℝ) - (n a : ℝ)| ≤ 1 := by
  by_cases h : a = i
  · subst h
    simp only [subOne, Function.update_self]
    rcases Nat.eq_zero_or_pos (n a) with h0 | h0
    · simp [h0]
    · rw [Nat.cast_sub (by omega)]; simp
  · simp [subOne, Function.update_apply, h]

lemma tgt_coord (N : BWNetwork L R) (n : State N) (j : JIdx N) (a : Idx N) :
    |((tgt N n j a : ℕ) : ℝ) - (n a : ℝ)| ≤ 2 := by
  rcases j with i | ⟨r, k₁, k₂⟩ | i
  · simp only [tgt]; linarith [addOne_coord N n i a]
  · simp only [tgt]
    have h1 := addOne_coord N (subOne N n ⟨r, k₁⟩) ⟨r, k₂⟩ a
    have h2 := subOne_coord N n ⟨r, k₁⟩ a
    calc |((addOne N (subOne N n ⟨r, k₁⟩) ⟨r, k₂⟩ a : ℕ) : ℝ) - (n a : ℝ)|
        ≤ |((addOne N (subOne N n ⟨r, k₁⟩) ⟨r, k₂⟩ a : ℕ) : ℝ) - ((subOne N n ⟨r, k₁⟩ a : ℕ) : ℝ)|
          + |((subOne N n ⟨r, k₁⟩ a : ℕ) : ℝ) - (n a : ℝ)| := abs_sub_le _ _ _
      _ ≤ 2 := by linarith
  · simp only [tgt]; linarith [subOne_coord N n i a]

lemma Mfull_symm (N : BWNetwork L R) : (Mfull N)ᵀ = Mfull N := by
  rw [Mfull, blockDiagonal'_transpose]
  congr 1; funext r
  have := (Mr_isHermitian N r).eq
  rwa [conjTranspose_eq_transpose_of_trivial] at this

lemma Mr_symm (N : BWNetwork L R) (r : Fin R) : (Mr N r)ᵀ = Mr N r := by
  have := (Mr_isHermitian N r).eq
  rwa [conjTranspose_eq_transpose_of_trivial] at this

lemma Pvec_pos (D : PhaseTypeD) {σ : ℝ} (hσ : 0 ≤ σ) (k : Phase D) : 0 < Pvec D σ k := by
  rw [Pvec_eq]; exact erl_pos (D.rate_pos _).le (by have := k.2.2; omega) hσ

lemma init_dot_Pvec_pos (D : PhaseTypeD) {σ : ℝ} (hσ : 0 ≤ σ) : 0 < D.init ⬝ᵥ Pvec D σ := by
  obtain ⟨⟨b, i⟩⟩ := phase_nonempty D
  have h := D.init_first_pos b
  calc 0 < D.init ⟨b, ⟨0, D.len_pos b⟩⟩ * Pvec D σ ⟨b, ⟨0, D.len_pos b⟩⟩ :=
        mul_pos h (Pvec_pos D hσ _)
    _ ≤ D.init ⬝ᵥ Pvec D σ := Finset.single_le_sum (f := fun k => D.init k * Pvec D σ k)
        (fun k _ => mul_nonneg (D.init_nonneg k) (Pvec_nonneg D hσ k)) (Finset.mem_univ _)

lemma init_M_pos (N : BWNetwork L R) (hκ : ∀ r, 0 < N.κ r) (hlam0 : ∀ r, 0 < N.lam0 r)
    (r : Fin R) (k : Phase (N.D r)) : 0 < ((N.D r).init ᵥ* Mr N r) k := by
  have e : ((N.D r).init ᵥ* Mr N r) k = (N.D r).init ⬝ᵥ (Mr N r *ᵥ Pi.single k 1) := by
    rw [dotProduct_mulVec, dotProduct_single_one]
  rw [e, dot_Mr_mulVec]
  apply mul_pos (div_pos (hκ r) (hlam0 r))
  have hint := integrableOn_bil (N.D r) (N.D r).init (Pi.single k 1)
  have hpos : ∀ σ : ℝ, 0 < σ → 0 < ((N.D r).init ⬝ᵥ Pvec (N.D r) σ) *
      (Pi.single k 1 ⬝ᵥ Pvec (N.D r) σ) / denom (N.D r) σ := by
    intro σ hσ
    have h1 := init_dot_Pvec_pos (N.D r) hσ.le
    have h2 : Pi.single k 1 ⬝ᵥ Pvec (N.D r) σ = Pvec (N.D r) σ k := by
      rw [dotProduct_comm, dotProduct_single_one]
    rw [h2]
    exact div_pos (mul_pos h1 (Pvec_pos (N.D r) hσ.le k)) (denom_pos (N.D r) hσ.le)
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint]
  · have hsub : Ioi (0:ℝ) ⊆ Function.support (fun σ => ((N.D r).init ⬝ᵥ Pvec (N.D r) σ) *
        (Pi.single k 1 ⬝ᵥ Pvec (N.D r) σ) / denom (N.D r) σ) ∩ Ioi 0 := fun σ hσ =>
      ⟨(hpos σ hσ).ne', hσ⟩
    exact lt_of_lt_of_le (isOpen_Ioi.measure_pos volume ⟨1, by norm_num⟩) (measure_mono hsub)
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun σ hσ => ?_)
    exact (hpos σ hσ).le

lemma avec_M_lower (N : BWNetwork L R) (hκ : ∀ r, 0 < N.κ r) (hlam0 : ∀ r, 0 < N.lam0 r) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Idx N → ℝ, (∀ i, 0 ≤ v i) →
      c * ∑ i, v i ≤ avec N ⬝ᵥ (Mfull N *ᵥ v) := by
  set u := avec N ᵥ* Mfull N
  have hu : ∀ i, 0 < u i := by
    rintro ⟨r, k⟩
    simp only [u, Mfull]
    rw [blockDiagonal'_vecMul_apply]
    have : (fun k' => avec N ⟨r, k'⟩) = N.lam0 r • (N.D r).init := by
      funext k'; simp [avec]
    rw [this, smul_vecMul, Pi.smul_apply, smul_eq_mul]
    exact mul_pos (hlam0 r) (init_M_pos N hκ hlam0 r k)
  by_cases hne : Nonempty (Idx N)
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min u
    refine ⟨u i₀, hu i₀, fun v hv => ?_⟩
    rw [dotProduct_mulVec, Finset.mul_sum, dotProduct]
    exact Finset.sum_le_sum fun i _ => by
      rw [mul_comm (u i)]; exact mul_le_mul_of_nonneg_left (hi₀ i) (hv i) |>.trans_eq' (by ring)
  · refine ⟨1, one_pos, fun v _ => ?_⟩
    simp only [not_nonempty_iff] at hne
    simp [Finset.univ_eq_empty, dotProduct]

end HTInsensBW.PhaseType



namespace HTInsensBW.PhaseType
open Matrix Filter Topology

variable {L R : ℕ}

lemma negS_M_rho (N : BWNetwork L R) (hκ : ∀ r, 0 < N.κ r) (hlam0 : ∀ r, 0 < N.lam0 r)
    (r : Fin R) : (-subgen (N.D r)) *ᵥ (Mr N r *ᵥ rhoR N r) = fun _ => N.κ r := by
  have h5 := lemma_5_proof N hκ hlam0 r
  have e : rhoR N r ᵥ* (Mr N r * (-subgen (N.D r))ᵀ) =
      (-subgen (N.D r)) *ᵥ (Mr N r *ᵥ rhoR N r) := by
    rw [← vecMul_vecMul, vecMul_transpose]
    congr 1
    rw [← mulVec_transpose, Mr_symm]
  have h6 : (1 / N.κ r) • (rhoR N r ᵥ* (Mr N r * (-subgen (N.D r))ᵀ)) = fun _ => (1:ℝ) := h5
  rw [e] at h6
  funext k
  have := congrFun h6 k
  simp only [Pi.smul_apply, smul_eq_mul] at this
  have hk := (hκ r).ne'
  calc ((-subgen (N.D r)) *ᵥ (Mr N r *ᵥ rhoR N r)) k
      = N.κ r * (1 / N.κ r * ((-subgen (N.D r)) *ᵥ (Mr N r *ᵥ rhoR N r)) k) := by
        field_simp
    _ = N.κ r := by rw [this, mul_one]

lemma quad_negS_nonneg (N : BWNetwork L R) (hκ : ∀ r, 0 < N.κ r) (hlam0 : ∀ r, 0 < N.lam0 r)
    (r : Fin R) (y : Phase (N.D r) → ℝ) :
    0 ≤ y ⬝ᵥ ((-subgen (N.D r)) *ᵥ (Mr N r *ᵥ y)) := by
  have e : y ⬝ᵥ ((-subgen (N.D r)) *ᵥ (Mr N r *ᵥ y)) =
      y ⬝ᵥ (Mr N r *ᵥ ((-subgen (N.D r))ᵀ *ᵥ y)) := by
    calc y ⬝ᵥ ((-subgen (N.D r)) *ᵥ (Mr N r *ᵥ y))
        = (y ᵥ* (-subgen (N.D r))) ⬝ᵥ (Mr N r *ᵥ y) := dotProduct_mulVec _ _ _
      _ = ((-subgen (N.D r))ᵀ *ᵥ y) ⬝ᵥ (Mr N r *ᵥ y) := by rw [mulVec_transpose]
      _ = (Mr N r *ᵥ y) ⬝ᵥ ((-subgen (N.D r))ᵀ *ᵥ y) := dotProduct_comm _ _
      _ = (y ᵥ* (Mr N r)ᵀ) ⬝ᵥ ((-subgen (N.D r))ᵀ *ᵥ y) := by rw [vecMul_transpose]
      _ = y ⬝ᵥ ((Mr N r)ᵀ *ᵥ ((-subgen (N.D r))ᵀ *ᵥ y)) := (dotProduct_mulVec _ _ _).symm
      _ = y ⬝ᵥ (Mr N r *ᵥ ((-subgen (N.D r))ᵀ *ᵥ y)) := by rw [Mr_symm]
  rw [e]
  have h1 := key6 N hκ hlam0 r y
  have h2 := Mr_quad_nonneg N hκ hlam0 r y
  have h3 := Kc_pos (N.D r)
  have : 0 ≤ (1 / (2 * Kc (N.D r))) * (y ⬝ᵥ (Mr N r *ᵥ y)) :=
    mul_nonneg (by positivity) h2
  linarith

lemma sum_rhoR (N : BWNetwork L R) (r : Fin R) : ∑ k, rhoR N r k = routeLoad0 N r := by
  have : ∑ k, rhoR N r k = rhoR N r ⬝ᵥ (fun _ => 1) := by simp [dotProduct]
  rw [this, rhoR, phaseLoad, inv_neg_subgen, smul_dotProduct, ← dotProduct_mulVec, routeLoad0,
    meanSize_eq, smul_eq_mul]

lemma routeLoad0_pos (N : BWNetwork L R) (hlam0 : ∀ r, 0 < N.lam0 r) (r : Fin R) :
    0 < routeLoad0 N r := by
  rw [routeLoad0, meanSize_eq]
  apply mul_pos (hlam0 r)
  obtain ⟨⟨b, i⟩⟩ := phase_nonempty (N.D r)
  have hg : ∀ k, 0 ≤ (Ginv (N.D r) *ᵥ fun _ => (1:ℝ)) k := fun k =>
    Ginv_mulVec_nonneg (N.D r) (fun _ => zero_le_one) k
  have hg0 : 0 < (Ginv (N.D r) *ᵥ fun _ => (1:ℝ)) ⟨b, ⟨0, (N.D r).len_pos b⟩⟩ := by
    rw [Ginv_mulVec_one]
    apply div_pos _ ((N.D r).rate_pos b)
    have := (N.D r).len_pos b
    simp only [Nat.sub_zero]; exact_mod_cast this
  calc 0 < (N.D r).init ⟨b, ⟨0, (N.D r).len_pos b⟩⟩ *
        (Ginv (N.D r) *ᵥ fun _ => (1:ℝ)) ⟨b, ⟨0, (N.D r).len_pos b⟩⟩ :=
        mul_pos ((N.D r).init_first_pos b) hg0
    _ ≤ (N.D r).init ⬝ᵥ (Ginv (N.D r) *ᵥ fun _ => (1:ℝ)) :=
        Finset.single_le_sum (f := fun k => (N.D r).init k * (Ginv (N.D r) *ᵥ fun _ => (1:ℝ)) k)
          (fun k _ => mul_nonneg ((N.D r).init_nonneg k) (hg k)) (Finset.mem_univ _)

/-- per-route drift bound -/
lemma route_E_bound (N : BWNetwork L R) (hκ : ∀ r, 0 < N.κ r) (hlam0 : ∀ r, 0 < N.lam0 r)
    (x : (Fin R → ℕ) → Fin R → ℝ) (hx : ∀ m, IsWPFAllocation N m (x m)) (n : State N)
    (r : Fin R) :
    (N.lam0 r • (N.D r).init) ⬝ᵥ (Mr N r *ᵥ fun k => (n ⟨r, k⟩ : ℝ)) +
      x (routeCount N n) r * ((fun k => (n ⟨r, k⟩ : ℝ)) ⬝ᵥ
        (subgen (N.D r) *ᵥ (Mr N r *ᵥ fun k => (n ⟨r, k⟩ : ℝ)))) ≤
      (if 0 < routeCount N n r then N.κ r * (routeLoad0 N r - (routeCount N n r : ℝ) *
        x (routeCount N n) r) / x (routeCount N n) r else 0) := by
  set v : Phase (N.D r) → ℝ := fun k => (n ⟨r, k⟩ : ℝ)
  set xr := x (routeCount N n) r
  set ρ := rhoR N r
  set S := subgen (N.D r)
  set M := Mr N r
  split_ifs with hm
  · have hxr : 0 < xr := (hx (routeCount N n)).2.1 r hm
    have h1 : N.lam0 r • (N.D r).init = ρ ᵥ* (-S) := by
      rw [vecMul_neg, rhoR_vecMul_subgen, neg_neg]
    have hA : (N.lam0 r • (N.D r).init) ⬝ᵥ (M *ᵥ v) = ρ ⬝ᵥ ((-S) *ᵥ (M *ᵥ v)) := by
      rw [h1]; exact (dotProduct_mulVec _ _ _).symm
    have hB : v ⬝ᵥ (S *ᵥ (M *ᵥ v)) = -(v ⬝ᵥ ((-S) *ᵥ (M *ᵥ v))) := by
      rw [neg_mulVec, dotProduct_neg, neg_neg]
    rw [hA, hB]
    set a := ρ ⬝ᵥ ((-S) *ᵥ (M *ᵥ v))
    set bq := v ⬝ᵥ ((-S) *ᵥ (M *ᵥ v))
    have hQ := quad_negS_nonneg N hκ hlam0 r (ρ - xr • v)
    have hρρ : ρ ⬝ᵥ ((-S) *ᵥ (M *ᵥ ρ)) = N.κ r * routeLoad0 N r := by
      rw [negS_M_rho N hκ hlam0 r, ← sum_rhoR]
      simp only [dotProduct]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
    have hvρ : v ⬝ᵥ ((-S) *ᵥ (M *ᵥ ρ)) = N.κ r * (routeCount N n r : ℝ) := by
      rw [negS_M_rho N hκ hlam0 r, routeCount, Nat.cast_sum]
      simp [dotProduct, Finset.mul_sum, mul_comm, v]
    have hexp : (ρ - xr • v) ⬝ᵥ ((-S) *ᵥ (M *ᵥ (ρ - xr • v))) =
        ρ ⬝ᵥ ((-S) *ᵥ (M *ᵥ ρ)) - xr * a - xr * (v ⬝ᵥ ((-S) *ᵥ (M *ᵥ ρ))) + xr ^ 2 * bq := by
      simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, a, bq]
      ring
    rw [hexp, hρρ, hvρ] at hQ
    rw [le_div_iff₀ hxr]
    nlinarith
  · have hv : v = 0 := by
      funext k
      have := coord_le_count N n r k
      simp only [v, Pi.zero_apply]
      have : n ⟨r, k⟩ = 0 := by omega
      simp [this]
    rw [hv]; simp

lemma D_bound (N : BWNetwork L R) (hH01 : ∀ ℓ r, N.H ℓ r = 0 ∨ N.H ℓ r = 1)
    (hκ : ∀ r, 0 < N.κ r) (hlam0 : ∀ r, 0 < N.lam0 r)
    (hload : ∀ ℓ, ∑ r, N.H ℓ r * routeLoad0 N r ≤ N.C ℓ)
    (x : (Fin R → ℕ) → Fin R → ℝ) (hx : ∀ m, IsWPFAllocation N m (x m)) (n : State N) :
    avec N ⬝ᵥ (Mfull N *ᵥ toReal N n) + nx N x n ⬝ᵥ (Sfull N *ᵥ (Mfull N *ᵥ toReal N n)) ≤ 0 := by
  have hMv : ∀ r, (fun k => (Mfull N *ᵥ toReal N n) ⟨r, k⟩) =
      Mr N r *ᵥ fun k => (n ⟨r, k⟩ : ℝ) := by
    intro r; funext k; rw [Mfull, blockDiagonal'_mulVec_apply]; rfl
  have e1 : avec N ⬝ᵥ (Mfull N *ᵥ toReal N n) = ∑ r, (N.lam0 r • (N.D r).init) ⬝ᵥ
      (Mr N r *ᵥ fun k => (n ⟨r, k⟩ : ℝ)) := by
    rw [Mfull, dot_blockDiag]
    apply Finset.sum_congr rfl; intro r _
    congr 1
  have e2 : nx N x n ⬝ᵥ (Sfull N *ᵥ (Mfull N *ᵥ toReal N n)) = ∑ r, x (routeCount N n) r *
      ((fun k => (n ⟨r, k⟩ : ℝ)) ⬝ᵥ (subgen (N.D r) *ᵥ (Mr N r *ᵥ fun k => (n ⟨r, k⟩ : ℝ)))) := by
    rw [Sfull, dot_blockDiag]
    apply Finset.sum_congr rfl; intro r _
    rw [hMv r, ← smul_eq_mul, ← smul_dotProduct]
    congr 1
    funext k; simp [nx, mul_comm]
  rw [e1, e2, ← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum fun r _ => route_E_bound N hκ hlam0 x hx n r).trans ?_
  set m := routeCount N n
  set y : Fin R → ℝ := fun r => if 0 < m r then routeLoad0 N r / m r else 1
  have hfo := first_order N hκ m (x m) (hx m) y (fun r hr => by
      simp only [y, if_pos hr]; exact div_pos (routeLoad0_pos N hlam0 r) (by exact_mod_cast hr))
    (fun ℓ => by
      refine le_trans ?_ (hload ℓ)
      apply Finset.sum_le_sum; intro r _
      have hH0 : 0 ≤ N.H ℓ r := by rcases hH01 ℓ r with h | h <;> rw [h] <;> norm_num
      simp only [y]
      split_ifs with h
      · have : (m r : ℝ) ≠ 0 := by exact_mod_cast h.ne'
        rw [mul_assoc, mul_div_cancel₀ _ this]
      · have : m r = 0 := by omega
        simp [this, mul_nonneg hH0 (routeLoad0_pos N hlam0 r).le])
  refine le_trans (le_of_eq ?_) hfo
  apply Finset.sum_congr rfl; intro r _
  simp only [y]
  split_ifs with h
  · have hm : (m r : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    have hxr : x m r ≠ 0 := ((hx m).2.1 r h).ne'
    field_simp
  · have : m r = 0 := by omega
    simp [this]

end HTInsensBW.PhaseType



namespace HTInsensBW.PhaseType
open Matrix Filter Topology

variable {L R : ℕ}

lemma linV_eq_dot (N : BWNetwork L R) (c : Idx N → ℝ) (n : State N) :
    linV N c n = c ⬝ᵥ toReal N n := rfl

/-- drift of a quadratic form `n ↦ nᵀ K n` with symmetric `K` -/
lemma drift_qf (N : BWNetwork L R) (x : (Fin R → ℕ) → Fin R → ℝ) (ε : ℝ) (n : State N)
    (K : Matrix (Idx N) (Idx N) ℝ) (hK : Kᵀ = K) :
    ∑ j, wgt N x ε n j * (toReal N (tgt N n j) ⬝ᵥ (K *ᵥ toReal N (tgt N n j)) -
      toReal N n ⬝ᵥ (K *ᵥ toReal N n)) =
    2 * ((1 - ε) * (avec N ⬝ᵥ (K *ᵥ toReal N n)) +
      nx N x n ⬝ᵥ (Sfull N *ᵥ (K *ᵥ toReal N n))) +
    ∑ j, wgt N x ε n j * ((toReal N (tgt N n j) - toReal N n) ⬝ᵥ
      (K *ᵥ (toReal N (tgt N n j) - toReal N n))) := by
  have hj : ∀ j, toReal N (tgt N n j) ⬝ᵥ (K *ᵥ toReal N (tgt N n j)) -
      toReal N n ⬝ᵥ (K *ᵥ toReal N n) =
      2 * (linV N (K *ᵥ toReal N n) (tgt N n j) - linV N (K *ᵥ toReal N n) n) +
      (toReal N (tgt N n j) - toReal N n) ⬝ᵥ (K *ᵥ (toReal N (tgt N n j) - toReal N n)) := by
    intro j
    have := qf_add K hK (toReal N n) (toReal N (tgt N n j) - toReal N n)
    rw [add_sub_cancel] at this
    rw [this, linV_eq_dot, linV_eq_dot, ← dotProduct_sub]
  simp_rw [hj]
  rw [← drift_gen N x ε n (K *ᵥ toReal N n), Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intros; ring

lemma toReal_nonneg (N : BWNetwork L R) (n : State N) (i : Idx N) : 0 ≤ toReal N n i :=
  Nat.cast_nonneg _

lemma msq_nonneg_full (N : BWNetwork L R) (hκ : ∀ r, 0 < N.κ r) (hlam0 : ∀ r, 0 < N.lam0 r)
    (v : Idx N → ℝ) : 0 ≤ v ⬝ᵥ (Mfull N *ᵥ v) := by
  rw [Mfull, dot_blockDiag]
  exact Finset.sum_nonneg fun r _ => Mr_quad_nonneg N hκ hlam0 r _

theorem first_moment (N : BWNetwork L R)
    (hH01 : ∀ ℓ r, N.H ℓ r = 0 ∨ N.H ℓ r = 1)
    (hroute : ∀ r, ∃ ℓ, N.H ℓ r = 1) (hC : ∀ ℓ, 0 < N.C ℓ)
    (hκ : ∀ r, 0 < N.κ r) (hlam0 : ∀ r, 0 < N.lam0 r)
    (hload : ∀ ℓ, ∑ r, N.H ℓ r * routeLoad0 N r ≤ N.C ℓ)
    (x : (Fin R → ℕ) → Fin R → ℝ) (hx : ∀ m, IsWPFAllocation N m (x m))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (π : State N → ℝ) (hπ : IsStationary (rates N x ε) π) :
    Summable (fun n => π n * ∑ i, (n i : ℝ)) := by
  obtain ⟨Q, hQ⟩ := wgt_sum_le N x hx hH01 hroute hC hlam0 hε0 hε1
  obtain ⟨c0, hc0, hc⟩ := avec_M_lower N hκ hlam0
  have hQ0 : 0 ≤ Q := le_trans (Finset.sum_nonneg fun j _ =>
    wgt_nonneg N x hx hlam0 hε1 (fun _ => 0) j) (hQ _)
  set KM := ∑ a, ∑ b, |Mfull N a b|
  have hKM : 0 ≤ KM := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _
  set Kq := 2 * KM * (Fintype.card (Idx N) * 2)
  have hKq : 0 ≤ Kq := by positivity
  set V : State N → ℝ := fun n => toReal N n ⬝ᵥ (Mfull N *ᵥ toReal N n)
  set f : State N → ℝ := fun n => 2 * ε * c0 * ∑ i, (n i : ℝ)
  have hqb : ∀ n j, (toReal N (tgt N n j) - toReal N n) ⬝ᵥ
      (Mfull N *ᵥ (toReal N (tgt N n j) - toReal N n)) ≤ Kq := by
    intro n j
    set d := toReal N (tgt N n j) - toReal N n
    have hd : ∀ a, |d a| ≤ 2 := fun a => tgt_coord N n j a
    have h1 := qf_bound (Mfull N) d d 2 (by norm_num) hd
    have h2 : ∑ a, |d a| ≤ Fintype.card (Idx N) * 2 := by
      calc ∑ a, |d a| ≤ ∑ _a : Idx N, (2:ℝ) := Finset.sum_le_sum fun a _ => hd a
        _ = Fintype.card (Idx N) * 2 := by simp
    calc d ⬝ᵥ (Mfull N *ᵥ d) ≤ |d ⬝ᵥ (Mfull N *ᵥ d)| := le_abs_self _
      _ ≤ 2 * KM * ∑ a, |d a| := h1
      _ ≤ Kq := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hdrift : ∀ n, ∑ j, wgt N x ε n j * (V (tgt N n j) - V n) ≤ Q * Kq - f n := by
    intro n
    simp only [V]
    rw [drift_qf N x ε n (Mfull N) (Mfull_symm N)]
    have hD := D_bound N hH01 hκ hlam0 hload x hx n
    have hlow := hc (toReal N n) (toReal_nonneg N n)
    have hw : ∑ j, wgt N x ε n j * ((toReal N (tgt N n j) - toReal N n) ⬝ᵥ
        (Mfull N *ᵥ (toReal N (tgt N n j) - toReal N n))) ≤ Q * Kq := by
      calc _ ≤ ∑ j, wgt N x ε n j * Kq := Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hqb n j) (wgt_nonneg N x hx hlam0 hε1 n j)
        _ = (∑ j, wgt N x ε n j) * Kq := by rw [Finset.sum_mul]
        _ ≤ Q * Kq := mul_le_mul_of_nonneg_right (hQ n) hKq
    have e : ∑ i, toReal N n i = ∑ i, (n i : ℝ) := rfl
    simp only [f]
    rw [e] at hlow
    nlinarith
  obtain ⟨hS, _⟩ := gz_bound (rates N x ε) (tgt N) (wgt N x ε) (rates_rep N x ε)
    (wgt_nonneg N x hx hlam0 hε1) Q hQ π hπ V f (Q * Kq) (mul_nonneg hQ0 hKq)
    (fun n => msq_nonneg_full N hκ hlam0 _)
    (fun n => mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Nat.cast_nonneg _)) hdrift
  have : (fun n => π n * ∑ i, (n i : ℝ)) = fun n => (1 / (2 * ε * c0)) * (π n * f n) := by
    funext n; simp only [f]; field_simp
  rw [this]
  exact hS.mul_left _

end HTInsensBW.PhaseType



namespace HTInsensBW.PhaseType
open Matrix Filter Topology

variable {L R : ℕ}

lemma l9_mInner_comm (N : BWNetwork L R) (a c : Idx N → ℝ) : mInner N a c = mInner N c a := by
  rw [mInner, mInner, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm, Mfull_symm]

lemma l9_msq_add_smul (N : BWNetwork L R) (a c : Idx N → ℝ) (t : ℝ) :
    msq N (a + t • c) = msq N a + 2 * t * mInner N a c + t * t * msq N c := by
  have h := l9_mInner_comm N c a
  simp only [msq, mInner, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul] at h ⊢
  rw [h]; ring

lemma l9_sq_le (N : BWNetwork L R) (hκ : ∀ r, 0 < N.κ r) (hlam0 : ∀ r, 0 < N.lam0 r)
    (a c : Idx N → ℝ) : mInner N a c ^ 2 ≤ msq N a * msq N c := by
  have h := discrim_le_zero (a := msq N c) (b := 2 * mInner N a c) (c := msq N a) (fun t => by
    have h0 : 0 ≤ msq N (a + t • c) := msq_nonneg_full N hκ hlam0 _
    rw [l9_msq_add_smul] at h0
    have e : msq N c * (t * t) + 2 * mInner N a c * t + msq N a =
        msq N a + 2 * t * mInner N a c + t * t * msq N c := by ring
    rw [e]; exact h0)
  rw [discrim] at h
  nlinarith

lemma l9_abs_le (N : BWNetwork L R) (hκ : ∀ r, 0 < N.κ r) (hlam0 : ∀ r, 0 < N.lam0 r)
    (a c : Idx N → ℝ) : |mInner N a c| ≤ mNorm N a * mNorm N c := by
  have h0 : 0 ≤ msq N a := msq_nonneg_full N hκ hlam0 a
  rw [mNorm, mNorm, ← Real.sqrt_mul h0, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (l9_sq_le N hκ hlam0 a c)

lemma l9_dot_sum_left {ι κ : Type*} [Fintype ι] [Fintype κ] (f : κ → ℝ) (b : κ → ι → ℝ)
    (v : ι → ℝ) : (fun i => ∑ l, f l * b l i) ⬝ᵥ v = ∑ l, f l * (b l ⬝ᵥ v) := by
  simp only [dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intros; apply Finset.sum_congr rfl; intros; ring

lemma l9_J_blocks (N : BWNetwork L R) (a c : Idx N → ℝ) :
    mInner N a ((-Sfull N)ᵀ *ᵥ c) = ∑ r, (fun k => a ⟨r, k⟩) ⬝ᵥ
      ((Mr N r * (-subgen (N.D r))ᵀ) *ᵥ fun k => c ⟨r, k⟩) := by
  rw [mInner, mulVec_mulVec, Mfull_mul_negSfullT, dot_blockDiag]

lemma l9_msq_blocks (N : BWNetwork L R) (a : Idx N → ℝ) :
    msq N a = ∑ r, (fun k => a ⟨r, k⟩) ⬝ᵥ (Mr N r *ᵥ fun k => a ⟨r, k⟩) := by
  rw [msq, mInner, Mfull, dot_blockDiag]

noncomputable def yv (N : BWNetwork L R) (x : (Fin R → ℕ) → Fin R → ℝ) (n : State N) :
    Idx N → ℝ := nx N x n - rho0 N

noncomputable def vr (N : BWNetwork L R) (p : Fin L → ℝ) (r : Fin R) : ℝ := ∑ ℓ, N.H ℓ r * p ℓ

noncomputable def wv (N : BWNetwork L R) (p : Fin L → ℝ) : Idx N → ℝ :=
  fun i => ∑ ℓ, p ℓ * bvec N ℓ i

noncomputable def ncv (N : BWNetwork L R) (β : critical N → ℝ) : Idx N → ℝ :=
  fun i => ∑ ℓ, β ℓ * bvec N ℓ i

lemma l9_Jb (N : BWNetwork L R) (hκ : ∀ r, 0 < N.κ r) (hlam0 : ∀ r, 0 < N.lam0 r)
    (x : (Fin R → ℕ) → Fin R → ℝ) (n : State N) (ℓ : Fin L) :
    mInner N (bvec N ℓ) ((-Sfull N)ᵀ *ᵥ yv N x n) = slack N ℓ - unused N x n ℓ := by
  have h := prop_P1_proof N hκ hlam0 x n ℓ
  have e : yv N x n = -(rho0 N - nx N x n) := by rw [yv, neg_sub]
  rw [e, mulVec_neg]
  simp only [mInner, mulVec_neg, dotProduct_neg] at h ⊢
  rw [h]; ring

lemma l9_n_sub_w (N : BWNetwork L R) (hκ : ∀ r, 0 < N.κ r) (x : (Fin R → ℕ) → Fin R → ℝ)
    (hx : ∀ m, IsWPFAllocation N m (x m)) (n : State N) (p : Fin L → ℝ)
    (hp : IsKKTMultiplier N (routeCount N n) (x (routeCount N n)) p) :
    (fun i => toReal N n i - wv N p i) = fun i => vr N p i.1 / N.κ i.1 * yv N x n i := by
  funext ⟨r, k⟩
  simp only [wv, vr, yv, bvec, toReal, nx, Pi.sub_apply]
  have hw : ∑ ℓ, p ℓ * (rho0 N ⟨r, k⟩ * N.H ℓ r / N.κ r) =
      rho0 N ⟨r, k⟩ / N.κ r * ∑ ℓ, N.H ℓ r * p ℓ := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
  rw [hw]
  have hκr := (hκ r).ne'
  rcases Nat.eq_zero_or_pos (routeCount N n r) with h0 | hpos
  · have : n ⟨r, k⟩ = 0 := by have := coord_le_count N n r k; omega
    simp only [this, Nat.cast_zero, zero_mul, zero_sub]
    ring
  · have hxr := (hx (routeCount N n)).2.1 r hpos
    have hxe := hp.2.2 r hpos
    have hv : (∑ ℓ, N.H ℓ r * p ℓ) ≠ 0 := by
      intro h; rw [h, div_zero] at hxe; linarith
    rw [hxe]; field_simp

lemma l9_J_w (N : BWNetwork L R) (hκ : ∀ r, 0 < N.κ r) (hlam0 : ∀ r, 0 < N.lam0 r)
    (x : (Fin R → ℕ) → Fin R → ℝ) (n : State N) (p : Fin L → ℝ)
    (hp : IsKKTMultiplier N (routeCount N n) (x (routeCount N n)) p) :
    mInner N (wv N p) ((-Sfull N)ᵀ *ᵥ yv N x n) = ∑ ℓ, p ℓ * slack N ℓ := by
  have e : mInner N (wv N p) ((-Sfull N)ᵀ *ᵥ yv N x n) =
      ∑ ℓ, p ℓ * mInner N (bvec N ℓ) ((-Sfull N)ᵀ *ᵥ yv N x n) := by
    exact l9_dot_sum_left p (fun ℓ => bvec N ℓ) _
  rw [e]
  apply Finset.sum_congr rfl; intro ℓ _
  rw [l9_Jb N hκ hlam0 x n ℓ, mul_sub, unused, hp.2.1 ℓ, sub_zero]

lemma l9_J_nc (N : BWNetwork L R) (hκ : ∀ r, 0 < N.κ r) (hlam0 : ∀ r, 0 < N.lam0 r)
    (x : (Fin R → ℕ) → Fin R → ℝ) (hx : ∀ m, IsWPFAllocation N m (x m)) (n : State N)
    (β : critical N → ℝ) (hβ : ∀ ℓ, 0 ≤ β ℓ) :
    mInner N (ncv N β) ((-Sfull N)ᵀ *ᵥ yv N x n) ≤ 0 := by
  have e : mInner N (ncv N β) ((-Sfull N)ᵀ *ᵥ yv N x n) =
      ∑ ℓ, β ℓ * mInner N (bvec N ℓ) ((-Sfull N)ᵀ *ᵥ yv N x n) := by
    exact l9_dot_sum_left β (fun ℓ => bvec N ℓ) _
  rw [e]
  apply Finset.sum_nonpos; intro ℓ _
  rw [l9_Jb N hκ hlam0 x n ℓ]
  have hs : slack N ℓ = 0 := by
    have := (Finset.mem_filter.mp ℓ.2).2
    rw [slack, this, sub_self]
  have hu : 0 ≤ unused N x n ℓ := by
    have := (hx (routeCount N n)).2.2.1 ℓ
    rw [unused]; linarith
  rw [hs]
  exact mul_nonpos_of_nonneg_of_nonpos (hβ ℓ) (by linarith)

lemma l9_J_D (N : BWNetwork L R) (x : (Fin R → ℕ) → Fin R → ℝ) (n : State N) (p : Fin L → ℝ) :
    mInner N (fun i => vr N p i.1 / N.κ i.1 * yv N x n i) ((-Sfull N)ᵀ *ᵥ yv N x n) =
      ∑ r, vr N p r / N.κ r * ((fun k => yv N x n ⟨r, k⟩) ⬝ᵥ
        ((Mr N r * (-subgen (N.D r))ᵀ) *ᵥ fun k => yv N x n ⟨r, k⟩)) := by
  rw [l9_J_blocks]
  apply Finset.sum_congr rfl; intro r _
  have : (fun k => vr N p r / N.κ r * yv N x n ⟨r, k⟩) =
      (vr N p r / N.κ r) • fun k => yv N x n ⟨r, k⟩ := by funext k; simp
  simp only
  rw [this, smul_dotProduct, smul_eq_mul]

lemma l9_msq_D (N : BWNetwork L R) (x : (Fin R → ℕ) → Fin R → ℝ) (n : State N) (p : Fin L → ℝ) :
    msq N (fun i => vr N p i.1 / N.κ i.1 * yv N x n i) =
      ∑ r, (vr N p r / N.κ r) ^ 2 * ((fun k => yv N x n ⟨r, k⟩) ⬝ᵥ
        (Mr N r *ᵥ fun k => yv N x n ⟨r, k⟩)) := by
  rw [l9_msq_blocks]
  apply Finset.sum_congr rfl; intro r _
  have : (fun k => vr N p r / N.κ r * yv N x n ⟨r, k⟩) =
      (vr N p r / N.κ r) • fun k => yv N x n ⟨r, k⟩ := by funext k; simp
  simp only
  rw [this, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring

lemma l9_core (N : BWNetwork L R) (hκ : ∀ r, 0 < N.κ r) (hlam0 : ∀ r, 0 < N.lam0 r)
    (x : (Fin R → ℕ) → Fin R → ℝ) (hx : ∀ m, IsWPFAllocation N m (x m)) (n : State N)
    (p : Fin L → ℝ) (hp : IsKKTMultiplier N (routeCount N n) (x (routeCount N n)) p)
    (β : critical N → ℝ) (hβ : ∀ ℓ, 0 ≤ β ℓ) :
    ∑ r, vr N p r / N.κ r * ((fun k => yv N x n ⟨r, k⟩) ⬝ᵥ
        ((Mr N r * (-subgen (N.D r))ᵀ) *ᵥ fun k => yv N x n ⟨r, k⟩)) + ∑ ℓ, p ℓ * slack N ℓ ≤
      mInner N (fun i => toReal N n i - ncv N β i) ((-Sfull N)ᵀ *ᵥ yv N x n) := by
  set u := (-Sfull N)ᵀ *ᵥ yv N x n
  have h1 := l9_J_D N x n p
  have h2 := l9_J_w N hκ hlam0 x n p hp
  have h3 := l9_J_nc N hκ hlam0 x hx n β hβ
  have h4 := l9_n_sub_w N hκ x hx n p hp
  have e : mInner N (fun i => toReal N n i - ncv N β i) u =
      mInner N (fun i => toReal N n i - wv N p i) u + mInner N (wv N p) u -
        mInner N (ncv N β) u := by
    simp only [mInner, dotProduct]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intros; ring
  rw [h4] at e
  linarith

end HTInsensBW.PhaseType



namespace HTInsensBW.PhaseType
open Matrix Filter Topology

variable {L R : ℕ}

noncomputable def cdY (N : BWNetwork L R) : ℝ := ∑ a, |rho0 N a| + ∑ ℓ, N.C ℓ

noncomputable def c0Y (N : BWNetwork L R) : ℝ :=
  Real.sqrt (cdY N * (∑ a, ∑ b, |((-Sfull N) * Mfull N * (-Sfull N)ᵀ) a b|) *
    (Fintype.card (Idx N) * cdY N))

lemma l9_y_bound (N : BWNetwork L R) (hH01 : ∀ ℓ r, N.H ℓ r = 0 ∨ N.H ℓ r = 1)
    (hroute : ∀ r, ∃ ℓ, N.H ℓ r = 1) (hC : ∀ ℓ, 0 < N.C ℓ)
    (x : (Fin R → ℕ) → Fin R → ℝ) (hx : ∀ m, IsWPFAllocation N m (x m)) (n : State N)
    (a : Idx N) : |yv N x n a| ≤ cdY N := by
  rw [yv, Pi.sub_apply, abs_sub_comm]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · exact Finset.single_le_sum (f := fun a => |rho0 N a|) (fun a _ => abs_nonneg _)
      (Finset.mem_univ a)
  · rw [abs_of_nonneg (nx_nonneg N x hx n a)]; exact nx_le N x hx hH01 hroute hC n a

lemma l9_cd_nonneg (N : BWNetwork L R) (hC : ∀ ℓ, 0 < N.C ℓ) : 0 ≤ cdY N :=
  add_nonneg (Finset.sum_nonneg fun a _ => abs_nonneg _) (Finset.sum_nonneg fun ℓ _ => (hC ℓ).le)

lemma l9_mNorm_u (N : BWNetwork L R) (hH01 : ∀ ℓ r, N.H ℓ r = 0 ∨ N.H ℓ r = 1)
    (hroute : ∀ r, ∃ ℓ, N.H ℓ r = 1) (hC : ∀ ℓ, 0 < N.C ℓ)
    (x : (Fin R → ℕ) → Fin R → ℝ) (hx : ∀ m, IsWPFAllocation N m (x m)) (n : State N) :
    mNorm N ((-Sfull N)ᵀ *ᵥ yv N x n) ≤ c0Y N := by
  set y := yv N x n
  set A := -Sfull N
  have e1 : ∀ u : Idx N → ℝ, (Aᵀ *ᵥ y) ⬝ᵥ u = y ⬝ᵥ (A *ᵥ u) := fun u => by
    rw [dotProduct_mulVec, mulVec_transpose]
  have e : msq N (Aᵀ *ᵥ y) = y ⬝ᵥ ((A * Mfull N * Aᵀ) *ᵥ y) := by
    rw [msq, mInner, e1, mulVec_mulVec, mulVec_mulVec]
  have hb := qf_bound (A * Mfull N * Aᵀ) y y (cdY N) (l9_cd_nonneg N hC)
    (l9_y_bound N hH01 hroute hC x hx n)
  have hs : ∑ a, |y a| ≤ Fintype.card (Idx N) * cdY N := by
    calc ∑ a, |y a| ≤ ∑ _a : Idx N, cdY N :=
          Finset.sum_le_sum fun a _ => l9_y_bound N hH01 hroute hC x hx n a
      _ = Fintype.card (Idx N) * cdY N := by simp
  have hK : 0 ≤ ∑ a, ∑ b, |(A * Mfull N * Aᵀ) a b| :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _
  rw [mNorm, c0Y]
  apply Real.sqrt_le_sqrt
  rw [e]
  calc y ⬝ᵥ ((A * Mfull N * Aᵀ) *ᵥ y) ≤ |y ⬝ᵥ ((A * Mfull N * Aᵀ) *ᵥ y)| := le_abs_self _
    _ ≤ cdY N * (∑ a, ∑ b, |(A * Mfull N * Aᵀ) a b|) * ∑ a, |y a| := hb
    _ ≤ cdY N * (∑ a, ∑ b, |(A * Mfull N * Aᵀ) a b|) * (Fintype.card (Idx N) * cdY N) :=
        mul_le_mul_of_nonneg_left hs (mul_nonneg (l9_cd_nonneg N hC) hK)

lemma l9_vr_nonneg (N : BWNetwork L R) (hH01 : ∀ ℓ r, N.H ℓ r = 0 ∨ N.H ℓ r = 1)
    (p : Fin L → ℝ) (hp0 : ∀ ℓ, 0 ≤ p ℓ) (r : Fin R) : 0 ≤ vr N p r :=
  Finset.sum_nonneg fun ℓ _ => mul_nonneg (by rcases hH01 ℓ r with h | h <;> rw [h] <;> norm_num)
    (hp0 ℓ)

lemma l9_vr_le (N : BWNetwork L R) (hH01 : ∀ ℓ r, N.H ℓ r = 0 ∨ N.H ℓ r = 1)
    (p : Fin L → ℝ) (hp0 : ∀ ℓ, 0 ≤ p ℓ) (r : Fin R) : vr N p r ≤ ∑ ℓ, p ℓ :=
  Finset.sum_le_sum fun ℓ _ => by
    rcases hH01 ℓ r with h | h <;> rw [h] <;> linarith [hp0 ℓ]

/-- `E + F ≤ c₀ d` -/
lemma l9_EF (N : BWNetwork L R) (hH01 : ∀ ℓ r, N.H ℓ r = 0 ∨ N.H ℓ r = 1)
    (hroute : ∀ r, ∃ ℓ, N.H ℓ r = 1) (hC : ∀ ℓ, 0 < N.C ℓ)
    (hκ : ∀ r, 0 < N.κ r) (hlam0 : ∀ r, 0 < N.lam0 r)
    (x : (Fin R → ℕ) → Fin R → ℝ) (hx : ∀ m, IsWPFAllocation N m (x m)) (n : State N)
    (p : Fin L → ℝ) (hp : IsKKTMultiplier N (routeCount N n) (x (routeCount N n)) p)
    (β : critical N → ℝ) (hβ : ∀ ℓ, 0 ≤ β ℓ) :
    ∑ r, vr N p r / N.κ r * (1 / (2 * Kc (N.D r)) * ((fun k => yv N x n ⟨r, k⟩) ⬝ᵥ
        (Mr N r *ᵥ fun k => yv N x n ⟨r, k⟩))) + ∑ ℓ, p ℓ * slack N ℓ ≤
      c0Y N * mNorm N (fun i => toReal N n i - ncv N β i) := by
  have hc := l9_core N hκ hlam0 x hx n p hp β hβ
  have h1 : ∑ r, vr N p r / N.κ r * (1 / (2 * Kc (N.D r)) * ((fun k => yv N x n ⟨r, k⟩) ⬝ᵥ
        (Mr N r *ᵥ fun k => yv N x n ⟨r, k⟩))) ≤
      ∑ r, vr N p r / N.κ r * ((fun k => yv N x n ⟨r, k⟩) ⬝ᵥ
        ((Mr N r * (-subgen (N.D r))ᵀ) *ᵥ fun k => yv N x n ⟨r, k⟩)) := by
    apply Finset.sum_le_sum; intro r _
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (l9_vr_nonneg N hH01 p hp.1 r) (hκ r).le)
    rw [← mulVec_mulVec]
    exact key6 N hκ hlam0 r _
  have h2 := l9_abs_le N hκ hlam0 (fun i => toReal N n i - ncv N β i) ((-Sfull N)ᵀ *ᵥ yv N x n)
  have h3 := l9_mNorm_u N hH01 hroute hC x hx n
  have h4 : 0 ≤ mNorm N (fun i => toReal N n i - ncv N β i) := Real.sqrt_nonneg _
  have h5 := le_abs_self (mInner N (fun i => toReal N n i - ncv N β i) ((-Sfull N)ᵀ *ᵥ yv N x n))
  have h6 := mul_le_mul_of_nonneg_left h3 h4
  nlinarith

lemma l9_W (N : BWNetwork L R) (x : (Fin R → ℕ) → Fin R → ℝ)
    (hx : ∀ m, IsWPFAllocation N m (x m)) (n : State N)
    (p : Fin L → ℝ) (hp : IsKKTMultiplier N (routeCount N n) (x (routeCount N n)) p) :
    ∑ ℓ, p ℓ * N.C ℓ = wsum N n := by
  have e1 : ∀ ℓ, p ℓ * N.C ℓ = p ℓ * ∑ r, N.H ℓ r * (routeCount N n r : ℝ) * x (routeCount N n) r :=
    fun ℓ => by have := hp.2.1 ℓ; rw [mul_sub] at this; linarith
  simp_rw [e1, Finset.mul_sum]
  rw [Finset.sum_comm, wsum]
  apply Finset.sum_congr rfl; intro r _
  have e2 : ∑ ℓ, p ℓ * (N.H ℓ r * (routeCount N n r : ℝ) * x (routeCount N n) r) =
      vr N p r * (routeCount N n r : ℝ) * x (routeCount N n) r := by
    rw [vr, Finset.sum_mul, Finset.sum_mul]; apply Finset.sum_congr rfl; intros; ring
  rw [e2]
  rcases Nat.eq_zero_or_pos (routeCount N n r) with h0 | hpos
  · simp [h0]
  · have hxr := (hx (routeCount N n)).2.1 r hpos
    have hxe := hp.2.2 r hpos
    have hv : vr N p r ≠ 0 := by
      intro h; rw [vr] at h; rw [h, div_zero] at hxe; linarith
    rw [hxe, vr] at *
    field_simp

end HTInsensBW.PhaseType



namespace HTInsensBW.PhaseType
open Matrix Filter Topology

variable {L R : ℕ}

noncomputable def KtotY (N : BWNetwork L R) : ℝ := ∑ r, 2 * Kc (N.D r) / N.κ r
noncomputable def CinvY (N : BWNetwork L R) : ℝ := ∑ ℓ, 1 / N.C ℓ
noncomputable def SinvY (N : BWNetwork L R) : ℝ :=
  ∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ ∉ critical N), 1 / slack N ℓ
noncomputable def bmaxY (N : BWNetwork L R) : ℝ := ∑ ℓ, ∑ i, |bvec N ℓ i|
noncomputable def c7Y (N : BWNetwork L R) : ℝ :=
  bmaxY N * (∑ a, ∑ b, |Mfull N a b|) * (Fintype.card (Idx N) * bmaxY N)
noncomputable def caY (N : BWNetwork L R) : ℝ :=
  ∑ ℓ₁, ∑ ℓ₂, |(Wm N)⁻¹ ℓ₁ ℓ₂| * mNorm N (bvec N ℓ₂)

lemma l9_slack_nonneg (N : BWNetwork L R) (hload : ∀ ℓ, ∑ r, N.H ℓ r * routeLoad0 N r ≤ N.C ℓ)
    (ℓ : Fin L) : 0 ≤ slack N ℓ := by rw [slack]; linarith [hload ℓ]

lemma l9_slack_pos (N : BWNetwork L R) (hload : ∀ ℓ, ∑ r, N.H ℓ r * routeLoad0 N r ≤ N.C ℓ)
    (ℓ : Fin L) (hℓ : ℓ ∉ critical N) : 0 < slack N ℓ := by
  rcases (l9_slack_nonneg N hload ℓ).lt_or_eq with h | h
  · exact h
  · exfalso; apply hℓ
    rw [critical, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [slack] at h; linarith

lemma l9_Sinv_nonneg (N : BWNetwork L R) (hload : ∀ ℓ, ∑ r, N.H ℓ r * routeLoad0 N r ≤ N.C ℓ) :
    0 ≤ SinvY N :=
  Finset.sum_nonneg fun ℓ hℓ => (one_div_pos.mpr
    (l9_slack_pos N hload ℓ (Finset.mem_filter.mp hℓ).2)).le

lemma l9_P'_le (N : BWNetwork L R) (hload : ∀ ℓ, ∑ r, N.H ℓ r * routeLoad0 N r ≤ N.C ℓ)
    (p : Fin L → ℝ) (hp0 : ∀ ℓ, 0 ≤ p ℓ) :
    ∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ ∉ critical N), p ℓ ≤
      SinvY N * ∑ ℓ, p ℓ * slack N ℓ := by
  rw [SinvY, Finset.sum_mul]
  apply Finset.sum_le_sum; intro ℓ hℓ
  have hs := l9_slack_pos N hload ℓ (Finset.mem_filter.mp hℓ).2
  have h1 : p ℓ * slack N ℓ ≤ ∑ ℓ, p ℓ * slack N ℓ :=
    Finset.single_le_sum (f := fun ℓ => p ℓ * slack N ℓ)
      (fun ℓ _ => mul_nonneg (hp0 ℓ) (l9_slack_nonneg N hload ℓ)) (Finset.mem_univ ℓ)
  rw [one_div_mul_eq_div, le_div_iff₀ hs]
  exact h1

lemma l9_P_le (N : BWNetwork L R) (hC : ∀ ℓ, 0 < N.C ℓ) (x : (Fin R → ℕ) → Fin R → ℝ)
    (hx : ∀ m, IsWPFAllocation N m (x m)) (n : State N)
    (p : Fin L → ℝ) (hp : IsKKTMultiplier N (routeCount N n) (x (routeCount N n)) p) :
    ∑ ℓ, p ℓ ≤ CinvY N * wsum N n := by
  rw [CinvY, Finset.sum_mul, ← l9_W N x hx n p hp]
  apply Finset.sum_le_sum; intro ℓ _
  have h1 : p ℓ * N.C ℓ ≤ ∑ ℓ, p ℓ * N.C ℓ :=
    Finset.single_le_sum (f := fun ℓ => p ℓ * N.C ℓ)
      (fun ℓ _ => mul_nonneg (hp.1 ℓ) (hC ℓ).le) (Finset.mem_univ ℓ)
  rw [one_div_mul_eq_div, le_div_iff₀ (hC ℓ)]
  exact h1

lemma l9_msqD_le (N : BWNetwork L R) (hH01 : ∀ ℓ r, N.H ℓ r = 0 ∨ N.H ℓ r = 1)
    (hκ : ∀ r, 0 < N.κ r) (hlam0 : ∀ r, 0 < N.lam0 r)
    (x : (Fin R → ℕ) → Fin R → ℝ) (n : State N) (p : Fin L → ℝ) (hp0 : ∀ ℓ, 0 ≤ p ℓ) :
    msq N (fun i => vr N p i.1 / N.κ i.1 * yv N x n i) ≤ KtotY N * (∑ ℓ, p ℓ) *
      ∑ r, vr N p r / N.κ r * (1 / (2 * Kc (N.D r)) * ((fun k => yv N x n ⟨r, k⟩) ⬝ᵥ
        (Mr N r *ᵥ fun k => yv N x n ⟨r, k⟩))) := by
  rw [l9_msq_D, Finset.mul_sum]
  apply Finset.sum_le_sum; intro r _
  set q := (fun k => yv N x n ⟨r, k⟩) ⬝ᵥ (Mr N r *ᵥ fun k => yv N x n ⟨r, k⟩)
  have hq : 0 ≤ q := Mr_quad_nonneg N hκ hlam0 r _
  have hK := Kc_pos (N.D r)
  have hv0 := l9_vr_nonneg N hH01 p hp0 r
  have hvP := l9_vr_le N hH01 p hp0 r
  have hkt : 2 * Kc (N.D r) / N.κ r ≤ KtotY N :=
    Finset.single_le_sum (f := fun r => 2 * Kc (N.D r) / N.κ r)
      (fun r _ => div_nonneg (mul_nonneg zero_le_two (Kc_pos _).le) (hκ r).le) (Finset.mem_univ r)
  have hκr := hκ r
  have e : (vr N p r / N.κ r) ^ 2 * q = (2 * Kc (N.D r) / N.κ r * vr N p r) *
      (vr N p r / N.κ r * (1 / (2 * Kc (N.D r)) * q)) := by
    field_simp
  rw [e]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (div_nonneg hv0 hκr.le)
    (mul_nonneg (by positivity) hq))
  exact mul_le_mul hkt hvP hv0 (le_trans (div_nonneg (mul_nonneg zero_le_two hK.le) hκr.le) hkt)

lemma l9_a_bound (N : BWNetwork L R) (p : Fin L → ℝ) (hp0 : ∀ ℓ, 0 ≤ p ℓ) (i : Idx N) :
    |wv N p i - ncv N (fun ℓ => p ℓ.1) i| ≤
      (∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ ∉ critical N), p ℓ) * bmaxY N := by
  have e : wv N p i - ncv N (fun ℓ => p ℓ.1) i =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ ∉ critical N), p ℓ * bvec N ℓ i := by
    have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun ℓ => ℓ ∈ critical N)
      (fun ℓ => p ℓ * bvec N ℓ i)
    have h2 : ∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ ∈ critical N), p ℓ * bvec N ℓ i =
        ncv N (fun ℓ => p ℓ.1) i := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter, ncv, ← Finset.sum_coe_sort]
    show ∑ ℓ, p ℓ * bvec N ℓ i - ncv N (fun ℓ => p ℓ.1) i = _
    linarith
  rw [e, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ => ?_)
  rw [abs_mul, abs_of_nonneg (hp0 ℓ)]
  apply mul_le_mul_of_nonneg_left _ (hp0 ℓ)
  calc |bvec N ℓ i| ≤ ∑ i, |bvec N ℓ i| :=
        Finset.single_le_sum (f := fun i => |bvec N ℓ i|) (fun i _ => abs_nonneg _)
          (Finset.mem_univ i)
    _ ≤ bmaxY N := Finset.single_le_sum (f := fun ℓ => ∑ i, |bvec N ℓ i|)
          (fun ℓ _ => Finset.sum_nonneg fun i _ => abs_nonneg _) (Finset.mem_univ ℓ)

lemma l9_msqa_le (N : BWNetwork L R) (p : Fin L → ℝ) (hp0 : ∀ ℓ, 0 ≤ p ℓ) :
    msq N (fun i => wv N p i - ncv N (fun ℓ => p ℓ.1) i) ≤
      c7Y N * (∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ ∉ critical N), p ℓ) ^ 2 := by
  set P' := ∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ ∉ critical N), p ℓ
  set a := fun i => wv N p i - ncv N (fun ℓ => p ℓ.1) i
  have hP' : 0 ≤ P' := Finset.sum_nonneg fun ℓ _ => hp0 ℓ
  have hbm : 0 ≤ bmaxY N := Finset.sum_nonneg fun ℓ _ => Finset.sum_nonneg fun i _ => abs_nonneg _
  have hd : ∀ i, |a i| ≤ P' * bmaxY N := fun i => l9_a_bound N p hp0 i
  have hb := qf_bound (Mfull N) a a (P' * bmaxY N) (mul_nonneg hP' hbm) hd
  have hs : ∑ i, |a i| ≤ Fintype.card (Idx N) * (P' * bmaxY N) := by
    calc ∑ i, |a i| ≤ ∑ _i : Idx N, P' * bmaxY N := Finset.sum_le_sum fun i _ => hd i
      _ = Fintype.card (Idx N) * (P' * bmaxY N) := by simp
  have hM : 0 ≤ ∑ a, ∑ b, |Mfull N a b| :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _
  calc msq N a ≤ |a ⬝ᵥ (Mfull N *ᵥ a)| := le_abs_self _
    _ ≤ P' * bmaxY N * (∑ a, ∑ b, |Mfull N a b|) * ∑ i, |a i| := hb
    _ ≤ P' * bmaxY N * (∑ a, ∑ b, |Mfull N a b|) * (Fintype.card (Idx N) * (P' * bmaxY N)) :=
        mul_le_mul_of_nonneg_left hs (mul_nonneg (mul_nonneg hP' hbm) hM)
    _ = c7Y N * P' ^ 2 := by rw [c7Y]; ring

lemma l9_alpha_bound (N : BWNetwork L R) (hκ : ∀ r, 0 < N.κ r) (hlam0 : ∀ r, 0 < N.lam0 r)
    (u : Idx N → ℝ) (ℓ : critical N) : |alphaS N u ℓ| ≤ caY N * mNorm N u := by
  have e : alphaS N u ℓ = ∑ ℓ₂, (Wm N)⁻¹ ℓ ℓ₂ * mInner N (bvec N ℓ₂) u := by
    rw [alphaS]; rfl
  rw [e]
  have hu : 0 ≤ mNorm N u := Real.sqrt_nonneg _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ ℓ₂, |(Wm N)⁻¹ ℓ ℓ₂ * mInner N (bvec N ℓ₂) u|
      ≤ ∑ ℓ₂, |(Wm N)⁻¹ ℓ ℓ₂| * mNorm N (bvec N ℓ₂) * mNorm N u :=
        Finset.sum_le_sum fun ℓ₂ _ => by
          rw [abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (l9_abs_le N hκ hlam0 _ _) (abs_nonneg _)
    _ = (∑ ℓ₂, |(Wm N)⁻¹ ℓ ℓ₂| * mNorm N (bvec N ℓ₂)) * mNorm N u := by rw [Finset.sum_mul]
    _ ≤ caY N * mNorm N u := by
        apply mul_le_mul_of_nonneg_right _ hu
        exact Finset.single_le_sum (f := fun ℓ₁ => ∑ ℓ₂, |(Wm N)⁻¹ ℓ₁ ℓ₂| * mNorm N (bvec N ℓ₂))
          (fun ℓ₁ _ => Finset.sum_nonneg fun ℓ₂ _ =>
            mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (Finset.mem_univ ℓ)

lemma l9_alpha_add (N : BWNetwork L R) (u v : Idx N → ℝ) :
    alphaS N (u + v) = alphaS N u + alphaS N v := by
  rw [alphaS, alphaS, alphaS, mulVec_add, mulVec_add, mulVec_add]

lemma l9_alpha_ncv (N : BWNetwork L R) (hrank : N.H.rank = L) (hκ : ∀ r, 0 < N.κ r)
    (hlam0 : ∀ r, 0 < N.lam0 r) (q : critical N → ℝ) : alphaS N (ncv N q) = q := by
  have e1 : ncv N q = (Bs N)ᵀ *ᵥ q := by
    funext i; simp only [ncv, mulVec, dotProduct, transpose_apply, Bs, of_apply]
    apply Finset.sum_congr rfl; intros; ring
  have e2 : Bs N *ᵥ (Mfull N *ᵥ ((Bs N)ᵀ *ᵥ q)) = Wm N *ᵥ q := by
    rw [Wm, ← mulVec_mulVec, ← mulVec_mulVec]
  rw [e1, alphaS, e2]
  change (Wm N)⁻¹ *ᵥ (Wm N *ᵥ q) = q
  rw [mulVec_mulVec, inv_mul_W N hrank hκ hlam0, one_mulVec]

end HTInsensBW.PhaseType



namespace HTInsensBW.PhaseType
open Matrix Filter Topology

variable {L R : ℕ}

lemma l9_per_beta (N : BWNetwork L R)
    (hH01 : ∀ ℓ r, N.H ℓ r = 0 ∨ N.H ℓ r = 1) (hrank : N.H.rank = L)
    (hroute : ∀ r, ∃ ℓ, N.H ℓ r = 1) (hC : ∀ ℓ, 0 < N.C ℓ)
    (hκ : ∀ r, 0 < N.κ r) (hlam0 : ∀ r, 0 < N.lam0 r)
    (hload : ∀ ℓ, ∑ r, N.H ℓ r * routeLoad0 N r ≤ N.C ℓ)
    (x : (Fin R → ℕ) → Fin R → ℝ) (hx : ∀ m, IsWPFAllocation N m (x m)) (n : State N)
    (p : Fin L → ℝ) (hp : IsKKTMultiplier N (routeCount N n) (x (routeCount N n)) p)
    (β : critical N → ℝ) (hβ : ∀ ℓ, 0 ≤ β ℓ) :
    (∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ ∉ critical N), p ℓ ≤
      (SinvY N * c0Y N + 1) * mNorm N (fun i => toReal N n i - ncv N β i)) ∧
    ∀ ℓ : critical N, (alphaS N (toReal N n) ℓ - p ℓ.1) ^ 2 ≤
      (2 * caY N ^ 2 * (KtotY N * CinvY N * c0Y N + c7Y N * SinvY N * c0Y N * CinvY N) + 1) *
        wsum N n * mNorm N (fun i => toReal N n i - ncv N β i) := by
  set d := mNorm N (fun i => toReal N n i - ncv N β i)
  set E := ∑ r, vr N p r / N.κ r * (1 / (2 * Kc (N.D r)) * ((fun k => yv N x n ⟨r, k⟩) ⬝ᵥ
        (Mr N r *ᵥ fun k => yv N x n ⟨r, k⟩)))
  set F := ∑ ℓ, p ℓ * slack N ℓ
  set P := ∑ ℓ, p ℓ
  set P' := ∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ ∉ critical N), p ℓ
  set W := wsum N n
  have hp0 := hp.1
  have hEF : E + F ≤ c0Y N * d := l9_EF N hH01 hroute hC hκ hlam0 x hx n p hp β hβ
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun r _ =>
    mul_nonneg (div_nonneg (l9_vr_nonneg N hH01 p hp0 r) (hκ r).le)
      (mul_nonneg (one_div_pos.mpr (mul_pos two_pos (Kc_pos _))).le
        (Mr_quad_nonneg N hκ hlam0 r _))
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun ℓ _ => mul_nonneg (hp0 ℓ) (l9_slack_nonneg N hload ℓ)
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hc0 : 0 ≤ c0Y N := Real.sqrt_nonneg _
  have hS0 := l9_Sinv_nonneg N hload
  have hCi : 0 ≤ CinvY N := Finset.sum_nonneg fun ℓ _ => (one_div_pos.mpr (hC ℓ)).le
  have hKt : 0 ≤ KtotY N := Finset.sum_nonneg fun r _ =>
    div_nonneg (mul_nonneg zero_le_two (Kc_pos _).le) (hκ r).le
  have hbm : 0 ≤ bmaxY N := Finset.sum_nonneg fun ℓ _ => Finset.sum_nonneg fun i _ => abs_nonneg _
  have hM : 0 ≤ ∑ a, ∑ b, |Mfull N a b| :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _
  have hc7 : 0 ≤ c7Y N := by
    rw [c7Y]; exact mul_nonneg (mul_nonneg hbm hM) (mul_nonneg (Nat.cast_nonneg _) hbm)
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun r _ => mul_nonneg (hκ r).le (Nat.cast_nonneg _)
  have hFd : F ≤ c0Y N * d := by linarith
  have hEd : E ≤ c0Y N * d := by linarith
  have hP'F : P' ≤ SinvY N * F := l9_P'_le N hload p hp0
  have hP'd : P' ≤ SinvY N * (c0Y N * d) := hP'F.trans (mul_le_mul_of_nonneg_left hFd hS0)
  have hP'0 : 0 ≤ P' := Finset.sum_nonneg fun ℓ _ => hp0 ℓ
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun ℓ _ => hp0 ℓ
  have hP'P : P' ≤ P := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun ℓ _ _ => hp0 ℓ)
  have hPW : P ≤ CinvY N * W := l9_P_le N hC x hx n p hp
  refine ⟨?_, ?_⟩
  · have : SinvY N * (c0Y N * d) ≤ (SinvY N * c0Y N + 1) * d := by nlinarith
    linarith
  intro ℓ
  set Dy : Idx N → ℝ := fun i => vr N p i.1 / N.κ i.1 * yv N x n i
  set a : Idx N → ℝ := fun i => wv N p i - ncv N (fun ℓ => p ℓ.1) i
  have hdec : toReal N n = Dy + a + ncv N (fun ℓ => p ℓ.1) := by
    have h4 := l9_n_sub_w N hκ x hx n p hp
    funext i
    have := congrFun h4 i
    simp only [Pi.add_apply, Dy, a]
    try simp only at this
    linarith
  have hα : alphaS N (toReal N n) ℓ - p ℓ.1 = alphaS N Dy ℓ + alphaS N a ℓ := by
    rw [hdec, l9_alpha_add, l9_alpha_add, l9_alpha_ncv N hrank hκ hlam0]
    simp only [Pi.add_apply]; ring
  have hca : 0 ≤ caY N := Finset.sum_nonneg fun ℓ₁ _ => Finset.sum_nonneg fun ℓ₂ _ =>
    mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have h1 := l9_alpha_bound N hκ hlam0 Dy ℓ
  have h2 := l9_alpha_bound N hκ hlam0 a ℓ
  have hmD : mNorm N Dy ^ 2 = msq N Dy := Real.sq_sqrt (msq_nonneg_full N hκ hlam0 _)
  have hma : mNorm N a ^ 2 = msq N a := Real.sq_sqrt (msq_nonneg_full N hκ hlam0 _)
  have hmD0 : 0 ≤ mNorm N Dy := Real.sqrt_nonneg _
  have hma0 : 0 ≤ mNorm N a := Real.sqrt_nonneg _
  have hsq : (alphaS N (toReal N n) ℓ - p ℓ.1) ^ 2 ≤ 2 * caY N ^ 2 * (msq N Dy + msq N a) := by
    rw [hα, ← hmD, ← hma]
    have h3 : |alphaS N Dy ℓ + alphaS N a ℓ| ≤ caY N * mNorm N Dy + caY N * mNorm N a :=
      (abs_add_le _ _).trans (add_le_add h1 h2)
    have h4 : (alphaS N Dy ℓ + alphaS N a ℓ) ^ 2 ≤ (caY N * mNorm N Dy + caY N * mNorm N a) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    nlinarith [sq_nonneg (mNorm N Dy - mNorm N a)]
  have hDy : msq N Dy ≤ KtotY N * CinvY N * c0Y N * W * d := by
    have := l9_msqD_le N hH01 hκ hlam0 x n p hp0
    calc msq N Dy ≤ KtotY N * P * E := this
      _ ≤ KtotY N * (CinvY N * W) * (c0Y N * d) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hPW hKt) hEd hE0 (mul_nonneg hKt (mul_nonneg hCi hW0))
      _ = KtotY N * CinvY N * c0Y N * W * d := by ring
  have hA : msq N a ≤ c7Y N * SinvY N * c0Y N * CinvY N * W * d := by
    have := l9_msqa_le N p hp0
    calc msq N a ≤ c7Y N * P' ^ 2 := this
      _ ≤ c7Y N * (P' * P) := by
          apply mul_le_mul_of_nonneg_left _ hc7
          rw [sq]; exact mul_le_mul_of_nonneg_left hP'P hP'0
      _ ≤ c7Y N * ((SinvY N * (c0Y N * d)) * (CinvY N * W)) := by
          apply mul_le_mul_of_nonneg_left _ hc7
          exact mul_le_mul hP'd hPW hP0 (mul_nonneg hS0 (mul_nonneg hc0 hd0))
      _ = c7Y N * SinvY N * c0Y N * CinvY N * W * d := by ring
  have hWd : 0 ≤ W * d := mul_nonneg hW0 hd0
  calc (alphaS N (toReal N n) ℓ - p ℓ.1) ^ 2 ≤ 2 * caY N ^ 2 * (msq N Dy + msq N a) := hsq
    _ ≤ 2 * caY N ^ 2 * (KtotY N * CinvY N * c0Y N * W * d +
          c7Y N * SinvY N * c0Y N * CinvY N * W * d) :=
        mul_le_mul_of_nonneg_left (add_le_add hDy hA) (by positivity)
    _ = 2 * caY N ^ 2 * (KtotY N * CinvY N * c0Y N + c7Y N * SinvY N * c0Y N * CinvY N) *
          (W * d) := by ring
    _ ≤ (2 * caY N ^ 2 * (KtotY N * CinvY N * c0Y N + c7Y N * SinvY N * c0Y N * CinvY N) + 1) *
          (W * d) := by linarith
    _ = _ := by ring

theorem lemma_9_proof {L R : ℕ} (N : BWNetwork L R)
    (hH01 : ∀ ℓ r, N.H ℓ r = 0 ∨ N.H ℓ r = 1) (hrank : N.H.rank = L)
    (hroute : ∀ r, ∃ ℓ, N.H ℓ r = 1) (hC : ∀ ℓ, 0 < N.C ℓ)
    (hκ : ∀ r, 0 < N.κ r) (hlam0 : ∀ r, 0 < N.lam0 r)
    (hload : ∀ ℓ, ∑ r, N.H ℓ r * routeLoad0 N r ≤ N.C ℓ) (hLs : (critical N).Nonempty)
    (x : (Fin R → ℕ) → Fin R → ℝ) (hx : ∀ m, IsWPFAllocation N m (x m)) :
    ∃ B2 B3 : ℝ, 0 < B2 ∧ 0 < B3 ∧ ∀ (n : State N) (p : Fin L → ℝ),
      IsKKTMultiplier N (routeCount N n) (x (routeCount N n)) p →
      (∀ (ℓ : Fin L) (hℓ : ℓ ∈ critical N),
        |alphaS N (toReal N n) ⟨ℓ, hℓ⟩ - p ℓ| ≤
          B2 * Real.sqrt (perpNorm N (toReal N n)) * Real.sqrt (wsum N n)) ∧
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ ∉ critical N), p ℓ ≤
        B3 * perpNorm N (toReal N n) := by
  set Bsq := 2 * caY N ^ 2 * (KtotY N * CinvY N * c0Y N + c7Y N * SinvY N * c0Y N * CinvY N) + 1
  have hBsq : 0 < Bsq := by
    have : 0 ≤ 2 * caY N ^ 2 * (KtotY N * CinvY N * c0Y N + c7Y N * SinvY N * c0Y N * CinvY N) := by
      have hc0 : 0 ≤ c0Y N := Real.sqrt_nonneg _
      have hS0 := l9_Sinv_nonneg N hload
      have hCi : 0 ≤ CinvY N := Finset.sum_nonneg fun ℓ _ => (one_div_pos.mpr (hC ℓ)).le
      have hKt : 0 ≤ KtotY N := Finset.sum_nonneg fun r _ =>
        div_nonneg (mul_nonneg zero_le_two (Kc_pos _).le) (hκ r).le
      have hbm : 0 ≤ bmaxY N :=
        Finset.sum_nonneg fun ℓ _ => Finset.sum_nonneg fun i _ => abs_nonneg _
      have hM : 0 ≤ ∑ a, ∑ b, |Mfull N a b| :=
        Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _
      have hc7 : 0 ≤ c7Y N := by
        rw [c7Y]; exact mul_nonneg (mul_nonneg hbm hM) (mul_nonneg (Nat.cast_nonneg _) hbm)
      positivity
    linarith
  have hS0 := l9_Sinv_nonneg N hload
  have hc0 : 0 ≤ c0Y N := Real.sqrt_nonneg _
  have hB3 : 0 < SinvY N * c0Y N + 1 := by nlinarith
  refine ⟨Real.sqrt Bsq, SinvY N * c0Y N + 1, Real.sqrt_pos.mpr hBsq, hB3, ?_⟩
  intro n p hp
  have hper := fun β hβ => l9_per_beta N hH01 hrank hroute hC hκ hlam0 hload x hx n p hp β hβ
  set S := (fun α : critical N → ℝ => mNorm N (fun i => toReal N n i - ∑ ℓ, α ℓ * bvec N ℓ i)) ''
    {α | ∀ ℓ, 0 ≤ α ℓ} with hSdef
  have hne : S.Nonempty := ⟨_, ⟨0, fun _ => le_refl _, rfl⟩⟩
  have hperp : perpNorm N (toReal N n) = sInf S := rfl
  have hperp0 : 0 ≤ perpNorm N (toReal N n) := by
    rw [hperp]
    exact le_csInf hne (fun b ⟨β, _, hb⟩ => hb ▸ Real.sqrt_nonneg _)
  have hW0 : 0 ≤ wsum N n := Finset.sum_nonneg fun r _ => mul_nonneg (hκ r).le (Nat.cast_nonneg _)
  refine ⟨fun ℓ hℓ => ?_, ?_⟩
  · set t := (alphaS N (toReal N n) ⟨ℓ, hℓ⟩ - p ℓ) ^ 2
    have hrhs : 0 ≤ Real.sqrt Bsq * Real.sqrt (perpNorm N (toReal N n)) * Real.sqrt (wsum N n) :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    rcases hW0.lt_or_eq with hW | hW
    · have hkey : t ≤ Bsq * wsum N n * perpNorm N (toReal N n) := by
        have hBW : 0 < Bsq * wsum N n := mul_pos hBsq hW
        have : t / (Bsq * wsum N n) ≤ perpNorm N (toReal N n) := by
          rw [hperp]
          refine le_csInf hne (fun b ⟨β, hβ, hb⟩ => ?_)
          rw [← hb, div_le_iff₀ hBW]
          have := (hper β hβ).2 ⟨ℓ, hℓ⟩
          have e : mNorm N (fun i => toReal N n i - ncv N β i) =
              mNorm N (fun i => toReal N n i - ∑ ℓ, β ℓ * bvec N ℓ i) := rfl
          rw [e] at this
          linarith
        rw [div_le_iff₀ hBW] at this
        linarith
      calc |alphaS N (toReal N n) ⟨ℓ, hℓ⟩ - p ℓ| = Real.sqrt t := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (Bsq * wsum N n * perpNorm N (toReal N n)) := Real.sqrt_le_sqrt hkey
        _ = Real.sqrt Bsq * Real.sqrt (perpNorm N (toReal N n)) * Real.sqrt (wsum N n) := by
            rw [Real.sqrt_mul (mul_nonneg hBsq.le hW0), Real.sqrt_mul hBsq.le]; ring
    · have h0 := (hper 0 (fun _ => le_refl _)).2 ⟨ℓ, hℓ⟩
      rw [← hW, mul_zero, zero_mul] at h0
      have : t = 0 := le_antisymm h0 (sq_nonneg _)
      have : |alphaS N (toReal N n) ⟨ℓ, hℓ⟩ - p ℓ| = 0 := by
        rw [← Real.sqrt_sq_eq_abs]; change Real.sqrt t = 0; rw [this, Real.sqrt_zero]
      rw [this]; exact hrhs
  · have : (∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ ∉ critical N), p ℓ) / (SinvY N * c0Y N + 1) ≤
        perpNorm N (toReal N n) := by
      rw [hperp]
      refine le_csInf hne (fun b ⟨β, hβ, hb⟩ => ?_)
      rw [← hb, div_le_iff₀ hB3]
      have := (hper β hβ).1
      have e : mNorm N (fun i => toReal N n i - ncv N β i) =
          mNorm N (fun i => toReal N n i - ∑ ℓ, β ℓ * bvec N ℓ i) := rfl
      rw [e] at this
      linarith
    rw [div_le_iff₀ hB3] at this
    linarith

end HTInsensBW.PhaseType


open HTInsensBW.PhaseType Matrix MeasureTheory

theorem solution {L R : ℕ} (N : BWNetwork L R)
    (hH01 : ∀ ℓ r, N.H ℓ r = 0 ∨ N.H ℓ r = 1) (hrank : N.H.rank = L)
    (hroute : ∀ r, ∃ ℓ, N.H ℓ r = 1) (hC : ∀ ℓ, 0 < N.C ℓ)
    (hκ : ∀ r, 0 < N.κ r) (hlam0 : ∀ r, 0 < N.lam0 r)
    (hload : ∀ ℓ, ∑ r, N.H ℓ r * routeLoad0 N r ≤ N.C ℓ) (hLs : (critical N).Nonempty)
    (x : (Fin R → ℕ) → Fin R → ℝ) (hx : ∀ m, IsWPFAllocation N m (x m)) :
    ∃ B2 B3 : ℝ, 0 < B2 ∧ 0 < B3 ∧ ∀ (n : State N) (p : Fin L → ℝ),
      IsKKTMultiplier N (routeCount N n) (x (routeCount N n)) p →
      (∀ (ℓ : Fin L) (hℓ : ℓ ∈ critical N),
        |alphaS N (toReal N n) ⟨ℓ, hℓ⟩ - p ℓ| ≤
          B2 * Real.sqrt (perpNorm N (toReal N n)) * Real.sqrt (wsum N n)) ∧
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ ∉ critical N), p ℓ ≤
        B3 * perpNorm N (toReal N n) := by
  exact lemma_9_proof N hH01 hrank hroute hC hκ hlam0 hload hLs x hx
