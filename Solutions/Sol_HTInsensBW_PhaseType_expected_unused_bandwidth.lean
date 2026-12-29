import Mathlib
import Definitions.Def_HTInsensBW_PhaseType_Model


namespace HTInsensBW.PhaseType
open Matrix

noncomputable def shiftM (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => if (j : ℕ) = i + 1 then 1 else 0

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

lemma unused_nonneg (N : BWNetwork L R) (x : (Fin R → ℕ) → Fin R → ℝ)
    (hx : ∀ m, IsWPFAllocation N m (x m)) (n : State N) (ℓ : Fin L) : 0 ≤ unused N x n ℓ := by
  have := (hx (routeCount N n)).2.2.1 ℓ
  rw [unused]; linarith

lemma unused_le (N : BWNetwork L R) (x : (Fin R → ℕ) → Fin R → ℝ)
    (hx : ∀ m, IsWPFAllocation N m (x m)) (hH01 : ∀ ℓ r, N.H ℓ r = 0 ∨ N.H ℓ r = 1)
    (n : State N) (ℓ : Fin L) : unused N x n ℓ ≤ N.C ℓ := by
  have hH0 : ∀ ℓ r, 0 ≤ N.H ℓ r := fun ℓ r => by rcases hH01 ℓ r with h | h <;> rw [h] <;> norm_num
  have : 0 ≤ ∑ r, N.H ℓ r * (routeCount N n r : ℝ) * x (routeCount N n) r :=
    Finset.sum_nonneg fun r _ => mul_nonneg (mul_nonneg (hH0 _ _) (Nat.cast_nonneg _))
      (x_nonneg N x hx _ _)
  rw [unused]; linarith

theorem expected_unused_bandwidth_proof {L R : ℕ} (N : BWNetwork L R)
    (hH01 : ∀ ℓ r, N.H ℓ r = 0 ∨ N.H ℓ r = 1) (hrank : N.H.rank = L)
    (hroute : ∀ r, ∃ ℓ, N.H ℓ r = 1) (hC : ∀ ℓ, 0 < N.C ℓ)
    (hκ : ∀ r, 0 < N.κ r) (hlam0 : ∀ r, 0 < N.lam0 r)
    (hload : ∀ ℓ, ∑ r, N.H ℓ r * routeLoad0 N r ≤ N.C ℓ) (hLs : (critical N).Nonempty)
    (x : (Fin R → ℕ) → Fin R → ℝ) (hx : ∀ m, IsWPFAllocation N m (x m)) :
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ π : State N → ℝ, IsStationary (rates N x ε) π →
      ∀ ℓ ∈ critical N, Summable (fun n => π n * unused N x n ℓ) ∧
        ∑' n, π n * unused N x n ℓ = ε * N.C ℓ := by
  intro ε hε0 hε1 π hπ ℓ hℓ
  obtain ⟨Q, hQ⟩ := wgt_sum_le N x hx hH01 hroute hC hlam0 hε0 hε1
  have hπs : Summable π := hπ.2.1.summable
  have hπ0 := hπ.1
  have hS : Summable (fun n => π n * unused N x n ℓ) := by
    refine Summable.of_norm_bounded (hπs.mul_right (N.C ℓ)) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hπ0 n),
      abs_of_nonneg (unused_nonneg N x hx n ℓ)]
    exact mul_le_mul_of_nonneg_left (unused_le N x hx hH01 n ℓ) (hπ0 n)
  refine ⟨hS, ?_⟩
  have h0 := stat_drift_zero (rates N x ε) (tgt N) (wgt N x ε) (rates_rep N x ε)
    (wgt_nonneg N x hx hlam0 hε1) Q hQ π hπ (linV N (cvec N ℓ)) _
    (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    (fun s j => linV_jump N (cvec N ℓ) s j)
  simp_rw [drift_linV N x ε _ ℓ hℓ, mul_sub] at h0
  rw [hS.tsum_sub (hπs.mul_right _), tsum_mul_right, hπ.2.1.tsum_eq, one_mul] at h0
  linarith

end HTInsensBW.PhaseType


open HTInsensBW.PhaseType 

theorem solution {L R : ℕ} (N : BWNetwork L R)
    (hH01 : ∀ ℓ r, N.H ℓ r = 0 ∨ N.H ℓ r = 1) (hrank : N.H.rank = L)
    (hroute : ∀ r, ∃ ℓ, N.H ℓ r = 1) (hC : ∀ ℓ, 0 < N.C ℓ)
    (hκ : ∀ r, 0 < N.κ r) (hlam0 : ∀ r, 0 < N.lam0 r)
    (hload : ∀ ℓ, ∑ r, N.H ℓ r * routeLoad0 N r ≤ N.C ℓ) (hLs : (critical N).Nonempty)
    (x : (Fin R → ℕ) → Fin R → ℝ) (hx : ∀ m, IsWPFAllocation N m (x m)) :
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ π : State N → ℝ, IsStationary (rates N x ε) π →
      ∀ ℓ ∈ critical N, Summable (fun n => π n * unused N x n ℓ) ∧
        ∑' n, π n * unused N x n ℓ = ε * N.C ℓ := by
  exact expected_unused_bandwidth_proof N hH01 hrank hroute hC hκ hlam0 hload hLs x hx
