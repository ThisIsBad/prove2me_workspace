import Mathlib
import Definitions.Def_ScaleInvRM_Basic

set_option linter.all false

section
open ScaleInvRM Finset

section Base
variable {ι : Type} [Fintype ι]

theorem dot_comm' (u v : ι → ℝ) : dot u v = dot v u := by
  unfold dot; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
theorem dot_add_left' (u v w : ι → ℝ) : dot (u + v) w = dot u w + dot v w := by
  unfold dot; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by simp [add_mul]
theorem dot_sub_left' (u v w : ι → ℝ) : dot (u - v) w = dot u w - dot v w := by
  unfold dot; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by simp [sub_mul]
theorem dot_smul_left' (c : ℝ) (u w : ι → ℝ) : dot (c • u) w = c * dot u w := by
  unfold dot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp [mul_assoc]
theorem dot_neg_left' (u w : ι → ℝ) : dot (-u) w = -dot u w := by
  unfold dot; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by simp
theorem dot_add_right' (u v w : ι → ℝ) : dot w (u + v) = dot w u + dot w v := by
  rw [dot_comm', dot_add_left', dot_comm' u, dot_comm' v]
theorem dot_sub_right' (u v w : ι → ℝ) : dot w (u - v) = dot w u - dot w v := by
  rw [dot_comm', dot_sub_left', dot_comm' u, dot_comm' v]
theorem dot_smul_right' (c : ℝ) (u w : ι → ℝ) : dot w (c • u) = c * dot w u := by
  rw [dot_comm', dot_smul_left', dot_comm' u]
theorem dot_neg_right' (u w : ι → ℝ) : dot w (-u) = -dot w u := by
  rw [dot_comm', dot_neg_left', dot_comm' u]
theorem dot_zero_left' (w : ι → ℝ) : dot 0 w = 0 := by simp [dot]
theorem dot_zero_right' (w : ι → ℝ) : dot w 0 = 0 := by simp [dot]
theorem dot_sum_left' {κ : Type*} (s : Finset κ) (f : κ → ι → ℝ) (w : ι → ℝ) :
    dot (∑ t ∈ s, f t) w = ∑ t ∈ s, dot (f t) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dot_zero_left']
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dot_add_left', ih]
theorem dot_sum_right' {κ : Type*} (s : Finset κ) (f : κ → ι → ℝ) (w : ι → ℝ) :
    dot w (∑ t ∈ s, f t) = ∑ t ∈ s, dot w (f t) := by
  rw [dot_comm', dot_sum_left']; exact Finset.sum_congr rfl fun i _ => dot_comm' _ _

theorem l2_nonneg' (v : ι → ℝ) : 0 ≤ l2 v := Real.sqrt_nonneg _
theorem l2_sq' (v : ι → ℝ) : l2 v ^ 2 = dot v v := by
  unfold l2 dot; rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  exact Finset.sum_congr rfl fun i _ => sq _
theorem l2_zero' : l2 (0 : ι → ℝ) = 0 := by simp [l2]
theorem l2_eq_zero' {v : ι → ℝ} (h : l2 v = 0) : v = 0 := by
  unfold l2 at h
  rw [Real.sqrt_eq_zero (Finset.sum_nonneg fun i _ => sq_nonneg _)] at h
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)] at h
  funext i; simpa using h i (Finset.mem_univ i)
theorem l2_pos' {v : ι → ℝ} (h : v ≠ 0) : 0 < l2 v :=
  lt_of_le_of_ne (l2_nonneg' v) fun h' => h (l2_eq_zero' h'.symm)
theorem dot_le' (u v : ι → ℝ) : dot u v ≤ l2 u * l2 v := by
  unfold dot l2
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
theorem abs_dot_le' (u v : ι → ℝ) : |dot u v| ≤ l2 u * l2 v := by
  unfold dot l2
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  exact Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
theorem l2_neg' (v : ι → ℝ) : l2 (-v) = l2 v := by simp [l2]
theorem l2_sub_comm' (u v : ι → ℝ) : l2 (u - v) = l2 (v - u) := by
  rw [← l2_neg' (u - v), neg_sub]
theorem l2_add_le' (u v : ι → ℝ) : l2 (u + v) ≤ l2 u + l2 v := by
  apply abs_le_of_sq_le_sq' _ (add_nonneg (l2_nonneg' u) (l2_nonneg' v)) |>.2
  have h := dot_le' u v
  rw [add_sq, l2_sq', l2_sq', l2_sq', dot_add_left', dot_add_right', dot_add_right', dot_comm' v u]
  linarith
theorem l2_sub_le' (u v : ι → ℝ) : l2 (u - v) ≤ l2 u + l2 v := by
  rw [sub_eq_add_neg, ← l2_neg' v]; exact l2_add_le' _ _
theorem l2_tri' (u v w : ι → ℝ) : l2 (u - w) ≤ l2 (u - v) + l2 (v - w) := by
  have := l2_add_le' (u - v) (v - w); simpa using this
theorem l2_smul' (c : ℝ) (v : ι → ℝ) : l2 (c • v) = |c| * l2 v := by
  rw [← abs_of_nonneg (l2_nonneg' (c • v)), ← abs_of_nonneg (l2_nonneg' v), ← abs_mul]
  apply (sq_eq_sq_iff_abs_eq_abs _ _).1
  rw [mul_pow, l2_sq', l2_sq', dot_smul_left', dot_smul_right']; ring
theorem abs_le_l2' (v : ι → ℝ) (i : ι) : |v i| ≤ l2 v := by
  apply Real.abs_le_sqrt
  exact Finset.single_le_sum (f := fun i => v i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
theorem l2_mono' {u v : ι → ℝ} (h : ∀ i, |u i| ≤ |v i|) : l2 u ≤ l2 v :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => sq_le_sq.2 (h i))
theorem l2_cont' : Continuous (l2 : (ι → ℝ) → ℝ) := by unfold l2; fun_prop
theorem dot_cont' (u : ι → ℝ) : Continuous (fun v => dot u v) := by unfold dot; fun_prop
theorem dot_cont2' (u : ι → ℝ) : Continuous (fun v => dot v u) := by unfold dot; fun_prop

theorem regret_cont' (x u : ℕ → ι → ℝ) (T : ℕ) :
    Continuous fun xs : ι → ℝ => ∑ t ∈ Icc 1 T, dot (xs - x t) (u t) := by unfold dot; fun_prop
theorem bdd_of' {X : Set (ι → ℝ)} (hX : IsCompact X) {f : (ι → ℝ) → ℝ} (hf : Continuous f) :
    BddAbove (f '' X) := (hX.image hf).bddAbove
theorem bddb_of' {X : Set (ι → ℝ)} (hX : IsCompact X) {f : (ι → ℝ) → ℝ} (hf : Continuous f) :
    BddBelow (f '' X) := (hX.image hf).bddBelow
theorem le_sup' {X : Set (ι → ℝ)} (hX : IsCompact X) {f : (ι → ℝ) → ℝ} (hf : Continuous f)
    {z : ι → ℝ} (hz : z ∈ X) : f z ≤ sSup (f '' X) :=
  le_csSup (bdd_of' hX hf) ⟨z, hz, rfl⟩
theorem sup_le' {X : Set (ι → ℝ)} (hX : X.Nonempty) {f : (ι → ℝ) → ℝ} {c : ℝ}
    (h : ∀ z ∈ X, f z ≤ c) : sSup (f '' X) ≤ c :=
  csSup_le (hX.image f) (by rintro _ ⟨z, hz, rfl⟩; exact h z hz)
theorem le_regret' {X : Set (ι → ℝ)} (hX : IsCompact X) (x u : ℕ → ι → ℝ) (T : ℕ)
    {z : ι → ℝ} (hz : z ∈ X) : ∑ t ∈ Icc 1 T, dot (z - x t) (u t) ≤ regret X x u T :=
  le_sup' hX (regret_cont' x u T) hz
theorem regret_le' {X : Set (ι → ℝ)} (hX : X.Nonempty) (x u : ℕ → ι → ℝ) (T : ℕ) {c : ℝ}
    (h : ∀ z ∈ X, ∑ t ∈ Icc 1 T, dot (z - x t) (u t) ≤ c) : regret X x u T ≤ c := sup_le' hX h

theorem dot_mulVec' {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℝ) (x : m → ℝ) (y : n → ℝ) :
    dot y (A.transpose.mulVec x) = dot x (A.mulVec y) := by
  have h1 : ∀ {k : Type} [Fintype k] (a b : k → ℝ), dot a b = a ⬝ᵥ b := fun a b => rfl
  rw [h1, h1, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, dotProduct_comm]

theorem gap_eq' {m n : Type} [Fintype m] [Fintype n]
    {X : Set (m → ℝ)} {Y : Set (n → ℝ)} (hXk : IsCompact X) (hXn : X.Nonempty)
    (hYk : IsCompact Y) (hYn : Y.Nonempty) (A : Matrix m n ℝ) (x : ℕ → m → ℝ) (y : ℕ → n → ℝ)
    (T : ℕ) (hT : 1 ≤ T) :
    dualityGap X Y A (avgIterate x T) (avgIterate y T) =
      (1 / (T : ℝ)) * (regret X x (fun t => A.mulVec (y t)) T +
        regret Y y (fun t => -(A.transpose.mulVec (x t))) T) := by
  have hT0 : (0:ℝ) < T := by exact_mod_cast hT
  have e1 : ∀ z, dot z (A.mulVec (avgIterate y T)) =
      1 / (T:ℝ) * (∑ t ∈ Icc 1 T, dot (z - x t) (A.mulVec (y t)) + ∑ t ∈ Icc 1 T, dot (x t) (A.mulVec (y t))) := by
    intro z
    rw [← Finset.sum_add_distrib]
    unfold avgIterate
    rw [Matrix.mulVec_smul, dot_smul_right', one_div, Matrix.mulVec_sum, dot_sum_right']
    congr 1
    exact Finset.sum_congr rfl fun t _ => by rw [dot_sub_left']; ring
  have e2 : ∀ z, dot z (A.transpose.mulVec (avgIterate x T)) =
      1 / (T:ℝ) * (-∑ t ∈ Icc 1 T, dot (z - y t) (-(A.transpose.mulVec (x t))) + ∑ t ∈ Icc 1 T, dot (x t) (A.mulVec (y t))) := by
    intro z
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    unfold avgIterate
    rw [Matrix.mulVec_smul, dot_smul_right', one_div, Matrix.mulVec_sum, dot_sum_right']
    congr 1
    exact Finset.sum_congr rfl fun t _ => by
      rw [dot_sub_left', dot_neg_right', dot_neg_right', dot_mulVec' A (x t) (y t)]; ring
  obtain ⟨z, hz, hzm⟩ := hXk.exists_isMaxOn hXn
    (regret_cont' x (fun t => A.mulVec (y t)) T).continuousOn
  obtain ⟨w, hw, hwm⟩ := hYk.exists_isMaxOn hYn
    (regret_cont' y (fun t => -(A.transpose.mulVec (x t))) T).continuousOn
  have r1 : regret X x (fun t => A.mulVec (y t)) T = ∑ t ∈ Icc 1 T, dot (z - x t) (A.mulVec (y t)) :=
    le_antisymm (regret_le' hXn _ _ _ fun v hv => hzm hv) (le_regret' hXk _ _ _ hz)
  have r2 : regret Y y (fun t => -(A.transpose.mulVec (x t))) T =
      ∑ t ∈ Icc 1 T, dot (w - y t) (-(A.transpose.mulVec (x t))) :=
    le_antisymm (regret_le' hYn _ _ _ fun v hv => hwm hv) (le_regret' hYk _ _ _ hw)
  have s1 : sSup ((fun xs : m → ℝ => dot xs (A.mulVec (avgIterate y T))) '' X) =
      dot z (A.mulVec (avgIterate y T)) := by
    refine le_antisymm (sup_le' hXn fun v hv => ?_) (le_sup' hXk (dot_cont2' _) hz)
    rw [e1, e1]
    have := hzm hv
    simp only [Set.mem_setOf_eq] at this
    gcongr
  have s2 : sInf ((fun ys : n → ℝ => dot ys (A.transpose.mulVec (avgIterate x T))) '' Y) =
      dot w (A.transpose.mulVec (avgIterate x T)) := by
    refine le_antisymm (csInf_le (bddb_of' hYk (dot_cont2' _)) ⟨w, hw, rfl⟩) (le_csInf (hYn.image _) ?_)
    rintro _ ⟨v, hv, rfl⟩
    simp only
    rw [e2, e2]
    have := hwm hv
    simp only [Set.mem_setOf_eq] at this
    gcongr
  unfold dualityGap
  rw [s1, s2, e1, e2, r1, r2]; ring

theorem avg_mem' {X : Set (ι → ℝ)} (hXc : Convex ℝ X) (x : ℕ → ι → ℝ) (T : ℕ) (hT : 1 ≤ T)
    (hx : ∀ t ∈ Icc 1 T, x t ∈ X) : avgIterate x T ∈ X := by
  have hT0 : (0:ℝ) < T := by exact_mod_cast hT
  unfold avgIterate
  rw [Finset.smul_sum]
  refine hXc.sum_mem (fun _ _ => by positivity) ?_ hx
  simp; field_simp

end Base

end

open ScaleInvRM


theorem solution {m n : Type} [Fintype m] [Fintype n]
    (X : Set (m → ℝ)) (Y : Set (n → ℝ))
    (hXc : Convex ℝ X) (hXk : IsCompact X) (hXn : X.Nonempty)
    (hYc : Convex ℝ Y) (hYk : IsCompact Y) (hYn : Y.Nonempty)
    (A : Matrix m n ℝ) (x : ℕ → m → ℝ) (y : ℕ → n → ℝ) (T : ℕ)
    (hx : ∀ t ∈ Finset.Icc 1 T, x t ∈ X) (hy : ∀ t ∈ Finset.Icc 1 T, y t ∈ Y) :
    0 ≤ regret X x (fun t => A.mulVec (y t)) T +
      regret Y y (fun t => -(A.transpose.mulVec (x t))) T := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · have h1 : regret X x (fun t => A.mulVec (y t)) 0 = 0 := by
      unfold regret; simp [hXn.image_const]
    have h2 : regret Y y (fun t => -(A.transpose.mulVec (x t))) 0 = 0 := by
      unfold regret; simp [hYn.image_const]
    rw [h1, h2]; simp
  · have hT0 : (0:ℝ) < T := by exact_mod_cast hT
    have h := gap_eq' hXk hXn hYk hYn A x y T hT
    have hx' := avg_mem' hXc x T hT hx
    have hy' := avg_mem' hYc y T hT hy
    have h1 : dot (avgIterate x T) (A.mulVec (avgIterate y T)) ≤
        sSup ((fun xs : m → ℝ => dot xs (A.mulVec (avgIterate y T))) '' X) :=
      le_sup' hXk (dot_cont2' _) hx'
    have h2 : sInf ((fun ys : n → ℝ => dot ys (A.transpose.mulVec (avgIterate x T))) '' Y) ≤
        dot (avgIterate y T) (A.transpose.mulVec (avgIterate x T)) :=
      csInf_le (bddb_of' hYk (dot_cont2' _)) ⟨_, hy', rfl⟩
    rw [dot_mulVec'] at h2
    have h3 : 0 ≤ dualityGap X Y A (avgIterate x T) (avgIterate y T) := by
      unfold dualityGap; linarith
    rw [h] at h3
    exact nonneg_of_mul_nonneg_right h3 (by positivity)
