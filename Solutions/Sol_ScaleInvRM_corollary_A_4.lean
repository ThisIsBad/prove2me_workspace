import Mathlib
import Definitions.Def_ScaleInvRM_AdOGD
import Definitions.Def_ScaleInvRM_Basic
import Definitions.Def_ScaleInvRM_VIP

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

section
open Finset
open ScaleInvRM

section OGD
variable {ι : Type} [Fintype ι]

theorem prop41' (η : ℝ) (hη : 0 < η) (m u xt x : ℕ → ι → ℝ)
    (h : IsUnconstrainedOGDRun η m u xt x) (xs : ι → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, dot (u t) (xs - x t) ≤
      l2 xs ^ 2 / (2 * η) + η * ∑ t ∈ Finset.Icc 1 T, l2 (u t - m t) ^ 2 -
        (1 / (2 * η)) * ∑ t ∈ Finset.Icc 1 T, l2 (x t - xt t) ^ 2 := by
  have key : ∑ t ∈ Finset.Icc 1 T, dot (u t) (xs - x t) ≤
      l2 xs ^ 2 / (2 * η) - l2 (xs - xt (T + 1)) ^ 2 / (2 * η) +
      η * ∑ t ∈ Finset.Icc 1 T, l2 (u t - m t) ^ 2 -
        (1 / (2 * η)) * ∑ t ∈ Finset.Icc 1 T, l2 (x t - xt t) ^ 2 := by
    induction T with
    | zero => simp [h.1]
    | succ T ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
        Finset.sum_Icc_succ_top (by omega)]
      obtain ⟨e1, e2⟩ := h.2 (T + 1) (by omega)
      have e3 : x (T + 1) - xt (T + 1) = η • m (T + 1) := by rw [e1]; simp
      have e4 : dot (u (T+1)) (xs - x (T+1)) = l2 (xs - xt (T+1)) ^ 2 / (2 * η) -
          l2 (xs - xt (T+1+1)) ^ 2 / (2 * η) + η / 2 * l2 (u (T+1) - m (T+1)) ^ 2 -
          (1 / (2 * η)) * l2 (x (T+1) - xt (T+1)) ^ 2 := by
        have e5 : xs - x (T+1) = (xs - xt (T+1)) - η • m (T+1) := by rw [e1]; module
        have e6 : xs - xt (T+1+1) = (xs - xt (T+1)) - η • u (T+1) := by rw [e2]; module
        rw [e3, e5, e6]
        generalize xs - xt (T+1) = z
        generalize u (T+1) = a
        generalize m (T+1) = b
        simp only [l2_sq', dot_sub_left', dot_sub_right', dot_smul_left', dot_smul_right',
          dot_comm' a z, dot_comm' b a]
        field_simp; ring
      have e7 : 0 ≤ η / 2 * l2 (u (T+1) - m (T+1)) ^ 2 := by positivity
      rw [e4, mul_add, mul_add]; linarith
  have : 0 ≤ l2 (xs - xt (T + 1)) ^ 2 / (2 * η) := by positivity
  linarith

/-- variational inequality of the projection -/
theorem proj_vi' {X : Set (ι → ℝ)} (hXc : Convex ℝ X) {y p : ι → ℝ} (h : IsEuclidProj X y p)
    {z : ι → ℝ} (hz : z ∈ X) : dot (y - p) (z - p) ≤ 0 := by
  by_contra hcon
  push Not at hcon
  set a := dot (y - p) (z - p) with ha
  set b := l2 (z - p) ^ 2 with hb
  clear_value a b
  have hb0 : 0 ≤ b := hb ▸ sq_nonneg _
  -- take s = a/(a+b)
  have key : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → 2 * s * a ≤ s ^ 2 * b := by
    intro s h0 h1
    have hm : p + s • (z - p) ∈ X := hXc.add_smul_sub_mem h.1 hz ⟨h0, h1⟩
    have h2 := pow_le_pow_left₀ (l2_nonneg' _) (h.2 _ hm) 2
    have e : y - (p + s • (z - p)) = (y - p) - s • (z - p) := by module
    rw [e, l2_sq', l2_sq'] at h2
    generalize hv : y - p = v at *
    generalize hw : z - p = w at *
    have e2 : dot (v - s • w) (v - s • w) = dot v v - 2 * s * a + s ^ 2 * b := by
      rw [hb, l2_sq', ha]
      simp only [dot_sub_left', dot_sub_right', dot_smul_left', dot_smul_right', dot_comm' w v]; ring
    rw [e2] at h2; linarith
  have hs := key (a / (a + b)) (by positivity) (by rw [div_le_one (by positivity)]; linarith)
  have : 0 < a / (a + b) := by positivity
  have h3 : 2 * a ≤ a / (a + b) * b := by
    apply le_of_mul_le_mul_left _ this; nlinarith
  have h4 : a / (a + b) * b ≤ a := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  linarith

/-- three-point inequality -/
theorem proj_3pt' {X : Set (ι → ℝ)} (hXc : Convex ℝ X) {c g p : ι → ℝ} {η : ℝ} (hη : 0 < η)
    (h : IsEuclidProj X (c + η • g) p) {z : ι → ℝ} (hz : z ∈ X) :
    dot (z - p) g ≤ 1 / (2 * η) * (l2 (z - c) ^ 2 - l2 (z - p) ^ 2 - l2 (p - c) ^ 2) := by
  have h1 := proj_vi' hXc h hz
  have e1 : c + η • g - p = η • g - (p - c) := by module
  have e2 : z - c = (z - p) + (p - c) := by module
  rw [e1] at h1
  rw [e2]
  generalize z - p = a at *
  generalize p - c = b at *
  simp only [l2_sq', dot_sub_left', dot_add_left', dot_add_right', dot_smul_left'] at h1 ⊢
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  rw [dot_comm' a g, dot_comm' a b]; nlinarith

/-- nonexpansiveness -/
theorem proj_nonexp' {X : Set (ι → ℝ)} (hXc : Convex ℝ X) {y y' p p' : ι → ℝ}
    (h : IsEuclidProj X y p) (h' : IsEuclidProj X y' p') : l2 (p - p') ≤ l2 (y - y') := by
  have h1 := proj_vi' hXc h h'.1
  have h2 := proj_vi' hXc h' h.1
  have h3 : l2 (p - p') ^ 2 ≤ dot (y - y') (p - p') := by
    have e1 : p' - p = -(p - p') := by module
    have e2 : y - y' = (y - p) - (y' - p') + (p - p') := by module
    rw [e1, dot_neg_right'] at h1
    rw [e2, l2_sq', dot_add_left', dot_sub_left' (y - p)]; linarith
  have h4 := h3.trans (dot_le' _ _)
  rcases (l2_nonneg' (p - p')).eq_or_lt with h0 | h0
  · rw [← h0]; exact l2_nonneg' _
  · rw [sq] at h4; exact le_of_mul_le_mul_right h4 h0

theorem diam_sub' {X : Set (ι → ℝ)} (hX : IsCompact X) {a b : ι → ℝ} (ha : a ∈ X) (hb : b ∈ X) :
    l2 (a - b) ≤ diamConst X := by
  refine le_trans ?_ (le_max_left _ _)
  refine le_csSup ?_ ⟨a, ha, b, hb, rfl⟩
  obtain ⟨C, hC⟩ := bdd_of' hX l2_cont'
  refine ⟨C + C, ?_⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact (l2_sub_le' a b).trans (add_le_add (hC ⟨a, ha, rfl⟩) (hC ⟨b, hb, rfl⟩))
theorem diam_norm' {X : Set (ι → ℝ)} (hX : IsCompact X) {a : ι → ℝ} (ha : a ∈ X) :
    l2 a ≤ diamConst X := (le_sup' hX l2_cont' ha).trans (le_max_right _ _)
theorem diam_nonneg' {X : Set (ι → ℝ)} (hX : IsCompact X) (hXn : X.Nonempty) : 0 ≤ diamConst X :=
  (l2_nonneg' _).trans (diam_norm' hX hXn.some_mem)

theorem lemD1' {X : Set (ι → ℝ)}
    (hXc : Convex ℝ X) (hXk : IsCompact X)
    {xcur u xnext : ι → ℝ} {η : ℝ} (hη : 0 < η) (hproj : IsEuclidProj X (xcur + η • u) xnext)
    {z : ι → ℝ} (hz : z ∈ X) :
    dot u (z - xnext) ≤ diamConst X / η * l2 (xnext - xcur) := by
  have h1 := proj_vi' hXc hproj hz
  have e1 : xcur + η • u - xnext = η • u - (xnext - xcur) := by module
  rw [e1, dot_sub_left', dot_smul_left'] at h1
  have h2 := dot_le' (xnext - xcur) (z - xnext)
  have h3 := diam_sub' hXk hz hproj.1
  have h4 := l2_nonneg' (xnext - xcur)
  rw [div_mul_eq_mul_div, le_div_iff₀ hη]
  nlinarith

/-- in an AdOGD run every iterate is a projection -/
theorem ad_proj' {X : Set (ι → ℝ)} {η : ℕ → ℝ} {m u xt x : ℕ → ι → ℝ}
    (hη : ∀ t, 1 ≤ t → 0 < η t) (h : IsAdOGDRun X η m u xt x) {t : ℕ} (ht : 1 ≤ t) :
    xt t ∈ X ∧ IsEuclidProj X (xt t + η t • m t) (x t) := by
  rcases Nat.lt_or_ge 1 t with h1 | h1
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    exact ⟨(h.2.2.2 s (by omega)).1.1, (h.2.2.2 s (by omega)).2⟩
  · obtain rfl : t = 1 := le_antisymm h1 ht
    refine ⟨by rw [h.2.2.1]; exact h.1, h.1, fun z hz => ?_⟩
    apply abs_le_of_sq_le_sq' _ (l2_nonneg' _) |>.2
    have e1 : xt 1 + η 1 • m 1 - x 1 = η 1 • m 1 := by rw [h.2.2.1]; module
    have e2 : xt 1 + η 1 • m 1 - z = η 1 • m 1 - (z - x 1) := by rw [h.2.2.1]; module
    rw [e1, e2]
    have h3 := h.2.1 z hz
    have h4 := hη 1 le_rfl
    have h5 : dot (z - x 1) (m 1) ≤ 0 := by rw [dot_sub_left']; linarith
    have h6 := sq_nonneg (l2 (z - x 1))
    generalize z - x 1 = w at *
    simp only [l2_sq', dot_sub_left', dot_sub_right', dot_smul_left', dot_smul_right', dot_comm' (m 1) w] at h6 ⊢
    nlinarith

theorem ad_step' {X : Set (ι → ℝ)} (hXc : Convex ℝ X) {η : ℕ → ℝ} {m u xt x : ℕ → ι → ℝ}
    (hη : ∀ t, 1 ≤ t → 0 < η t) (h : IsAdOGDRun X η m u xt x) {t : ℕ} (ht : 1 ≤ t)
    {z : ι → ℝ} (hz : z ∈ X) :
    dot (z - x t) (u t) ≤ 1 / (2 * η t) * (l2 (z - xt t) ^ 2 - l2 (z - xt (t + 1)) ^ 2) +
      dot (xt (t + 1) - x t) (u t - m t) - 1 / (2 * η t) * l2 (x t - xt t) ^ 2
      - 1 / (2 * η t) * l2 (x t - xt (t + 1)) ^ 2 ∧
    dot (xt (t + 1) - x t) (u t - m t) ≤ η t * l2 (u t - m t) ^ 2 := by
  have hη' := hη t ht
  obtain ⟨p1, p2⟩ := ad_proj' hη h ht
  have p3 := (h.2.2.2 t ht).1
  have a1 := proj_3pt' hXc hη' p3 hz
  have a2 := proj_3pt' hXc hη' p2 p3.1
  constructor
  · rw [l2_sub_comm' (x t) (xt (t+1))]
    have e : dot (z - x t) (u t) = dot (z - xt (t+1)) (u t) + dot (xt (t+1) - x t) (m t) +
        dot (xt (t+1) - x t) (u t - m t) := by
      simp only [dot_sub_left', dot_sub_right']; ring
    rw [e]
    simp only [mul_sub] at a1 a2 ⊢
    linarith
  · have a3 := proj_nonexp' hXc p3 p2
    have e : xt t + η t • u t - (xt t + η t • m t) = η t • (u t - m t) := by module
    rw [e, l2_smul', abs_of_pos hη'] at a3
    calc _ ≤ _ := dot_le' _ _
      _ ≤ (η t * l2 (u t - m t)) * l2 (u t - m t) := by
        have := l2_nonneg' (u t - m t); gcongr
      _ = _ := by ring

/-- the telescoping argument, with general loss terms -/
theorem ad_tel' {X : Set (ι → ℝ)} (hXc : Convex ℝ X) (hXk : IsCompact X) {η : ℕ → ℝ} {m u xt x : ℕ → ι → ℝ}
    (hη : ∀ t, 1 ≤ t → 0 < η t) (hmono : ∀ t, 1 ≤ t → η (t + 1) ≤ η t)
    (h : IsAdOGDRun X η m u xt x) {T : ℕ} (hT : 1 ≤ T) {z : ι → ℝ} (hz : z ∈ X) :
    ∑ t ∈ Icc 1 T, dot (z - x t) (u t) ≤ diamConst X ^ 2 / (2 * η T) +
      ∑ t ∈ Icc 1 T, dot (xt (t + 1) - x t) (u t - m t) -
      ∑ t ∈ Icc 1 T, 1 / (2 * η t) * l2 (x t - xt t) ^ 2 -
      ∑ t ∈ Icc 1 T, 1 / (2 * η t) * l2 (x t - xt (t + 1)) ^ 2 := by
  have hD : ∀ t, 1 ≤ t → l2 (z - xt t) ^ 2 ≤ diamConst X ^ 2 := fun t ht => by
    have := l2_nonneg' (z - xt t)
    have := diam_sub' hXk hz (ad_proj' hη h ht).1
    gcongr
  have key : ∑ t ∈ Icc 1 T, dot (z - x t) (u t) ≤ diamConst X ^ 2 / (2 * η T) -
      1 / (2 * η T) * l2 (z - xt (T + 1)) ^ 2 +
      ∑ t ∈ Icc 1 T, dot (xt (t + 1) - x t) (u t - m t) -
      ∑ t ∈ Icc 1 T, 1 / (2 * η t) * l2 (x t - xt t) ^ 2 -
      ∑ t ∈ Icc 1 T, 1 / (2 * η t) * l2 (x t - xt (t + 1)) ^ 2 := by
    induction T, hT using Nat.le_induction with
    | base =>
      have h1 := (ad_step' hXc hη h le_rfl hz).1
      have h2 : 1 / (2 * η 1) * l2 (z - xt 1) ^ 2 ≤ diamConst X ^ 2 / (2 * η 1) := by
        have := hη 1 le_rfl
        rw [div_mul_eq_mul_div, one_mul]
        exact div_le_div_of_nonneg_right (hD 1 le_rfl) (by positivity)
      simp only [Finset.Icc_self, Finset.sum_singleton]
      rw [mul_sub] at h1; linarith
    | succ T hT ih =>
      have h1 := (ad_step' hXc hη h (t := T + 1) (by omega) hz).1
      have h2 := hη T hT
      have h3 := hη (T + 1) (by omega)
      have h4 := hmono T hT
      have h5 : diamConst X ^ 2 / (2 * η T) - 1 / (2 * η T) * l2 (z - xt (T + 1)) ^ 2 ≤
          diamConst X ^ 2 / (2 * η (T+1)) - 1 / (2 * η (T+1)) * l2 (z - xt (T + 1)) ^ 2 := by
        have h6 : 1 / (2 * η T) ≤ 1 / (2 * η (T + 1)) := by gcongr
        have h7 := hD (T + 1) (by omega)
        have := mul_le_mul_of_nonneg_right h6 (sub_nonneg.2 h7)
        calc _ = 1 / (2 * η T) * (diamConst X ^ 2 - l2 (z - xt (T + 1)) ^ 2) := by ring
          _ ≤ _ := this
          _ = _ := by ring
      simp only [Finset.sum_Icc_succ_top (show 1 ≤ T + 1 by omega)]
      rw [mul_sub] at h1; linarith
  have h8 : 0 ≤ 1 / (2 * η T) * l2 (z - xt (T + 1)) ^ 2 := by
    have := hη T hT; positivity
  linarith

theorem thmA1a' {X : Set (ι → ℝ)} (hXc : Convex ℝ X) (hXk : IsCompact X) (hXn : X.Nonempty)
    {m u xt x : ℕ → ι → ℝ} {η : ℕ → ℝ} (hη : ∀ t, 1 ≤ t → 0 < η t) (hmono : ∀ t, 1 ≤ t → η (t + 1) ≤ η t)
    (h : IsAdOGDRun X η m u xt x) {T : ℕ} (hT : 1 ≤ T) :
    regret X x u T ≤
          diamConst X ^ 2 / η T + ∑ t ∈ Finset.Icc 1 T, η t * l2 (u t - m t) ^ 2 -
            ∑ t ∈ Finset.Icc 1 T, 1 / (2 * η t) * l2 (x t - xt t) ^ 2 -
            ∑ t ∈ Finset.Icc 1 T, 1 / (2 * η t) * l2 (x t - xt (t + 1)) ^ 2 := by
  refine regret_le' hXn _ _ _ fun z hz => ?_
  have h1 := ad_tel' hXc hXk hη hmono h hT hz
  have h2 : ∑ t ∈ Icc 1 T, dot (xt (t + 1) - x t) (u t - m t) ≤ ∑ t ∈ Icc 1 T, η t * l2 (u t - m t) ^ 2 :=
    Finset.sum_le_sum fun t ht => (ad_step' hXc hη h (Finset.mem_Icc.1 ht).1 hz).2
  have h3 : diamConst X ^ 2 / (2 * η T) ≤ diamConst X ^ 2 / η T := by
    have := hη T hT; gcongr; linarith
  linarith

/-- facts about the adaptive rate -/
theorem mis_succ' (m u : ℕ → ι → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    misprediction m u (t + 1) = misprediction m u t + l2 (u t - m t) ^ 2 := by
  unfold misprediction; rw [Finset.sum_Ico_succ_top ht]
theorem mis_eq' (m u : ℕ → ι → ℝ) (T : ℕ) :
    ∑ t ∈ Icc 1 T, l2 (u t - m t) ^ 2 = misprediction m u (T + 1) := by
  unfold misprediction; congr 1

theorem rate' {η₀ : ℝ} {m u : ℕ → ι → ℝ} {η : ℕ → ℝ} (h0 : 0 < η₀) (hδ : 0 < l2 (u 1 - m 1))
    (h : IsAdaptiveRate η₀ m u η) :
    (∀ t, 2 ≤ t → l2 (u 1 - m 1) ≤ √(misprediction m u t)) ∧
    (∀ t, 1 ≤ t → 0 < η t) ∧ (∀ t, 1 ≤ t → η (t + 1) ≤ η t) ∧
    (∀ t, 1 ≤ t → 1 / η t ≤ √(misprediction m u (t + 1)) / η₀) ∧
    (∀ t, 1 ≤ t → l2 (u 1 - m 1) / η₀ ≤ 1 / η t) ∧ η 1 = η₀ / l2 (u 1 - m 1) := by
  have hm2 : misprediction m u 2 = l2 (u 1 - m 1) ^ 2 := by
    rw [mis_succ' m u le_rfl]; simp [misprediction]
  have hmono : ∀ s t, 1 ≤ s → s ≤ t → misprediction m u s ≤ misprediction m u t := by
    intro s t hs hst
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hst)
      fun _ _ _ => sq_nonneg _
  have h1 : ∀ t, 2 ≤ t → l2 (u 1 - m 1) ≤ √(misprediction m u t) := fun t ht =>
    Real.le_sqrt_of_sq_le (hm2 ▸ hmono 2 t (by norm_num) ht)
  have hη1 : η 1 = η₀ / l2 (u 1 - m 1) := by
    rw [h.2, h.1 2 le_rfl, hm2, Real.sqrt_sq hδ.le]
  have h2 : ∀ t, 1 ≤ t → 0 < η t := by
    intro t ht
    rcases ht.eq_or_lt with rfl | ht
    · rw [hη1]; positivity
    · rw [h.1 t ht]; have := hδ.trans_le (h1 t ht); positivity
  refine ⟨h1, h2, ?_, ?_, ?_, hη1⟩
  · intro t ht
    rcases ht.eq_or_lt with rfl | ht
    · exact h.2.ge
    · rw [h.1 t ht, h.1 (t + 1) (by omega)]
      have := hδ.trans_le (h1 t ht)
      have := Real.sqrt_le_sqrt (hmono t (t + 1) (by omega) (by omega))
      gcongr
  · intro t ht
    rcases ht.eq_or_lt with rfl | ht
    · rw [hη1, one_div_div]; have := h1 2 le_rfl; gcongr
    · rw [h.1 t ht, one_div_div]
      have := Real.sqrt_le_sqrt (hmono t (t + 1) (by omega) (by omega))
      gcongr
  · intro t ht
    rcases ht.eq_or_lt with rfl | ht
    · rw [hη1, one_div_div]
    · rw [h.1 t ht, one_div_div]; have := h1 t ht; gcongr

theorem thmA1b' {X : Set (ι → ℝ)} (hXc : Convex ℝ X) (hXk : IsCompact X) (hXn : X.Nonempty)
    {m u xt x : ℕ → ι → ℝ} {η : ℕ → ℝ} {η₀ B : ℝ} (hB : ∀ t, 1 ≤ t → l2 (u t - m t) ≤ B)
    (h0 : 0 < η₀) (hδ : 0 < l2 (u 1 - m 1))
    (hr : IsAdaptiveRate η₀ m u η) {T : ℕ} (hT : 1 ≤ T) :
    diamConst X ^ 2 / η T + ∑ t ∈ Finset.Icc 1 T, η t * l2 (u t - m t) ^ 2 -
            ∑ t ∈ Finset.Icc 1 T, 1 / (2 * η t) * l2 (x t - xt t) ^ 2 -
            ∑ t ∈ Finset.Icc 1 T, 1 / (2 * η t) * l2 (x t - xt (t + 1)) ^ 2 ≤
          (3 * η₀ * B / l2 (u 1 - m 1) + diamConst X ^ 2 / η₀) *
              Real.sqrt (∑ t ∈ Finset.Icc 1 T, l2 (u t - m t) ^ 2) -
            l2 (u 1 - m 1) / (2 * η₀) * (∑ t ∈ Finset.Icc 1 T, l2 (x t - xt t) ^ 2 +
              ∑ t ∈ Finset.Icc 1 T, l2 (x t - xt (t + 1)) ^ 2) := by
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := rate' h0 hδ hr
  set δ := l2 (u 1 - m 1) with hδd
  have hBδ : δ ≤ B := hB 1 le_rfl
  have hb : 1 ≤ B / δ := (one_le_div hδ).2 hBδ
  have a1 : diamConst X ^ 2 / η T ≤ diamConst X ^ 2 / η₀ * √(∑ t ∈ Icc 1 T, l2 (u t - m t) ^ 2) := by
    rw [mis_eq']
    calc diamConst X ^ 2 / η T = diamConst X ^ 2 * (1 / η T) := by ring
      _ ≤ diamConst X ^ 2 * (√(misprediction m u (T + 1)) / η₀) :=
        mul_le_mul_of_nonneg_left (r4 T hT) (sq_nonneg _)
      _ = _ := by ring
  have pen : ∀ f : ℕ → ℝ, δ / (2 * η₀) * ∑ t ∈ Icc 1 T, f t ^ 2 ≤
      ∑ t ∈ Icc 1 T, 1 / (2 * η t) * f t ^ 2 := by
    intro f
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => ?_
    have := r5 t (Finset.mem_Icc.1 ht).1
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    calc δ / (2 * η₀) = (δ / η₀) / 2 := by field_simp
      _ ≤ (1 / η t) / 2 := by gcongr
      _ = _ := by field_simp
  have a2 : ∑ t ∈ Icc 1 T, η t * l2 (u t - m t) ^ 2 ≤
      3 * η₀ * B / δ * √(∑ t ∈ Icc 1 T, l2 (u t - m t) ^ 2) := by
    rw [mis_eq']
    clear a1 pen
    induction T, hT using Nat.le_induction with
    | base =>
      have h2 : misprediction m u (1 + 1) = δ ^ 2 := by rw [mis_succ' m u le_rfl]; simp [misprediction, hδd]
      simp only [Finset.Icc_self, Finset.sum_singleton]
      rw [h2, Real.sqrt_sq hδ.le, r6, ← hδd]
      calc η₀ / δ * δ ^ 2 = η₀ * δ * 1 := by field_simp
        _ ≤ η₀ * δ * (3 * (B / δ)) := by gcongr; linarith
        _ = _ := by ring
    | succ T hT ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      refine (add_le_add_left ih _).trans ?_
      rw [mis_succ' m u (show 1 ≤ T + 1 by omega)]
      set P := misprediction m u (T + 1) with hP
      have hP0 : 0 ≤ P := Finset.sum_nonneg fun _ _ => sq_nonneg _
      set a := l2 (u (T+1) - m (T+1)) with ha
      have ha0 : 0 ≤ a := l2_nonneg' _
      have haB : a ≤ B := hB (T + 1) (by omega)
      have hp : δ ≤ √P := r1 (T + 1) (by omega)
      rw [hr.1 (T + 1) (by omega), ← hP]
      set p := √P with hpd
      set q := √(P + a ^ 2) with hqd
      have hp2 : p ^ 2 = P := Real.sq_sqrt hP0
      have hq2 : q ^ 2 = P + a ^ 2 := Real.sq_sqrt (by positivity)
      have hp0 : 0 < p := hδ.trans_le hp
      have hq0 : 0 ≤ q := Real.sqrt_nonneg _
      have hpq : p ≤ q := Real.sqrt_le_sqrt (by nlinarith)
      have hqb : q ≤ (3 * (B / δ) - 1) * p := by
        apply abs_le_of_sq_le_sq' _ (by nlinarith) |>.2
        have h5 : a ≤ B / δ * p := by
          calc a ≤ B := haB
            _ = B / δ * δ := by field_simp
            _ ≤ B / δ * p := by gcongr
        have h6 : a ^ 2 ≤ (B / δ * p) ^ 2 := by gcongr
        rw [hq2, ← hp2]
        nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hb) (by linarith : (0:ℝ) ≤ B / δ)) (sq_nonneg p),
          mul_nonneg (sub_nonneg.2 hb) (sq_nonneg p)]
      have h7 : a ^ 2 / p ≤ 3 * (B / δ) * (q - p) := by
        rw [div_le_iff₀ hp0]
        have : a ^ 2 = (q - p) * (q + p) := by nlinarith
        rw [this]
        nlinarith [mul_nonneg (sub_nonneg.2 hpq) (sub_nonneg.2 hqb)]
      calc 3 * η₀ * B / δ * p + η₀ / p * a ^ 2 = η₀ * (3 * (B / δ) * p + a ^ 2 / p) := by ring
        _ ≤ η₀ * (3 * (B / δ) * p + 3 * (B / δ) * (q - p)) := by gcongr
        _ = _ := by ring
  have b1 := pen fun t => l2 (x t - xt t)
  have b2 := pen fun t => l2 (x t - xt (t + 1))
  rw [add_mul, mul_add]; linarith

end OGD

end

section
open Finset
open ScaleInvRM

section Core

theorem core' {I : Type} [Fintype I] {w C K β : I → ℝ} {L : ℝ} {reg D : I → ℕ → ℝ}
    (hw : ∀ i, 0 < w i) (hC : ∀ i, 0 ≤ C i) (hK : ∀ i, 0 ≤ K i) (hβ : ∀ i, 0 < β i) (hL : 0 ≤ L)
    (hD : ∀ i T, 0 ≤ D i T)
    (h : ∀ i T, 1 ≤ T → reg i T ≤ C i * √(K i + L * ∑ j, D j T) - β i * D i T)
    (hs : ∀ T, 1 ≤ T → 0 ≤ ∑ i, w i * reg i T) :
    ∃ S : ℝ, 0 ≤ S ∧ (∀ T, 1 ≤ T → ∑ j, D j T ≤ S) ∧
      ∀ i T, 1 ≤ T → reg i T ≤ C i * √(K i + L * S) := by
  have hb : ∃ b : ℝ, 0 < b ∧ ∀ i, b ≤ w i * β i := by
    rcases isEmpty_or_nonempty I with hI | hI
    · exact ⟨1, one_pos, fun i => hI.elim i⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min fun i => w i * β i
      exact ⟨_, mul_pos (hw i) (hβ i), hi⟩
  obtain ⟨b, hb0, hb⟩ := hb
  set A := ∑ i, w i * C i with hA
  set Kb := ∑ i, K i with hKb
  have hKb0 : 0 ≤ Kb := Finset.sum_nonneg fun i _ => hK i
  have main : ∀ T, 1 ≤ T → ∑ j, D j T ≤ Kb + A ^ 2 * (L + 1) / b ^ 2 := by
    intro T hT
    set s := ∑ j, D j T with hsd
    have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ => hD i T
    set y := √(Kb + L * s) with hy
    have hy2 : y ^ 2 = Kb + L * s := Real.sq_sqrt (by positivity)
    have h1 : b * s ≤ A * y := by
      have h2 : ∑ i, w i * reg i T ≤ ∑ i, (w i * C i * y - b * D i T) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h3 : √(K i + L * s) ≤ y := by
          apply Real.sqrt_le_sqrt
          have := Finset.single_le_sum (fun i _ => hK i) (Finset.mem_univ i)
          linarith
        calc w i * reg i T ≤ w i * (C i * √(K i + L * s) - β i * D i T) :=
              mul_le_mul_of_nonneg_left (h i T hT) (hw i).le
          _ = w i * C i * √(K i + L * s) - w i * β i * D i T := by ring
          _ ≤ _ := by
            have a1 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (hw i).le (hC i))
            have a2 := mul_le_mul_of_nonneg_right (hb i) (hD i T)
            linarith
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at h2
      have := hs T hT
      linarith
    have h4 : 0 ≤ (b * y - A * (L + 1)) ^ 2 := sq_nonneg _
    have h5 : 2 * (b * (A * y)) * (L + 1) ≤ b ^ 2 * (Kb + L * s) + A ^ 2 * (L + 1) ^ 2 := by
      rw [← hy2]; nlinarith
    have h6 : 2 * b * (b * s) * (L + 1) ≤ 2 * (b * (A * y)) * (L + 1) := by
      have : 0 ≤ 2 * b * (L + 1) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 this]
    have h7 : b ^ 2 * s * (L + 1) ≤ (b ^ 2 * Kb + A ^ 2 * (L + 1)) * (L + 1) := by
      nlinarith [mul_nonneg (sq_nonneg b) hs0, mul_nonneg (mul_nonneg (sq_nonneg b) hKb0) hL]
    have h8 := le_of_mul_le_mul_right h7 (by positivity)
    have : Kb + A ^ 2 * (L + 1) / b ^ 2 = (b ^ 2 * Kb + A ^ 2 * (L + 1)) / b ^ 2 := by field_simp
    rw [this, le_div_iff₀ (by positivity)]; linarith
  refine ⟨Kb + A ^ 2 * (L + 1) / b ^ 2, by positivity, main, fun i T hT => ?_⟩
  refine (h i T hT).trans ?_
  have a1 := mul_nonneg (hβ i).le (hD i T)
  have a2 : √(K i + L * ∑ j, D j T) ≤ √(K i + L * (Kb + A ^ 2 * (L + 1) / b ^ 2)) := by
    apply Real.sqrt_le_sqrt
    have := mul_le_mul_of_nonneg_left (main T hT) hL
    linarith
  have := mul_le_mul_of_nonneg_left a2 (hC i)
  linarith

theorem sum_split' {e g : ℕ → ℝ} (he : ∀ t, 0 ≤ e t) (hg : ∀ t, 0 ≤ g t) (s : ℕ)
    (h : ∀ t, s < t → e t ≤ g t) (T : ℕ) :
    ∑ t ∈ Icc 1 T, e t ≤ ∑ t ∈ Icc 1 s, e t + ∑ t ∈ Icc 1 T, g t := by
  have h1 : ∀ t ∈ Icc 1 T, e t ≤ (if t ≤ s then e t else 0) + g t := by
    intro t _
    split_ifs with hts
    · linarith [hg t]
    · linarith [h t (not_le.1 hts)]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_filter]
  refine add_le_add ?_ le_rfl
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun t _ _ => he t
  intro t ht
  simp only [Finset.mem_filter, Finset.mem_Icc] at ht ⊢
  omega

theorem best' {b : ℕ → ℝ} (h0 : ∀ t, 0 ≤ b t) {Q : ℝ} (hQ : ∀ T, ∑ t ∈ Icc 1 T, b t ^ 2 ≤ Q)
    (T : ℕ) (hT : 1 ≤ T) : ∃ t, 1 ≤ t ∧ t ≤ T ∧ b t ≤ √Q / √T := by
  have hT0 : (0:ℝ) < T := by exact_mod_cast hT
  have h1 : ∑ t ∈ Icc 1 T, b t ^ 2 ≤ ∑ t ∈ Icc 1 T, Q / T := by
    refine (hQ T).trans (le_of_eq ?_)
    simp; field_simp
  obtain ⟨t, ht, h2⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_Icc.2 hT) h1
  refine ⟨t, (Finset.mem_Icc.1 ht).1, (Finset.mem_Icc.1 ht).2, ?_⟩
  rw [← Real.sqrt_div' _ hT0.le]
  exact Real.le_sqrt_of_sq_le h2

theorem sum_best' {I : Type} [Fintype I] {b : I → ℕ → ℝ} {Q : I → ℝ}
    (hQ : ∀ i T, ∑ t ∈ Icc 1 T, b i t ^ 2 ≤ Q i) (T : ℕ) :
    ∑ t ∈ Icc 1 T, (∑ i, b i t) ^ 2 ≤ (Fintype.card I : ℝ) * ∑ i, Q i := by
  calc ∑ t ∈ Icc 1 T, (∑ i, b i t) ^ 2 ≤ ∑ t ∈ Icc 1 T, (Fintype.card I : ℝ) * ∑ i, b i t ^ 2 := by
        refine Finset.sum_le_sum fun t _ => ?_
        have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset I)) (f := fun i => b i t)
        simpa using this
    _ = (Fintype.card I : ℝ) * ∑ i, ∑ t ∈ Icc 1 T, b i t ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ _ := by gcongr with i; exact hQ i T

theorem lin_sq' {e d : ℕ → ℝ} {E S a c : ℝ}
    (hE : ∀ T, ∑ t ∈ Icc 1 T, e t ^ 2 ≤ E) (hS : ∀ T, ∑ t ∈ Icc 1 T, d t ^ 2 ≤ S) (T : ℕ) :
    ∑ t ∈ Icc 1 T, (a * e t + c * d t) ^ 2 ≤ 2 * a ^ 2 * E + 2 * c ^ 2 * S := by
  calc _ ≤ ∑ t ∈ Icc 1 T, (2 * a ^ 2 * e t ^ 2 + 2 * c ^ 2 * d t ^ 2) := by
        refine Finset.sum_le_sum fun t _ => ?_
        nlinarith [sq_nonneg (a * e t - c * d t)]
    _ = 2 * a ^ 2 * ∑ t ∈ Icc 1 T, e t ^ 2 + 2 * c ^ 2 * ∑ t ∈ Icc 1 T, d t ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by gcongr; exacts [hE T, hS T]

/-- per-agent gap bound from one-step improvement -/
theorem agent_gap' {ι : Type} [Fintype ι] {X : Set (ι → ℝ)} (hXk : IsCompact X)
    {xt m x u : ℕ → ι → ℝ} (hx : ∀ t, 1 ≤ t → x t ∈ X)
    (hOS : OneStepImprovement X xt m x u) {M E S : ℝ} (hM : ∀ t, 1 ≤ t → l2 (m t) ≤ M)
    (hE : ∀ T, ∑ t ∈ Icc 1 T, l2 (u t - m t) ^ 2 ≤ E)
    (hS : ∀ T, ∑ t ∈ Icc 1 T, l2 (x t - xt t) ^ 2 ≤ S) :
    ∃ b : ℕ → ℝ, (∀ t, 0 ≤ b t) ∧ (∀ t, 1 ≤ t → ∀ z ∈ X, dot (u t) (z - x t) ≤ b t) ∧
      ∃ Q : ℝ, ∀ T, ∑ t ∈ Icc 1 T, b t ^ 2 ≤ Q := by
  obtain ⟨c, hc, hOS⟩ := hOS
  have hM0 : 0 ≤ M := (l2_nonneg' _).trans (hM 1 le_rfl)
  have hD0 : 0 ≤ diamConst X := diam_nonneg' hXk ⟨_, hx 1 le_rfl⟩
  refine ⟨fun t => diamConst X * l2 (u t - m t) + (√E / c + M) * l2 (x t - xt t), ?_, ?_, _,
    lin_sq' hE hS⟩
  · intro t
    have := l2_nonneg' (u t - m t); have := l2_nonneg' (x t - xt t); positivity
  · intro t ht z hz
    have e : dot (u t) (z - x t) = dot (u t - m t) (z - x t) + dot (m t) (z - xt t) -
        dot (m t) (x t - xt t) := by
      simp only [dot_sub_left', dot_sub_right']; ring
    have h1 : dot (u t - m t) (z - x t) ≤ diamConst X * l2 (u t - m t) := by
      refine (dot_le' _ _).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (diam_sub' hXk hz (hx t ht)) (l2_nonneg' _)
    have h2 : dot (m t) (z - xt t) ≤ √E / c * l2 (x t - xt t) := by
      have h3 := hOS t t ht le_rfl
      have hcont : Continuous fun x' : ι → ℝ => dot (m t) (x' - xt t) := by unfold dot; fun_prop
      have h4 := le_sup' hXk hcont hz
      have h5 : √(∑ τ ∈ Icc 1 t, l2 (u τ - m τ) ^ 2) ≤ √E := Real.sqrt_le_sqrt (hE t)
      have h6 := l2_nonneg' (x t - xt t)
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      nlinarith [mul_le_mul_of_nonneg_left h4 hc.le, mul_le_mul_of_nonneg_left h5 h6]
    have h7 : -dot (m t) (x t - xt t) ≤ M * l2 (x t - xt t) := by
      have h8 := (abs_le.1 (abs_dot_le' (m t) (x t - xt t))).1
      have := mul_le_mul_of_nonneg_right (hM t ht) (l2_nonneg' (x t - xt t))
      linarith
    rw [e]; linarith
end Core

section VIP
variable {ι : Type} [Fintype ι] {d : ι → ℕ}

theorem jnorm_sq' (z : Joint d) : jnorm z ^ 2 = ∑ i, l2 (z i) ^ 2 := by
  unfold jnorm
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold l2; rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
theorem jnorm_nonneg' (z : Joint d) : 0 ≤ jnorm z := Real.sqrt_nonneg _
theorem l2_le_jnorm' (z : Joint d) (i : ι) : l2 (z i) ≤ jnorm z := by
  apply abs_le_of_sq_le_sq' _ (jnorm_nonneg' z) |>.2
  rw [jnorm_sq']
  exact Finset.single_le_sum (f := fun i => l2 (z i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

variable {X : (i : ι) → Set (Fin (d i) → ℝ)} {F : Joint d → Joint d} {xt m x u : ℕ → Joint d}

theorem vip_core' (hXk : ∀ i, IsCompact (X i)) (hXn : ∀ i, (X i).Nonempty)
    (hF : LipschitzOnJoint X F) (hMinty : WeightedMinty X F) (hP : Protocol X F xt x u)
    (hRVU : ∀ i, RVUBound (X i) (fun t => xt t i) (fun t => m t i) (fun t => x t i)
      (fun t => u t i))
    (hNM : ∀ i, NoMovementUntilNonzero (X i) (fun t => xt t i) (fun t => m t i) (fun t => x t i)
      (fun t => u t i) (fun t => F (xt t) i)) :
    (∃ C : ℝ, ∀ i : ι, ∀ T : ℕ, regret (X i) (fun t => x t i) (fun t => u t i) T ≤ C) ∧
    (∃ S : ℝ, ∀ i T, ∑ t ∈ Icc 1 T, l2 (x t i - xt t i) ^ 2 ≤ S) ∧
    (∃ E : ℝ, ∀ i T, ∑ t ∈ Icc 1 T, l2 (u t i - m t i) ^ 2 ≤ E) ∧
    (∃ M : ℝ, ∀ i t, 1 ≤ t → l2 (m t i) ≤ M) := by
  classical
  obtain ⟨L, hL⟩ := hF
  obtain ⟨w, hw, xs, hxs, hMin⟩ := hMinty
  choose C hC β hβ hR using hRVU
  -- misprediction bound
  have hlip : ∀ t, 1 ≤ t → ∀ i, l2 (F (x t) i - F (xt t) i) ^ 2 ≤ L ^ 2 * ∑ j, l2 (x t j - xt t j) ^ 2 := by
    intro t ht i
    have h1 := hL _ (hP t ht).2.1 _ (hP t ht).1
    have h2 := l2_le_jnorm' (F (x t) - F (xt t)) i
    have h3 := jnorm_sq' (x t - xt t)
    simp only [Pi.sub_apply] at h2 h3
    have h4 := l2_nonneg' (F (x t) i - F (xt t) i)
    rw [← h3, ← mul_pow]
    exact pow_le_pow_left₀ h4 (h2.trans h1) 2
  have hmis : ∀ i, ∃ K : ℝ, 0 ≤ K ∧ ∀ T, ∑ t ∈ Icc 1 T, l2 (u t i - m t i) ^ 2 ≤
      K + L ^ 2 * ∑ j, ∑ t ∈ Icc 1 T, l2 (x t j - xt t j) ^ 2 := by
    intro i
    have fin : ∀ s : ℕ, (∀ t, s < t → 1 ≤ t →
        l2 (u t i - m t i) ^ 2 ≤ L ^ 2 * ∑ j, l2 (x t j - xt t j) ^ 2) →
        ∃ K : ℝ, 0 ≤ K ∧ ∀ T, ∑ t ∈ Icc 1 T, l2 (u t i - m t i) ^ 2 ≤
      K + L ^ 2 * ∑ j, ∑ t ∈ Icc 1 T, l2 (x t j - xt t j) ^ 2 := by
      intro s hs
      refine ⟨∑ t ∈ Icc 1 s, l2 (u t i - m t i) ^ 2, Finset.sum_nonneg fun _ _ => sq_nonneg _, fun T => ?_⟩
      have := sum_split' (e := fun t => l2 (u t i - m t i) ^ 2)
        (g := fun t => L ^ 2 * ∑ j, l2 (x t j - xt t j) ^ 2) (fun _ => sq_nonneg _)
        (fun t => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) s
        (fun t ht => hs t ht (by omega)) T
      rwa [← Finset.mul_sum, Finset.sum_comm] at this
    by_cases hex : ∃ s, 1 ≤ s ∧ u s i ≠ 0
    · obtain ⟨s, hs1, hs⟩ := hex
      refine fin s fun t hst ht => ?_
      have h1 : m t i = F (xt t) i := ((hNM i).2 t ht).2 fun hall => hs (hall s hs1 hst)
      rw [h1, (hP t ht).2.2]; exact hlip t ht i
    · push Not at hex
      refine fin 0 fun t _ ht => ?_
      have h1 : m t i = 0 := (((hNM i).2 t ht).1 fun τ h1 _ => hex τ h1).1
      rw [h1, hex t ht, sub_zero, l2_zero']
      have : 0 ≤ ∑ j, l2 (x t j - xt t j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
  choose K hK0 hK using hmis
  obtain ⟨S, hS0, hS, hreg⟩ := core' (I := ι) (w := w) (C := C) (K := K) (β := β) (L := L ^ 2)
    (reg := fun i T => regret (X i) (fun t => x t i) (fun t => u t i) T)
    (D := fun i T => ∑ t ∈ Icc 1 T, l2 (x t i - xt t i) ^ 2)
    hw (fun i => (hC i).le) hK0 hβ (sq_nonneg _) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (fun i T _ => by
      refine (hR i T).trans ?_
      have := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hK i T)) (hC i).le
      linarith)
    (fun T _ => by
      have h1 : ∑ i, w i * ∑ t ∈ Icc 1 T, dot (xs i - x t i) (u t i) ≤
          ∑ i, w i * regret (X i) (fun t => x t i) (fun t => u t i) T :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (le_regret' (hXk i) (fun t => x t i) (fun t => u t i) T (hxs i)) (hw i).le
      refine le_trans ?_ h1
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_nonneg fun t ht => ?_
      have ht' := (Finset.mem_Icc.1 ht).1
      have := hMin _ (hP t ht').2.1
      rw [(hP t ht').2.2]
      refine this.trans (le_of_eq (Finset.sum_congr rfl fun i _ => by rw [dot_comm'])))
  have hSi : ∀ i T, ∑ t ∈ Icc 1 T, l2 (x t i - xt t i) ^ 2 ≤ S := by
    intro i T
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simpa using hS0
    · exact (Finset.single_le_sum (f := fun i => ∑ t ∈ Icc 1 T, l2 (x t i - xt t i) ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (hS T hT)
  have fam : ∀ f : ι → ℝ, (∀ i, 0 ≤ f i) → ∀ i, f i ≤ ∑ j, f j := fun f hf i =>
    Finset.single_le_sum (fun i _ => hf i) (Finset.mem_univ i)
  refine ⟨⟨∑ i, C i * √(K i + L ^ 2 * S), fun i T => ?_⟩, ⟨S, hSi⟩,
    ⟨∑ i, (K i + L ^ 2 * S), fun i T => ?_⟩, ?_⟩
  · have h1 := fam (fun i => C i * √(K i + L ^ 2 * S))
      (fun i => mul_nonneg (hC i).le (Real.sqrt_nonneg _)) i
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · refine le_trans ?_ ((mul_nonneg (hC i).le (Real.sqrt_nonneg _)).trans h1)
      exact regret_le' (hXn i) _ _ _ fun z _ => by simp
    · exact (hreg i T hT).trans h1
  · have h1 := fam (fun i => K i + L ^ 2 * S) (fun i => by have := hK0 i; positivity) i
    refine le_trans ?_ h1
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · have := hK0 i; simp; positivity
    · refine (hK i T).trans ?_
      have := mul_le_mul_of_nonneg_left (hS T hT) (sq_nonneg L); linarith
  · refine ⟨jnorm (F xs) + |L| * √(∑ i, diamConst (X i) ^ 2), fun i t ht => ?_⟩
    have hnn : 0 ≤ jnorm (F xs) + |L| * √(∑ i, diamConst (X i) ^ 2) := by
      have := jnorm_nonneg' (F xs); positivity
    by_cases hf : ∀ τ : ℕ, 1 ≤ τ → τ < t → u τ i = 0
    · have h1 : m t i = 0 := (((hNM i).2 t ht).1 hf).1
      rw [h1, l2_zero']; exact hnn
    · have h1 : m t i = F (xt t) i := ((hNM i).2 t ht).2 hf
      have h2 := hL _ (hP t ht).1 _ hxs
      have h3 : jnorm (xt t - xs) ≤ √(∑ i, diamConst (X i) ^ 2) := by
        apply Real.le_sqrt_of_sq_le
        rw [jnorm_sq']
        refine Finset.sum_le_sum fun j _ => ?_
        exact pow_le_pow_left₀ (l2_nonneg' _) (diam_sub' (hXk j) ((hP t ht).1 j) (hxs j)) 2
      have h4 := l2_le_jnorm' (F (xt t) - F xs) i
      simp only [Pi.sub_apply] at h4
      have h5 := l2_add_le' (F (xt t) i - F xs i) (F xs i)
      rw [sub_add_cancel] at h5
      have h6 := l2_le_jnorm' (F xs) i
      have h7 : L * jnorm (xt t - xs) ≤ |L| * √(∑ i, diamConst (X i) ^ 2) :=
        mul_le_mul (le_abs_self L) h3 (jnorm_nonneg' _) (abs_nonneg _)
      rw [h1]; linarith

theorem thm57' (hXk : ∀ i, IsCompact (X i)) (hXn : ∀ i, (X i).Nonempty)
    (hF : LipschitzOnJoint X F) (hMinty : WeightedMinty X F) (hP : Protocol X F xt x u)
    (hRVU : ∀ i, RVUBound (X i) (fun t => xt t i) (fun t => m t i) (fun t => x t i)
      (fun t => u t i))
    (hNM : ∀ i, NoMovementUntilNonzero (X i) (fun t => xt t i) (fun t => m t i) (fun t => x t i)
      (fun t => u t i) (fun t => F (xt t) i))
    (hOS : ∀ i, OneStepImprovement (X i) (fun t => xt t i) (fun t => m t i) (fun t => x t i)
      (fun t => u t i)) :
    ∃ C : ℝ, ∀ T : ℕ, 1 ≤ T → ∃ t : ℕ, 1 ≤ t ∧ t ≤ T ∧
      IsApproxVIPSol X F (C / Real.sqrt T) (x t) := by
  obtain ⟨-, ⟨S, hS⟩, ⟨E, hE⟩, ⟨M, hM⟩⟩ := vip_core' hXk hXn hF hMinty hP hRVU hNM
  have := fun i => agent_gap' (hXk i) (fun t ht => (hP t ht).2.1 i) (hOS i) (hM i) (hE i) (hS i)
  choose b hb0 hb Q hQ using this
  refine ⟨√((Fintype.card ι : ℝ) * ∑ i, Q i), fun T hT => ?_⟩
  obtain ⟨t, ht1, ht2, ht3⟩ := best' (b := fun t => ∑ i, b i t)
    (fun t => Finset.sum_nonneg fun i _ => hb0 i t) (sum_best' hQ) T hT
  refine ⟨t, ht1, ht2, (hP t ht1).2.1, fun z hz => le_trans ?_ ht3⟩
  refine Finset.sum_le_sum fun i _ => ?_
  have := hb i t ht1 (z i) (hz i)
  rwa [(hP t ht1).2.2] at this
end VIP

end

section
open Finset
open ScaleInvRM

section SP

theorem sq_young' {ι : Type} [Fintype ι] (a b c : ι → ℝ) :
    l2 (a - c) ^ 2 ≤ 2 * (l2 (a - b) ^ 2 + l2 (c - b) ^ 2) := by
  have h1 := pow_le_pow_left₀ (l2_nonneg' _) (l2_tri' a b c) 2
  rw [l2_sub_comm' b c] at h1
  nlinarith [sq_nonneg (l2 (a - b) - l2 (c - b))]

theorem sp_agent' {ι : Type} [Fintype ι] {X : Set (ι → ℝ)} (hXc : Convex ℝ X) (hXk : IsCompact X)
    {m u xt x : ℕ → ι → ℝ} {η : ℕ → ℝ} {η₀ E S : ℝ} (h0 : 0 < η₀) (hδ : 0 < l2 (u 1 - m 1))
    (hr : IsAdaptiveRate η₀ m u η) (h : IsAdOGDRun X η m u xt x)
    (hE : ∀ T, ∑ t ∈ Icc 1 T, l2 (u t - m t) ^ 2 ≤ E)
    (hS : ∀ T, ∑ t ∈ Icc 1 T, l2 (x t - xt t) ^ 2 ≤ S) :
    ∃ b : ℕ → ℝ, (∀ t, 0 ≤ b t) ∧ (∀ t, 1 ≤ t → ∀ z ∈ X, dot (u t) (z - x t) ≤ b t) ∧
      ∃ Q : ℝ, ∀ T, ∑ t ∈ Icc 1 T, b t ^ 2 ≤ Q := by
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := rate' h0 hδ hr
  have hx : ∀ t, 1 ≤ t → x t ∈ X := fun t ht => (ad_proj' r2 h ht).2.1
  have hD0 : 0 ≤ diamConst X := diam_nonneg' hXk ⟨_, hx 1 le_rfl⟩
  refine ⟨fun t => diamConst X * l2 (u t - m t) + (diamConst X * (√E / η₀)) * l2 (x t - xt t), ?_, ?_, _,
    lin_sq' hE hS⟩
  · intro t
    have := l2_nonneg' (u t - m t); have := l2_nonneg' (x t - xt t); positivity
  · intro t ht z hz
    have e : dot (u t) (z - x t) = dot (u t - m t) (z - x t) + dot (m t) (z - x t) := by
      simp only [dot_sub_left']; ring
    have h1 : dot (u t - m t) (z - x t) ≤ diamConst X * l2 (u t - m t) := by
      refine (dot_le' _ _).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (diam_sub' hXk hz (hx t ht)) (l2_nonneg' _)
    have h2 := lemD1' hXc hXk (r2 t ht) (ad_proj' r2 h ht).2 hz
    have h3 : diamConst X / η t ≤ diamConst X * (√E / η₀) := by
      have h4 := r4 t ht
      rw [← mis_eq'] at h4
      calc _ = diamConst X * (1 / η t) := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hD0
          exact h4.trans (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (hE t)) h0.le)
    have h5 := mul_le_mul_of_nonneg_right h3 (l2_nonneg' (x t - xt t))
    rw [e]; simp only; linarith

theorem frob' {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℝ) (v : n → ℝ) :
    l2 (A.mulVec v) ^ 2 ≤ (∑ i, ∑ j, A i j ^ 2) * l2 v ^ 2 := by
  have e : ∀ {k : Type} [Fintype k] (w : k → ℝ), l2 w ^ 2 = ∑ i, w i ^ 2 := fun w => by
    unfold l2; exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [e, e, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- sum of mispredictions of the optimistic predictions -/
theorem opt_mis' {ι κ : Type} [Fintype ι] [Fintype κ] {u : ℕ → ι → ℝ} {y yt : ℕ → κ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hu : ∀ s t, 1 ≤ s → 1 ≤ t → l2 (u t - u s) ^ 2 ≤ L * l2 (y t - y s) ^ 2) (T : ℕ) :
    ∑ t ∈ Icc 1 T, l2 (u t - prevUtility u t) ^ 2 ≤ l2 (u 1) ^ 2 +
      2 * L * (∑ t ∈ Icc 1 T, l2 (y t - yt t) ^ 2 + ∑ t ∈ Icc 1 T, l2 (y t - yt (t + 1)) ^ 2) := by
  have key : ∀ T, 1 ≤ T → ∑ t ∈ Icc 1 T, l2 (u t - prevUtility u t) ^ 2 +
      2 * L * l2 (y T - yt (T + 1)) ^ 2 ≤ l2 (u 1) ^ 2 +
      2 * L * (∑ t ∈ Icc 1 T, l2 (y t - yt t) ^ 2 + ∑ t ∈ Icc 1 T, l2 (y t - yt (t + 1)) ^ 2) := by
    intro T hT
    induction T, hT using Nat.le_induction with
    | base =>
      have e : prevUtility u 1 = 0 := if_pos le_rfl
      simp only [Finset.Icc_self, Finset.sum_singleton, e, sub_zero]
      have : 0 ≤ 2 * L * l2 (y 1 - yt 1) ^ 2 := by positivity
      linarith
    | succ T hT ih =>
      simp only [Finset.sum_Icc_succ_top (show 1 ≤ T + 1 by omega)]
      have e : prevUtility u (T + 1) = u T := by
        unfold prevUtility; rw [if_neg (by omega)]; rfl
      rw [e]
      have h1 := hu T (T + 1) hT (by omega)
      have h2 := mul_le_mul_of_nonneg_left (sq_young' (y (T + 1)) (yt (T + 1)) (y T)) hL
      linarith
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp; positivity
  · have := key T hT
    have : 0 ≤ 2 * L * l2 (y T - yt (T + 1)) ^ 2 := by positivity
    linarith

variable {m n : Type} [Fintype m] [Fintype n] {X : Set (m → ℝ)} {Y : Set (n → ℝ)} {A : Matrix m n ℝ}

theorem fact22' (hXc : Convex ℝ X) (hXk : IsCompact X) (hXn : X.Nonempty)
    (hYc : Convex ℝ Y) (hYk : IsCompact Y) (hYn : Y.Nonempty) (x : ℕ → m → ℝ) (y : ℕ → n → ℝ)
    (hx : ∀ t, 1 ≤ t → x t ∈ X) (hy : ∀ t, 1 ≤ t → y t ∈ Y) (T : ℕ) (hT : 1 ≤ T) :
    0 ≤ regret X x (fun t => A.mulVec (y t)) T + regret Y y (fun t => -(A.transpose.mulVec (x t))) T := by
  have hT0 : (0:ℝ) < T := by exact_mod_cast hT
  have h := gap_eq' hXk hXn hYk hYn A x y T hT
  have hx' := avg_mem' hXc x T hT fun t ht => hx t (Finset.mem_Icc.1 ht).1
  have hy' := avg_mem' hYc y T hT fun t ht => hy t (Finset.mem_Icc.1 ht).1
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

theorem sp_core' (hXc : Convex ℝ X) (hXk : IsCompact X) (hXn : X.Nonempty)
    (hYc : Convex ℝ Y) (hYk : IsCompact Y) (hYn : Y.Nonempty)
    {ηX ηY : ℝ} (hηX : 0 < ηX) (hηY : 0 < ηY)
    {xt x : ℕ → m → ℝ} {yt y : ℕ → n → ℝ} (h : IsAdOGDSelfPlay X Y A ηX ηY xt x yt y)
    (hδX : 0 < l2 (A.mulVec (y 1))) (hδY : 0 < l2 (-(A.transpose.mulVec (x 1)))) :
    (∃ C : ℝ, ∀ T : ℕ, 1 ≤ T →
      (∑ t ∈ Finset.Icc 1 T, l2 (x t - xt t) ^ 2 + ∑ t ∈ Finset.Icc 1 T, l2 (x t - xt (t + 1)) ^ 2) +
        (∑ t ∈ Finset.Icc 1 T, l2 (y t - yt t) ^ 2 +
          ∑ t ∈ Finset.Icc 1 T, l2 (y t - yt (t + 1)) ^ 2) ≤ C) ∧
    (∃ C : ℝ, ∀ T : ℕ, 1 ≤ T → ∃ t : ℕ, 1 ≤ t ∧ t ≤ T ∧
      dualityGap X Y A (x t) (y t) ≤ C / Real.sqrt T) := by
  obtain ⟨etaX, etaY, rX, runX, rY, runY⟩ := h
  set uX : ℕ → m → ℝ := fun t => A.mulVec (y t) with huX
  set uY : ℕ → n → ℝ := fun t => -(A.transpose.mulVec (x t)) with huY
  have pX1 : prevUtility uX 1 = 0 := if_pos le_rfl
  have pY1 : prevUtility uY 1 = 0 := if_pos le_rfl
  have dX : 0 < l2 (uX 1 - prevUtility uX 1) := by rw [pX1, sub_zero]; exact hδX
  have dY : 0 < l2 (uY 1 - prevUtility uY 1) := by rw [pY1, sub_zero]; exact hδY
  obtain ⟨-, aX2, aX3, -, -, -⟩ := rate' hηX dX rX
  obtain ⟨-, aY2, aY3, -, -, -⟩ := rate' hηY dY rY
  have hx : ∀ t, 1 ≤ t → x t ∈ X := fun t ht => (ad_proj' aX2 runX ht).2.1
  have hy : ∀ t, 1 ≤ t → y t ∈ Y := fun t ht => (ad_proj' aY2 runY ht).2.1
  set L : ℝ := (∑ i, ∑ j, A i j ^ 2) + ∑ i, ∑ j, A.transpose i j ^ 2 with hL
  have l1' : 0 ≤ ∑ i, ∑ j, A i j ^ 2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have l2'' : 0 ≤ ∑ i, ∑ j, A.transpose i j ^ 2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hL0 : 0 ≤ L := add_nonneg l1' l2''
  have lipX : ∀ s t, 1 ≤ s → 1 ≤ t → l2 (uX t - uX s) ^ 2 ≤ L * l2 (y t - y s) ^ 2 := by
    intro s t _ _
    have e : uX t - uX s = A.mulVec (y t - y s) := by rw [Matrix.mulVec_sub]
    rw [e]
    exact (frob' _ _).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have lipY : ∀ s t, 1 ≤ s → 1 ≤ t → l2 (uY t - uY s) ^ 2 ≤ L * l2 (x t - x s) ^ 2 := by
    intro s t _ _
    have e : uY t - uY s = -(A.transpose.mulVec (x t - x s)) := by
      rw [Matrix.mulVec_sub, huY]; simp only; abel
    rw [e, l2_neg']
    exact (frob' _ _).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have misX := fun T => opt_mis' (yt := yt) hL0 lipX T
  have misY := fun T => opt_mis' (yt := xt) hL0 lipY T
  -- a crude uniform bound on single mispredictions
  have bd : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {u : ℕ → ι → ℝ} {z : ℕ → κ → ℝ} {Z : Set (κ → ℝ)},
      IsCompact Z → (∀ t, 1 ≤ t → z t ∈ Z) →
      (∀ s t, 1 ≤ s → 1 ≤ t → l2 (u t - u s) ^ 2 ≤ L * l2 (z t - z s) ^ 2) →
      ∃ B, ∀ t, 1 ≤ t → l2 (u t - prevUtility u t) ≤ B := by
    intro ι κ _ _ u z Z hZ hz hu
    refine ⟨l2 (u 1) + √(L * diamConst Z ^ 2), fun t ht => ?_⟩
    have n1 := l2_nonneg' (u 1)
    have n2 := Real.sqrt_nonneg (L * diamConst Z ^ 2)
    rcases ht.eq_or_lt with rfl | ht1
    · have e : prevUtility u 1 = 0 := if_pos le_rfl
      rw [e, sub_zero]; linarith
    · have e : prevUtility u t = u (t - 1) := if_neg (by omega)
      rw [e]
      have h1 := hu (t - 1) t (by omega) ht
      have h2 := pow_le_pow_left₀ (l2_nonneg' _) (diam_sub' hZ (hz t ht) (hz (t - 1) (by omega))) 2
      have h3 := Real.le_sqrt_of_sq_le (h1.trans (mul_le_mul_of_nonneg_left h2 hL0))
      linarith
  obtain ⟨BX, hBX⟩ := bd hYk hy lipX
  obtain ⟨BY, hBY⟩ := bd hXk hx lipY
  have BX0 : 0 ≤ BX := (l2_nonneg' _).trans (hBX 1 le_rfl)
  have BY0 : 0 ≤ BY := (l2_nonneg' _).trans (hBY 1 le_rfl)
  set DX : ℕ → ℝ := fun T => ∑ t ∈ Finset.Icc 1 T, l2 (x t - xt t) ^ 2 + ∑ t ∈ Finset.Icc 1 T, l2 (x t - xt (t + 1)) ^ 2 with hDX
  set DY : ℕ → ℝ := fun T => ∑ t ∈ Finset.Icc 1 T, l2 (y t - yt t) ^ 2 + ∑ t ∈ Finset.Icc 1 T, l2 (y t - yt (t + 1)) ^ 2 with hDY
  have DX0 : ∀ T, 0 ≤ DX T := fun T => add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have DY0 : ∀ T, 0 ≤ DY T := fun T => add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hRX : ∀ T, 1 ≤ T → regret X x uX T ≤
      (3 * ηX * BX / l2 (uX 1 - prevUtility uX 1) + diamConst X ^ 2 / ηX) * √(l2 (uX 1) ^ 2 + 2 * L * (DX T + DY T)) -
        l2 (uX 1 - prevUtility uX 1) / (2 * ηX) * DX T := by
    intro T hT
    have h1 := (thmA1a' hXc hXk hXn aX2 aX3 runX hT).trans (thmA1b' (xt := xt) (x := x) hXc hXk hXn hBX hηX dX rX hT)
    refine h1.trans ?_
    have h2 : √(∑ t ∈ Icc 1 T, l2 (uX t - prevUtility uX t) ^ 2) ≤ √(l2 (uX 1) ^ 2 + 2 * L * (DX T + DY T)) := by
      apply Real.sqrt_le_sqrt
      refine (misX T).trans ?_
      have := mul_nonneg hL0 (DX0 T)
      show l2 (uX 1) ^ 2 + 2 * L * DY T ≤ _
      linarith
    have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 3 * ηX * BX / l2 (uX 1 - prevUtility uX 1) + diamConst X ^ 2 / ηX by positivity)
    linarith
  have hRY : ∀ T, 1 ≤ T → regret Y y uY T ≤
      (3 * ηY * BY / l2 (uY 1 - prevUtility uY 1) + diamConst Y ^ 2 / ηY) * √(l2 (uY 1) ^ 2 + 2 * L * (DX T + DY T)) -
        l2 (uY 1 - prevUtility uY 1) / (2 * ηY) * DY T := by
    intro T hT
    have h1 := (thmA1a' hYc hYk hYn aY2 aY3 runY hT).trans (thmA1b' (xt := yt) (x := y) hYc hYk hYn hBY hηY dY rY hT)
    refine h1.trans ?_
    have h2 : √(∑ t ∈ Icc 1 T, l2 (uY t - prevUtility uY t) ^ 2) ≤ √(l2 (uY 1) ^ 2 + 2 * L * (DX T + DY T)) := by
      apply Real.sqrt_le_sqrt
      refine (misY T).trans ?_
      have := mul_nonneg hL0 (DY0 T)
      show l2 (uY 1) ^ 2 + 2 * L * DX T ≤ _
      linarith
    have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 3 * ηY * BY / l2 (uY 1 - prevUtility uY 1) + diamConst Y ^ 2 / ηY by positivity)
    linarith
  obtain ⟨S, hS0, hS, -⟩ := core' (I := Bool) (w := fun _ => 1)
    (C := fun b => cond b (3 * ηX * BX / l2 (uX 1 - prevUtility uX 1) + diamConst X ^ 2 / ηX)
      (3 * ηY * BY / l2 (uY 1 - prevUtility uY 1) + diamConst Y ^ 2 / ηY))
    (K := fun b => cond b (l2 (uX 1) ^ 2) (l2 (uY 1) ^ 2))
    (β := fun b => cond b (l2 (uX 1 - prevUtility uX 1) / (2 * ηX)) (l2 (uY 1 - prevUtility uY 1) / (2 * ηY)))
    (L := 2 * L) (reg := fun b T => cond b (regret X x uX T) (regret Y y uY T))
    (D := fun b T => cond b (DX T) (DY T))
    (fun _ => one_pos) (by rintro (_ | _) <;> simp only [cond_true, cond_false] <;> positivity)
    (by rintro (_ | _) <;> simp only [cond_true, cond_false] <;> positivity)
    (by rintro (_ | _) <;> simp only [cond_true, cond_false] <;> positivity) (by positivity)
    (by rintro (_ | _) T; exacts [DY0 T, DX0 T])
    (by
      rintro (_ | _) T hT
      · simpa [Fintype.sum_bool] using hRY T hT
      · simpa [Fintype.sum_bool] using hRX T hT)
    (by
      intro T hT
      simpa [Fintype.sum_bool] using fact22' (A := A) hXc hXk hXn hYc hYk hYn x y hx hy T hT)
  have hS' : ∀ T, 1 ≤ T → DX T + DY T ≤ S := fun T hT => by simpa [Fintype.sum_bool] using hS T hT
  refine ⟨⟨S, hS'⟩, ?_⟩
  have hS2 : ∀ T, DX T + DY T ≤ S := by
    intro T
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simpa [hDX, hDY] using hS0
    · exact hS' T hT
  have eX : ∀ T, ∑ t ∈ Icc 1 T, l2 (uX t - prevUtility uX t) ^ 2 ≤ l2 (uX 1) ^ 2 + 2 * L * S := fun T => by
    refine (misX T).trans ?_
    have h1 : DY T ≤ S := by linarith [hS2 T, DX0 T]
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * L by positivity)
    show l2 (uX 1) ^ 2 + 2 * L * DY T ≤ _
    linarith
  have eY : ∀ T, ∑ t ∈ Icc 1 T, l2 (uY t - prevUtility uY t) ^ 2 ≤ l2 (uY 1) ^ 2 + 2 * L * S := fun T => by
    refine (misY T).trans ?_
    have h1 : DX T ≤ S := by linarith [hS2 T, DY0 T]
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * L by positivity)
    show l2 (uY 1) ^ 2 + 2 * L * DX T ≤ _
    linarith
  have sX : ∀ T, ∑ t ∈ Icc 1 T, l2 (x t - xt t) ^ 2 ≤ S := fun T => by
    have : 0 ≤ ∑ t ∈ Finset.Icc 1 T, l2 (x t - xt (t + 1)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 := hS2 T; have h2 := DY0 T
    simp only [hDX] at h1; linarith
  have sY : ∀ T, ∑ t ∈ Icc 1 T, l2 (y t - yt t) ^ 2 ≤ S := fun T => by
    have : 0 ≤ ∑ t ∈ Finset.Icc 1 T, l2 (y t - yt (t + 1)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 := hS2 T; have h2 := DX0 T
    simp only [hDY] at h1; linarith
  obtain ⟨bX, bX0, bX1, QX, hQX⟩ := sp_agent' hXc hXk hηX dX rX runX eX sX
  obtain ⟨bY, bY0, bY1, QY, hQY⟩ := sp_agent' hYc hYk hηY dY rY runY eY sY
  have key := sum_best' (I := Bool) (b := fun b => cond b bX bY) (Q := fun b => cond b QX QY)
    (by rintro (_ | _) T; exacts [hQY T, hQX T])
  refine ⟨√((Fintype.card Bool : ℝ) * ∑ b : Bool, cond b QX QY), fun T hT => ?_⟩
  obtain ⟨t, ht1, ht2, ht3⟩ := best' (b := fun t => ∑ b : Bool, (cond b bX bY : ℕ → ℝ) t)
    (fun t => Finset.sum_nonneg fun b _ => by rcases b with _ | _; exacts [bY0 t, bX0 t]) key T hT
  refine ⟨t, ht1, ht2, le_trans ?_ ht3⟩
  have g1 : sSup ((fun xs => dot xs (A.mulVec (y t))) '' X) ≤ dot (x t) (A.mulVec (y t)) + bX t := by
    refine sup_le' hXn fun z hz => ?_
    have := bX1 t ht1 z hz
    simp only [huX] at this
    rw [dot_sub_right', dot_comm' _ z, dot_comm' _ (x t)] at this
    linarith
  have g2 : dot (x t) (A.mulVec (y t)) - bY t ≤ sInf ((fun ys => dot ys (A.transpose.mulVec (x t))) '' Y) := by
    refine le_csInf (hYn.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    have := bY1 t ht1 z hz
    simp only [huY] at this
    rw [dot_neg_left', dot_sub_right', dot_comm' _ z, dot_comm' _ (y t), dot_mulVec' A (x t) (y t)] at this
    simp only; linarith
  unfold dualityGap
  simp only [Fintype.sum_bool, cond_true, cond_false]
  linarith
end SP

end

open ScaleInvRM


theorem solution {m n : Type} [Fintype m] [Fintype n]
    (X : Set (m → ℝ)) (Y : Set (n → ℝ))
    (hXc : Convex ℝ X) (hXk : IsCompact X) (hXn : X.Nonempty)
    (hYc : Convex ℝ Y) (hYk : IsCompact Y) (hYn : Y.Nonempty)
    (A : Matrix m n ℝ) (ηX ηY : ℝ) (hηX : 0 < ηX) (hηY : 0 < ηY)
    (xt x : ℕ → m → ℝ) (yt y : ℕ → n → ℝ) (h : IsAdOGDSelfPlay X Y A ηX ηY xt x yt y)
    (hδX : 0 < l2 (A.mulVec (y 1))) (hδY : 0 < l2 (-(A.transpose.mulVec (x 1)))) :
    ∃ C : ℝ, ∀ T : ℕ, 1 ≤ T →
      (∑ t ∈ Finset.Icc 1 T, l2 (x t - xt t) ^ 2 + ∑ t ∈ Finset.Icc 1 T, l2 (x t - xt (t + 1)) ^ 2) +
        (∑ t ∈ Finset.Icc 1 T, l2 (y t - yt t) ^ 2 +
          ∑ t ∈ Finset.Icc 1 T, l2 (y t - yt (t + 1)) ^ 2) ≤ C := by
  exact (sp_core' hXc hXk hXn hYc hYk hYn hηX hηY h hδX hδY).1
