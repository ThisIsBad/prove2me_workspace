import Mathlib
import Definitions.Def_ScaleInvRM_AdOGD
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

open ScaleInvRM


theorem solution {ι : Type} [Fintype ι] (X : Set (ι → ℝ))
    (hXc : Convex ℝ X) (hXk : IsCompact X) (hXn : X.Nonempty)
    (xcur u xnext : ι → ℝ) (η : ℝ) (hη : 0 < η) (hproj : IsEuclidProj X (xcur + η • u) xnext) :
    sSup ((fun x' : ι → ℝ => dot u (x' - xnext)) '' X) ≤
      diamConst X / η * l2 (xnext - xcur) := by
  exact sup_le' (f := fun x' : ι → ℝ => dot u (x' - xnext)) hXn fun z hz => lemD1' hXc hXk hη hproj hz
