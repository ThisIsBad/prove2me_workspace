import Mathlib
import Definitions.Def_ScaleInvRM_RegretMatching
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
namespace ScaleInvRM

section RM
variable {ι : Type} [Fintype ι]

theorem pp_nonneg' (r : ι → ℝ) (i : ι) : 0 ≤ posPart r i := le_max_right _ _
theorem pp_le' (r : ι → ℝ) (i : ι) : r i ≤ posPart r i := le_max_left _ _
theorem pp_of_nonneg' {r : ι → ℝ} (h : ∀ i, 0 ≤ r i) : posPart r = r := by
  funext i; exact max_eq_left (h i)
theorem pp_idem' (r : ι → ℝ) : posPart (posPart r) = posPart r := pp_of_nonneg' (pp_nonneg' r)
theorem pp_dot_self' (r : ι → ℝ) : dot (posPart r) r = l2 (posPart r) ^ 2 := by
  rw [l2_sq']; unfold dot posPart
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases le_total (r i) 0 with h | h <;> simp [h]
theorem pp_zero_iff' (r : ι → ℝ) : posPart r = 0 ↔ ∀ i, r i ≤ 0 := by
  constructor
  · intro h i; have := pp_le' r i; rw [h] at this; exact this
  · intro h; funext i; exact max_eq_right (h i)
theorem dot_mono_right' {a b c : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (h : ∀ i, b i ≤ c i) :
    dot a b ≤ dot a c :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (ha i)
theorem l1_pp' (r : ι → ℝ) : l1 (posPart r) = ∑ i, posPart r i :=
  Finset.sum_congr rfl fun i _ => abs_of_nonneg (pp_nonneg' r i)
theorem l1_pos' {v : ι → ℝ} (h : v ≠ 0) : 0 < l1 v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact Finset.sum_pos' (fun i _ => abs_nonneg _) ⟨i, Finset.mem_univ _, abs_pos.2 hi⟩
theorem normalize_mem' {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (h : v ≠ 0) :
    normalize v ∈ stdSimplex ℝ ι := by
  have h1 := l1_pos' h
  refine ⟨fun i => mul_nonneg (inv_nonneg.2 h1.le) (hv i), ?_⟩
  have : ∑ i, normalize v i = (l1 v)⁻¹ * l1 v := by
    unfold normalize l1; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [abs_of_nonneg (hv i)]
  rw [this, inv_mul_cancel₀ h1.ne']
theorem normalize_smul' {c : ℝ} (hc : 0 < c) (v : ι → ℝ) : normalize (c • v) = normalize v := by
  have : l1 (c • v) = c * l1 v := by
    unfold l1; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [abs_mul, abs_of_pos hc]
  unfold normalize
  rw [this, smul_smul, mul_inv, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
theorem eq_l1_smul' {v : ι → ℝ} (h : v ≠ 0) : v = l1 v • normalize v := by
  unfold normalize; rw [smul_smul, mul_inv_cancel₀ (l1_pos' h).ne', one_smul]
theorem pp_smul' {c : ℝ} (hc : 0 < c) (v : ι → ℝ) : posPart (c • v) = c • posPart v := by
  funext i; simp only [posPart, Pi.smul_apply, smul_eq_mul]
  rw [mul_max_of_nonneg _ _ hc.le, mul_zero]

theorem dot_const' (x : ι → ℝ) (c : ℝ) : dot x (fun _ => c) = c * ∑ i, x i := by
  unfold dot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
theorem dot_instRegret' {x : ι → ℝ} (hx : x ∈ stdSimplex ℝ ι) (w z : ι → ℝ)
    (hz : ∑ i, z i = 1) : dot z (instRegret w x) = dot w (z - x) := by
  have : instRegret w x = w - fun _ => dot w x := rfl
  rw [this, dot_sub_right', dot_const', hz, dot_sub_right', dot_comm' z w]; ring

/-- monotonicity of the truncated norm. -/
theorem pp_step' {p g x : ι → ℝ} {k : ℝ} (hx : x ∈ stdSimplex ℝ ι)
    (hp : posPart p = k • x) (w : ι → ℝ) (hg : g = instRegret w x) :
    l2 (posPart p) ≤ l2 (posPart (p + g)) := by
  have h0 : dot (posPart p) g = 0 := by
    rw [hp, dot_smul_left', hg, dot_instRegret' hx _ _ hx.2, sub_self, dot_zero_right', mul_zero]
  have h1 : l2 (posPart p) ^ 2 ≤ l2 (posPart p) * l2 (posPart (p + g)) := by
    calc l2 (posPart p) ^ 2 = dot (posPart p) (p + g) := by
            rw [dot_add_right', h0, pp_dot_self', add_zero]
      _ ≤ dot (posPart p) (posPart (p + g)) := dot_mono_right' (pp_nonneg' p) (pp_le' _)
      _ ≤ _ := dot_le' _ _
  rcases (l2_nonneg' (posPart p)).eq_or_lt with h | h
  · rw [← h]; exact l2_nonneg' _
  · rw [sq] at h1; exact le_of_mul_le_mul_left h1 h

/-- growth of the truncated norm. -/
theorem pp_step_ub' {p g x : ι → ℝ} {k : ℝ} (hx : x ∈ stdSimplex ℝ ι)
    (hp : posPart p = k • x) (w : ι → ℝ) (hg : g = instRegret w x) :
    l2 (posPart (p + g)) ^ 2 ≤ l2 (posPart p) ^ 2 + l2 g ^ 2 := by
  have h0 : dot (posPart p) g = 0 := by
    rw [hp, dot_smul_left', hg, dot_instRegret' hx _ _ hx.2, sub_self, dot_zero_right', mul_zero]
  have h1 : l2 (posPart (p + g)) ≤ l2 (posPart p + g) := by
    apply l2_mono'; intro i
    rw [abs_of_nonneg (pp_nonneg' _ i)]
    refine max_le (le_trans ?_ (le_abs_self _)) (abs_nonneg _)
    have := pp_le' p i
    simp only [Pi.add_apply]; linarith
  calc l2 (posPart (p + g)) ^ 2 ≤ l2 (posPart p + g) ^ 2 := by
        have := l2_nonneg' (posPart (p + g)); gcongr
    _ = _ := by
        rw [l2_sq', l2_sq', l2_sq', dot_add_left', dot_add_right', dot_add_right', dot_comm' g, h0]; ring

theorem gamma_anti' (v : ι → ℝ) {a b : ℝ} (hab : a < b) (h : ∃ i, a < v i) :
    l2 (posPart (v - fun _ => b)) < l2 (posPart (v - fun _ => a)) := by
  apply Real.sqrt_lt_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  obtain ⟨i, hi⟩ := h
  have hle : ∀ j, posPart (v - fun _ => b) j ≤ posPart (v - fun _ => a) j := fun j =>
    max_le_max (by simp only [Pi.sub_apply]; linarith) le_rfl
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
  · have := hle j; have := pp_nonneg' (v - fun _ => b) j; gcongr
  · have h1 : posPart (v - fun _ => b) i < posPart (v - fun _ => a) i :=
      max_lt (lt_of_lt_of_le (by simp only [Pi.sub_apply]; linarith) (le_max_left _ _))
        (lt_of_lt_of_le (by simp only [Pi.sub_apply]; linarith) (le_max_left _ _))
    have := pp_nonneg' (v - fun _ => b) i; gcongr

theorem gamma_unique' (v : ι → ℝ) {a b : ℝ} (h : l2 (posPart (v - fun _ => a)) = l2 (posPart (v - fun _ => b)))
    (hpos : 0 < l2 (posPart (v - fun _ => a))) : a = b := by
  have key : ∀ c, 0 < l2 (posPart (v - fun _ => c)) → ∃ i, c < v i := by
    intro c hc
    by_contra hcon
    push Not at hcon
    rw [(pp_zero_iff' _).2 (fun i => by simpa using hcon i), l2_zero'] at hc
    exact lt_irrefl _ hc
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd h (gamma_anti' v hab (key a hpos)).ne'
  · exact hab
  · exact absurd h (gamma_anti' v hab (key b (h ▸ hpos))).ne
end RM
end ScaleInvRM

end

section
open Finset
namespace ScaleInvRM

section RM2
variable {ι : Type} [Fintype ι]

theorem gamma_claim' [Nonempty ι] (v : ι → ℝ) :
    StrictAntiOn (fun γ : ℝ => l2 (posPart (v - fun _ => γ)))
        (Set.Iio (Finset.univ.sup' Finset.univ_nonempty v)) ∧
      (∀ γ : ℝ, Finset.univ.sup' Finset.univ_nonempty v ≤ γ → l2 (posPart (v - fun _ => γ)) = 0) ∧
      ∀ t : ℝ, 0 < t → ∃! γ : ℝ, l2 (posPart (v - fun _ => γ)) = t := by
  have hz : ∀ γ : ℝ, Finset.univ.sup' Finset.univ_nonempty v ≤ γ → l2 (posPart (v - fun _ => γ)) = 0 := by
    intro γ hγ
    rw [(pp_zero_iff' _).2, l2_zero']
    intro i
    have := Finset.le_sup' v (Finset.mem_univ i)
    simp only [Pi.sub_apply]; linarith
  refine ⟨?_, hz, ?_⟩
  · intro a ha b hb hab
    apply gamma_anti' v hab
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v
    exact ⟨i, by rw [← hi]; exact ha⟩
  · intro t ht
    obtain ⟨i⟩ := ‹Nonempty ι›
    set M := Finset.univ.sup' Finset.univ_nonempty v
    have hcont : Continuous fun γ : ℝ => l2 (posPart (v - fun _ => γ)) := by
      refine l2_cont'.comp ?_
      unfold posPart
      refine continuous_pi fun i => ?_
      simp only [Pi.sub_apply]; fun_prop
    have hiM : v i ≤ M := Finset.le_sup' v (Finset.mem_univ i)
    have hlow : t ≤ l2 (posPart (v - fun _ => v i - t)) := by
      refine le_trans ?_ (abs_le_l2' _ i)
      refine le_trans ?_ (le_abs_self _)
      refine le_trans ?_ (pp_le' _ i)
      simp
    have := intermediate_value_Icc' (show v i - t ≤ M by linarith) hcont.continuousOn
    obtain ⟨γ, _, hγ⟩ := this ⟨by simp only [hz M le_rfl]; exact ht.le, hlow⟩
    refine ⟨γ, hγ, fun γ' hγ' => ?_⟩
    simp only at hγ hγ'
    exact gamma_unique' v (by rw [hγ, hγ']) (by rw [hγ']; exact ht)

theorem rm_mem' {plus : Bool} {u r x : ℕ → ι → ℝ} (h : IsRMRun plus u r x) {t : ℕ} (ht : 1 ≤ t) :
    x t ∈ stdSimplex ℝ ι := by
  by_cases hp : posPart (r t) = 0
  · exact (h.2 t ht).1 hp
  · rw [(h.2 t ht).2.1 hp]; exact normalize_mem' (pp_nonneg' _) hp

theorem lemma31' (plus : Bool) (u r x : ℕ → ι → ℝ)
    (h : IsRMRun plus u r x) (t : ℕ) (ht : 1 ≤ t) :
    l2 (posPart (r t)) ≤ l2 (posPart (r (t + 1))) := by
  have hx := rm_mem' h ht
  have hk : ∃ k : ℝ, posPart (r t) = k • x t := by
    by_cases hp : posPart (r t) = 0
    · exact ⟨0, by rw [hp, zero_smul]⟩
    · exact ⟨_, by rw [(h.2 t ht).2.1 hp]; exact eq_l1_smul' hp⟩
  obtain ⟨k, hk⟩ := hk
  have := pp_step' hx hk (u t) rfl
  rw [(h.2 t ht).2.2]
  cases plus
  · simpa using this
  · simpa [pp_idem'] using this

/-! IR-PRM runs -/
section run
variable {plus : Bool} {m u rt xt mm r x : ℕ → ι → ℝ} (h : IsIRPRMRun plus m u rt xt mm r x)
include h

theorem ir_xt' {t : ℕ} (ht : 1 ≤ t) (hp : posPart (rt t) ≠ 0) :
    xt t = normalize (posPart (rt t)) := by
  rcases Nat.lt_or_ge 1 t with h1 | h1
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    exact (h.2.2.2 s (by omega)).2.2.2.1 hp
  · obtain rfl : t = 1 := le_antisymm h1 ht
    rw [pp_of_nonneg' h.1] at hp ⊢
    exact h.2.1 hp

theorem ir_pp_r' {t : ℕ} (ht : 1 ≤ t) : l2 (posPart (r t)) = l2 (posPart (rt t)) := by
  by_cases hp : posPart (rt t) = 0
  · rw [((h.2.2.2 t ht).1 hp).2.1]
  · obtain ⟨_, ⟨γ, hγ, hr⟩, _⟩ := (h.2.2.2 t ht).2.1 hp
    rw [hr, hγ]

theorem ir_r_ne' {t : ℕ} (ht : 1 ≤ t) (hp : posPart (rt t) ≠ 0) : posPart (r t) ≠ 0 := by
  intro h0
  have := ir_pp_r' h ht
  rw [h0, l2_zero'] at this
  exact hp (l2_eq_zero' this.symm)

theorem ir_mem' {t : ℕ} (ht : 1 ≤ t) : xt t ∈ stdSimplex ℝ ι ∧ x t ∈ stdSimplex ℝ ι := by
  have key : ∀ t, 1 ≤ t → xt t ∈ stdSimplex ℝ ι → x t ∈ stdSimplex ℝ ι := by
    intro t ht hxt
    by_cases hp : posPart (rt t) = 0
    · rw [((h.2.2.2 t ht).1 hp).2.2]; exact hxt
    · rw [((h.2.2.2 t ht).2.1 hp).2.2]
      exact normalize_mem' (pp_nonneg' _) (ir_r_ne' h ht hp)
  induction t, ht using Nat.le_induction with
  | base =>
    have : xt 1 ∈ stdSimplex ℝ ι := by
      by_cases h0 : rt 1 = 0
      · exact h.2.2.1 h0
      · rw [h.2.1 h0]; exact normalize_mem' h.1 h0
    exact ⟨this, key 1 le_rfl this⟩
  | succ t ht ih =>
    have : xt (t + 1) ∈ stdSimplex ℝ ι := by
      by_cases hp : posPart (rt (t + 1)) = 0
      · rw [(h.2.2.2 t ht).2.2.2.2 hp]; exact ih.2
      · rw [(h.2.2.2 t ht).2.2.2.1 hp]; exact normalize_mem' (pp_nonneg' _) hp
    exact ⟨this, key _ (by omega) this⟩

theorem ir_k' {t : ℕ} (ht : 1 ≤ t) : ∃ k : ℝ, posPart (r t) = k • x t := by
  by_cases hp : posPart (rt t) = 0
  · exact ⟨0, by rw [((h.2.2.2 t ht).1 hp).2.1, hp, zero_smul]⟩
  · exact ⟨_, by rw [((h.2.2.2 t ht).2.1 hp).2.2]; exact eq_l1_smul' (ir_r_ne' h ht hp)⟩

theorem ir_pp_next' {t : ℕ} (ht : 1 ≤ t) :
    posPart (rt (t + 1)) = posPart (r t + instRegret (u t - mm t) (x t)) := by
  rw [(h.2.2.2 t ht).2.2.1]
  cases plus
  · simp
  · simp [pp_idem']

theorem ir_mono' {t : ℕ} (ht : 1 ≤ t) : l2 (posPart (rt t)) ≤ l2 (posPart (rt (t + 1))) := by
  obtain ⟨k, hk⟩ := ir_k' h ht
  rw [ir_pp_next' h ht, ← ir_pp_r' h ht]
  exact pp_step' (ir_mem' h ht).2 hk _ rfl

theorem ir_growth' (T : ℕ) : l2 (posPart (rt (T + 1))) ^ 2 ≤
    l2 (rt 1) ^ 2 + ∑ t ∈ Icc 1 T, l2 (instRegret (u t - mm t) (x t)) ^ 2 := by
  induction T with
  | zero => simp [pp_of_nonneg' h.1]
  | succ T ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    obtain ⟨k, hk⟩ := ir_k' h (t := T + 1) (by omega)
    have := pp_step_ub' (ir_mem' h (t := T + 1) (by omega)).2 hk (u (T+1) - mm (T+1)) rfl
    rw [ir_pp_next' h (by omega)]
    rw [ir_pp_r' h (by omega)] at this
    linarith
end run

/-- key geometric estimate. -/
theorem geo' [Nonempty ι] {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hp0 : p ≠ 0) (hpq : l2 p = l2 q) :
    1 / (Fintype.card ι : ℝ) * l2 p * l1 p * l2 (normalize p - normalize q) ^ 2 ≤ l2 (p - q) ^ 2 := by
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hρ : 0 < l2 p := l2_pos' hp0
  have hq0 : q ≠ 0 := by intro h; rw [hpq, h, l2_zero'] at hρ; exact lt_irrefl _ hρ
  have hP := l1_pos' hp0
  have hQ := l1_pos' hq0
  have l2le : ∀ v : ι → ℝ, l2 v ≤ l1 v := by
    intro v
    unfold l2 l1
    rw [Real.sqrt_le_left (Finset.sum_nonneg fun i _ => abs_nonneg _)]
    calc ∑ i, v i ^ 2 = ∑ i, |v i| ^ 2 := by simp
      _ ≤ _ := Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _
  have hP1 := l2le p
  have hQ1 := l2le q
  rw [← hpq] at hQ1
  set P := l1 p with hPdef
  set Q := l1 q with hQdef
  set ρ := l2 p with hρdef
  set n : ℝ := (Fintype.card ι : ℝ) with hndef
  set v := normalize p - normalize q with hv
  have e1 : p = P • v + (P / Q) • q := by
    have h1 := eq_l1_smul' hp0
    rw [← hPdef] at h1
    have h3 : (P / Q) • q = P • normalize q := by
      show _ = P • ((l1 q)⁻¹ • q)
      rw [smul_smul, ← hQdef, div_eq_mul_inv]
    rw [h3, hv, smul_sub, ← h1]; simp
  have hsum : ∑ i, v i = 0 := by
    have h1 := (normalize_mem' hp hp0).2
    have h2 := (normalize_mem' hq hq0).2
    simp [hv, h1, h2]
  clear_value v
  have hq1 : dot q (fun _ => (1:ℝ)) = Q := by
    rw [dot_const', one_mul, hQdef]; exact Finset.sum_congr rfl fun i _ => (abs_of_nonneg (hq i)).symm
  have hv1 : dot v (fun _ => (1:ℝ)) = 0 := by rw [dot_const', hsum, mul_zero]
  have h11 : dot (fun _ : ι => (1:ℝ)) (fun _ => (1:ℝ)) = n := by simp [dot, hndef]
  have hqq : dot q q = ρ ^ 2 := by rw [← l2_sq', ← hpq]
  -- Cauchy–Schwarz for v and q - (Q/n) 1
  have hcs : dot v q ^ 2 ≤ dot v v * (ρ ^ 2 - Q ^ 2 / n) := by
    have h1 := abs_dot_le' v (q - (Q / n) • fun _ => (1:ℝ))
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    have a1 : dot v (q - (Q / n) • fun _ => (1:ℝ)) = dot v q := by
      rw [dot_sub_right', dot_smul_right', hv1]; ring
    have a2 : dot (q - (Q / n) • fun _ => (1:ℝ)) (q - (Q / n) • fun _ => (1:ℝ)) = ρ ^ 2 - Q ^ 2 / n := by
      simp only [dot_sub_right', dot_sub_left', dot_smul_right', dot_smul_left', hqq, h11, hq1,
        dot_comm' (fun _ => (1:ℝ)) q]
      field_simp; ring
    rwa [sq_abs, mul_pow, l2_sq', l2_sq', a1, a2] at h2
  have hcs2 : dot (p - q) q ^ 2 ≤ dot (p - q) (p - q) * ρ ^ 2 := by
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (abs_dot_le' (p - q) q) 2
    rwa [sq_abs, mul_pow, l2_sq', l2_sq', hqq] at h2
  have hexp : dot (p - q) (p - q) * ρ ^ 2 - dot (p - q) q ^ 2 =
      P ^ 2 * (dot v v * ρ ^ 2 - dot v q ^ 2) := by
    have e2 : p - q = P • v + (P / Q - 1) • q := by
      nth_rewrite 1 [e1]; module
    rw [e2]
    simp only [dot_add_left', dot_add_right', dot_smul_left', dot_smul_right', hqq, dot_comm' q v]
    ring
  have hvv : 0 ≤ dot v v := by rw [← l2_sq']; positivity
  have hmain : P ^ 2 * (dot v v * (Q ^ 2 / n)) ≤ dot (p - q) (p - q) * ρ ^ 2 := by
    have : P ^ 2 * (dot v v * (Q ^ 2 / n)) ≤ P ^ 2 * (dot v v * ρ ^ 2 - dot v q ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _); linarith
    nlinarith [sq_nonneg (dot (p - q) q)]
  rw [l2_sq', l2_sq']
  have h5 : 1 / n * ρ * P * dot v v * ρ ^ 2 ≤ P ^ 2 * (dot v v * (Q ^ 2 / n)) := by
    have h6 : ρ * P * ρ ^ 2 ≤ P ^ 2 * Q ^ 2 := by
      calc ρ * P * ρ ^ 2 ≤ P * P * Q ^ 2 := by gcongr
        _ = _ := by ring
    calc 1 / n * ρ * P * dot v v * ρ ^ 2 = (dot v v / n) * (ρ * P * ρ ^ 2) := by ring
      _ ≤ (dot v v / n) * (P ^ 2 * Q ^ 2) := by gcongr
      _ = _ := by ring
  have h7 := h5.trans hmain
  exact le_of_mul_le_mul_right h7 (by positivity)

end RM2
end ScaleInvRM

end

section
open Finset
namespace ScaleInvRM

section SI
variable {ι : Type} [Fintype ι]

theorem instRegret_smul' (c : ℝ) (w x : ι → ℝ) : instRegret (c • w) x = c • instRegret w x := by
  funext i; simp only [instRegret, dot_smul_left', Pi.smul_apply, smul_eq_mul]; ring

theorem si_one' (plus : Bool) {c : ℝ} (hc : 0 < c) {m u rt xt mm r x rt' xt' mm' r' x' : ℕ → ι → ℝ}
    (h : IsIRPRMRun plus m u rt xt mm r x) (h0 : rt 1 = 0)
    (h' : IsIRPRMRun plus (fun t => c • m t) (fun t => c • u t) rt' xt' mm' r' x') (h0' : rt' 1 = 0)
    (hs : xt' 1 = xt 1) : ∀ t : ℕ, 1 ≤ t → x' t = x t := by
  have step : ∀ t, 1 ≤ t → rt' t = c • rt t → xt' t = xt t →
      x' t = x t ∧ rt' (t + 1) = c • rt (t + 1) ∧ xt' (t + 1) = xt (t + 1) := by
    intro t ht e1 e2
    have a := h.2.2.2 t ht
    have a' := h'.2.2.2 t ht
    have hpp : posPart (rt' t) = c • posPart (rt t) := by rw [e1, pp_smul' hc]
    have key : x' t = x t ∧ mm' t = c • mm t ∧ r' t = c • r t := by
      by_cases hp : posPart (rt t) = 0
      · have hp' : posPart (rt' t) = 0 := by rw [hpp, hp, smul_zero]
        obtain ⟨b1, b2, b3⟩ := a.1 hp
        obtain ⟨b1', b2', b3'⟩ := a'.1 hp'
        exact ⟨by rw [b3, b3', e2], by rw [b1, b1', smul_zero], by rw [b2, b2', e1]⟩
      · have hp' : posPart (rt' t) ≠ 0 := by
          rw [hpp]; exact smul_ne_zero hc.ne' hp
        obtain ⟨b1, ⟨γ, b2, b3⟩, b4⟩ := a.2.1 hp
        obtain ⟨b1', ⟨γ', b2', b3'⟩, b4'⟩ := a'.2.1 hp'
        have e3 : rt' t + c • m t - (fun _ => c * γ) = c • (rt t + m t - fun _ => γ) := by
          funext i; simp only [e1, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        have e4 : γ' = c * γ := by
          apply gamma_unique' (rt' t + c • m t)
          · rw [b2', e3, pp_smul' hc, l2_smul', b2, hpp, l2_smul']
          · rw [b2']; exact l2_pos' hp'
        have e5 : r' t = c • r t := by rw [b3', e4, b3]; exact e3
        exact ⟨by rw [b4, b4', e5, pp_smul' hc, normalize_smul' hc], by rw [b1, b1'], e5⟩
    obtain ⟨k1, k2, k3⟩ := key
    have e6 : r' t + instRegret (c • u t - mm' t) (x' t) = c • (r t + instRegret (u t - mm t) (x t)) := by
      rw [k1, k2, k3, ← smul_sub, instRegret_smul', smul_add]
    have k4 : rt' (t + 1) = c • rt (t + 1) := by
      rw [a'.2.2.1, a.2.2.1]
      cases plus
      · simpa using e6
      · simpa [← pp_smul' hc] using congrArg posPart e6
    have hpp2 : posPart (rt' (t + 1)) = c • posPart (rt (t + 1)) := by rw [k4, pp_smul' hc]
    refine ⟨k1, k4, ?_⟩
    by_cases hp : posPart (rt (t + 1)) = 0
    · have hp' : posPart (rt' (t + 1)) = 0 := by rw [hpp2, hp, smul_zero]
      rw [a.2.2.2.2 hp, a'.2.2.2.2 hp', k1]
    · have hp' : posPart (rt' (t + 1)) ≠ 0 := by rw [hpp2]; exact smul_ne_zero hc.ne' hp
      rw [a.2.2.2.1 hp, a'.2.2.2.1 hp', hpp2, normalize_smul' hc]
  have inv : ∀ t, 1 ≤ t → rt' t = c • rt t ∧ xt' t = xt t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact ⟨by rw [h0, h0', smul_zero], hs⟩
    | succ t ht ih => exact (step t ht ih.1 ih.2).2
  exact fun t ht => (step t ht (inv t ht).1 (inv t ht).2).1

/-- with zero prediction and `[r̃]₊ ≠ 0` the strategy is `[r̃]₊/‖[r̃]₊‖₁` and `r = r̃`. -/
theorem ir_zero_pred' {plus : Bool} {m u rt xt mm r x : ℕ → ι → ℝ}
    (h : IsIRPRMRun plus m u rt xt mm r x) {t : ℕ} (ht : 1 ≤ t) (hm : m t = 0)
    (hp : posPart (rt t) ≠ 0) : r t = rt t ∧ x t = normalize (posPart (rt t)) ∧ mm t = 0 := by
  obtain ⟨b1, ⟨γ, b2, b3⟩, b4⟩ := (h.2.2.2 t ht).2.1 hp
  rw [hm] at b1 b2 b3
  have e0 : (rt t + 0 - fun _ => (0:ℝ)) = rt t := by funext i; simp
  have : γ = 0 := by
    apply gamma_unique' (rt t + 0)
    · rw [b2, e0]
    · rw [b2]; exact l2_pos' hp
  rw [this, e0] at b3
  exact ⟨b3, by rw [b4, b3], b1⟩

theorem normalize_apply' {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (i : ι) :
    normalize v i = v i / ∑ j, v j := by
  have : l1 v = ∑ j, v j := Finset.sum_congr rfl fun i _ => abs_of_nonneg (hv i)
  unfold normalize; rw [this]; simp [div_eq_inv_mul]

theorem si_two' [Nonempty ι] (plus : Bool) (hn : 2 ≤ Fintype.card ι) (r₀ : ι → ℝ) (h0 : ∀ i, 0 ≤ r₀ i)
    (hr : r₀ ≠ 0) :
      ∃ c : ℝ, 0 < c ∧ ∃ m u : ℕ → ι → ℝ, ∀ rt xt mm r x rt' xt' mm' r' x' : ℕ → ι → ℝ,
        IsIRPRMRun plus m u rt xt mm r x → rt 1 = r₀ →
        IsIRPRMRun plus (fun t => c • m t) (fun t => c • u t) rt' xt' mm' r' x' → rt' 1 = r₀ →
        ∃ t : ℕ, 1 ≤ t ∧ x' t ≠ x t := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ r₀ Finset.univ_nonempty
  have hi' : ∀ j, r₀ i ≤ r₀ j := fun j => hi j (Finset.mem_univ j)
  set s : ℝ := ∑ j, r₀ j with hs
  have hl1 : l1 r₀ = s := Finset.sum_congr rfl fun i _ => abs_of_nonneg (h0 i)
  have hspos : 0 < s := hl1 ▸ l1_pos' hr
  set p : ℝ := r₀ i / s with hp
  have hp0 : 0 ≤ p := div_nonneg (h0 i) hspos.le
  have hpi : r₀ i = s * p := by rw [hp]; field_simp
  set n : ℝ := (Fintype.card ι : ℝ) with hnn
  have hn2 : (2:ℝ) ≤ n := by rw [hnn]; exact_mod_cast hn
  -- the computation of the second strategy
  have main : ∀ (lam : ℝ), 0 < lam → lam ≤ s → ∀ (m u rt xt mm r x : ℕ → ι → ℝ),
      IsIRPRMRun plus m u rt xt mm r x → rt 1 = r₀ → (∀ t, m t = 0) → (u 1 = lam • Pi.single i (1:ℝ)) →
      0 < s + lam * (1 - n * p) ∧ x 2 i = (s * p + lam * (1 - p)) / (s + lam * (1 - n * p)) := by
    intro lam hl hls m u rt xt mm r x h h1 hm hu
    have hpp1 : posPart (rt 1) = r₀ := by rw [h1]; exact pp_of_nonneg' h0
    obtain ⟨a1, a2, a3⟩ := ir_zero_pred' h le_rfl (hm 1) (by rw [hpp1]; exact hr)
    rw [hpp1] at a2
    have hxi : x 1 i = p := by rw [a2, normalize_apply' h0]
    have hdot : dot (u 1) (x 1) = lam * p := by
      rw [hu, dot_smul_left']; congr 1
      simp [dot, Pi.single_apply, hxi]
    have hv : r 1 + instRegret (u 1 - mm 1) (x 1) =
        fun j => r₀ j + lam * (if j = i then 1 else 0) - lam * p := by
      rw [a1, a3, sub_zero, h1]; funext j
      simp only [Pi.add_apply, instRegret, hdot]; rw [hu]
      simp [Pi.single_apply]; ring
    have hvn : ∀ j, 0 ≤ (fun j => r₀ j + lam * (if j = i then 1 else 0) - lam * p) j := by
      intro j
      have h3 : lam * p ≤ r₀ j := by
        calc lam * p ≤ s * p := by gcongr
          _ = r₀ i := hpi.symm
          _ ≤ r₀ j := hi' j
      have h4 : 0 ≤ lam * (if j = i then (1:ℝ) else 0) := by split_ifs <;> simp [hl.le]
      simp only; linarith
    have hrt2 : posPart (rt 2) = fun j => r₀ j + lam * (if j = i then 1 else 0) - lam * p := by
      have := ir_pp_next' h le_rfl
      rw [show (1 + 1 : ℕ) = 2 from rfl] at this
      rw [this, hv]; exact pp_of_nonneg' hvn
    have hsum : ∑ j, (r₀ j + lam * (if j = i then (1:ℝ) else 0) - lam * p) = s + lam * (1 - n * p) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← hs, ← Finset.mul_sum]
      simp [← hnn]; ring
    have hne : posPart (rt 2) ≠ 0 := by
      intro hz
      have h5 := ir_mono' h le_rfl
      rw [show (1 + 1 : ℕ) = 2 from rfl, hz, l2_zero', hpp1] at h5
      exact absurd (l2_pos' hr) (not_lt.2 h5)
    have hpos : 0 < s + lam * (1 - n * p) := by
      rw [← hsum]
      have := l1_pos' hne
      rw [l1_pp', hrt2] at this; exact this
    refine ⟨hpos, ?_⟩
    obtain ⟨b1, b2, b3⟩ := ir_zero_pred' h (t := 2) (by norm_num) (hm 2) hne
    rw [b2, normalize_apply' (pp_nonneg' _), hrt2, hsum]
    simp only [if_true]
    rw [hpi]; ring
  refine ⟨2, two_pos, fun _ => 0, fun _ => (s / 2) • Pi.single i (1:ℝ), ?_⟩
  intro rt xt mm r x rt' xt' mm' r' x' h h1 h' h1'
  refine ⟨2, by norm_num, fun heq => ?_⟩
  obtain ⟨q1, q2⟩ := main (s / 2) (by positivity) (by linarith) _ _ _ _ _ _ _ h h1 (fun _ => rfl) rfl
  obtain ⟨q1', q2'⟩ := main s hspos le_rfl _ _ _ _ _ _ _ h' h1' (fun _ => smul_zero _)
    (by simp only [smul_smul]; congr 1; ring)
  rw [heq, q2, div_eq_div_iff q1.ne' q1'.ne'] at q2'
  have h6 : s ^ 2 * ((1 - p) - p * (1 - n * p)) = 0 := by nlinarith
  have h7 : (1 - p) - p * (1 - n * p) = 0 := by
    rcases mul_eq_zero.1 h6 with h | h
    · exact absurd h (by positivity)
    · exact h
  nlinarith [sq_nonneg (p - 1/2), mul_nonneg (sub_nonneg.2 hn2) (sq_nonneg p)]

end SI
end ScaleInvRM

end

open ScaleInvRM


theorem solution {ι : Type} [Fintype ι] [Nonempty ι] (plus : Bool) :
    (∀ c : ℝ, 0 < c → ∀ m u rt xt mm r x rt' xt' mm' r' x' : ℕ → ι → ℝ,
      IsIRPRMRun plus m u rt xt mm r x → rt 1 = 0 →
      IsIRPRMRun plus (fun t => c • m t) (fun t => c • u t) rt' xt' mm' r' x' → rt' 1 = 0 →
      xt' 1 = xt 1 → ∀ t : ℕ, 1 ≤ t → x' t = x t) ∧
    (2 ≤ Fintype.card ι → ∀ r₀ : ι → ℝ, (∀ i, 0 ≤ r₀ i) → r₀ ≠ 0 →
      ∃ c : ℝ, 0 < c ∧ ∃ m u : ℕ → ι → ℝ, ∀ rt xt mm r x rt' xt' mm' r' x' : ℕ → ι → ℝ,
        IsIRPRMRun plus m u rt xt mm r x → rt 1 = r₀ →
        IsIRPRMRun plus (fun t => c • m t) (fun t => c • u t) rt' xt' mm' r' x' → rt' 1 = r₀ →
        ∃ t : ℕ, 1 ≤ t ∧ x' t ≠ x t) := by
  refine ⟨fun c hc m u rt xt mm r x rt' xt' mm' r' x' h h0 h' h0' hs t ht =>
    si_one' plus hc h h0 h' h0' hs t ht, fun hn r₀ h0 hr => si_two' plus hn r₀ h0 hr⟩
