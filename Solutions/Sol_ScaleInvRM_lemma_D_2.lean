import Mathlib
import Definitions.Def_ScaleInvRM_RegretMatching
import Definitions.Def_ScaleInvRM_VIP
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

section RVU
variable {ι : Type} [Fintype ι]

theorem simplex_l2_le' {z : ι → ℝ} (hz : z ∈ stdSimplex ℝ ι) : l2 z ≤ 1 := by
  unfold l2
  rw [← Real.sqrt_one]
  apply Real.sqrt_le_sqrt
  rw [← hz.2]
  refine Finset.sum_le_sum fun i hi => ?_
  have h1 : z i ≤ 1 := hz.2 ▸ Finset.single_le_sum (fun i _ => hz.1 i) hi
  have h0 := hz.1 i
  nlinarith

theorem ir_step' [Nonempty ι] {plus : Bool} {m u rt xt mm r x : ℕ → ι → ℝ}
    (h : IsIRPRMRun plus m u rt xt mm r x) {t : ℕ} (ht : 1 ≤ t) {z : ι → ℝ} (hz : z ∈ stdSimplex ℝ ι) :
    dot (z - x t) (u t) ≤ dot z (rt (t + 1)) - dot z (rt t) -
      1 / (2 * (Fintype.card ι : ℝ)) * (l2 (posPart (rt t)) * l2 (x t - xt t) ^ 2) := by
  have hx := (ir_mem' h ht).2
  have h1 : dot z (r t + instRegret (u t - mm t) (x t)) ≤ dot z (rt (t + 1)) := by
    rw [(h.2.2.2 t ht).2.2.1]
    apply dot_mono_right' hz.1
    intro i
    cases plus
    · simp
    · exact pp_le' _ i
  rw [dot_add_right', dot_instRegret' hx _ _ hz.2] at h1
  by_cases hp : posPart (rt t) = 0
  · obtain ⟨e1, e2, e3⟩ := (h.2.2.2 t ht).1 hp
    rw [e1, e2, sub_zero, dot_comm' (u t)] at h1
    rw [hp, l2_zero', zero_mul, mul_zero]
    linarith
  · obtain ⟨e1, ⟨γ, hγ, e2⟩, e3⟩ := (h.2.2.2 t ht).2.1 hp
    have hr0 := ir_r_ne' h ht hp
    have hP := l1_pos' hr0
    have hg := geo' (pp_nonneg' (r t)) (pp_nonneg' (rt t)) hr0 (ir_pp_r' h ht)
    rw [← e3, ← ir_xt' h ht hp, ir_pp_r' h ht] at hg
    set P := l1 (posPart (r t))
    have e4 : posPart (r t) = P • x t := by rw [e3]; exact eq_l1_smul' hr0
    have e5 : l2 (posPart (r t) - posPart (rt t)) ^ 2 ≤ 2 * (P * dot (x t) (r t - rt t)) := by
      rw [← dot_smul_left', ← e4, dot_sub_right', pp_dot_self', l2_sq', dot_sub_left', dot_sub_right',
        dot_sub_right', ← l2_sq', ← l2_sq', ir_pp_r' h ht, dot_comm' (posPart (rt t))]
      have := dot_mono_right' (pp_nonneg' (r t)) (pp_le' (rt t))
      linarith
    have e6 : 1 / (2 * (Fintype.card ι : ℝ)) * (l2 (posPart (rt t)) * l2 (x t - xt t) ^ 2) ≤
        dot (x t) (r t - rt t) := by
      have h8 := hg.trans e5
      have h9 : P * (1 / (2 * (Fintype.card ι : ℝ)) * (l2 (posPart (rt t)) * l2 (x t - xt t) ^ 2)) ≤
          P * dot (x t) (r t - rt t) := by
        have : P * (1 / (2 * (Fintype.card ι : ℝ)) * (l2 (posPart (rt t)) * l2 (x t - xt t) ^ 2)) =
          (1 / (Fintype.card ι : ℝ) * l2 (posPart (rt t)) * P * l2 (x t - xt t) ^ 2) / 2 := by
          field_simp
        rw [this]; linarith
      exact le_of_mul_le_mul_left h9 hP
    have e7 : dot (x t) (r t - rt t) = dot (x t) (m t) - γ := by
      rw [e2, dot_sub_right', dot_sub_right', dot_add_right', dot_const', hx.2]; ring
    have e8 : dot z (r t) = dot z (rt t) + dot z (m t) - γ := by
      rw [e2, dot_sub_right', dot_add_right', dot_const', hz.2]; ring
    rw [e8, e1] at h1
    simp only [dot_sub_left', dot_sub_right'] at h1 ⊢
    rw [dot_comm' (u t) z, dot_comm' (m t) z, dot_comm' (u t) (x t), dot_comm' (m t) (x t)] at h1
    linarith

theorem thm32' [Nonempty ι] (plus : Bool)
    (m u rt xt mm r x : ℕ → ι → ℝ) (h : IsIRPRMRun plus m u rt xt mm r x) (T : ℕ) :
    regret (stdSimplex ℝ ι) x u T ≤
      Real.sqrt (l2 (rt 1) ^ 2 + ∑ t ∈ Finset.Icc 1 T, l2 (instRegret (u t - mm t) (x t)) ^ 2) -
        (1 / (2 * (Fintype.card ι : ℝ))) *
          ∑ t ∈ Finset.Icc 1 T, l2 (posPart (rt t)) * l2 (x t - xt t) ^ 2 := by
  refine regret_le' ⟨_, (ir_mem' h le_rfl).1⟩ _ _ _ fun z hz => ?_
  have key : ∑ t ∈ Icc 1 T, dot (z - x t) (u t) ≤ dot z (rt (T + 1)) - dot z (rt 1) -
      (1 / (2 * (Fintype.card ι : ℝ))) *
          ∑ t ∈ Finset.Icc 1 T, l2 (posPart (rt t)) * l2 (x t - xt t) ^ 2 := by
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
      have := ir_step' h (t := T + 1) (by omega) hz
      rw [mul_add]; linarith
  have h1 : dot z (rt (T + 1)) ≤
      Real.sqrt (l2 (rt 1) ^ 2 + ∑ t ∈ Finset.Icc 1 T, l2 (instRegret (u t - mm t) (x t)) ^ 2) := by
    calc dot z (rt (T + 1)) ≤ dot z (posPart (rt (T + 1))) := dot_mono_right' hz.1 (pp_le' _)
      _ ≤ l2 z * l2 (posPart (rt (T + 1))) := dot_le' _ _
      _ ≤ 1 * l2 (posPart (rt (T + 1))) := by
        have := simplex_l2_le' hz; have := l2_nonneg' (posPart (rt (T + 1))); gcongr
      _ = l2 (posPart (rt (T + 1))) := one_mul _
      _ ≤ _ := Real.le_sqrt_of_sq_le (ir_growth' h T)
  have h2 : 0 ≤ dot z (rt 1) := Finset.sum_nonneg fun i _ => mul_nonneg (hz.1 i) (h.1 i)
  linarith

end RVU
end ScaleInvRM

end

section
open Finset
namespace ScaleInvRM

section D2
variable {ι : Type} [Fintype ι]

theorem card_sqrt_pos' [Nonempty ι] : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos

/-- `‖g‖ ≤ K ‖w‖` -/
theorem instRegret_le' {x : ι → ℝ} (hx : x ∈ stdSimplex ℝ ι) (w : ι → ℝ) :
    l2 (instRegret w x) ≤ (1 + l2 (fun _ : ι => (1:ℝ))) * l2 w := by
  have e : instRegret w x = w - (dot w x) • fun _ => (1:ℝ) := by
    funext i; simp [instRegret]
  rw [e]
  refine (l2_sub_le' _ _).trans ?_
  rw [l2_smul']
  have h1 : |dot w x| ≤ l2 w := by
    refine (abs_dot_le' _ _).trans ?_
    have := simplex_l2_le' hx; have := l2_nonneg' w
    nlinarith
  have := l2_nonneg' (fun _ : ι => (1:ℝ))
  nlinarith

theorem l2_simplex_lb' [Nonempty ι] {z : ι → ℝ} (hz : z ∈ stdSimplex ℝ ι) :
    1 ≤ l2 (fun _ : ι => (1:ℝ)) * l2 z := by
  have h := dot_le' (fun _ : ι => (1:ℝ)) z
  have : dot (fun _ : ι => (1:ℝ)) z = 1 := by rw [dot_comm', dot_const', hz.2, one_mul]
  linarith

/-- if two nonneg. vectors have equal `ℓ₂` norm, their distance is controlled by that of the normalized ones -/
theorem unnormalize' [Nonempty ι] {p q x y : ι → ℝ} {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hx : x ∈ stdSimplex ℝ ι)
    (hy : y ∈ stdSimplex ℝ ι) (hp : p = P • x) (hq : q = Q • y) (hpq : l2 p = l2 q) :
    l2 (p - q) ≤ 2 * l2 (fun _ : ι => (1:ℝ)) * l2 p * l2 (x - y) := by
  have a1 : l2 p = P * l2 x := by rw [hp, l2_smul', abs_of_nonneg hP]
  have a2 : l2 p = Q * l2 y := by rw [hpq, hq, l2_smul', abs_of_nonneg hQ]
  have b2 := l2_simplex_lb' hy
  have hy0 := l2_nonneg' y
  have hy1 : 0 < l2 y := by
    rcases hy0.eq_or_lt with h | h
    · rw [← h] at b2; norm_num at b2
    · exact h
  have hN := l2_nonneg' (fun _ : ι => (1:ℝ))
  have b1 := l2_simplex_lb' hx
  -- p - q = P (x - y) + (P - Q) y
  have e : p - q = P • (x - y) + (P - Q) • y := by rw [hp, hq]; module
  have c1 : |P - Q| * l2 y ≤ P * l2 (x - y) := by
    have : (P - Q) * l2 y = P * (l2 y - l2 x) := by nlinarith
    have h1 : |P - Q| * l2 y = |(P - Q) * l2 y| := by rw [abs_mul, abs_of_pos hy1]
    rw [h1, this, abs_mul, abs_of_nonneg hP]
    apply mul_le_mul_of_nonneg_left _ hP
    rw [abs_le]
    constructor
    · have := l2_tri' x y 0; simp only [sub_zero] at this; linarith
    · have := l2_tri' y x 0; simp only [sub_zero] at this; rw [l2_sub_comm' y x] at this; linarith
  have c2 : P ≤ l2 (fun _ : ι => (1:ℝ)) * l2 p := by rw [a1]; nlinarith
  rw [e]
  refine (l2_add_le' _ _).trans ?_
  rw [l2_smul', l2_smul', abs_of_nonneg hP]
  have hd := l2_nonneg' (x - y)
  nlinarith [mul_le_mul_of_nonneg_right c2 hd]

/-- predictions step estimate -/
theorem pred_step' [Nonempty ι] {plus : Bool} {m u rt xt mm r x : ℕ → ι → ℝ}
    (h : IsIRPRMRun plus m u rt xt mm r x) {t : ℕ} (ht : 1 ≤ t) (hnn : ∀ i, 0 ≤ rt t i)
    (hp : posPart (rt t) ≠ 0) {B ρ : ℝ} (hB : l2 (m t) ≤ B) (hρ : 0 < ρ) (hρt : ρ ≤ l2 (posPart (rt t)))
    {z : ι → ℝ} (hz : z ∈ stdSimplex ℝ ι) :
    dot (mm t) (z - xt t) ≤ (2 * B / ρ * l2 (fun _ : ι => (1:ℝ)) + 4 * l2 (fun _ : ι => (1:ℝ))) *
      l2 (posPart (rt t)) * l2 (x t - xt t) := by
  obtain ⟨b1, ⟨γ, b2, b3⟩, b4⟩ := (h.2.2.2 t ht).2.1 hp
  have hxt := (ir_mem' h ht).1
  have hx := (ir_mem' h ht).2
  have hrt : posPart (rt t) = rt t := pp_of_nonneg' hnn
  have hN := l2_nonneg' (fun _ : ι => (1:ℝ))
  set N := l2 (fun _ : ι => (1:ℝ))
  set R := l2 (posPart (rt t)) with hR
  have hR0 : 0 < R := l2_pos' hp
  have hB0 : 0 ≤ B := (l2_nonneg' _).trans hB
  have hmi : ∀ i, |m t i| ≤ B := fun i => (abs_le_l2' _ i).trans hB
  have hγ : γ ≤ B := by
    by_contra hcon
    push Not at hcon
    have h1 : l2 (posPart (rt t - fun _ => (γ - B))) < l2 (posPart (rt t - fun _ => (0:ℝ))) := by
      apply gamma_anti' _ (by linarith)
      by_contra h2
      push Not at h2
      exact hp ((pp_zero_iff' _).2 h2)
    have h2 : l2 (posPart (rt t + m t - fun _ => γ)) ≤ l2 (posPart (rt t - fun _ => (γ - B))) := by
      apply l2_mono'; intro i
      rw [abs_of_nonneg (pp_nonneg' _ i), abs_of_nonneg (pp_nonneg' _ i)]
      apply max_le_max _ le_rfl
      have := (abs_le.1 (hmi i)).2
      simp only [Pi.sub_apply, Pi.add_apply]; linarith
    have h3 : rt t - (fun _ => (0:ℝ)) = rt t := by funext i; simp
    rw [h3] at h1; linarith
  -- negative part of r
  set n : ι → ℝ := posPart (r t) - r t with hn
  have hn0 : ∀ i, 0 ≤ n i := fun i => by simp only [hn, Pi.sub_apply]; linarith [pp_le' (r t) i]
  have hnB : ∀ i, n i ≤ 2 * B := by
    intro i
    have h1 : r t i = rt t i + m t i - γ := by rw [b3]; simp
    have h2 := (abs_le.1 (hmi i)).1
    have h3 := hnn i
    simp only [hn, Pi.sub_apply, posPart]
    rcases le_total (r t i) 0 with h4 | h4
    · rw [max_eq_right h4]; linarith
    · rw [max_eq_left h4]; linarith
  have hnl : l2 n ≤ 2 * B * N := by
    have : l2 n ≤ l2 ((2 * B) • fun _ : ι => (1:ℝ)) := by
      apply l2_mono'; intro i
      rw [abs_of_nonneg (hn0 i)]; simp only [Pi.smul_apply, smul_eq_mul, mul_one]
      exact (hnB i).trans (le_abs_self _)
    rwa [l2_smul', abs_of_nonneg (by positivity)] at this
  have hnx : dot n (x t) = 0 := by
    obtain ⟨k, hk⟩ := ir_k' h ht
    have hr0 := ir_r_ne' h ht hp
    rw [b4]
    unfold normalize
    rw [dot_smul_right', hn, dot_sub_left', dot_comm' (r t), pp_dot_self', l2_sq', sub_self, mul_zero]
  -- decomposition of m
  have e1 : m t = (posPart (r t) - rt t) - n + γ • fun _ => (1:ℝ) := by
    funext i
    have h1 := congrFun b3 i
    simp only [hn, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one] at h1 ⊢
    linarith
  have hz1 : dot (fun _ : ι => (1:ℝ)) (z - xt t) = 0 := by
    rw [dot_sub_right', dot_comm', dot_const', dot_comm' _ (xt t), dot_const', hz.2, hxt.2]; ring
  have k1 : dot (posPart (r t) - rt t) (z - xt t) ≤ 4 * N * R * l2 (x t - xt t) := by
    have hr0 := ir_r_ne' h ht hp
    have h1 := unnormalize' (p := posPart (r t)) (q := posPart (rt t)) (x := x t) (y := xt t)
      (l1_pos' hr0).le (l1_pos' hp).le hx hxt (by rw [b4]; exact eq_l1_smul' hr0)
      (by rw [ir_xt' h ht hp]; exact eq_l1_smul' hp) (ir_pp_r' h ht)
    rw [ir_pp_r' h ht, ← hR] at h1
    rw [hrt] at h1
    have h2 : l2 (z - xt t) ≤ 2 := (l2_sub_le' _ _).trans
      (by linarith [simplex_l2_le' hz, simplex_l2_le' hxt])
    calc _ ≤ _ := dot_le' _ _
      _ ≤ (2 * N * R * l2 (x t - xt t)) * 2 := by
        apply mul_le_mul h1 h2 (l2_nonneg' _)
        have := l2_nonneg' (x t - xt t); positivity
      _ = _ := by ring
  have k2 : -dot n (z - xt t) ≤ 2 * B / ρ * N * R * l2 (x t - xt t) := by
    have h1 : 0 ≤ dot n z := Finset.sum_nonneg fun i _ => mul_nonneg (hn0 i) (hz.1 i)
    have h2 : -dot n (z - xt t) ≤ -dot n (x t - xt t) := by
      simp only [dot_sub_right', hnx]; linarith
    have h3 : -dot n (x t - xt t) ≤ l2 n * l2 (x t - xt t) := by
      rw [← dot_neg_right']; refine (dot_le' _ _).trans ?_; rw [l2_neg']
    have h4 : 1 ≤ R / ρ := (one_le_div hρ).2 hρt
    have h5 := l2_nonneg' (x t - xt t)
    calc _ ≤ 2 * B * N * l2 (x t - xt t) := h2.trans (h3.trans (by gcongr))
      _ ≤ 2 * B * N * l2 (x t - xt t) * (R / ρ) := le_mul_of_one_le_right (by positivity) h4
      _ = _ := by ring
  rw [b1, e1, dot_add_left', dot_sub_left', dot_smul_left', hz1]
  linarith

theorem lemD2' [Nonempty ι] {m u rt xt mm r x : ℕ → ι → ℝ}
    (h : IsIRPRMRun true m u rt xt mm r x) (h0 : rt 1 = 0)
    (hm : ∃ B : ℝ, ∀ t : ℕ, 1 ≤ t → l2 (m t) ≤ B) :
    OneStepImprovement (stdSimplex ℝ ι) xt mm x u := by
  obtain ⟨B, hB⟩ := hm
  have hB0 : 0 ≤ B := (l2_nonneg' _).trans (hB 1 le_rfl)
  have hnn : ∀ t, 1 ≤ t → ∀ i, 0 ≤ rt t i := by
    intro t ht
    rcases ht.eq_or_lt with rfl | ht
    · exact h.1
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      rw [(h.2.2.2 s (by omega)).2.2.1]; simp only [if_true]; exact pp_nonneg' _
  have hNe : (stdSimplex ℝ ι).Nonempty := ⟨_, (ir_mem' h le_rfl).1⟩
  have hmono : ∀ s t, 1 ≤ s → s ≤ t → l2 (posPart (rt s)) ≤ l2 (posPart (rt t)) := by
    intro s t hs hst
    induction t, hst using Nat.le_induction with
    | base => exact le_rfl
    | succ t hst ih => exact ih.trans (ir_mono' h (by omega))
  -- lower bound on nonzero norms
  have hρ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ t, 1 ≤ t → posPart (rt t) ≠ 0 → ρ ≤ l2 (posPart (rt t)) := by
    classical
    by_cases hex : ∃ t, 1 ≤ t ∧ posPart (rt t) ≠ 0
    · refine ⟨_, l2_pos' (Nat.find_spec hex).2, fun t ht hp => ?_⟩
      exact hmono _ _ (Nat.find_spec hex).1 (Nat.find_min' hex ⟨ht, hp⟩)
    · push Not at hex
      exact ⟨1, one_pos, fun t ht hp => absurd (hex t ht) hp⟩
  obtain ⟨ρ, hρ0, hρ⟩ := hρ
  set N := l2 (fun _ : ι => (1:ℝ)) with hN
  have hN0 : 0 ≤ N := l2_nonneg' _
  set K : ℝ := (2 * B / ρ * N + 4 * N) * (1 + N) + 1 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨1 / K, by positivity, fun T t ht htT => ?_⟩
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hK0]
  have hd := l2_nonneg' (x t - xt t)
  have hs := Real.sqrt_nonneg (∑ τ ∈ Icc 1 T, l2 (u τ - mm τ) ^ 2)
  refine sup_le' (f := fun x' => dot (mm t) (x' - xt t)) hNe fun z hz => ?_
  by_cases hp : posPart (rt t) = 0
  · rw [((h.2.2.2 t ht).1 hp).1, dot_zero_left']; positivity
  · have h1 := pred_step' h ht (hnn t ht) hp (hB t ht) hρ0 (hρ t ht hp) hz
    rw [← hN] at h1
    have h2 : l2 (posPart (rt t)) ≤ (1 + N) * √(∑ τ ∈ Icc 1 T, l2 (u τ - mm τ) ^ 2) := by
      apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum]
      calc l2 (posPart (rt t)) ^ 2 ≤ l2 (posPart (rt (T + 1))) ^ 2 := by
            have := l2_nonneg' (posPart (rt t)); have := hmono t (T + 1) ht (by omega); gcongr
        _ ≤ l2 (rt 1) ^ 2 + ∑ t ∈ Icc 1 T, l2 (instRegret (u t - mm t) (x t)) ^ 2 := ir_growth' h T
        _ = ∑ t ∈ Icc 1 T, l2 (instRegret (u t - mm t) (x t)) ^ 2 := by rw [h0, l2_zero']; ring
        _ ≤ _ := by
          refine Finset.sum_le_sum fun τ hτ => ?_
          rw [← mul_pow]
          have := instRegret_le' (ir_mem' h (Finset.mem_Icc.1 hτ).1).2 (u τ - mm τ)
          have := l2_nonneg' (instRegret (u τ - mm τ) (x τ))
          gcongr
    refine h1.trans ?_
    set S := √(∑ τ ∈ Icc 1 T, l2 (u τ - mm τ) ^ 2)
    calc _ ≤ (2 * B / ρ * N + 4 * N) * ((1 + N) * S) * l2 (x t - xt t) := by gcongr
      _ = l2 (x t - xt t) * S * (K - 1) := by rw [hK]; ring
      _ ≤ l2 (x t - xt t) * S * K := by apply mul_le_mul_of_nonneg_left _ (by positivity); linarith

end D2
end ScaleInvRM

end

open ScaleInvRM


theorem solution {ι : Type} [Fintype ι] [Nonempty ι] (m u rt xt mm r x : ℕ → ι → ℝ)
    (h : IsIRPRMRun true m u rt xt mm r x) (h0 : rt 1 = 0)
    (hm : ∃ B : ℝ, ∀ t : ℕ, 1 ≤ t → l2 (m t) ≤ B) :
    OneStepImprovement (stdSimplex ℝ ι) xt mm x u := by
  exact lemD2' h h0 hm
