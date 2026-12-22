import Mathlib
import Definitions.Def_ScaleInvRM_CFR
import Definitions.Def_ScaleInvRM_Basic
import Definitions.Def_ScaleInvRM_RegretMatching
import Definitions.Def_ScaleInvRM_VIP
import Definitions.Def_ScaleInvRM_AdOGD
import Definitions.Def_ScaleInvRM_EFG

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
open Finset DilatableEntropy
open ScaleInvRM

section EFG
variable (P : SeqDecisionProblem)

theorem reach_eq' (b : Behavioral P) (j : P.J) : reach P b j = seqForm P b (P.parent j) := by
  unfold reach
  rw [WellFounded.fix_eq]
  split
  · rename_i h; rw [h]; rfl
  · rename_i j' a h
    calc _ = seqForm P b (some ⟨j', a⟩) := rfl
      _ = _ := by rw [h]

theorem cfUtil_eq' (g : Seq P → ℝ) (b : Behavioral P) (j : P.J) (a : P.A j) :
    cfUtil P g b j a = g (some ⟨j, a⟩) +
      ∑ k ∈ Finset.univ.filter (fun k : P.J => P.parent k = some ⟨j, a⟩), dot (cfUtil P g b k) (b k) := by
  conv_lhs => unfold cfUtil
  rw [WellFounded.fix_eq]
  congr 1
  exact Finset.sum_attach (Finset.univ.filter (fun k : P.J => P.parent k = some ⟨j, a⟩))
    (fun k => dot (cfUtil P g b k) (b k))

theorem flow' (g : Seq P → ℝ) (b : Behavioral P) (q : Seq P → ℝ) :
    ∑ j : P.J, (∑ a, q (some ⟨j, a⟩) * cfUtil P g b j a - q (P.parent j) * dot (cfUtil P g b j) (b j)) =
      dot g q - q none * (g none + ∑ k ∈ Finset.univ.filter (fun k : P.J => P.parent k = none),
        dot (cfUtil P g b k) (b k)) := by
  set W : Seq P → ℝ := fun σ => ∑ k ∈ Finset.univ.filter (fun k : P.J => P.parent k = σ),
        dot (cfUtil P g b k) (b k) with hW
  have h1 : ∑ j : P.J, q (P.parent j) * dot (cfUtil P g b j) (b j) = ∑ σ : Seq P, q σ * W σ := by
    rw [← Finset.sum_fiberwise (s := (Finset.univ : Finset P.J)) (g := P.parent)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hW, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [(Finset.mem_filter.1 hk).2]
  have h2 : ∑ j : P.J, ∑ a, q (some ⟨j, a⟩) * cfUtil P g b j a =
      ∑ s : (Σ j, P.A j), q (some s) * (g (some s) + W (some s)) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
    rw [cfUtil_eq']
  rw [Finset.sum_sub_distrib, h1, h2, Fintype.sum_option]
  unfold dot
  rw [Fintype.sum_option]
  simp only [mul_add, Finset.sum_add_distrib]
  have h3 : ∑ s : (Σ j, P.A j), g (some s) * q (some s) = ∑ s : (Σ j, P.A j), q (some s) * g (some s) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h3]
  simp only [hW, dot]
  ring

theorem flow_self' (g : Seq P → ℝ) (b : Behavioral P) :
    ∑ j : P.J, (∑ a, seqForm P b (some ⟨j, a⟩) * cfUtil P g b j a -
      seqForm P b (P.parent j) * dot (cfUtil P g b j) (b j)) = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← reach_eq', sub_eq_zero]
  unfold dot; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  show reach P b j * b j a * _ = _
  ring

theorem localize' {q : Seq P → ℝ} (hq : q ∈ seqFormPolytope P) :
    ∃ y : Behavioral P, IsBehavioral P y ∧ ∀ (g : Seq P → ℝ) (b : Behavioral P),
      dot g (q - seqForm P b) = ∑ j : P.J, q (P.parent j) * dot (cfUtil P g b j) (y j - b j) := by
  classical
  obtain ⟨h0, h1, h2⟩ := hq
  have hy : ∀ j : P.J, ∃ y : P.A j → ℝ, y ∈ stdSimplex ℝ (P.A j) ∧
      ∀ a, q (some ⟨j, a⟩) = q (P.parent j) * y a := by
    intro j
    rcases (h0 (P.parent j)).eq_or_lt with h | h
    · obtain ⟨a0⟩ := P.instNonemptyA j
      refine ⟨Pi.single a0 1, single_mem_stdSimplex ℝ a0, fun a => ?_⟩
      have h3 := h2 j
      rw [← h] at h3
      rw [← h, zero_mul]
      exact (Finset.sum_eq_zero_iff_of_nonneg fun a _ => h0 _).1 h3 a (Finset.mem_univ a)
    · refine ⟨fun a => q (some ⟨j, a⟩) / q (P.parent j), ⟨fun a => div_nonneg (h0 _) h.le, ?_⟩, fun a => ?_⟩
      · rw [← Finset.sum_div, h2 j, div_self h.ne']
      · field_simp
  choose y hy1 hy2 using hy
  refine ⟨y, hy1, fun g b => ?_⟩
  have e1 := flow' P g b q
  have e2 := flow' P g b (seqForm P b)
  rw [flow_self'] at e2
  have e3 : seqForm P b none = 1 := rfl
  rw [e3] at e2
  rw [h1] at e1
  rw [dot_sub_right']
  have e4 : ∑ j : P.J, q (P.parent j) * dot (cfUtil P g b j) (y j - b j) =
      ∑ j : P.J, (∑ a, q (some ⟨j, a⟩) * cfUtil P g b j a -
        q (P.parent j) * dot (cfUtil P g b j) (b j)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dot_sub_right', mul_sub]; congr 1
    unfold dot; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hy2]; ring
  rw [e4, e1]; linarith

theorem prop61' (x : ℕ → Behavioral P)
    (g : ℕ → Seq P → ℝ) (T : ℕ) {qs : Seq P → ℝ} (hqs : qs ∈ seqFormPolytope P) :
    ∑ t ∈ Finset.Icc 1 T, dot (g t) (qs - seqForm P (x t)) ≤
      ∑ j : P.J, qs (P.parent j) * cfRegret P (fun t => cfUtil P (g t) (x t)) x j T := by
  obtain ⟨y, hy, hy2⟩ := localize' P hqs
  simp only [hy2]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hqs.1 _)
  unfold cfRegret
  refine le_trans (le_of_eq ?_) (le_regret' (isCompact_stdSimplex ℝ (P.A j)) _ _ T (hy j))
  exact Finset.sum_congr rfl fun t _ => dot_comm' _ _

theorem poly_le_one' {q : Seq P → ℝ} (hq : q ∈ seqFormPolytope P) : ∀ σ, q σ ≤ 1 := by
  obtain ⟨h0, h1, h2⟩ := hq
  have hj : ∀ j : P.J, q (P.parent j) ≤ 1 := by
    intro j
    induction j using (parent_wf P).induction with
    | _ j ih =>
      cases h : P.parent j with
      | none => rw [h1]
      | some s =>
        obtain ⟨j', a⟩ := s
        refine le_trans ?_ (ih j' ⟨a, h⟩)
        rw [← h2 j']
        exact Finset.single_le_sum (f := fun a => q (some ⟨j', a⟩)) (fun _ _ => h0 _) (Finset.mem_univ a)
  intro σ
  cases σ with
  | none => rw [h1]
  | some s =>
    obtain ⟨j, a⟩ := s
    refine le_trans ?_ (hj j)
    rw [← h2 j]
    exact Finset.single_le_sum (f := fun a => q (some ⟨j, a⟩)) (fun _ _ => h0 _) (Finset.mem_univ a)

theorem poly_compact' : IsCompact (seqFormPolytope P) := by
  refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ : Seq P => isCompact_Icc (a := (0:ℝ)) (b := 1)) ?_ ?_
  · have : seqFormPolytope P = (⋂ σ, {x : Seq P → ℝ | 0 ≤ x σ}) ∩ ({x | x none = 1} ∩
        ⋂ j : P.J, {x | ∑ a : P.A j, x (some ⟨j, a⟩) = x (P.parent j)}) := by
      ext x; simp [seqFormPolytope]
    rw [this]
    refine IsClosed.inter (isClosed_iInter fun σ => isClosed_le continuous_const (continuous_apply σ))
      (IsClosed.inter (isClosed_eq (continuous_apply _) continuous_const) (isClosed_iInter fun j =>
        isClosed_eq (by fun_prop) (continuous_apply _)))
  · intro q hq σ _
    exact ⟨hq.1 σ, poly_le_one' P hq σ⟩

theorem seqForm_mem' {b : Behavioral P} (hb : IsBehavioral P b) : seqForm P b ∈ seqFormPolytope P := by
  have hj : ∀ j : P.J, 0 ≤ reach P b j := by
    intro j
    induction j using (parent_wf P).induction with
    | _ j ih =>
      rw [reach_eq']
      cases h : P.parent j with
      | none => exact zero_le_one
      | some s =>
        obtain ⟨j', a⟩ := s
        exact mul_nonneg (ih j' ⟨a, h⟩) ((hb j').1 a)
  refine ⟨?_, rfl, fun j => ?_⟩
  · intro σ
    cases σ with
    | none => exact zero_le_one
    | some s => exact mul_nonneg (hj s.1) ((hb s.1).1 s.2)
  · rw [← reach_eq']
    show ∑ a, reach P b j * b j a = _
    rw [← Finset.mul_sum, (hb j).2, mul_one]

theorem behav_ne' : ∃ b : Behavioral P, IsBehavioral P b := by
  classical
  exact ⟨fun j => Pi.single (Classical.arbitrary _) 1, fun j => single_mem_stdSimplex ℝ _⟩

theorem poly_ne' : (seqFormPolytope P).Nonempty :=
  ⟨_, seqForm_mem' P (behav_ne' P).choose_spec⟩

variable {P} {P₁ P₂ : SeqDecisionProblem} {A : Matrix (Seq P₁) (Seq P₂) ℝ}

theorem nashGap_eq' (q₁ : Seq P₁ → ℝ) (q₂ : Seq P₂ → ℝ) :
    nashGap P₁ P₂ A q₁ q₂ = dualityGap (seqFormPolytope P₁) (seqFormPolytope P₂) A q₁ q₂ := by
  unfold nashGap dualityGap
  simp only [dot_mulVec']

theorem regret_sum' (hNE : HasFullReachNash P₁ P₂ A) :
    ∃ (w₁ : P₁.J → ℝ) (w₂ : P₂.J → ℝ), (∀ j, 0 < w₁ j) ∧ (∀ j, 0 < w₂ j) ∧
    ∀ (x₁ : ℕ → Behavioral P₁) (x₂ : ℕ → Behavioral P₂),
      (∀ t, 1 ≤ t → IsBehavioral P₁ (x₁ t) ∧ IsBehavioral P₂ (x₂ t)) → ∀ T,
      0 ≤ ∑ j, w₁ j * cfRegret P₁ (fun t => cfUtil₁ P₁ P₂ A (x₁ t) (x₂ t)) x₁ j T +
        ∑ j, w₂ j * cfRegret P₂ (fun t => cfUtil₂ P₁ P₂ A (x₁ t) (x₂ t)) x₂ j T := by
  obtain ⟨q₁, q₂, ⟨m1, m2, n1, n2⟩, r1, r2⟩ := hNE
  refine ⟨fun j => q₁ (P₁.parent j), fun j => q₂ (P₂.parent j), r1, r2, fun x₁ x₂ hx T => ?_⟩
  have h1 := prop61' P₁ x₁ (fun t => A.mulVec (seqForm P₂ (x₂ t))) T m1
  have h2 := prop61' P₂ x₂ (fun t => -(A.transpose.mulVec (seqForm P₁ (x₁ t)))) T m2
  refine le_trans ?_ (add_le_add h1 h2)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun t ht => ?_
  obtain ⟨b1, b2⟩ := hx t (Finset.mem_Icc.1 ht).1
  have k1 := n1 _ (seqForm_mem' P₁ b1)
  have k2 := n2 _ (seqForm_mem' P₂ b2)
  generalize seqForm P₁ (x₁ t) = s₁ at *
  generalize seqForm P₂ (x₂ t) = s₂ at *
  rw [dot_neg_left', dot_sub_right', dot_sub_right', dot_comm' _ q₁, dot_comm' _ s₁, dot_comm' _ q₂, dot_comm' _ s₂,
    dot_mulVec', dot_mulVec']
  linarith

theorem avg_gap' (x₁ : ℕ → Behavioral P₁) (x₂ : ℕ → Behavioral P₂) {C : ℝ} (hC : 0 ≤ C) {T : ℕ} (hT : 1 ≤ T)
    (h1 : ∀ j, cfRegret P₁ (fun t => cfUtil₁ P₁ P₂ A (x₁ t) (x₂ t)) x₁ j T ≤ C)
    (h2 : ∀ j, cfRegret P₂ (fun t => cfUtil₂ P₁ P₂ A (x₁ t) (x₂ t)) x₂ j T ≤ C) :
    nashGap P₁ P₂ A (avgSeqForm P₁ x₁ T) (avgSeqForm P₂ x₂ T) ≤
      (C * Fintype.card P₁.J + C * Fintype.card P₂.J) / T := by
  rw [nashGap_eq']
  unfold avgSeqForm
  rw [gap_eq' (poly_compact' P₁) (poly_ne' P₁) (poly_compact' P₂) (poly_ne' P₂) A _ _ T hT]
  have e0 : (C * Fintype.card P₁.J + C * Fintype.card P₂.J) / (T:ℝ) =
    1 / (T:ℝ) * (C * Fintype.card P₁.J + C * Fintype.card P₂.J) := by ring
  rw [e0]
  have gen : ∀ (P : SeqDecisionProblem) (x : ℕ → Behavioral P) (g : ℕ → Seq P → ℝ),
      (∀ j, cfRegret P (fun t => cfUtil P (g t) (x t)) x j T ≤ C) →
      regret (seqFormPolytope P) (fun t => seqForm P (x t)) g T ≤ C * Fintype.card P.J := by
    intro P x g h
    refine regret_le' (poly_ne' P) _ _ _ fun z hz => ?_
    have h3 := prop61' P x g T hz
    calc _ = ∑ t ∈ Finset.Icc 1 T, dot (g t) (z - seqForm P (x t)) :=
          Finset.sum_congr rfl fun t _ => dot_comm' _ _
      _ ≤ _ := h3
      _ ≤ ∑ j : P.J, C := by
          refine Finset.sum_le_sum fun j _ => ?_
          have a0 := hz.1 (P.parent j)
          have a1 := poly_le_one' P hz (P.parent j)
          calc _ ≤ z (P.parent j) * C := mul_le_mul_of_nonneg_left (h j) a0
            _ ≤ 1 * C := mul_le_mul_of_nonneg_right a1 hC
            _ = C := one_mul C
      _ = _ := by simp [mul_comm]
  have k1 := gen P₁ x₁ (fun t => A.mulVec (seqForm P₂ (x₂ t))) h1
  have k2 := gen P₂ x₂ (fun t => -(A.transpose.mulVec (seqForm P₁ (x₁ t)))) h2
  apply mul_le_mul_of_nonneg_left (add_le_add k1 k2) (by positivity)

theorem iter_gap' (x₁ : Behavioral P₁) (x₂ : Behavioral P₂) {b₁ : P₁.J → ℝ} {b₂ : P₂.J → ℝ}
    (hb1 : ∀ j, 0 ≤ b₁ j) (hb2 : ∀ j, 0 ≤ b₂ j)
    (h1 : ∀ j, ∀ z ∈ stdSimplex ℝ (P₁.A j), dot (cfUtil₁ P₁ P₂ A x₁ x₂ j) (z - x₁ j) ≤ b₁ j)
    (h2 : ∀ j, ∀ z ∈ stdSimplex ℝ (P₂.A j), dot (cfUtil₂ P₁ P₂ A x₁ x₂ j) (z - x₂ j) ≤ b₂ j) :
    nashGap P₁ P₂ A (seqForm P₁ x₁) (seqForm P₂ x₂) ≤ ∑ j, b₁ j + ∑ j, b₂ j := by
  have gen : ∀ (P : SeqDecisionProblem) (x : Behavioral P) (g : Seq P → ℝ) (b : P.J → ℝ),
      (∀ j, 0 ≤ b j) → (∀ j, ∀ z ∈ stdSimplex ℝ (P.A j), dot (cfUtil P g x j) (z - x j) ≤ b j) →
      ∀ q ∈ seqFormPolytope P, dot g (q - seqForm P x) ≤ ∑ j, b j := by
    intro P x g b hb h q hq
    obtain ⟨y, hy, hy2⟩ := localize' P hq
    rw [hy2]
    refine Finset.sum_le_sum fun j _ => ?_
    have a0 := hq.1 (P.parent j)
    have a1 := poly_le_one' P hq (P.parent j)
    calc _ ≤ q (P.parent j) * b j := mul_le_mul_of_nonneg_left (h j _ (hy j)) a0
      _ ≤ 1 * b j := mul_le_mul_of_nonneg_right a1 (hb j)
      _ = b j := one_mul _
  rw [nashGap_eq']
  unfold dualityGap
  have k1 : sSup ((fun xs => dot xs (A.mulVec (seqForm P₂ x₂))) '' seqFormPolytope P₁) ≤
      dot (seqForm P₁ x₁) (A.mulVec (seqForm P₂ x₂)) + ∑ j, b₁ j := by
    refine sup_le' (poly_ne' P₁) fun q hq => ?_
    have := gen P₁ x₁ (A.mulVec (seqForm P₂ x₂)) b₁ hb1 h1 q hq
    rw [dot_sub_right', dot_comm' _ q, dot_comm' _ (seqForm P₁ x₁)] at this
    linarith
  have k2 : dot (seqForm P₁ x₁) (A.mulVec (seqForm P₂ x₂)) - ∑ j, b₂ j ≤
      sInf ((fun ys => dot ys (A.transpose.mulVec (seqForm P₁ x₁))) '' seqFormPolytope P₂) := by
    refine le_csInf ((poly_ne' P₂).image _) ?_
    rintro _ ⟨q, hq, rfl⟩
    have := gen P₂ x₂ (-(A.transpose.mulVec (seqForm P₁ x₁))) b₂ hb2 h2 q hq
    rw [dot_neg_left', dot_sub_right', dot_comm' _ q, dot_comm' _ (seqForm P₂ x₂), dot_mulVec' A _ (seqForm P₂ x₂)] at this
    simp only; linarith
  linarith

/-! smoothness -/
theorem ev_smooth' (P : SeqDecisionProblem) (j : P.J) (a : P.A j) :
    ContDiff ℝ 1 fun b : Behavioral P => b j a :=
  contDiff_pi.1 (contDiff_pi.1 (contDiff_id (𝕜 := ℝ) (E := Behavioral P)) j) a
theorem reach_smooth' (P : SeqDecisionProblem) (j : P.J) : ContDiff ℝ 1 fun b : Behavioral P => reach P b j := by
  induction j using (parent_wf P).induction with
  | _ j ih =>
    simp only [reach_eq']
    cases h : P.parent j with
    | none => exact contDiff_const
    | some s =>
      obtain ⟨j', a⟩ := s
      show ContDiff ℝ 1 fun b : Behavioral P => reach P b j' * b j' a
      exact (ih j' ⟨a, h⟩).mul (ev_smooth' P j' a)

theorem seqForm_smooth' (P : SeqDecisionProblem) (σ : Seq P) :
    ContDiff ℝ 1 fun b : Behavioral P => seqForm P b σ := by
  cases σ with
  | none => exact contDiff_const
  | some s =>
    show ContDiff ℝ 1 fun b : Behavioral P => reach P b s.1 * b s.1 s.2
    exact (reach_smooth' P s.1).mul (ev_smooth' P s.1 s.2)

theorem cfUtil_smooth' (P : SeqDecisionProblem) (j : P.J) :
    ContDiff ℝ 1 fun p : (Seq P → ℝ) × Behavioral P => cfUtil P p.1 p.2 j := by
  induction j using P.wf.induction with
  | _ j ih =>
    refine contDiff_pi.2 fun a => ?_
    simp only [cfUtil_eq']
    refine ContDiff.add (by fun_prop) (ContDiff.sum fun k hk => ?_)
    have h1 := ih k ⟨a, (Finset.mem_filter.1 hk).2⟩
    unfold dot
    refine ContDiff.sum fun c _ => ?_
    exact (contDiff_pi.1 h1 c).mul ((ev_smooth' P k c).comp contDiff_snd)

theorem cf1_smooth' (j : P₁.J) :
    ContDiff ℝ 1 fun p : Behavioral P₁ × Behavioral P₂ => cfUtil₁ P₁ P₂ A p.1 p.2 j := by
  have h1 : ContDiff ℝ 1 fun p : Behavioral P₁ × Behavioral P₂ => A.mulVec (seqForm P₂ p.2) := by
    refine contDiff_pi.2 fun σ => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact ContDiff.sum fun τ _ => contDiff_const.mul ((seqForm_smooth' P₂ τ).comp contDiff_snd)
  exact (cfUtil_smooth' P₁ j).comp (h1.prodMk contDiff_fst)

theorem cf2_smooth' (j : P₂.J) :
    ContDiff ℝ 1 fun p : Behavioral P₁ × Behavioral P₂ => cfUtil₂ P₁ P₂ A p.1 p.2 j := by
  have h1 : ContDiff ℝ 1 fun p : Behavioral P₁ × Behavioral P₂ => -(A.transpose.mulVec (seqForm P₁ p.1)) := by
    refine contDiff_pi.2 fun σ => ?_
    simp only [Pi.neg_apply, Matrix.mulVec, dotProduct]
    exact (ContDiff.sum fun τ _ => contDiff_const.mul ((seqForm_smooth' P₁ τ).comp contDiff_fst)).neg
  exact (cfUtil_smooth' P₂ j).comp (h1.prodMk contDiff_snd)

theorem l2_le_norm' {α : Type} [Fintype α] (v : α → ℝ) : l2 v ^ 2 ≤ Fintype.card α * ‖v‖ ^ 2 := by
  unfold l2
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  calc ∑ i, v i ^ 2 ≤ ∑ i : α, ‖v‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm v i) 2
    _ = _ := by simp

theorem norm_le_l2' {α : Type} [Fintype α] (v : α → ℝ) : ‖v‖ ≤ l2 v :=
  (pi_norm_le_iff_of_nonneg (l2_nonneg' v)).2 fun i => abs_le_l2' v i

theorem lip_bdd' {α : Type} [Fintype α] {f : Behavioral P₁ × Behavioral P₂ → α → ℝ} (hf : ContDiff ℝ 1 f) :
    ∃ L M : ℝ, 0 ≤ L ∧ 0 ≤ M ∧
      (∀ x₁ x₂ y₁ y₂, IsBehavioral P₁ x₁ → IsBehavioral P₂ x₂ → IsBehavioral P₁ y₁ → IsBehavioral P₂ y₂ →
        l2 (f (x₁, x₂) - f (y₁, y₂)) ^ 2 ≤ L * (∑ j, l2 (x₁ j - y₁ j) ^ 2 + ∑ j, l2 (x₂ j - y₂ j) ^ 2)) ∧
      (∀ x₁ x₂, IsBehavioral P₁ x₁ → IsBehavioral P₂ x₂ → l2 (f (x₁, x₂)) ≤ M) := by
  set s : Set (Behavioral P₁ × Behavioral P₂) :=
    (Set.univ.pi fun j => stdSimplex ℝ (P₁.A j)) ×ˢ (Set.univ.pi fun j => stdSimplex ℝ (P₂.A j)) with hs
  have hc : IsCompact s := (isCompact_univ_pi fun j => isCompact_stdSimplex ℝ (P₁.A j)).prod
    (isCompact_univ_pi fun j => isCompact_stdSimplex ℝ (P₂.A j))
  have hcv : Convex ℝ s := (convex_pi fun j _ => convex_stdSimplex ℝ (P₁.A j)).prod
    (convex_pi fun j _ => convex_stdSimplex ℝ (P₂.A j))
  have hmem : ∀ {x₁ x₂}, IsBehavioral P₁ x₁ → IsBehavioral P₂ x₂ → (x₁, x₂) ∈ s :=
    fun h1 h2 => ⟨fun j _ => h1 j, fun j _ => h2 j⟩
  obtain ⟨K, hK⟩ := hf.contDiffOn.exists_lipschitzOnWith one_ne_zero hcv hc
  obtain ⟨M, hM⟩ := (hc.image (l2_cont'.comp hf.continuous)).bddAbove
  obtain ⟨z₁, hz1⟩ := behav_ne' P₁
  obtain ⟨z₂, hz2⟩ := behav_ne' P₂
  refine ⟨Fintype.card α * (K:ℝ) ^ 2, M, by positivity,
    (l2_nonneg' _).trans (hM ⟨_, hmem hz1 hz2, rfl⟩), ?_, fun x₁ x₂ h1 h2 => hM ⟨_, hmem h1 h2, rfl⟩⟩
  intro x₁ x₂ y₁ y₂ h1 h2 h3 h4
  have e1 := hK.norm_sub_le (hmem h1 h2) (hmem h3 h4)
  set R := ∑ j, l2 (x₁ j - y₁ j) ^ 2 + ∑ j, l2 (x₂ j - y₂ j) ^ 2 with hR
  have n1 : 0 ≤ ∑ j, l2 (x₁ j - y₁ j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have n2 : 0 ≤ ∑ j, l2 (x₂ j - y₂ j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e2 : ‖(x₁, x₂) - (y₁, y₂)‖ ≤ √R := by
    rw [Prod.mk_sub_mk, Prod.norm_def]
    refine max_le ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
      refine (norm_le_l2' _).trans (Real.le_sqrt_of_sq_le ?_)
      have := Finset.single_le_sum (f := fun j => l2 (x₁ j - y₁ j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      simp only [Pi.sub_apply] at this ⊢; linarith
    · refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
      refine (norm_le_l2' _).trans (Real.le_sqrt_of_sq_le ?_)
      have := Finset.single_le_sum (f := fun j => l2 (x₂ j - y₂ j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      simp only [Pi.sub_apply] at this ⊢; linarith
  have e3 : ‖f (x₁, x₂) - f (y₁, y₂)‖ ^ 2 ≤ (K:ℝ) ^ 2 * R := by
    have h5 := pow_le_pow_left₀ (norm_nonneg _) (e1.trans (mul_le_mul_of_nonneg_left e2 K.2)) 2
    rwa [mul_pow, Real.sq_sqrt (by positivity)] at h5
  refine (l2_le_norm' _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left e3 (by positivity)

end EFG

end

section
open Finset DilatableEntropy
open ScaleInvRM

section Agents
variable {α : Type} [Fintype α]

theorem const_dot' {v z x : α → ℝ} (hv : IsConstVec v) (hz : z ∈ stdSimplex ℝ α) (hx : x ∈ stdSimplex ℝ α) :
    dot v (z - x) = 0 := by
  obtain ⟨c, rfl⟩ := hv
  have : ∀ y : α → ℝ, y ∈ stdSimplex ℝ α → dot (fun _ => c) y = c := by
    intro y hy
    show ∑ i, c * y i = c
    rw [← Finset.mul_sum, hy.2, mul_one]
  rw [dot_sub_right', this z hz, this x hx, sub_self]

/-- misprediction bound for one decision point: either never triggered or `Σ‖u-m‖² ≤ K + Σ g` -/
theorem trig' {m u f : ℕ → α → ℝ} {g : ℕ → ℝ} (hg : ∀ t, 0 ≤ g t)
    (hm : ∀ t, 1 ≤ t → ¬ (∀ τ : ℕ, 1 ≤ τ → τ < t → IsConstVec (u τ)) → m t = f t)
    (hfg : ∀ t, 2 ≤ t → l2 (u t - f t) ^ 2 ≤ g t) :
    (∀ t, 1 ≤ t → IsConstVec (u t)) ∨
      ∃ K : ℝ, 0 ≤ K ∧ ∀ T, ∑ t ∈ Icc 1 T, l2 (u t - m t) ^ 2 ≤ K + ∑ t ∈ Icc 1 T, g t := by
  by_cases h : ∀ t, 1 ≤ t → IsConstVec (u t)
  · exact Or.inl h
  · right
    push Not at h
    obtain ⟨s, hs1, hs⟩ := h
    refine ⟨∑ t ∈ Icc 1 s, l2 (u t - m t) ^ 2, Finset.sum_nonneg fun _ _ => sq_nonneg _, fun T => ?_⟩
    refine sum_split' (e := fun t => l2 (u t - m t) ^ 2) (fun _ => sq_nonneg _) hg s (fun t ht => ?_) T
    rw [hm t (by omega) fun hall => hs (hall s hs1 ht)]
    exact hfg t (by omega)

/-- regret of a run whose utilities are all constant -/
theorem const_regret' {x u : ℕ → α → ℝ} (hx : ∀ t, 1 ≤ t → x t ∈ stdSimplex ℝ α)
    (h : ∀ t, 1 ≤ t → IsConstVec (u t)) (T : ℕ) : regret (stdSimplex ℝ α) x u T ≤ 0 := by
  refine regret_le' ⟨_, hx 1 le_rfl⟩ _ _ _ fun z hz => le_of_eq (Finset.sum_eq_zero fun t ht => ?_)
  have ht' := (Finset.mem_Icc.1 ht).1
  rw [dot_comm']; exact const_dot' (h t ht') hz (hx t ht')

/-- RVU for one agent in terms of `g`, with a general path quantity `D` vanishing if never triggered -/
theorem agent_rvu' {m u x f : ℕ → α → ℝ} {g D : ℕ → ℝ} (hg : ∀ t, 0 ≤ g t)
    (hx : ∀ t, 1 ≤ t → x t ∈ stdSimplex ℝ α)
    (hm : ∀ t, 1 ≤ t → ¬ (∀ τ : ℕ, 1 ≤ τ → τ < t → IsConstVec (u τ)) → m t = f t)
    (hfg : ∀ t, 2 ≤ t → l2 (u t - f t) ^ 2 ≤ g t)
    (hD : (∀ t, 1 ≤ t → IsConstVec (u t)) → ∀ T, D T = 0)
    {C β : ℝ} (hC : 0 ≤ C)
    (hR : ∀ T, 1 ≤ T → regret (stdSimplex ℝ α) x u T ≤ C * √(∑ t ∈ Icc 1 T, l2 (u t - m t) ^ 2) - β * D T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T, 1 ≤ T → regret (stdSimplex ℝ α) x u T ≤
      C * √(K + ∑ t ∈ Icc 1 T, g t) - β * D T := by
  rcases trig' hg hm hfg with h | ⟨K, hK, hKT⟩
  · refine ⟨0, le_rfl, fun T _ => ?_⟩
    rw [hD h T, mul_zero, sub_zero]
    exact (const_regret' hx h T).trans (mul_nonneg hC (Real.sqrt_nonneg _))
  · refine ⟨K, hK, fun T hT => (hR T hT).trans ?_⟩
    have := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hKT T)) hC
    linarith

/-- gap of one agent -/
theorem agent_gap2' {m u xt x f : ℕ → α → ℝ} {g : ℕ → ℝ} (hg : ∀ t, 0 ≤ g t)
    (hx : ∀ t, 1 ≤ t → x t ∈ stdSimplex ℝ α)
    (hm : ∀ t, 1 ≤ t → ¬ (∀ τ : ℕ, 1 ≤ τ → τ < t → IsConstVec (u τ)) → m t = f t)
    (hfg : ∀ t, 2 ≤ t → l2 (u t - f t) ^ 2 ≤ g t)
    (hOS : OneStepImprovement (stdSimplex ℝ α) xt m x u) {M G S : ℝ} (hM : ∀ t, 1 ≤ t → l2 (m t) ≤ M)
    (hG : ∀ T, ∑ t ∈ Icc 1 T, g t ≤ G)
    (hS : ∀ T, ∑ t ∈ Icc 1 T, l2 (x t - xt t) ^ 2 ≤ S) :
    ∃ b : ℕ → ℝ, (∀ t, 0 ≤ b t) ∧ (∀ t, 1 ≤ t → ∀ z ∈ stdSimplex ℝ α, dot (u t) (z - x t) ≤ b t) ∧
      ∃ Q : ℝ, ∀ T, ∑ t ∈ Icc 1 T, b t ^ 2 ≤ Q := by
  rcases trig' hg hm hfg with h | ⟨K, hK, hKT⟩
  · exact ⟨fun _ => 0, fun _ => le_rfl, fun t ht z hz => (const_dot' (h t ht) hz (hx t ht)).le, 0, by simp⟩
  · exact agent_gap' (isCompact_stdSimplex ℝ α) hx hOS hM
      (E := K + G) (fun T => (hKT T).trans (by linarith [hG T])) hS
end Agents

section Final
variable {P₁ P₂ : SeqDecisionProblem} {A : Matrix (Seq P₁) (Seq P₂) ℝ}

/-- constant regret and `O(1/T)` average gap from local RVU bounds -/
theorem efg_final' (hNE : HasFullReachNash P₁ P₂ A) {x₁ : ℕ → Behavioral P₁} {x₂ : ℕ → Behavioral P₂}
    (hx : ∀ t, 1 ≤ t → IsBehavioral P₁ (x₁ t) ∧ IsBehavioral P₂ (x₂ t))
    {D₁ : P₁.J → ℕ → ℝ} {D₂ : P₂.J → ℕ → ℝ} (hD1 : ∀ j T, 0 ≤ D₁ j T) (hD2 : ∀ j T, 0 ≤ D₂ j T)
    {L : ℝ} (hL : 0 ≤ L)
    (h1 : ∀ j, ∃ C K β : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ 0 < β ∧ ∀ T, 1 ≤ T →
      cfRegret P₁ (fun t => cfUtil₁ P₁ P₂ A (x₁ t) (x₂ t)) x₁ j T ≤
        C * √(K + L * (∑ j, D₁ j T + ∑ j, D₂ j T)) - β * D₁ j T)
    (h2 : ∀ j, ∃ C K β : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ 0 < β ∧ ∀ T, 1 ≤ T →
      cfRegret P₂ (fun t => cfUtil₂ P₁ P₂ A (x₁ t) (x₂ t)) x₂ j T ≤
        C * √(K + L * (∑ j, D₁ j T + ∑ j, D₂ j T)) - β * D₂ j T) :
    (∃ S : ℝ, 0 ≤ S ∧ ∀ T, 1 ≤ T → ∑ j, D₁ j T + ∑ j, D₂ j T ≤ S) ∧
    (∃ C : ℝ, ∀ T : ℕ, 1 ≤ T →
      (∀ j : P₁.J, cfRegret P₁ (fun t => cfUtil₁ P₁ P₂ A (x₁ t) (x₂ t)) x₁ j T ≤ C) ∧
      (∀ j : P₂.J, cfRegret P₂ (fun t => cfUtil₂ P₁ P₂ A (x₁ t) (x₂ t)) x₂ j T ≤ C) ∧
      nashGap P₁ P₂ A (avgSeqForm P₁ x₁ T) (avgSeqForm P₂ x₂ T) ≤ C / T) := by
  obtain ⟨w₁, w₂, hw1, hw2, hsum⟩ := regret_sum' hNE
  choose C₁ K₁ β₁ hC1 hK1 hβ1 hR1 using h1
  choose C₂ K₂ β₂ hC2 hK2 hβ2 hR2 using h2
  obtain ⟨S, hS0, hS, hreg⟩ := core' (I := P₁.J ⊕ P₂.J) (w := Sum.elim w₁ w₂) (C := Sum.elim C₁ C₂)
    (K := Sum.elim K₁ K₂) (β := Sum.elim β₁ β₂) (L := L)
    (reg := Sum.elim (fun j T => cfRegret P₁ (fun t => cfUtil₁ P₁ P₂ A (x₁ t) (x₂ t)) x₁ j T)
      (fun j T => cfRegret P₂ (fun t => cfUtil₂ P₁ P₂ A (x₁ t) (x₂ t)) x₂ j T))
    (D := Sum.elim D₁ D₂)
    (by rintro (j | j); exacts [hw1 j, hw2 j]) (by rintro (j | j); exacts [hC1 j, hC2 j])
    (by rintro (j | j); exacts [hK1 j, hK2 j]) (by rintro (j | j); exacts [hβ1 j, hβ2 j]) hL
    (by rintro (j | j) T; exacts [hD1 j T, hD2 j T])
    (by
      rintro (j | j) T hT
      · simpa [Fintype.sum_sum_type] using hR1 j T hT
      · simpa [Fintype.sum_sum_type] using hR2 j T hT)
    (by intro T hT; simpa [Fintype.sum_sum_type] using hsum x₁ x₂ hx T)
  refine ⟨⟨S, hS0, fun T hT => by simpa [Fintype.sum_sum_type] using hS T hT⟩, ?_⟩
  set c : ℝ := ∑ j, C₁ j * √(K₁ j + L * S) + ∑ j, C₂ j * √(K₂ j + L * S) with hc
  have p1 : ∀ j, 0 ≤ C₁ j * √(K₁ j + L * S) := fun j => mul_nonneg (hC1 j) (Real.sqrt_nonneg _)
  have p2 : ∀ j, 0 ≤ C₂ j * √(K₂ j + L * S) := fun j => mul_nonneg (hC2 j) (Real.sqrt_nonneg _)
  have s1 : 0 ≤ ∑ j, C₁ j * √(K₁ j + L * S) := Finset.sum_nonneg fun j _ => p1 j
  have s2 : 0 ≤ ∑ j, C₂ j * √(K₂ j + L * S) := Finset.sum_nonneg fun j _ => p2 j
  have hc0 : 0 ≤ c := add_nonneg s1 s2
  have r1 : ∀ T, 1 ≤ T → ∀ j, cfRegret P₁ (fun t => cfUtil₁ P₁ P₂ A (x₁ t) (x₂ t)) x₁ j T ≤ c := by
    intro T hT j
    have a := hreg (Sum.inl j) T hT
    have b := Finset.single_le_sum (fun j _ => p1 j) (Finset.mem_univ j)
    simp only [Sum.elim_inl] at a
    linarith
  have r2 : ∀ T, 1 ≤ T → ∀ j, cfRegret P₂ (fun t => cfUtil₂ P₁ P₂ A (x₁ t) (x₂ t)) x₂ j T ≤ c := by
    intro T hT j
    have a := hreg (Sum.inr j) T hT
    have b := Finset.single_le_sum (fun j _ => p2 j) (Finset.mem_univ j)
    simp only [Sum.elim_inr] at a
    linarith
  have n1 : (0:ℝ) ≤ Fintype.card P₁.J := by positivity
  have n2 : (0:ℝ) ≤ Fintype.card P₂.J := by positivity
  refine ⟨c + (c * Fintype.card P₁.J + c * Fintype.card P₂.J), fun T hT => ⟨fun j => ?_, fun j => ?_, ?_⟩⟩
  · have := r1 T hT j; have := mul_nonneg hc0 n1; have := mul_nonneg hc0 n2; linarith
  · have := r2 T hT j; have := mul_nonneg hc0 n1; have := mul_nonneg hc0 n2; linarith
  · refine (avg_gap' x₁ x₂ hc0 hT (r1 T hT) (r2 T hT)).trans ?_
    have hT0 : (0:ℝ) < T := by exact_mod_cast hT
    exact div_le_div_of_nonneg_right (by linarith) hT0.le

theorem efg_best' {x₁ : ℕ → Behavioral P₁} {x₂ : ℕ → Behavioral P₂}
    (h1 : ∀ j, ∃ b : ℕ → ℝ, (∀ t, 0 ≤ b t) ∧ (∀ t, 1 ≤ t → ∀ z ∈ stdSimplex ℝ (P₁.A j),
      dot (cfUtil₁ P₁ P₂ A (x₁ t) (x₂ t) j) (z - x₁ t j) ≤ b t) ∧ ∃ Q : ℝ, ∀ T, ∑ t ∈ Icc 1 T, b t ^ 2 ≤ Q)
    (h2 : ∀ j, ∃ b : ℕ → ℝ, (∀ t, 0 ≤ b t) ∧ (∀ t, 1 ≤ t → ∀ z ∈ stdSimplex ℝ (P₂.A j),
      dot (cfUtil₂ P₁ P₂ A (x₁ t) (x₂ t) j) (z - x₂ t j) ≤ b t) ∧ ∃ Q : ℝ, ∀ T, ∑ t ∈ Icc 1 T, b t ^ 2 ≤ Q) :
    ∃ C' : ℝ, ∀ T : ℕ, 1 ≤ T → ∃ t : ℕ, 1 ≤ t ∧ t ≤ T ∧
      nashGap P₁ P₂ A (seqForm P₁ (x₁ t)) (seqForm P₂ (x₂ t)) ≤ C' / Real.sqrt T := by
  choose b₁ p1 q1 Q₁ s1 using h1
  choose b₂ p2 q2 Q₂ s2 using h2
  have key := sum_best' (I := P₁.J ⊕ P₂.J) (b := Sum.elim b₁ b₂) (Q := Sum.elim Q₁ Q₂)
    (by rintro (j | j) T; exacts [s1 j T, s2 j T])
  refine ⟨√((Fintype.card (P₁.J ⊕ P₂.J) : ℝ) * ∑ i, Sum.elim Q₁ Q₂ i), fun T hT => ?_⟩
  obtain ⟨t, a1, a2, a3⟩ := best' (b := fun t => ∑ i, Sum.elim b₁ b₂ i t)
    (fun t => Finset.sum_nonneg fun i _ => by rcases i with j | j; exacts [p1 j t, p2 j t]) key T hT
  refine ⟨t, a1, a2, le_trans ?_ a3⟩
  have := iter_gap' (A := A) (x₁ t) (x₂ t) (b₁ := fun j => b₁ j t) (b₂ := fun j => b₂ j t)
    (fun j => p1 j t) (fun j => p2 j t) (fun j => q1 j t a1) (fun j => q2 j t a1)
  simpa [Fintype.sum_sum_type] using this

theorem unif_lip' (P₁ P₂ : SeqDecisionProblem) (A : Matrix (Seq P₁) (Seq P₂) ℝ) :
    ∃ L M : ℝ, 0 ≤ L ∧ 0 ≤ M ∧
      (∀ x₁ x₂ y₁ y₂, IsBehavioral P₁ x₁ → IsBehavioral P₂ x₂ → IsBehavioral P₁ y₁ → IsBehavioral P₂ y₂ →
        (∀ j, l2 (cfUtil₁ P₁ P₂ A x₁ x₂ j - cfUtil₁ P₁ P₂ A y₁ y₂ j) ^ 2 ≤
          L * (∑ j, l2 (x₁ j - y₁ j) ^ 2 + ∑ j, l2 (x₂ j - y₂ j) ^ 2)) ∧
        (∀ j, l2 (cfUtil₂ P₁ P₂ A x₁ x₂ j - cfUtil₂ P₁ P₂ A y₁ y₂ j) ^ 2 ≤
          L * (∑ j, l2 (x₁ j - y₁ j) ^ 2 + ∑ j, l2 (x₂ j - y₂ j) ^ 2))) ∧
      (∀ x₁ x₂, IsBehavioral P₁ x₁ → IsBehavioral P₂ x₂ →
        (∀ j, l2 (cfUtil₁ P₁ P₂ A x₁ x₂ j) ≤ M) ∧ (∀ j, l2 (cfUtil₂ P₁ P₂ A x₁ x₂ j) ≤ M)) := by
  choose L₁ M₁ a1 a2 a3 a4 using fun j => lip_bdd' (cf1_smooth' (A := A) j)
  choose L₂ M₂ b1 b2 b3 b4 using fun j => lip_bdd' (cf2_smooth' (A := A) j)
  have fam : ∀ {I : Type} [Fintype I] (f : I → ℝ), (∀ i, 0 ≤ f i) → ∀ i, f i ≤ ∑ j, f j :=
    fun f hf i => Finset.single_le_sum (fun i _ => hf i) (Finset.mem_univ i)
  have s1 : 0 ≤ ∑ j, L₁ j := Finset.sum_nonneg fun j _ => a1 j
  have s2 : 0 ≤ ∑ j, L₂ j := Finset.sum_nonneg fun j _ => b1 j
  have s3 : 0 ≤ ∑ j, M₁ j := Finset.sum_nonneg fun j _ => a2 j
  have s4 : 0 ≤ ∑ j, M₂ j := Finset.sum_nonneg fun j _ => b2 j
  refine ⟨∑ j, L₁ j + ∑ j, L₂ j, ∑ j, M₁ j + ∑ j, M₂ j, add_nonneg s1 s2, add_nonneg s3 s4, ?_, ?_⟩
  · intro x₁ x₂ y₁ y₂ h1 h2 h3 h4
    have n : 0 ≤ ∑ j, l2 (x₁ j - y₁ j) ^ 2 + ∑ j, l2 (x₂ j - y₂ j) ^ 2 :=
      add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    refine ⟨fun j => (a3 j _ _ _ _ h1 h2 h3 h4).trans (mul_le_mul_of_nonneg_right ?_ n),
      fun j => (b3 j _ _ _ _ h1 h2 h3 h4).trans (mul_le_mul_of_nonneg_right ?_ n)⟩
    · linarith [fam L₁ a1 j]
    · linarith [fam L₂ b1 j]
  · intro x₁ x₂ h1 h2
    refine ⟨fun j => (a4 j _ _ h1 h2).trans ?_, fun j => (b4 j _ _ h1 h2).trans ?_⟩
    · linarith [fam M₁ a2 j]
    · linarith [fam M₂ b2 j]

theorem swap_sum' {J₁ J₂ : Type} [Fintype J₁] [Fintype J₂] (L : ℝ) (a : J₁ → ℕ → ℝ) (b : J₂ → ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Icc 1 T, L * (∑ j, a j t + ∑ j, b j t) =
      L * (∑ j, ∑ t ∈ Icc 1 T, a j t + ∑ j, ∑ t ∈ Icc 1 T, b j t) := by
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_comm]
  congr 2; rw [Finset.sum_comm]

theorem frozen_D' {α : Type} [Fintype α] {xt m x u f : ℕ → α → ℝ} (h : NoMovementUntilNonconstant xt m x u f)
    (hc : ∀ t, 1 ≤ t → IsConstVec (u t)) (T : ℕ) : ∑ t ∈ Icc 1 T, l2 (x t - xt t) ^ 2 = 0 := by
  refine Finset.sum_eq_zero fun t ht => ?_
  obtain ⟨-, h2, h3⟩ := (h.2 t (Finset.mem_Icc.1 ht).1).1 fun τ hτ _ => hc τ hτ
  rw [h2, h3, sub_self, l2_zero']; norm_num

theorem thm62' (hNE : HasFullReachNash P₁ P₂ A)
    (xt₁ m₁ x₁ : ℕ → Behavioral P₁) (xt₂ m₂ x₂ : ℕ → Behavioral P₂)
    (hX : ∀ t : ℕ, 1 ≤ t → IsBehavioral P₁ (xt₁ t) ∧ IsBehavioral P₁ (x₁ t) ∧
      IsBehavioral P₂ (xt₂ t) ∧ IsBehavioral P₂ (x₂ t))
    (hRVU₁ : ∀ j : P₁.J, RVUBound (stdSimplex ℝ (P₁.A j)) (fun t => xt₁ t j) (fun t => m₁ t j)
      (fun t => x₁ t j) (fun t => cfUtil₁ P₁ P₂ A (x₁ t) (x₂ t) j))
    (hRVU₂ : ∀ j : P₂.J, RVUBound (stdSimplex ℝ (P₂.A j)) (fun t => xt₂ t j) (fun t => m₂ t j)
      (fun t => x₂ t j) (fun t => cfUtil₂ P₁ P₂ A (x₁ t) (x₂ t) j))
    (hNM₁ : ∀ j : P₁.J, NoMovementUntilNonconstant (fun t => xt₁ t j) (fun t => m₁ t j)
      (fun t => x₁ t j) (fun t => cfUtil₁ P₁ P₂ A (x₁ t) (x₂ t) j)
      (fun t => cfUtil₁ P₁ P₂ A (xt₁ t) (xt₂ t) j))
    (hNM₂ : ∀ j : P₂.J, NoMovementUntilNonconstant (fun t => xt₂ t j) (fun t => m₂ t j)
      (fun t => x₂ t j) (fun t => cfUtil₂ P₁ P₂ A (x₁ t) (x₂ t) j)
      (fun t => cfUtil₂ P₁ P₂ A (xt₁ t) (xt₂ t) j)) :
    (∃ C : ℝ, ∀ T : ℕ, 1 ≤ T →
      (∀ j : P₁.J, cfRegret P₁ (fun t => cfUtil₁ P₁ P₂ A (x₁ t) (x₂ t)) x₁ j T ≤ C) ∧
      (∀ j : P₂.J, cfRegret P₂ (fun t => cfUtil₂ P₁ P₂ A (x₁ t) (x₂ t)) x₂ j T ≤ C) ∧
      nashGap P₁ P₂ A (avgSeqForm P₁ x₁ T) (avgSeqForm P₂ x₂ T) ≤ C / T) ∧
    ((∀ j : P₁.J, OneStepImprovement (stdSimplex ℝ (P₁.A j)) (fun t => xt₁ t j)
        (fun t => m₁ t j) (fun t => x₁ t j) (fun t => cfUtil₁ P₁ P₂ A (x₁ t) (x₂ t) j)) →
      (∀ j : P₂.J, OneStepImprovement (stdSimplex ℝ (P₂.A j)) (fun t => xt₂ t j)
        (fun t => m₂ t j) (fun t => x₂ t j) (fun t => cfUtil₂ P₁ P₂ A (x₁ t) (x₂ t) j)) →
      ∃ C' : ℝ, ∀ T : ℕ, 1 ≤ T → ∃ t : ℕ, 1 ≤ t ∧ t ≤ T ∧
        nashGap P₁ P₂ A (seqForm P₁ (x₁ t)) (seqForm P₂ (x₂ t)) ≤ C' / Real.sqrt T) := by
  obtain ⟨L, M, hL, hM, hlip, hbd⟩ := unif_lip' P₁ P₂ A
  set g : ℕ → ℝ := fun t => L * (∑ j, l2 (x₁ t j - xt₁ t j) ^ 2 + ∑ j, l2 (x₂ t j - xt₂ t j) ^ 2) with hg
  have hg0 : ∀ t, 0 ≤ g t := fun t => mul_nonneg hL
    (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hgs : ∀ T, ∑ t ∈ Icc 1 T, g t = L * (∑ j, ∑ t ∈ Icc 1 T, l2 (x₁ t j - xt₁ t j) ^ 2 +
      ∑ j, ∑ t ∈ Icc 1 T, l2 (x₂ t j - xt₂ t j) ^ 2) := fun T =>
    swap_sum' L (fun j t => l2 (x₁ t j - xt₁ t j) ^ 2) (fun j t => l2 (x₂ t j - xt₂ t j) ^ 2) T
  have hl := fun t (ht : 1 ≤ t) => hlip _ _ _ _ (hX t ht).2.1 (hX t ht).2.2.2 (hX t ht).1 (hX t ht).2.2.1
  obtain ⟨⟨S, hS0, hS⟩, hfirst⟩ := efg_final' (A := A) (x₁ := x₁) (x₂ := x₂) hNE
    (fun t ht => ⟨(hX t ht).2.1, (hX t ht).2.2.2⟩)
    (D₁ := fun j T => ∑ t ∈ Icc 1 T, l2 (x₁ t j - xt₁ t j) ^ 2)
    (D₂ := fun j T => ∑ t ∈ Icc 1 T, l2 (x₂ t j - xt₂ t j) ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    hL
    (fun j => by
      obtain ⟨C, hC, β, hβ, hR⟩ := hRVU₁ j
      obtain ⟨K, hK, h⟩ := agent_rvu' (g := g) hg0 (fun t ht => (hX t ht).2.1 j)
        (fun t ht => ((hNM₁ j).2 t ht).2) (fun t ht => (hl t (by omega)).1 j)
        (D := fun T => ∑ t ∈ Icc 1 T, l2 (x₁ t j - xt₁ t j) ^ 2)
        (frozen_D' (hNM₁ j)) hC.le (fun T _ => hR T)
      exact ⟨C, K, β, hC.le, hK, hβ, fun T hT => by rw [← hgs]; exact h T hT⟩)
    (fun j => by
      obtain ⟨C, hC, β, hβ, hR⟩ := hRVU₂ j
      obtain ⟨K, hK, h⟩ := agent_rvu' (g := g) hg0 (fun t ht => (hX t ht).2.2.2 j)
        (fun t ht => ((hNM₂ j).2 t ht).2) (fun t ht => (hl t (by omega)).2 j)
        (D := fun T => ∑ t ∈ Icc 1 T, l2 (x₂ t j - xt₂ t j) ^ 2)
        (frozen_D' (hNM₂ j)) hC.le (fun T _ => hR T)
      exact ⟨C, K, β, hC.le, hK, hβ, fun T hT => by rw [← hgs]; exact h T hT⟩)
  refine ⟨hfirst, fun hO1 hO2 => ?_⟩
  have hST : ∀ T, ∑ j, ∑ t ∈ Icc 1 T, l2 (x₁ t j - xt₁ t j) ^ 2 +
      ∑ j, ∑ t ∈ Icc 1 T, l2 (x₂ t j - xt₂ t j) ^ 2 ≤ S := by
    intro T
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simpa using hS0
    · exact hS T hT
  have hG : ∀ T, ∑ t ∈ Icc 1 T, g t ≤ L * S := fun T => by
    rw [hgs]; exact mul_le_mul_of_nonneg_left (hST T) hL
  have n1 : ∀ T, 0 ≤ ∑ j, ∑ t ∈ Icc 1 T, l2 (x₁ t j - xt₁ t j) ^ 2 := fun T =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have n2 : ∀ T, 0 ≤ ∑ j, ∑ t ∈ Icc 1 T, l2 (x₂ t j - xt₂ t j) ^ 2 := fun T =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine efg_best' (fun j => ?_) (fun j => ?_)
  · refine agent_gap2' (M := M) hg0 (fun t ht => (hX t ht).2.1 j)
      (fun t ht => ((hNM₁ j).2 t ht).2) (fun t ht => (hl t (by omega)).1 j) (hO1 j) (fun t ht => ?_) hG
      (S := S) (fun T => ?_)
    · by_cases hf : ∀ τ : ℕ, 1 ≤ τ → τ < t → IsConstVec (cfUtil₁ P₁ P₂ A (x₁ τ) (x₂ τ) j)
      · have e : m₁ t j = 0 := (((hNM₁ j).2 t ht).1 hf).1
        show l2 (m₁ t j) ≤ M
        rw [e, l2_zero']; exact hM
      · have e : m₁ t j = cfUtil₁ P₁ P₂ A (xt₁ t) (xt₂ t) j := ((hNM₁ j).2 t ht).2 hf
        show l2 (m₁ t j) ≤ M
        rw [e]; exact (hbd _ _ (hX t ht).1 (hX t ht).2.2.1).1 j
    · have := Finset.single_le_sum (f := fun j => ∑ t ∈ Icc 1 T, l2 (x₁ t j - xt₁ t j) ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      have := hST T; have := n2 T
      linarith
  · refine agent_gap2' (M := M) hg0 (fun t ht => (hX t ht).2.2.2 j)
      (fun t ht => ((hNM₂ j).2 t ht).2) (fun t ht => (hl t (by omega)).2 j) (hO2 j) (fun t ht => ?_) hG
      (S := S) (fun T => ?_)
    · by_cases hf : ∀ τ : ℕ, 1 ≤ τ → τ < t → IsConstVec (cfUtil₂ P₁ P₂ A (x₁ τ) (x₂ τ) j)
      · have e : m₂ t j = 0 := (((hNM₂ j).2 t ht).1 hf).1
        show l2 (m₂ t j) ≤ M
        rw [e, l2_zero']; exact hM
      · have e : m₂ t j = cfUtil₂ P₁ P₂ A (xt₁ t) (xt₂ t) j := ((hNM₂ j).2 t ht).2 hf
        show l2 (m₂ t j) ≤ M
        rw [e]; exact (hbd _ _ (hX t ht).1 (hX t ht).2.2.1).2 j
    · have := Finset.single_le_sum (f := fun j => ∑ t ∈ Icc 1 T, l2 (x₂ t j - xt₂ t j) ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      have := hST T; have := n1 T
      linarith
end Final

end

section
open Finset DilatableEntropy
namespace ScaleInvRM

section IREG
variable {α : Type} [Fintype α] [Nonempty α]
variable {m u rt xt mm r x : ℕ → α → ℝ}

theorem ireg_frozen' (h : IsIRPRMRun true m u rt xt mm r x) (h0 : rt 1 = 0) {t : ℕ} (ht : 1 ≤ t)
    (hf : FrozenBefore u t) : rt t = 0 ∧ xt t = xt 1 := by
  induction t, ht using Nat.le_induction with
  | base => exact ⟨h0, rfl⟩
  | succ t ht ih =>
    obtain ⟨i1, i2⟩ := ih fun τ h1 h2 => hf τ h1 (by omega)
    have hp : posPart (rt t) = 0 := by rw [i1]; exact (pp_zero_iff' _).2 fun i => le_rfl
    obtain ⟨a1, a2, a3⟩ := (h.2.2.2 t ht).1 hp
    have hx := (ir_mem' h ht).2
    have hg : instRegret (u t - mm t) (x t) = 0 := by
      obtain ⟨c, hc⟩ := hf t ht (by omega)
      rw [a1, sub_zero, hc]
      have : dot (fun _ => c) (x t) = c := by rw [dot_comm', dot_const', hx.2, mul_one]
      funext i; simp [instRegret, this]
    have hr : rt (t + 1) = 0 := by
      rw [(h.2.2.2 t ht).2.2.1, a2, i1, hg, add_zero]; simp only [if_true]
      exact (pp_zero_iff' _).2 fun i => le_rfl
    refine ⟨hr, ?_⟩
    rw [(h.2.2.2 t ht).2.2.2.2 (by rw [hr]; exact (pp_zero_iff' _).2 fun i => le_rfl), a3, i2]

theorem ir_mono2' (h : IsIRPRMRun true m u rt xt mm r x) {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) :
    l2 (posPart (rt s)) ≤ l2 (posPart (rt t)) := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ t hst ih => exact ih.trans (ir_mono' h (by omega))

theorem ireg_moving' (h : IsIRPRMRun true m u rt xt mm r x) (h0 : rt 1 = 0) (hpos : ∀ a, 0 < xt 1 a)
    {t : ℕ} (hf : ¬ FrozenBefore u t) : posPart (rt t) ≠ 0 := by
  classical
  have hex : ∃ s, 1 ≤ s ∧ s < t ∧ ¬ IsConstVec (u s) := by
    unfold FrozenBefore at hf; push Not at hf; exact hf
  obtain ⟨s1, s2, s3⟩ := Nat.find_spec hex
  set s := Nat.find hex
  have hfs : FrozenBefore u s := by
    intro τ h1 h2
    by_contra hcon
    exact Nat.find_min hex h2 ⟨h1, by omega, hcon⟩
  obtain ⟨i1, i2⟩ := ireg_frozen' h h0 s1 hfs
  have hp : posPart (rt s) = 0 := by rw [i1]; exact (pp_zero_iff' _).2 fun i => le_rfl
  obtain ⟨a1, a2, a3⟩ := (h.2.2.2 s s1).1 hp
  have hx := (ir_mem' h s1).2
  have hnext : posPart (rt (s + 1)) ≠ 0 := by
    intro hz
    rw [ir_pp_next' h s1, a2, i1, zero_add, a1, sub_zero, pp_zero_iff'] at hz
    have h1 : dot (x s) (instRegret (u s) (x s)) = 0 := by
      rw [dot_instRegret' hx _ _ hx.2, sub_self, dot_zero_right']
    have h2 : ∀ i, x s i * instRegret (u s) (x s) i ≤ 0 := fun i =>
      mul_nonpos_of_nonneg_of_nonpos (hx.1 i) (hz i)
    have h3 := (Finset.sum_eq_zero_iff_of_nonpos fun i _ => h2 i).1 h1
    apply s3
    refine ⟨dot (u s) (x s), funext fun i => ?_⟩
    have h4 := h3 i (Finset.mem_univ i)
    have h5 : 0 < x s i := by rw [a3, i2]; exact hpos i
    have h6 : instRegret (u s) (x s) i = 0 := by
      rcases mul_eq_zero.1 h4 with h | h
      · exact absurd h h5.ne'
      · exact h
    simp only [instRegret] at h6; linarith
  intro hz
  have := ir_mono2' h (s := s + 1) (t := t) (by omega) (by omega)
  rw [hz, l2_zero'] at this
  exact absurd (l2_pos' hnext) (not_lt.2 this)

theorem ireg_nm' (h : IsIRPRMRun true m u rt xt mm r x) (h0 : rt 1 = 0) (hpos : ∀ a, 0 < xt 1 a) :
    NoMovementUntilNonconstant xt mm x u m := by
  refine ⟨hpos, fun t ht => ⟨fun hf => ?_, fun hf => ?_⟩⟩
  · obtain ⟨i1, i2⟩ := ireg_frozen' h h0 ht hf
    obtain ⟨a1, a2, a3⟩ := (h.2.2.2 t ht).1 (by rw [i1]; exact (pp_zero_iff' _).2 fun i => le_rfl)
    exact ⟨a1, by rw [a3, i2], i2⟩
  · exact ((h.2.2.2 t ht).2.1 (ireg_moving' h h0 hpos hf)).1

theorem ireg_rvu' (h : IsIRPRMRun true m u rt xt mm r x) (h0 : rt 1 = 0) :
    RVUBound (stdSimplex ℝ α) xt mm x u := by
  classical
  have hρ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ t, 1 ≤ t → posPart (rt t) ≠ 0 → ρ ≤ l2 (posPart (rt t)) := by
    by_cases hex : ∃ t, 1 ≤ t ∧ posPart (rt t) ≠ 0
    · refine ⟨_, l2_pos' (Nat.find_spec hex).2, fun t ht hp => ?_⟩
      exact ir_mono2' h (Nat.find_spec hex).1 (Nat.find_min' hex ⟨ht, hp⟩)
    · push Not at hex
      exact ⟨1, one_pos, fun t ht hp => absurd (hex t ht) hp⟩
  obtain ⟨ρ, hρ0, hρ⟩ := hρ
  have hn : (0:ℝ) < Fintype.card α := card_sqrt_pos'
  have hN := l2_nonneg' (fun _ : α => (1:ℝ))
  refine ⟨1 + l2 (fun _ : α => (1:ℝ)), by positivity, 1 / (2 * (Fintype.card α : ℝ)) * ρ, by positivity, fun T => ?_⟩
  refine (thm32' true m u rt xt mm r x h T).trans ?_
  have h1 : √(l2 (rt 1) ^ 2 + ∑ t ∈ Finset.Icc 1 T, l2 (instRegret (u t - mm t) (x t)) ^ 2) ≤
      (1 + l2 (fun _ : α => (1:ℝ))) * √(∑ t ∈ Icc 1 T, l2 (u t - mm t) ^ 2) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), h0, l2_zero', Finset.mul_sum]
    have : ∀ t ∈ Icc 1 T, l2 (instRegret (u t - mm t) (x t)) ^ 2 ≤
        (1 + l2 (fun _ : α => (1:ℝ))) ^ 2 * l2 (u t - mm t) ^ 2 := by
      intro t ht
      rw [← mul_pow]
      exact pow_le_pow_left₀ (l2_nonneg' _) (instRegret_le' (ir_mem' h (Finset.mem_Icc.1 ht).1).2 _) 2
    have := Finset.sum_le_sum this
    linarith
  have h2 : 1 / (2 * (Fintype.card α : ℝ)) * ρ * ∑ t ∈ Icc 1 T, l2 (x t - xt t) ^ 2 ≤
      1 / (2 * (Fintype.card α : ℝ)) * ∑ t ∈ Icc 1 T, l2 (posPart (rt t)) * l2 (x t - xt t) ^ 2 := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => ?_
    have ht' := (Finset.mem_Icc.1 ht).1
    by_cases hp : posPart (rt t) = 0
    · rw [((h.2.2.2 t ht').1 hp).2.2, sub_self, l2_zero']; simp
    · exact mul_le_mul_of_nonneg_right (hρ t ht' hp) (sq_nonneg _)
  linarith
end IREG

section FAd
variable {α : Type} [Fintype α]

theorem shift_sum' (F : ℕ → ℝ) (s : ℕ) (hs : 1 ≤ s) (h0 : ∀ t, 1 ≤ t → t < s → F t = 0) (T : ℕ) :
    ∑ t ∈ Icc 1 T, F t = ∑ t ∈ Icc 1 (T + 1 - s), F (t + s - 1) := by
  induction T with
  | zero => have : 0 + 1 - s = 0 := by omega
            rw [this]; simp
  | succ T ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    rcases Nat.lt_or_ge (T + 1) s with h | h
    · rw [h0 _ (by omega) h]
      have e1 : T + 1 - s = 0 := by omega
      have e2 : T + 1 + 1 - s = 0 := by omega
      rw [e1, e2]; simp
    · have e2 : T + 1 + 1 - s = (T + 1 - s) + 1 := by omega
      rw [e2, Finset.sum_Icc_succ_top (by omega)]
      congr 2; omega

theorem first_trig' {u : ℕ → α → ℝ} (h : ¬ ∀ t, 1 ≤ t → IsConstVec (u t)) :
    ∃ s, 1 ≤ s ∧ ¬ IsConstVec (u s) ∧ FrozenBefore u s := by
  classical
  push Not at h
  refine ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2, fun τ h1 h2 => ?_⟩
  by_contra hcon
  exact Nat.find_min h h2 ⟨h1, hcon⟩

theorem frozen_mem' {η₀ : ℝ} {m u xt x : ℕ → α → ℝ} (h : IsFrozenAdOGD η₀ m u xt x) :
    ∀ t, 1 ≤ t → xt t ∈ stdSimplex ℝ α ∧ x t ∈ stdSimplex ℝ α := by
  intro t ht
  by_cases hf : FrozenBefore u t
  · obtain ⟨e1, e2⟩ := h.2.2.1 t ht hf
    rw [e1, e2]; exact ⟨h.1, h.1⟩
  · obtain ⟨s, s1, s2, s3⟩ := first_trig' (u := u) fun hc => hf fun τ h1 _ => hc τ h1
    obtain ⟨η, -, hrun⟩ := h.2.2.2 s s1 s2 s3
    have hst : s < t := by
      by_contra hcon
      exact hf fun τ h1 h2 => s3 τ h1 (by omega)
    have := hrun.2.2.2 (t - s) (by omega)
    have e : t - s + 1 + s - 1 = t := by omega
    simp only [shiftFrom, e] at this
    exact ⟨this.1.1, this.2.1⟩

theorem frozen_ad' [Nonempty α] {η₀ B M : ℝ} (hη₀ : 0 < η₀) {m u xt x : ℕ → α → ℝ} (h : IsFrozenAdOGD η₀ m u xt x)
    (hm : ∀ t, 1 ≤ t → FrozenBefore u t → m t = 0) (hB : ∀ t, 1 ≤ t → l2 (u t - m t) ≤ B)
    (hM : ∀ t, 1 ≤ t → l2 (m t) ≤ M) :
    (∃ C : ℝ, 0 < C ∧ ∃ β : ℝ, 0 < β ∧ ∀ T, regret (stdSimplex ℝ α) x u T ≤
      C * √(∑ t ∈ Icc 1 T, l2 (u t - m t) ^ 2) -
        β * (∑ t ∈ Icc 1 T, l2 (x t - xt t) ^ 2 + ∑ t ∈ Icc 1 T, l2 (x t - xt (t + 1)) ^ 2)) ∧
    OneStepImprovement (stdSimplex ℝ α) xt m x u := by
  have hmem := frozen_mem' h
  have hne : (stdSimplex ℝ α).Nonempty := ⟨_, h.1⟩
  have hB0 : 0 ≤ B := (l2_nonneg' _).trans (hB 1 le_rfl)
  have hM0 : 0 ≤ M := (l2_nonneg' _).trans (hM 1 le_rfl)
  set Δ := stdSimplex ℝ α with hΔ
  have hΔk : IsCompact Δ := isCompact_stdSimplex ℝ α
  have hΔc : Convex ℝ Δ := convex_stdSimplex ℝ α
  have hD0 : 0 ≤ diamConst Δ := diam_nonneg' hΔk hne
  by_cases hc : ∀ t, 1 ≤ t → IsConstVec (u t)
  · have hfr : ∀ t, FrozenBefore u t := fun t τ h1 _ => hc τ h1
    constructor
    · refine ⟨1, one_pos, 1, one_pos, fun T => ?_⟩
      have z1 : ∑ t ∈ Icc 1 T, l2 (x t - xt t) ^ 2 = 0 := Finset.sum_eq_zero fun t ht => by
        obtain ⟨e1, e2⟩ := h.2.2.1 t (Finset.mem_Icc.1 ht).1 (hfr t)
        rw [e1, e2, sub_self, l2_zero']; norm_num
      have z2 : ∑ t ∈ Icc 1 T, l2 (x t - xt (t + 1)) ^ 2 = 0 := Finset.sum_eq_zero fun t ht => by
        obtain ⟨e1, e2⟩ := h.2.2.1 t (Finset.mem_Icc.1 ht).1 (hfr t)
        obtain ⟨e3, e4⟩ := h.2.2.1 (t + 1) (by omega) (hfr _)
        rw [e2, e3, sub_self, l2_zero']; norm_num
      rw [z1, z2]
      have := const_regret' (fun t ht => (hmem t ht).2) hc T
      have := Real.sqrt_nonneg (∑ t ∈ Icc 1 T, l2 (u t - m t) ^ 2)
      linarith
    · refine ⟨1, one_pos, fun T t ht _ => ?_⟩
      rw [one_mul]
      refine sup_le' (f := fun x' => dot (m t) (x' - xt t)) hne fun z _ => ?_
      rw [hm t ht (hfr t), dot_zero_left']
      exact mul_nonneg (l2_nonneg' _) (Real.sqrt_nonneg _)
  · obtain ⟨s, s1, s2, s3⟩ := first_trig' hc
    obtain ⟨η, hrate, hrun⟩ := h.2.2.2 s s1 s2 s3
    have hms : m s = 0 := hm s s1 s3
    have hus : u s ≠ 0 := fun h0 => s2 ⟨0, by rw [h0]; rfl⟩
    have e1s : 1 + s - 1 = s := by omega
    have hδ : 0 < l2 (shiftFrom u s 1 - shiftFrom m s 1) := by
      simp only [shiftFrom, e1s, hms, sub_zero]; exact l2_pos' hus
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := rate' hη₀ hδ hrate
    set δ := l2 (shiftFrom u s 1 - shiftFrom m s 1) with hδd
    have hfr : ∀ t, 1 ≤ t → t ≤ s → FrozenBefore u t := fun t _ hts τ h1 h2 => s3 τ h1 (by omega)
    have zero1 : ∀ t, 1 ≤ t → t < s → l2 (x t - xt t) ^ 2 = 0 := fun t ht hts => by
      obtain ⟨e1, e2⟩ := h.2.2.1 t ht (hfr t ht hts.le)
      rw [e1, e2, sub_self, l2_zero']; norm_num
    have zero2 : ∀ t, 1 ≤ t → t < s → l2 (x t - xt (t + 1)) ^ 2 = 0 := fun t ht hts => by
      obtain ⟨e1, e2⟩ := h.2.2.1 t ht (hfr t ht hts.le)
      obtain ⟨e3, e4⟩ := h.2.2.1 (t + 1) (by omega) (hfr _ (by omega) hts)
      rw [e2, e3, sub_self, l2_zero']; norm_num
    -- the shifted misprediction sum is below the full one
    have mis_le : ∀ T, s ≤ T → ∑ t ∈ Icc 1 (T + 1 - s), l2 (shiftFrom u s t - shiftFrom m s t) ^ 2 ≤
        ∑ t ∈ Icc 1 T, l2 (u t - m t) ^ 2 := by
      intro T hT
      have := shift_sum' (fun t => if t < s then 0 else l2 (u t - m t) ^ 2) s s1
        (fun t _ hts => if_pos hts) T
      have e : ∑ t ∈ Icc 1 (T + 1 - s), l2 (shiftFrom u s t - shiftFrom m s t) ^ 2 =
          ∑ t ∈ Icc 1 (T + 1 - s), (fun t => if t < s then 0 else l2 (u t - m t) ^ 2) (t + s - 1) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have := (Finset.mem_Icc.1 ht).1
        simp only [shiftFrom]
        rw [if_neg (by omega)]
      rw [e, ← this]
      refine Finset.sum_le_sum fun t _ => ?_
      split_ifs
      · exact sq_nonneg _
      · exact le_rfl
    constructor
    · have hCpos : 0 < 3 * η₀ * B / δ + diamConst Δ ^ 2 / η₀ + 1 := by positivity
      refine ⟨3 * η₀ * B / δ + diamConst Δ ^ 2 / η₀ + 1, hCpos, δ / (2 * η₀), by positivity, fun T => ?_⟩
      have hsq := Real.sqrt_nonneg (∑ t ∈ Icc 1 T, l2 (u t - m t) ^ 2)
      rcases Nat.lt_or_ge T s with hT | hT
      · have z1 : ∑ t ∈ Icc 1 T, l2 (x t - xt t) ^ 2 = 0 := Finset.sum_eq_zero fun t ht => by
          have := Finset.mem_Icc.1 ht; exact zero1 t this.1 (by omega)
        have z2 : ∑ t ∈ Icc 1 T, l2 (x t - xt (t + 1)) ^ 2 = 0 := Finset.sum_eq_zero fun t ht => by
          have := Finset.mem_Icc.1 ht; exact zero2 t this.1 (by omega)
        rw [z1, z2]
        have : regret Δ x u T ≤ 0 := by
          refine regret_le' hne _ _ _ fun z hz => le_of_eq (Finset.sum_eq_zero fun t ht => ?_)
          have ht' := Finset.mem_Icc.1 ht
          rw [dot_comm']; exact const_dot' (s3 t ht'.1 (by omega)) hz (hmem t ht'.1).2
        have := mul_nonneg hCpos.le hsq
        linarith
      · have hT' : 1 ≤ T + 1 - s := by omega
        have hB' : ∀ t, 1 ≤ t → l2 (shiftFrom u s t - shiftFrom m s t) ≤ B := fun t ht =>
          hB (t + s - 1) (by omega)
        have a1 := (thmA1a' hΔc hΔk hne r2 r3 hrun hT').trans
          (thmA1b' (xt := shiftFrom xt s) (x := shiftFrom x s) hΔc hΔk hne
            (B := B) hB' hη₀ hδ hrate hT')
        rw [← hδd] at a1
        have d1 : ∑ t ∈ Icc 1 (T + 1 - s), l2 (shiftFrom x s t - shiftFrom xt s t) ^ 2 =
            ∑ t ∈ Icc 1 T, l2 (x t - xt t) ^ 2 :=
          (shift_sum' (fun t => l2 (x t - xt t) ^ 2) s s1 zero1 T).symm
        have d2 : ∑ t ∈ Icc 1 (T + 1 - s), l2 (shiftFrom x s t - shiftFrom xt s (t + 1)) ^ 2 =
            ∑ t ∈ Icc 1 T, l2 (x t - xt (t + 1)) ^ 2 := by
          rw [shift_sum' (fun t => l2 (x t - xt (t + 1)) ^ 2) s s1 zero2 T]
          refine Finset.sum_congr rfl fun t ht => ?_
          have := (Finset.mem_Icc.1 ht).1
          have e : t + 1 + s - 1 = t + s - 1 + 1 := by omega
          simp only [shiftFrom, e]
        rw [d1, d2] at a1
        have a2 : regret Δ x u T ≤ regret Δ (shiftFrom x s) (shiftFrom u s) (T + 1 - s) := by
          refine regret_le' hne _ _ _ fun z hz => ?_
          rw [shift_sum' (fun t => dot (z - x t) (u t)) s s1 (fun t ht hts => by
            rw [dot_comm']; exact const_dot' (s3 t ht hts) hz (hmem t ht).2) T]
          exact le_regret' hΔk (shiftFrom x s) (shiftFrom u s) (T + 1 - s) hz
        have a3 := Real.sqrt_le_sqrt (mis_le T hT)
        have hc0 : 0 ≤ 3 * η₀ * B / δ + diamConst Δ ^ 2 / η₀ := by positivity
        have a4 := mul_le_mul_of_nonneg_left a3 hc0
        have e : (3 * η₀ * B / δ + diamConst Δ ^ 2 / η₀ + 1) * √(∑ t ∈ Icc 1 T, l2 (u t - m t) ^ 2) =
          (3 * η₀ * B / δ + diamConst Δ ^ 2 / η₀) * √(∑ t ∈ Icc 1 T, l2 (u t - m t) ^ 2) +
            √(∑ t ∈ Icc 1 T, l2 (u t - m t) ^ 2) := by ring
        rw [e]; linarith
    · set K := diamConst Δ / η₀ + M / δ + 1 with hK
      have hK0 : 0 < K := by positivity
      refine ⟨1 / K, by positivity, fun T t ht htT => ?_⟩
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hK0]
      have hd := l2_nonneg' (x t - xt t)
      have hsq := Real.sqrt_nonneg (∑ τ ∈ Icc 1 T, l2 (u τ - m τ) ^ 2)
      refine sup_le' (f := fun x' => dot (m t) (x' - xt t)) hne fun z hz => ?_
      rcases Nat.lt_or_ge s t with hts | hts
      · have ht1 : 1 ≤ t + 1 - s := by omega
        have et : t + 1 - s + s - 1 = t := by omega
        have p1 := (ad_proj' r2 hrun ht1).2
        have b1 := lemD1' hΔc hΔk (r2 _ ht1) p1 hz
        simp only [shiftFrom, et] at b1
        have b2 := r4 _ ht1
        rw [← mis_eq'] at b2
        have b3 : √(∑ τ ∈ Icc 1 (t + 1 - s), l2 (shiftFrom u s τ - shiftFrom m s τ) ^ 2) ≤
            √(∑ τ ∈ Icc 1 T, l2 (u τ - m τ) ^ 2) := by
          apply Real.sqrt_le_sqrt
          refine (mis_le t hts.le).trans ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl htT)
            fun _ _ _ => sq_nonneg _
        have b4 := r1 (t + 1 - s + 1) (by omega)
        rw [← mis_eq'] at b4
        set Q := √(∑ τ ∈ Icc 1 T, l2 (u τ - m τ) ^ 2)
        have b5 : δ ≤ Q := b4.trans b3
        have b6 : diamConst Δ / η (t + 1 - s) ≤ diamConst Δ / η₀ * Q := by
          calc _ = diamConst Δ * (1 / η (t + 1 - s)) := by ring
            _ ≤ diamConst Δ * (Q / η₀) := by
              apply mul_le_mul_of_nonneg_left _ hD0
              exact b2.trans (div_le_div_of_nonneg_right b3 hη₀.le)
            _ = _ := by ring
        have b7 : dot (m t) (x t - xt t) ≤ M / δ * Q * l2 (x t - xt t) := by
          refine (dot_le' _ _).trans (mul_le_mul_of_nonneg_right ?_ hd)
          calc l2 (m t) ≤ M := hM t ht
            _ = M / δ * δ := by field_simp
            _ ≤ M / δ * Q := mul_le_mul_of_nonneg_left b5 (by positivity)
        have b8 := mul_le_mul_of_nonneg_right b6 hd
        have e : dot (m t) (z - xt t) = dot (m t) (z - x t) + dot (m t) (x t - xt t) := by
          simp only [dot_sub_right']; ring
        have b9 : 0 ≤ l2 (x t - xt t) * Q := mul_nonneg hd hsq
        have e2 : l2 (x t - xt t) * Q * K = diamConst Δ / η₀ * Q * l2 (x t - xt t) +
          M / δ * Q * l2 (x t - xt t) + l2 (x t - xt t) * Q := by rw [hK]; ring
        rw [e, e2]; linarith
      · rw [hm t ht (hfr t ht hts), dot_zero_left']
        positivity
end FAd
end ScaleInvRM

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

section
open Finset DilatableEntropy
namespace ScaleInvRM

section FP
variable {α : Type} [Fintype α]

theorem fp_frozen' {u f : ℕ → α → ℝ} {t : ℕ} (h : FrozenBefore u t) : frozenPrediction u f t = 0 := by
  unfold frozenPrediction; rw [if_pos h]
theorem fp_moving' {u f : ℕ → α → ℝ} {t : ℕ} (h : ¬ FrozenBefore u t) : frozenPrediction u f t = f t := by
  unfold frozenPrediction; rw [if_neg h]
theorem fp_bound' {u f : ℕ → α → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ t, 2 ≤ t → l2 (f t) ≤ M) (t : ℕ) (ht : 1 ≤ t) :
    l2 (frozenPrediction u f t) ≤ M := by
  by_cases h : FrozenBefore u t
  · rw [fp_frozen' h, l2_zero']; exact hM
  · rw [fp_moving' h]
    apply hf
    by_contra hcon
    exact h fun τ h1 h2 => by omega

theorem fp_nm' {η₀ : ℝ} {u xt x f : ℕ → α → ℝ} (h : IsFrozenAdOGD η₀ (frozenPrediction u f) u xt x) :
    NoMovementUntilNonconstant xt (frozenPrediction u f) x u f :=
  ⟨h.2.1, fun t ht => ⟨fun hf => ⟨fp_frozen' hf, (h.2.2.1 t ht hf).2, (h.2.2.1 t ht hf).1⟩,
    fun hf => fp_moving' hf⟩⟩

theorem fp_agent' [Nonempty α] {η₀ M : ℝ} (h0 : 0 < η₀) (hM : 0 ≤ M) {u xt x f : ℕ → α → ℝ}
    (h : IsFrozenAdOGD η₀ (frozenPrediction u f) u xt x)
    (hu : ∀ t, 1 ≤ t → l2 (u t) ≤ M) (hf : ∀ t, 2 ≤ t → l2 (f t) ≤ M) :
    (∃ C : ℝ, 0 < C ∧ ∃ β : ℝ, 0 < β ∧ ∀ T, regret (stdSimplex ℝ α) x u T ≤
      C * √(∑ t ∈ Icc 1 T, l2 (u t - frozenPrediction u f t) ^ 2) -
        β * (∑ t ∈ Icc 1 T, l2 (x t - xt t) ^ 2 + ∑ t ∈ Icc 1 T, l2 (x t - xt (t + 1)) ^ 2)) ∧
    OneStepImprovement (stdSimplex ℝ α) xt (frozenPrediction u f) x u :=
  frozen_ad' (B := M + M) (M := M) h0 h (fun _ _ hfr => fp_frozen' hfr)
    (fun t ht => (l2_sub_le' _ _).trans (add_le_add (hu t ht) (fp_bound' hM hf t ht))) (fp_bound' hM hf)

theorem rvu_of' {xt m x u : ℕ → α → ℝ}
    (h : ∃ C : ℝ, 0 < C ∧ ∃ β : ℝ, 0 < β ∧ ∀ T, regret (stdSimplex ℝ α) x u T ≤
      C * √(∑ t ∈ Icc 1 T, l2 (u t - m t) ^ 2) -
        β * (∑ t ∈ Icc 1 T, l2 (x t - xt t) ^ 2 + ∑ t ∈ Icc 1 T, l2 (x t - xt (t + 1)) ^ 2)) :
    RVUBound (stdSimplex ℝ α) xt m x u := by
  obtain ⟨C, hC, β, hβ, h⟩ := h
  refine ⟨C, hC, β, hβ, fun T => (h T).trans ?_⟩
  have : 0 ≤ β * ∑ t ∈ Icc 1 T, l2 (x t - xt (t + 1)) ^ 2 :=
    mul_nonneg hβ.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  linarith

/-- the second-order path term vanishes if every utility is constant -/
theorem fp_D' {η₀ : ℝ} {u xt x f : ℕ → α → ℝ} (h : IsFrozenAdOGD η₀ (frozenPrediction u f) u xt x)
    (hc : ∀ t, 1 ≤ t → IsConstVec (u t)) (T : ℕ) :
    ∑ t ∈ Icc 1 T, l2 (x t - xt t) ^ 2 + ∑ t ∈ Icc 1 T, l2 (x t - xt (t + 1)) ^ 2 = 0 := by
  have hfr : ∀ t, FrozenBefore u t := fun t τ h1 _ => hc τ h1
  have z1 : ∑ t ∈ Icc 1 T, l2 (x t - xt t) ^ 2 = 0 := Finset.sum_eq_zero fun t ht => by
    obtain ⟨e1, e2⟩ := h.2.2.1 t (Finset.mem_Icc.1 ht).1 (hfr t)
    rw [e1, e2, sub_self, l2_zero']; norm_num
  have z2 : ∑ t ∈ Icc 1 T, l2 (x t - xt (t + 1)) ^ 2 = 0 := Finset.sum_eq_zero fun t ht => by
    obtain ⟨e1, e2⟩ := h.2.2.1 t (Finset.mem_Icc.1 ht).1 (hfr t)
    obtain ⟨e3, e4⟩ := h.2.2.1 (t + 1) (by omega) (hfr _)
    rw [e2, e3, sub_self, l2_zero']; norm_num
  rw [z1, z2, add_zero]

/-- the shifted term `‖x(t-1) - x̃(t)‖²` for `t ≥ 2` -/
theorem shift_le' (h : ℕ → ℝ) (h0 : ∀ t, 0 ≤ h t) (T : ℕ) :
    ∑ t ∈ Icc 1 T, (if 2 ≤ t then h (t - 1) else 0) ≤ ∑ t ∈ Icc 1 T, h t := by
  have key : ∑ t ∈ Icc 1 T, (if 2 ≤ t then h (t - 1) else 0) + (if 1 ≤ T then h T else 0) ≤ ∑ t ∈ Icc 1 T, h t := by
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), if_pos (show 1 ≤ T + 1 by omega)]
      have e : (if 2 ≤ T + 1 then h (T + 1 - 1) else 0) = if 1 ≤ T then h T else 0 := by
        by_cases hT : 1 ≤ T
        · rw [if_pos hT, if_pos (by omega)]; rfl
        · rw [if_neg hT, if_neg (by omega)]
      rw [e]; linarith
  have : 0 ≤ (if 1 ≤ T then h T else 0) := by split_ifs; exacts [h0 T, le_rfl]
  linarith
end FP

section Opt
/-- total second-order path of one agent -/
noncomputable def mvD {α : Type} [Fintype α] (x xt : ℕ → α → ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ Icc 1 T, l2 (x t - xt t) ^ 2 + ∑ t ∈ Icc 1 T, l2 (x t - xt (t + 1)) ^ 2
/-- per-round movement of one agent -/
noncomputable def mvC {α : Type} [Fintype α] (x xt : ℕ → α → ℝ) (t : ℕ) : ℝ :=
  l2 (x t - xt t) ^ 2 + (if 2 ≤ t then l2 (x (t - 1) - xt (t - 1 + 1)) ^ 2 else 0)

theorem mvD_nonneg {α : Type} [Fintype α] (x xt : ℕ → α → ℝ) (T : ℕ) : 0 ≤ mvD x xt T :=
  add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
theorem mvC_nonneg {α : Type} [Fintype α] (x xt : ℕ → α → ℝ) (t : ℕ) : 0 ≤ mvC x xt t := by
  unfold mvC; split_ifs <;> positivity
theorem mvC_sum {α : Type} [Fintype α] (x xt : ℕ → α → ℝ) (T : ℕ) :
    ∑ t ∈ Icc 1 T, mvC x xt t ≤ mvD x xt T := by
  unfold mvC mvD
  rw [Finset.sum_add_distrib]
  have := shift_le' (fun t => l2 (x t - xt (t + 1)) ^ 2) (fun _ => sq_nonneg _) T
  linarith
theorem mvC_step {α : Type} [Fintype α] (x xt : ℕ → α → ℝ) {t : ℕ} (ht : 2 ≤ t) :
    l2 (x t - x (t - 1)) ^ 2 ≤ 2 * mvC x xt t := by
  have e : t - 1 + 1 = t := by omega
  unfold mvC; rw [if_pos ht, e]; exact sq_young' _ _ _

variable {J₁ J₂ : Type} [Fintype J₁] [Fintype J₂] {B₁ : J₁ → Type} {B₂ : J₂ → Type}
  [∀ j, Fintype (B₁ j)] [∀ j, Fintype (B₂ j)]

theorem opt_g' (x₁ xt₁ : ℕ → ∀ j, B₁ j → ℝ) (x₂ xt₂ : ℕ → ∀ j, B₂ j → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    ∃ g : ℕ → ℝ, (∀ t, 0 ≤ g t) ∧
      (∀ t, 2 ≤ t → L * (∑ j, l2 (x₁ t j - x₁ (t - 1) j) ^ 2 + ∑ j, l2 (x₂ t j - x₂ (t - 1) j) ^ 2) ≤ g t) ∧
      ∀ T, ∑ t ∈ Icc 1 T, g t ≤ (2 * L) * (∑ j, mvD (fun t => x₁ t j) (fun t => xt₁ t j) T +
        ∑ j, mvD (fun t => x₂ t j) (fun t => xt₂ t j) T) := by
  have hL2 : 0 ≤ 2 * L := by positivity
  refine ⟨fun t => (2 * L) * (∑ j, mvC (fun t => x₁ t j) (fun t => xt₁ t j) t +
        ∑ j, mvC (fun t => x₂ t j) (fun t => xt₂ t j) t), fun t => ?_, fun t ht => ?_, fun T => ?_⟩
  · exact mul_nonneg hL2 (add_nonneg (Finset.sum_nonneg fun j _ => mvC_nonneg _ _ t)
      (Finset.sum_nonneg fun j _ => mvC_nonneg _ _ t))
  · have s1 : ∑ j, l2 (x₁ t j - x₁ (t - 1) j) ^ 2 ≤ 2 * ∑ j, mvC (fun t => x₁ t j) (fun t => xt₁ t j) t := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => mvC_step (fun t => x₁ t j) (fun t => xt₁ t j) ht
    have s2 : ∑ j, l2 (x₂ t j - x₂ (t - 1) j) ^ 2 ≤ 2 * ∑ j, mvC (fun t => x₂ t j) (fun t => xt₂ t j) t := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => mvC_step (fun t => x₂ t j) (fun t => xt₂ t j) ht
    refine (mul_le_mul_of_nonneg_left (add_le_add s1 s2) hL).trans (le_of_eq ?_)
    ring
  · rw [swap_sum']
    exact mul_le_mul_of_nonneg_left (add_le_add (Finset.sum_le_sum fun j _ => mvC_sum _ _ T)
      (Finset.sum_le_sum fun j _ => mvC_sum _ _ T)) hL2

variable {α : Type} [Fintype α]

/-- one agent of the optimistic setup: RVU bound in terms of the total movement -/
theorem opt_rvu' [Nonempty α] {η₀ M : ℝ} (h0 : 0 < η₀) (hM : 0 ≤ M) {u xt x f : ℕ → α → ℝ}
    (h : IsFrozenAdOGD η₀ (frozenPrediction u f) u xt x)
    (hu : ∀ t, 1 ≤ t → l2 (u t) ≤ M) (hf : ∀ t, 2 ≤ t → l2 (f t) ≤ M)
    {g W : ℕ → ℝ} (hg : ∀ t, 0 ≤ g t) (hfg : ∀ t, 2 ≤ t → l2 (u t - f t) ^ 2 ≤ g t)
    (hW : ∀ T, ∑ t ∈ Icc 1 T, g t ≤ W T) :
    ∃ C K β : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ 0 < β ∧ ∀ T, 1 ≤ T →
      regret (stdSimplex ℝ α) x u T ≤ C * √(K + W T) - β * mvD x xt T := by
  obtain ⟨C, hC, β, hβ, hR⟩ := (fp_agent' h0 hM h hu hf).1
  obtain ⟨K, hK, h3⟩ := agent_rvu' (g := g) (f := f) (m := frozenPrediction u f) hg
    (fun t ht => (frozen_mem' h t ht).2)
    (fun t _ hf => fp_moving' hf) hfg (D := mvD x xt) (fun hc T => fp_D' h hc T) hC.le (fun T _ => hR T)
  refine ⟨C, K, β, hC.le, hK, hβ, fun T hT => (h3 T hT).trans ?_⟩
  have := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (add_le_add_right (hW T) K)) hC.le
  linarith

/-- one agent of the optimistic setup: summable gap bounds -/
theorem opt_gap' [Nonempty α] {η₀ M : ℝ} (h0 : 0 < η₀) (hM : 0 ≤ M) {u xt x f : ℕ → α → ℝ}
    (h : IsFrozenAdOGD η₀ (frozenPrediction u f) u xt x)
    (hu : ∀ t, 1 ≤ t → l2 (u t) ≤ M) (hf : ∀ t, 2 ≤ t → l2 (f t) ≤ M)
    {g : ℕ → ℝ} (hg : ∀ t, 0 ≤ g t) (hfg : ∀ t, 2 ≤ t → l2 (u t - f t) ^ 2 ≤ g t)
    {G S : ℝ} (hG : ∀ T, ∑ t ∈ Icc 1 T, g t ≤ G) (hS : ∀ T, mvD x xt T ≤ S) :
    ∃ b : ℕ → ℝ, (∀ t, 0 ≤ b t) ∧ (∀ t, 1 ≤ t → ∀ z ∈ stdSimplex ℝ α, dot (u t) (z - x t) ≤ b t) ∧
      ∃ Q : ℝ, ∀ T, ∑ t ∈ Icc 1 T, b t ^ 2 ≤ Q := by
  refine agent_gap2' (M := M) (S := S) (f := f) (m := frozenPrediction u f) hg
    (fun t ht => (frozen_mem' h t ht).2) (fun t _ hf => fp_moving' hf) hfg (fp_agent' h0 hM h hu hf).2
    (fp_bound' hM hf) hG (fun T => ?_)
  have h1 := hS T
  have h2 : 0 ≤ ∑ t ∈ Icc 1 T, l2 (x t - xt (t + 1)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold mvD at h1; linarith
end Opt

section C63
variable {P₁ P₂ : SeqDecisionProblem} {A : Matrix (Seq P₁) (Seq P₂) ℝ}

/-- conclusion of Corollary 6.3 -/
def Concl63 (P₁ P₂ : SeqDecisionProblem) (A : Matrix (Seq P₁) (Seq P₂) ℝ)
    (x₁ : ℕ → Behavioral P₁) (x₂ : ℕ → Behavioral P₂) : Prop :=
    (∃ C : ℝ, ∀ T : ℕ, 1 ≤ T →
      (∀ j : P₁.J, cfRegret P₁ (fun t => cfUtil₁ P₁ P₂ A (x₁ t) (x₂ t)) x₁ j T ≤ C) ∧
      (∀ j : P₂.J, cfRegret P₂ (fun t => cfUtil₂ P₁ P₂ A (x₁ t) (x₂ t)) x₂ j T ≤ C) ∧
      nashGap P₁ P₂ A (avgSeqForm P₁ x₁ T) (avgSeqForm P₂ x₂ T) ≤ C / T) ∧
    (∃ C' : ℝ, ∀ T : ℕ, 1 ≤ T → ∃ t : ℕ, 1 ≤ t ∧ t ≤ T ∧
      nashGap P₁ P₂ A (seqForm P₁ (x₁ t)) (seqForm P₂ (x₂ t)) ≤ C' / Real.sqrt T)

theorem c63_ireg' (hNE : HasFullReachNash P₁ P₂ A) {xt₁ x₁ : ℕ → Behavioral P₁} {xt₂ x₂ : ℕ → Behavioral P₂}
    (h : IsCFRIREGRun P₁ P₂ A xt₁ x₁ xt₂ x₂) : Concl63 P₁ P₂ A x₁ x₂ := by
  obtain ⟨h1, h2⟩ := h
  choose rt₁ mm₁ r₁ run₁ z₁ p₁ using h1
  choose rt₂ mm₂ r₂ run₂ z₂ p₂ using h2
  obtain ⟨L, M, hL, hM, hlip, hbd⟩ := unif_lip' P₁ P₂ A
  have hX : ∀ t : ℕ, 1 ≤ t → IsBehavioral P₁ (xt₁ t) ∧ IsBehavioral P₁ (x₁ t) ∧
      IsBehavioral P₂ (xt₂ t) ∧ IsBehavioral P₂ (x₂ t) := fun t ht =>
    ⟨fun j => (ir_mem' (run₁ j) ht).1, fun j => (ir_mem' (run₁ j) ht).2,
      fun j => (ir_mem' (run₂ j) ht).1, fun j => (ir_mem' (run₂ j) ht).2⟩
  have key := thm62' hNE xt₁ (fun t j => mm₁ j t) x₁ xt₂ (fun t j => mm₂ j t) x₂ hX
    (fun j => ireg_rvu' (run₁ j) (z₁ j)) (fun j => ireg_rvu' (run₂ j) (z₂ j))
    (fun j => ireg_nm' (run₁ j) (z₁ j) (p₁ j)) (fun j => ireg_nm' (run₂ j) (z₂ j) (p₂ j))
  exact ⟨key.1, key.2
    (fun j => lemD2' (run₁ j) (z₁ j) ⟨M, fun t ht => (hbd _ _ (hX t ht).1 (hX t ht).2.2.1).1 j⟩)
    (fun j => lemD2' (run₂ j) (z₂ j) ⟨M, fun t ht => (hbd _ _ (hX t ht).1 (hX t ht).2.2.1).2 j⟩)⟩

theorem c63_eg' (hNE : HasFullReachNash P₁ P₂ A) {η₁ : P₁.J → ℝ} {η₂ : P₂.J → ℝ}
    (hη₁ : ∀ j, 0 < η₁ j) (hη₂ : ∀ j, 0 < η₂ j)
    {xt₁ x₁ : ℕ → Behavioral P₁} {xt₂ x₂ : ℕ → Behavioral P₂}
    (h : IsCFRAdOGDExtraGradRun P₁ P₂ A η₁ η₂ xt₁ x₁ xt₂ x₂) : Concl63 P₁ P₂ A x₁ x₂ := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨L, M, hL, hM, hlip, hbd⟩ := unif_lip' P₁ P₂ A
  have hX : ∀ t : ℕ, 1 ≤ t → IsBehavioral P₁ (xt₁ t) ∧ IsBehavioral P₁ (x₁ t) ∧
      IsBehavioral P₂ (xt₂ t) ∧ IsBehavioral P₂ (x₂ t) := fun t ht =>
    ⟨fun j => (frozen_mem' (h1 j) t ht).1, fun j => (frozen_mem' (h1 j) t ht).2,
      fun j => (frozen_mem' (h2 j) t ht).1, fun j => (frozen_mem' (h2 j) t ht).2⟩
  have a1 := fun j => fp_agent' (hη₁ j) hM (h1 j)
    (fun t ht => (hbd _ _ (hX t ht).2.1 (hX t ht).2.2.2).1 j)
    (fun t ht => (hbd _ _ (hX t (by omega)).1 (hX t (by omega)).2.2.1).1 j)
  have a2 := fun j => fp_agent' (hη₂ j) hM (h2 j)
    (fun t ht => (hbd _ _ (hX t ht).2.1 (hX t ht).2.2.2).2 j)
    (fun t ht => (hbd _ _ (hX t (by omega)).1 (hX t (by omega)).2.2.1).2 j)
  have key := thm62' hNE xt₁
    (fun t j => frozenPrediction (fun t => cfUtil₁ P₁ P₂ A (x₁ t) (x₂ t) j)
      (fun t => cfUtil₁ P₁ P₂ A (xt₁ t) (xt₂ t) j) t) x₁ xt₂
    (fun t j => frozenPrediction (fun t => cfUtil₂ P₁ P₂ A (x₁ t) (x₂ t) j)
      (fun t => cfUtil₂ P₁ P₂ A (xt₁ t) (xt₂ t) j) t) x₂ hX
    (fun j => rvu_of' (a1 j).1) (fun j => rvu_of' (a2 j).1)
    (fun j => fp_nm' (h1 j)) (fun j => fp_nm' (h2 j))
  exact ⟨key.1, key.2 (fun j => (a1 j).2) (fun j => (a2 j).2)⟩

theorem c63_opt' (hNE : HasFullReachNash P₁ P₂ A) {η₁ : P₁.J → ℝ} {η₂ : P₂.J → ℝ}
    (hη₁ : ∀ j, 0 < η₁ j) (hη₂ : ∀ j, 0 < η₂ j)
    {xt₁ x₁ : ℕ → Behavioral P₁} {xt₂ x₂ : ℕ → Behavioral P₂}
    (h : IsCFRAdOGDOptimisticRun P₁ P₂ A η₁ η₂ xt₁ x₁ xt₂ x₂) : Concl63 P₁ P₂ A x₁ x₂ := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨L, M, hL, hM, hlip, hbd⟩ := unif_lip' P₁ P₂ A
  have hX : ∀ t : ℕ, 1 ≤ t → IsBehavioral P₁ (x₁ t) ∧ IsBehavioral P₂ (x₂ t) := fun t ht =>
    ⟨fun j => (frozen_mem' (h1 j) t ht).2, fun j => (frozen_mem' (h2 j) t ht).2⟩
  obtain ⟨g, hg0, step, hgs⟩ := opt_g' x₁ xt₁ x₂ xt₂ hL
  have hl := fun t (ht : 2 ≤ t) => hlip _ _ _ _ (hX t (by omega)).1 (hX t (by omega)).2
    (hX (t - 1) (by omega)).1 (hX (t - 1) (by omega)).2
  have bu1 : ∀ j t, 1 ≤ t → l2 (cfUtil₁ P₁ P₂ A (x₁ t) (x₂ t) j) ≤ M :=
    fun j t ht => (hbd _ _ (hX t ht).1 (hX t ht).2).1 j
  have bu2 : ∀ j t, 1 ≤ t → l2 (cfUtil₂ P₁ P₂ A (x₁ t) (x₂ t) j) ≤ M :=
    fun j t ht => (hbd _ _ (hX t ht).1 (hX t ht).2).2 j
  have hL2 : 0 ≤ 2 * L := by positivity
  obtain ⟨⟨S, hS0, hS⟩, hfirst⟩ := efg_final' (A := A) (x₁ := x₁) (x₂ := x₂) hNE hX
    (D₁ := fun j => mvD (fun t => x₁ t j) (fun t => xt₁ t j))
    (D₂ := fun j => mvD (fun t => x₂ t j) (fun t => xt₂ t j))
    (fun j T => mvD_nonneg _ _ T) (fun j T => mvD_nonneg _ _ T) hL2
    (fun j => opt_rvu' (hη₁ j) hM (h1 j) (bu1 j) (fun t ht => bu1 j (t - 1) (by omega)) hg0
      (fun t ht => ((hl t ht).1 j).trans (step t ht)) hgs)
    (fun j => opt_rvu' (hη₂ j) hM (h2 j) (bu2 j) (fun t ht => bu2 j (t - 1) (by omega)) hg0
      (fun t ht => ((hl t ht).2 j).trans (step t ht)) hgs)
  refine ⟨hfirst, ?_⟩
  have hST : ∀ T, ∑ j, mvD (fun t => x₁ t j) (fun t => xt₁ t j) T +
      ∑ j, mvD (fun t => x₂ t j) (fun t => xt₂ t j) T ≤ S := by
    intro T
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simpa [mvD] using hS0
    · exact hS T hT
  have hG : ∀ T, ∑ t ∈ Icc 1 T, g t ≤ (2 * L) * S := fun T =>
    (hgs T).trans (mul_le_mul_of_nonneg_left (hST T) hL2)
  have n1 : ∀ T, 0 ≤ ∑ j, mvD (fun t => x₁ t j) (fun t => xt₁ t j) T :=
    fun T => Finset.sum_nonneg fun j _ => mvD_nonneg _ _ T
  have n2 : ∀ T, 0 ≤ ∑ j, mvD (fun t => x₂ t j) (fun t => xt₂ t j) T :=
    fun T => Finset.sum_nonneg fun j _ => mvD_nonneg _ _ T
  have S1 : ∀ j T, mvD (fun t => x₁ t j) (fun t => xt₁ t j) T ≤ S := fun j T => by
    have := Finset.single_le_sum (f := fun j => mvD (fun t => x₁ t j) (fun t => xt₁ t j) T)
      (fun j _ => mvD_nonneg _ _ T) (Finset.mem_univ j)
    have := hST T; have := n2 T; linarith
  have S2 : ∀ j T, mvD (fun t => x₂ t j) (fun t => xt₂ t j) T ≤ S := fun j T => by
    have := Finset.single_le_sum (f := fun j => mvD (fun t => x₂ t j) (fun t => xt₂ t j) T)
      (fun j _ => mvD_nonneg _ _ T) (Finset.mem_univ j)
    have := hST T; have := n1 T; linarith
  exact efg_best' (fun j => opt_gap' (hη₁ j) hM (h1 j) (bu1 j) (fun t ht => bu1 j (t - 1) (by omega)) hg0
      (fun t ht => ((hl t ht).1 j).trans (step t ht)) hG (S1 j))
    (fun j => opt_gap' (hη₂ j) hM (h2 j) (bu2 j) (fun t ht => bu2 j (t - 1) (by omega)) hg0
      (fun t ht => ((hl t ht).2 j).trans (step t ht)) hG (S2 j))
end C63
end ScaleInvRM

end

open ScaleInvRM


theorem solution (P₁ P₂ : DilatableEntropy.SeqDecisionProblem)
    (A : Matrix (DilatableEntropy.Seq P₁) (DilatableEntropy.Seq P₂) ℝ)
    (hNE : HasFullReachNash P₁ P₂ A)
    (η₁ : P₁.J → ℝ) (η₂ : P₂.J → ℝ) (hη₁ : ∀ j, 0 < η₁ j) (hη₂ : ∀ j, 0 < η₂ j)
    (xt₁ x₁ : ℕ → Behavioral P₁) (xt₂ x₂ : ℕ → Behavioral P₂)
    (hrun : IsCFRIREGRun P₁ P₂ A xt₁ x₁ xt₂ x₂ ∨
      IsCFRAdOGDExtraGradRun P₁ P₂ A η₁ η₂ xt₁ x₁ xt₂ x₂ ∨
      IsCFRAdOGDOptimisticRun P₁ P₂ A η₁ η₂ xt₁ x₁ xt₂ x₂) :
    (∃ C : ℝ, ∀ T : ℕ, 1 ≤ T →
      (∀ j : P₁.J, cfRegret P₁ (fun t => cfUtil₁ P₁ P₂ A (x₁ t) (x₂ t)) x₁ j T ≤ C) ∧
      (∀ j : P₂.J, cfRegret P₂ (fun t => cfUtil₂ P₁ P₂ A (x₁ t) (x₂ t)) x₂ j T ≤ C) ∧
      nashGap P₁ P₂ A (avgSeqForm P₁ x₁ T) (avgSeqForm P₂ x₂ T) ≤ C / T) ∧
    (∃ C' : ℝ, ∀ T : ℕ, 1 ≤ T → ∃ t : ℕ, 1 ≤ t ∧ t ≤ T ∧
      nashGap P₁ P₂ A (seqForm P₁ (x₁ t)) (seqForm P₂ (x₂ t)) ≤ C' / Real.sqrt T) := by
  rcases hrun with h | h | h
  · exact c63_ireg' hNE h
  · exact c63_eg' hNE hη₁ hη₂ h
  · exact c63_opt' hNE hη₁ hη₂ h
