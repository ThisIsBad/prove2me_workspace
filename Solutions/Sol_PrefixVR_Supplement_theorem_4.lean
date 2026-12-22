import Mathlib
import Definitions.Def_ConvexOptAlg_SmoothGD_Defs
import Definitions.Def_KatyushaNs_favg
import Definitions.Def_PrefixVR_Variation
import Definitions.Def_PrefixVR_Assumption3
import Definitions.Def_PrefixVR_step
import Definitions.Def_ThreeOpSplitting_ConvexRates_Problem
import Definitions.Def_NesterovFB_Rates_Algorithm
import Definitions.Def_DCAExtrap_convexSubdiff
import Definitions.Def_PrefixVR_Supplement_compositeObj
import Definitions.Def_PrefixVR_Supplement_step2
import Definitions.Def_PrefixVR_Supplement_Sample2
import Definitions.Def_PrefixVR_Supplement_run2
import Definitions.Def_PrefixVR_prefixGrad
import Definitions.Def_PrefixVR_Sample
import Definitions.Def_PrefixVR_run

namespace PVRAux
open Finset

/-! ### Averages over finite products -/

noncomputable def EE {α : Type*} [Fintype α] (F : α → ℝ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * ∑ a, F a

lemma EE_mono {α : Type*} [Fintype α] {F G : α → ℝ} (h : ∀ a, F a ≤ G a) : EE F ≤ EE G :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => h a) (by positivity)

lemma EE_nonneg {α : Type*} [Fintype α] {F : α → ℝ} (h : ∀ a, 0 ≤ F a) : 0 ≤ EE F :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => h a)

lemma EE_add {α : Type*} [Fintype α] (F G : α → ℝ) :
    EE (fun a => F a + G a) = EE F + EE G := by
  simp [EE, Finset.sum_add_distrib, mul_add]

lemma EE_sub {α : Type*} [Fintype α] (F G : α → ℝ) :
    EE (fun a => F a - G a) = EE F - EE G := by
  simp [EE, Finset.sum_sub_distrib, mul_sub]

lemma EE_mul {α : Type*} [Fintype α] (c : ℝ) (F : α → ℝ) :
    EE (fun a => c * F a) = c * EE F := by
  simp only [EE, ← Finset.mul_sum]; ring

lemma EE_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    EE (fun _ : α => c) = c := by
  have : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [EE]

section pi
variable {β ι : Type*} [DecidableEq ι] {D : ι → Type*}

def upd (ω : β × ((k : ι) → D k)) (k : ι) (d : D k) : β × ((k : ι) → D k) :=
  (ω.1, Function.update ω.2 k d)

lemma sum_upd [Fintype β] [Fintype ι] [∀ k, Fintype (D k)] (k : ι)
    (F : β × ((k : ι) → D k) → ℝ) :
    ∑ ω, ∑ d : D k, F (upd ω k d) = (Fintype.card (D k) : ℝ) * ∑ ω, F ω := by
  have hinv : Function.Involutive
      (fun p : (β × ((k : ι) → D k)) × D k => (upd p.1 k p.2, p.1.2 k)) := by
    rintro ⟨⟨a, w⟩, d⟩
    simp [upd]
  have h1 := Equiv.sum_comp hinv.toPerm (fun p : (β × ((k : ι) → D k)) × D k => F p.1)
  simp only [Function.Involutive.coe_toPerm] at h1
  rw [Fintype.sum_prod_type (fun p : (β × ((k : ι) → D k)) × D k => F (upd p.1 k p.2)),
    Fintype.sum_prod_type (fun p : (β × ((k : ι) → D k)) × D k => F p.1)] at h1
  rw [h1, Finset.mul_sum]
  simp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma one_step [Fintype β] [Fintype ι] [∀ k, Fintype (D k)] [∀ k, Nonempty (D k)] (k : ι)
    (X ξ : β × ((k : ι) → D k) → H) (B : β × ((k : ι) → D k) → ℝ)
    (hX : ∀ ω d, X (upd ω k d) = X ω)
    (h0 : ∀ ω, ∑ d, ξ (upd ω k d) = 0)
    (h2 : ∀ ω, ∑ d, ‖ξ (upd ω k d)‖ ^ 2 ≤ (Fintype.card (D k) : ℝ) * B ω) :
    EE (fun ω => ‖X ω + ξ ω‖ ^ 2) ≤ EE (fun ω => ‖X ω‖ ^ 2) + EE B := by
  have hc : (0 : ℝ) < Fintype.card (D k) := by exact_mod_cast Fintype.card_pos
  rw [← EE_add]
  unfold EE
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_of_mul_le_mul_left ?_ hc
  rw [← sum_upd k, Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  have e : ∀ d, ‖X (upd ω k d) + ξ (upd ω k d)‖ ^ 2
      = ‖X ω‖ ^ 2 + 2 * inner ℝ (X ω) (ξ (upd ω k d)) + ‖ξ (upd ω k d)‖ ^ 2 := by
    intro d; rw [hX, norm_add_sq_real]
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, ← inner_sum, h0, inner_zero_right]
  have := h2 ω
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith

end pi

section batch
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- second moment of a sum of independent centred uniform draws -/
lemma batch {α : Type*} [Fintype α] [Nonempty α] (b : ℕ) (ζ : α → H) (h0 : ∑ a, ζ a = 0)
    (B : ℝ) (hB : ∑ a, ‖ζ a‖ ^ 2 ≤ (Fintype.card α : ℝ) * B) :
    ∑ J : Fin b → α, ‖∑ l, ζ (J l)‖ ^ 2 ≤ (Fintype.card (Fin b → α) : ℝ) * (b * B) := by
  have key : ∀ s : Finset (Fin b),
      EE (fun ω : Unit × ((_ : Fin b) → α) => ‖∑ l ∈ s, ζ (ω.2 l)‖ ^ 2) ≤ s.card * B := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [EE]
    | insert a s ha ih =>
      have := one_step (β := Unit) (D := fun _ : Fin b => α) a
        (fun ω => ∑ l ∈ s, ζ (ω.2 l)) (fun ω => ζ (ω.2 a)) (fun _ => B)
        (by
          intro ω d
          refine Finset.sum_congr rfl fun l hl => ?_
          have : l ≠ a := fun h => ha (h ▸ hl)
          simp [upd, this])
        (by intro ω; simpa [upd] using h0)
        (by intro ω; simpa [upd] using hB)
      rw [EE_const] at this
      simp only [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      push_cast
      simp only [add_comm (ζ _)]
      linarith
  have h := key Finset.univ
  have hc : (0 : ℝ) < Fintype.card (Fin b → α) := by exact_mod_cast Fintype.card_pos
  simp only [EE, Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_unit, one_mul,
    Finset.univ_unique, Finset.sum_singleton, Finset.card_univ, Fintype.card_fin] at h
  rwa [inv_mul_le_iff₀ hc] at h

/-- the variance is at most the second moment about any point -/
lemma var_le {α : Type*} [Fintype α] [Nonempty α] (z : α → H) (c : H) :
    ∑ a, ‖z a - (Fintype.card α : ℝ)⁻¹ • ∑ a', z a'‖ ^ 2 ≤ ∑ a, ‖z a - c‖ ^ 2 := by
  set m := (Fintype.card α : ℝ)⁻¹ • ∑ a', z a' with hm
  have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h0 : ∑ a, (z a - m) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
      hm, smul_inv_smul₀ hc, sub_self]
  have e : ∀ a, ‖z a - c‖ ^ 2
      = ‖z a - m‖ ^ 2 + 2 * inner ℝ (z a - m) (m - c) + ‖m - c‖ ^ 2 := by
    intro a; rw [← norm_add_sq_real]; congr 2; abel
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner, h0, inner_zero_left]
  have : 0 ≤ ∑ _a : α, ‖m - c‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  linarith

lemma centred {α : Type*} [Fintype α] [Nonempty α] (z : α → H) :
    ∑ a, (z a - (Fintype.card α : ℝ)⁻¹ • ∑ a', z a') = 0 := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_inv_smul₀ hc, sub_self]

end batch

/-! ### The output index -/

lemma EE_tau {T : ℕ} {W : Type*} [Fintype W] (hT : 1 ≤ T)
    (G : Fin T → Fin T × W → ℝ) (hG : ∀ k a w, G k (a, w) = G k (k, w)) :
    EE (fun ω : Fin T × W => G ω.1 ω) = (T : ℝ)⁻¹ * ∑ k, EE (G k) := by
  have hT' : (T : ℝ) ≠ 0 := by positivity
  simp only [EE, ← Finset.mul_sum, Fintype.sum_prod_type]
  have : ∀ k : Fin T, ∑ a : Fin T, ∑ w : W, G k (a, w) = T * ∑ w, G k (k, w) := by
    intro k
    simp only [hG k]
    simp [Finset.mul_sum]
  simp only [this, ← Finset.mul_sum]
  field_simp

/-! ### The finite window -/

lemma cyclePos_eq (q s m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ q) :
    PrefixVR.cyclePos q (s * q + m) = m := by
  unfold PrefixVR.cyclePos
  have : (s * q + m - 1) / q = s := by
    rw [show s * q + m - 1 = (m - 1) + s * q by omega, Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt (by omega)]
    simp
  rw [this]; omega

lemma exists_cycle (q t : ℕ) (hq : 1 ≤ q) (ht : 1 ≤ t) :
    ∃ s m, 1 ≤ m ∧ m ≤ q ∧ t = s * q + m := by
  refine ⟨(t - 1) / q, (t - 1) % q + 1, by omega, ?_, ?_⟩
  · have := Nat.mod_lt (t - 1) (show q > 0 by omega); omega
  · have := Nat.div_add_mod (t - 1) q
    rw [mul_comm] at this; omega

lemma sum_shift_le (S : ℕ → ℝ) (hS : ∀ u, 0 ≤ S u) (a t N : ℕ) (ha : 1 ≤ a) (hN : t ≤ a + N) :
    ∑ u ∈ Icc a (t - 1), S u ≤ ∑ j ∈ Icc 1 N, (if j < t then S (t - j) else 0) := by
  have h1 : ∑ u ∈ Icc a (t - 1), S u
      = ∑ j ∈ (Icc a (t - 1)).image (fun u => t - u), (if j < t then S (t - j) else 0) := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.mem_Icc] at hu
      rw [if_pos (by omega)]; congr 1; omega
    · intro u hu v hv h
      simp only [Finset.coe_Icc, Set.mem_Icc] at hu hv
      simp only at h
      omega
  rw [h1]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro j hj
    simp only [Finset.mem_image, Finset.mem_Icc] at hj ⊢
    omega
  · intro j _ _; split_ifs; exacts [hS _, le_rfl]

lemma sum_delay_le (S : ℕ → ℝ) (hS : ∀ u, 0 ≤ S u) (j T : ℕ) :
    ∑ t ∈ Icc 1 T, (if j < t then S (t - j) else 0) ≤ ∑ u ∈ Icc 1 T, S u := by
  rw [← Finset.sum_filter]
  have h1 : ∑ t ∈ (Icc 1 T).filter (fun t => j < t), S (t - j)
      = ∑ u ∈ ((Icc 1 T).filter (fun t => j < t)).image (fun t => t - j), S u := by
    rw [Finset.sum_image]
    intro u hu v hv h
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hu hv
    simp only at h
    omega
  rw [h1]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hS _
  intro u hu
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at hu ⊢
  omega

lemma window_sum (N T : ℕ) (c : ℝ) (hc : 0 ≤ c) (S V : ℕ → ℝ) (hS : ∀ u, 0 ≤ S u)
    (hV : ∀ t, 1 ≤ t → t ≤ T → V t ≤ c * ∑ j ∈ Icc 1 N, (if j < t then S (t - j) else 0)) :
    ∑ t ∈ Icc 1 T, V t ≤ N * c * ∑ t ∈ Icc 1 T, S t := by
  calc ∑ t ∈ Icc 1 T, V t
      ≤ ∑ t ∈ Icc 1 T, c * ∑ j ∈ Icc 1 N, (if j < t then S (t - j) else 0) :=
        Finset.sum_le_sum fun t ht => by
          rw [Finset.mem_Icc] at ht; exact hV t ht.1 ht.2
    _ = c * ∑ j ∈ Icc 1 N, ∑ t ∈ Icc 1 T, (if j < t then S (t - j) else 0) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ c * ∑ j ∈ Icc 1 N, ∑ t ∈ Icc 1 T, S t :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => sum_delay_le S hS j T) hc
    _ = N * c * ∑ t ∈ Icc 1 T, S t := by simp; ring

lemma window_A (q T : ℕ) (c : ℝ) (S A : ℕ → ℝ) (hc : 0 ≤ c) (hS : ∀ u, 0 ≤ S u)
    (hA1 : ∀ s, s * q + 1 ≤ T → A (s * q + 1) ≤ 0)
    (hA : ∀ s m, 1 ≤ m → m < q → s * q + m + 1 ≤ T →
      A (s * q + m + 1) ≤ A (s * q + m) + c * S (s * q + m + 1))
    (s m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ q) (h3 : s * q + m ≤ T) :
    A (s * q + m) ≤ c * ∑ u ∈ Icc (s * q + 1) (s * q + m), S u := by
  induction m, h1 using Nat.le_induction with
  | base =>
    refine (hA1 s h3).trans (mul_nonneg hc (Finset.sum_nonneg fun _ _ => hS _))
  | succ m hm ih =>
    have := ih (by omega) (by omega)
    have h4 := hA s m hm (by omega) (by omega)
    rw [← add_assoc, Finset.sum_Icc_succ_top (by omega), mul_add]
    linarith

lemma window_V (q T : ℕ) (hq : 1 ≤ q) (c : ℝ) (S A V : ℕ → ℝ) (hc : 0 ≤ c) (hS : ∀ u, 0 ≤ S u)
    (hA1 : ∀ s, s * q + 1 ≤ T → A (s * q + 1) ≤ 0)
    (hA : ∀ s m, 1 ≤ m → m < q → s * q + m + 1 ≤ T →
      A (s * q + m + 1) ≤ A (s * q + m) + c * S (s * q + m + 1))
    (hV1 : V 1 ≤ 0)
    (hV : ∀ s m, 1 ≤ m → m < q → s * q + m ≤ T →
      V (s * q + m + 1) ≤ V (s * q + m) + c * S (s * q + m))
    (hVq : ∀ s, s * q + q ≤ T → V (s * q + q + 1) ≤ A (s * q + q))
    (t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ T + 1) :
    V t ≤ c * ∑ j ∈ Icc 1 (2 * q), (if j < t then S (t - j) else 0) := by
  have key : ∀ s m, 1 ≤ m → m ≤ q → s * q + m ≤ T + 1 →
      V (s * q + m) ≤ c * ∑ u ∈ Icc ((s - 1) * q + 1) (s * q + m - 1), S u := by
    intro s m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro _ h3
      rcases s with _ | s
      · simpa using hV1
      · have e : (s + 1) * q = s * q + q := by ring
        have a1 := hVq s (by omega)
        have a2 := window_A q T c S A hc hS hA1 hA s q hq le_rfl (by omega)
        simp only [Nat.add_sub_cancel, e]
        linarith
    | succ m hm ih =>
      intro h3 h4
      have a1 := ih (by omega) (by omega)
      have a2 := hV s m hm (by omega) (by omega)
      have e : s * q + (m + 1) - 1 = (s * q + m - 1) + 1 := by omega
      have hle : (s - 1) * q ≤ s * q := Nat.mul_le_mul_right _ (by omega)
      rw [e, Finset.sum_Icc_succ_top (by omega), mul_add,
        show s * q + m - 1 + 1 = s * q + m by omega, ← add_assoc]
      linarith
  obtain ⟨s, m, hm, hmq, rfl⟩ := exists_cycle q t hq h1
  refine (key s m hm hmq h2).trans (mul_le_mul_of_nonneg_left ?_ hc)
  refine sum_shift_le S hS _ _ _ (by omega) ?_
  rcases s with _ | s
  · simp; omega
  · have e : (s + 1) * q = s * q + q := by ring
    simp only [Nat.add_sub_cancel, e]; omega

end PVRAux

namespace PVRAux
open Finset PrefixVR

/-! ### Deterministic description of a run -/

section sem
variable {n d : ℕ} [NeZero n]
  (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))

noncomputable def hP (η : ℝ) (t j : ℕ) (st : State d) : EuclideanSpace ℝ (Fin d) :=
  if cyclePos n t = 1 then (n : ℝ)⁻¹ • g (Fin.ofNat n 0) (st.x - η • st.v)
  else st.h + (((cyclePos n t - 1 : ℕ) : ℝ) / n) •
      (g (Fin.ofNat n j) (st.x - η • st.v) - g (Fin.ofNat n j) st.x)
    + (n : ℝ)⁻¹ • g (Fin.ofNat n (cyclePos n t - 1)) (st.x - η • st.v)

noncomputable def stepP (η : ℝ) (t τ j : ℕ) (i : Fin n) (st : State d) : State d :=
  ⟨st.x - η • st.v,
    if cyclePos n t < n then st.v + (g i (st.x - η • st.v) - g i st.x) else hP g η t j st,
    hP g η t j st,
    if t = τ then st.x else st.xout⟩

lemma step_run (η : ℝ) (t τ j : ℕ) (i : Fin n) (st : State d) :
    ∃ L : List (Fin n × EuclideanSpace ℝ (Fin d)), L.length ≤ 5 ∧
      (∀ q ∈ L, q.2 = st.x ∨ q.2 = st.x - η • st.v) ∧
      ∀ l, (step (logOracle g) η t τ j i st).run l = (stepP g η t τ j i st, l ++ L) := by
  by_cases h1 : cyclePos n t = 1 <;> by_cases h2 : cyclePos n t < n
  · refine ⟨[(Fin.ofNat n 0, st.x - η • st.v), (i, st.x - η • st.v), (i, st.x)], by simp,
      by simp, fun l => ?_⟩
    have h2' : 1 < n := h1 ▸ h2
    simp [step, stepP, hP, h1, h2', logOracle]
    rfl
  · refine ⟨[(Fin.ofNat n 0, st.x - η • st.v)], by simp, by simp, fun l => ?_⟩
    have h2' : ¬ 1 < n := h1 ▸ h2
    simp [step, stepP, hP, h1, h2', logOracle]
    rfl
  · refine ⟨[(Fin.ofNat n j, st.x - η • st.v), (Fin.ofNat n j, st.x),
      (Fin.ofNat n (cyclePos n t - 1), st.x - η • st.v), (i, st.x - η • st.v), (i, st.x)],
      by simp, by simp, fun l => ?_⟩
    simp [step, stepP, hP, h1, h2, logOracle]
    rfl
  · refine ⟨[(Fin.ofNat n j, st.x - η • st.v), (Fin.ofNat n j, st.x),
      (Fin.ofNat n (cyclePos n t - 1), st.x - η • st.v)], by simp, by simp, fun l => ?_⟩
    simp [step, stepP, hP, h1, h2, logOracle]
    rfl

omit [NeZero n] in
lemma init_run (x₁ : EuclideanSpace ℝ (Fin d)) :
    ∃ L : List (Fin n × EuclideanSpace ℝ (Fin d)), L.length = n ∧
      ∀ l, (init (logOracle g) x₁).run l = (⟨x₁, gradAvg g x₁, 0, x₁⟩, l ++ L) := by
  have key : ∀ (Q : List (Fin n)) (acc : EuclideanSpace ℝ (Fin d)) l,
      (Q.foldlM (fun acc i => do
        let a ← logOracle g i x₁
        pure (acc + a)) acc : QueryM n d _).run l
        = (acc + (Q.map fun i => g i x₁).sum, l ++ Q.map fun i => (i, x₁)) := by
    intro Q
    induction Q with
    | nil => intro acc l; simp; rfl
    | cons a Q ih =>
      intro acc l
      have := ih (acc + g a x₁) (l ++ [(a, x₁)])
      simp only [List.foldlM_cons, List.map_cons, List.sum_cons]
      rw [show acc + (g a x₁ + (Q.map fun i => g i x₁).sum)
        = acc + g a x₁ + (Q.map fun i => g i x₁).sum by abel]
      rw [show l ++ ((a, x₁) :: Q.map fun i => (i, x₁))
        = l ++ [(a, x₁)] ++ Q.map fun i => (i, x₁) by simp]
      rw [← this]
      rfl
  refine ⟨(List.finRange n).map fun i => (i, x₁), by simp, fun l => ?_⟩
  have := key (List.finRange n) 0 l
  unfold init
  rw [StateT.run_bind, this]
  simp only [zero_add, gradAvg, Fin.sum_univ_def]
  rfl

variable {T : ℕ} (η : ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) (ω : Sample n T)

lemma stateAt_one : stateAt g η x₁ ω 1 = ⟨x₁, gradAvg g x₁, 0, x₁⟩ := by
  obtain ⟨L, -, h⟩ := init_run g x₁
  have := h []
  simp only [stateAt, run, runUpTo, Nat.sub_self, this]

lemma stateAt_succ (t : ℕ) (ht : 1 ≤ t) : stateAt g η x₁ ω (t + 1)
    = stepP g η t (tau ω) (drawSeq ω (t - 1)).1 (drawSeq ω (t - 1)).2 (stateAt g η x₁ ω t) := by
  obtain ⟨t, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  simp only [Nat.add_sub_cancel, stateAt, run, runUpTo]
  rw [StateT.run_bind]
  obtain ⟨L, -, -, h⟩ := step_run g η (t + 1) (tau ω) (drawSeq ω t).1 (drawSeq ω t).2
    ((runUpTo (logOracle g) η x₁ (tau ω) (drawSeq ω) t).run []).1
  exact congrArg Prod.fst (h _)

lemma queryLog_le : (queryLog g η x₁ ω).length ≤ n + 5 * T := by
  have key : ∀ k, ((run g η x₁ ω k).run []).2.length ≤ n + 5 * k := by
    intro k
    induction k with
    | zero =>
      obtain ⟨L, hL, h⟩ := init_run g x₁
      have := h []
      simp only [run, runUpTo, this]
      simp [hL]
    | succ k ih =>
      obtain ⟨L, hL, -, h⟩ := step_run g η (k + 1) (tau ω) (drawSeq ω k).1 (drawSeq ω k).2
        ((runUpTo (logOracle g) η x₁ (tau ω) (drawSeq ω) k).run []).1
      have e : ((run g η x₁ ω (k + 1)).run []).2 = ((run g η x₁ ω k).run []).2 ++ L :=
        congrArg Prod.snd (h _)
      rw [e, List.length_append]; omega
  exact key T

lemma x_succ (t : ℕ) (ht : 1 ≤ t) :
    xIter g η x₁ ω (t + 1) = xIter g η x₁ ω t - η • vIter g η x₁ ω t := by
  simp only [xIter, vIter, stateAt_succ g η x₁ ω t ht, stepP]

lemma updateLog_spec (t : ℕ) (ht : 1 ≤ t) : (updateLog g η x₁ ω t).length ≤ 5 ∧
    ∀ q ∈ updateLog g η x₁ ω t, q.2 = xIter g η x₁ ω t ∨ q.2 = xIter g η x₁ ω (t + 1) := by
  obtain ⟨L, hL, hq, h⟩ := step_run g η t (tau ω) (drawSeq ω (t - 1)).1 (drawSeq ω (t - 1)).2
    (stateAt g η x₁ ω t)
  have e : updateLog g η x₁ ω t = L := by
    have := congrArg Prod.snd (h [])
    simpa [updateLog] using this
  rw [e, x_succ g η x₁ ω t ht]
  exact ⟨hL, hq⟩

lemma output_eq : output g η x₁ ω = xIter g η x₁ ω (tau ω) := by
  have key : ∀ t, tau ω + 1 ≤ t → (stateAt g η x₁ ω t).xout = xIter g η x₁ ω (tau ω) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => rw [stateAt_succ g η x₁ ω _ (by simp [tau])]; simp [stepP, xIter]
    | succ t ht ih =>
      rw [stateAt_succ g η x₁ ω t (by omega)]
      simp only [stepP]
      rw [if_neg (by omega), ih]
  exact key (T + 1) (by have := ω.1.2; simp only [tau]; omega)

/-- the state (up to the saved output) only depends on past draws -/
lemma stateAt_congr (ω ω' : Sample n T) (t : ℕ) (ht : 1 ≤ t)
    (h : ∀ k : Fin T, k.val + 1 < t → ω.2 k = ω'.2 k) :
    (stateAt g η x₁ ω t).x = (stateAt g η x₁ ω' t).x ∧
    (stateAt g η x₁ ω t).v = (stateAt g η x₁ ω' t).v ∧
    (stateAt g η x₁ ω t).h = (stateAt g η x₁ ω' t).h := by
  induction t, ht using Nat.le_induction with
  | base => simp [stateAt_one]
  | succ t ht ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun k hk => h k (by omega)
    have hd : drawSeq ω (t - 1) = drawSeq ω' (t - 1) := by
      unfold drawSeq
      split_ifs with hk
      · rw [h ⟨t - 1, hk⟩ (by simp only; omega)]
      · rfl
    rw [stateAt_succ g η x₁ ω t ht, stateAt_succ g η x₁ ω' t ht, hd]
    simp only [stepP, hP, h1, h2, h3, and_self]

lemma stateAt_upd (ω : Sample n T) (k : Fin T) (e) (t : ℕ) (ht : 1 ≤ t) (htk : t ≤ k.val + 1) :
    (stateAt g η x₁ (upd ω k e) t).x = (stateAt g η x₁ ω t).x ∧
    (stateAt g η x₁ (upd ω k e) t).v = (stateAt g η x₁ ω t).v ∧
    (stateAt g η x₁ (upd ω k e) t).h = (stateAt g η x₁ ω t).h := by
  refine stateAt_congr g η x₁ _ _ t ht fun k' hk' => ?_
  have : k' ≠ k := by rintro rfl; omega
  simp [upd, this]

end sem

end PVRAux

namespace PVRAux
open Finset PrefixVR

/-! ### Centred increments -/

section draw
variable {n d : ℕ} [NeZero n]
  (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))

omit [NeZero n] in
lemma sum_filter_lt {M : Type*} [AddCommMonoid M] (k : ℕ) (hk : k ≤ n) (f : Fin n → M) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), f i
      = ∑ a : Fin k, f (Fin.castLE hk a) := by
  symm
  refine Finset.sum_bij (fun a _ => Fin.castLE hk a) ?_ ?_ ?_ ?_
  · intro a _; simp
  · intro a _ b _ h; simpa [Fin.ext_iff] using h
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨⟨i.val, hi⟩, Finset.mem_univ _, by simp⟩
  · intro a _; rfl

omit [NeZero n] in
lemma prefixGrad_n (x : EuclideanSpace ℝ (Fin d)) : prefixGrad g n x = gradAvg g x := by
  simp [prefixGrad, gradAvg]

lemma prefixGrad_succ (k : ℕ) (hk : k < n) (x : EuclideanSpace ℝ (Fin d)) :
    prefixGrad g (k + 1) x = prefixGrad g k x + (n : ℝ)⁻¹ • g (Fin.ofNat n k) x := by
  unfold prefixGrad
  rw [sum_filter_lt (k + 1) hk (fun i => g i x), sum_filter_lt k hk.le (fun i => g i x),
    Fin.sum_univ_castSucc, smul_add]
  congr 3
  simp [Fin.ext_iff, Nat.mod_eq_of_lt hk]

omit [NeZero n] in
lemma prefixGrad_zero (x : EuclideanSpace ℝ (Fin d)) : prefixGrad g 0 x = 0 := by
  simp [prefixGrad]

variable (δ : ℝ) (hvar : Variation g δ)
include hvar

lemma var_sum (x y : EuclideanSpace ℝ (Fin d)) :
    ∑ i, ‖g i y - g i x - (gradAvg g y - gradAvg g x)‖ ^ 2 ≤ n * (δ ^ 2 * ‖y - x‖ ^ 2) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have := hvar y x
  rw [inv_mul_le_iff₀ hn] at this
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) this
  congr 2; abel

omit hvar in
lemma active_zero (x y : EuclideanSpace ℝ (Fin d)) :
    ∑ i, (g i y - g i x - (gradAvg g y - gradAvg g x)) = 0 := by
  have := centred (fun i : Fin n => g i y - g i x)
  simpa [gradAvg, Finset.sum_sub_distrib, smul_sub] using this

lemma prefix_draw (k : ℕ) (h1 : 1 ≤ k) (hk : k ≤ n) (x y : EuclideanSpace ℝ (Fin d)) :
    ∑ a : Fin k, (((k : ℝ) / n) • (g (Fin.ofNat n a) y - g (Fin.ofNat n a) x)
        - (prefixGrad g k y - prefixGrad g k x)) = 0 ∧
    ∑ a : Fin k, ‖((k : ℝ) / n) • (g (Fin.ofNat n a) y - g (Fin.ofNat n a) x)
        - (prefixGrad g k y - prefixGrad g k x)‖ ^ 2 ≤ k * (δ ^ 2 * ‖y - x‖ ^ 2) := by
  have : Nonempty (Fin k) := ⟨⟨0, h1⟩⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hk0 : (0 : ℝ) < k := by exact_mod_cast h1
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
  have ec : ∀ a : Fin k, Fin.ofNat n (a : ℕ) = Fin.castLE hk a := by
    intro a; simp [Fin.ext_iff, Nat.mod_eq_of_lt (a.2.trans_le hk)]
  set z : Fin k → EuclideanSpace ℝ (Fin d) :=
    fun a => g (Fin.castLE hk a) y - g (Fin.castLE hk a) x with hz
  have e : ∀ a : Fin k, ((k : ℝ) / n) • (g (Fin.ofNat n a) y - g (Fin.ofNat n a) x)
        - (prefixGrad g k y - prefixGrad g k x)
      = ((k : ℝ) / n) • (z a - (Fintype.card (Fin k) : ℝ)⁻¹ • ∑ a', z a') := by
    intro a
    unfold prefixGrad
    rw [ec, sum_filter_lt k hk (fun i => g i y), sum_filter_lt k hk (fun i => g i x), ← smul_sub,
      ← Finset.sum_sub_distrib, smul_sub ((k : ℝ) / n) (z a), smul_smul, Fintype.card_fin]
    congr 2
    field_simp
  simp only [e, ← Finset.smul_sum, centred, smul_zero, true_and, norm_smul, mul_pow,
    ← Finset.mul_sum]
  have h2 := var_le z (gradAvg g y - gradAvg g x)
  have h3 : ∑ a, ‖z a - (gradAvg g y - gradAvg g x)‖ ^ 2 ≤ n * (δ ^ 2 * ‖y - x‖ ^ 2) := by
    refine le_trans ?_ (var_sum g δ hvar x y)
    rw [← sum_filter_lt k hk (fun i => ‖g i y - g i x - (gradAvg g y - gradAvg g x)‖ ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => by positivity
  have h4 := h2.trans h3
  have hD : 0 ≤ δ ^ 2 * ‖y - x‖ ^ 2 := by positivity
  rw [Real.norm_eq_abs, sq_abs]
  calc ((k : ℝ) / n) ^ 2 * _ ≤ ((k : ℝ) / n) ^ 2 * (n * (δ ^ 2 * ‖y - x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = (k / n) * (k * (δ ^ 2 * ‖y - x‖ ^ 2)) := by field_simp
    _ ≤ 1 * (k * (δ ^ 2 * ‖y - x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_right ((div_le_one hn).2 hkn) (by positivity)
    _ = _ := one_mul _

end draw

/-! ### The estimator recursions of Algorithm 1 -/

section est
variable {n d : ℕ} [NeZero n]
  (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (η : ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) (T : ℕ)

noncomputable def SS (u : ℕ) : ℝ :=
  EE (fun ω : Sample n T => ‖xIter g η x₁ ω (u + 1) - xIter g η x₁ ω u‖ ^ 2)

noncomputable def AA (t : ℕ) : ℝ :=
  EE (fun ω : Sample n T =>
    ‖hAfter g η x₁ ω t - prefixGrad g (cyclePos n t) (xIter g η x₁ ω (t + 1))‖ ^ 2)

noncomputable def VV (t : ℕ) : ℝ :=
  EE (fun ω : Sample n T => ‖vIter g η x₁ ω t - gradAvg g (xIter g η x₁ ω t)‖ ^ 2)

lemma SS_nonneg (u : ℕ) : 0 ≤ SS g η x₁ T u := EE_nonneg fun _ => by positivity

lemma moveEnergy_eq (u : ℕ) (hu : 1 ≤ u) : moveEnergy g η x₁ T u = SS g η x₁ T u := by
  rw [moveEnergy, if_pos hu]; rfl

lemma h_succ (ω : Sample n T) (t : ℕ) (ht : 1 ≤ t) :
    hAfter g η x₁ ω t = hP g η t (drawSeq ω (t - 1)).1 (stateAt g η x₁ ω t) := by
  rw [hAfter, stateAt_succ g η x₁ ω t ht]; rfl

lemma AA_one (s : ℕ) : AA g η x₁ T (s * n + 1) ≤ 0 := by
  have hn := Nat.pos_of_neZero n
  have hc := cyclePos_eq n s 1 le_rfl hn
  unfold AA
  rw [hc]
  refine le_of_eq ?_
  have : ∀ ω : Sample n T, ‖hAfter g η x₁ ω (s * n + 1)
      - prefixGrad g 1 (xIter g η x₁ ω (s * n + 1 + 1))‖ ^ 2 = 0 := by
    intro ω
    rw [h_succ g η x₁ T ω _ (by omega), hP, if_pos hc, x_succ g η x₁ ω _ (by omega)]
    have := prefixGrad_succ g 0 hn (xIter g η x₁ ω (s * n + 1) - η • vIter g η x₁ ω (s * n + 1))
    rw [prefixGrad_zero, zero_add, zero_add] at this
    rw [this]
    simp [xIter, vIter]
  simp only [this]
  simp [EE]

lemma sum_fst_fin {J m n : ℕ} (h : J = m) {M : Type*} [AddCommMonoid M] (F : ℕ → M) :
    ∑ e : Fin J × Fin n, F e.1 = n • ∑ a : Fin m, F a := by
  subst h
  rw [Fintype.sum_prod_type]
  simp [Finset.smul_sum]

instance (n t : ℕ) : NeZero (jCard n t) := ⟨by unfold jCard; omega⟩

lemma drawSeq_upd (ω : Sample n T) (k : Fin T) (e : Fin (jCard n (k.val + 1)) × Fin n) :
    drawSeq (upd ω k e : Sample n T) k.val = ((e.1 : ℕ), e.2) := by
  simp [drawSeq, upd]

variable (δ : ℝ) (hvar : Variation g δ)
include hvar

lemma AA_succ (s m : ℕ) (h1 : 1 ≤ m) (h2 : m < n) (hT : s * n + m + 1 ≤ T) :
    AA g η x₁ T (s * n + m + 1)
      ≤ AA g η x₁ T (s * n + m) + δ ^ 2 * SS g η x₁ T (s * n + m + 1) := by
  have hc1 := cyclePos_eq n s m h1 h2.le
  have hc2 : cyclePos n (s * n + m + 1) = m + 1 := cyclePos_eq n s (m + 1) (by omega) h2
  set k : Fin T := ⟨s * n + m, by omega⟩ with hk
  have hJ : jCard n (k.val + 1) = m := by
    simp only [jCard, hk, hc2]; omega
  have hup := fun (ω : Sample n T) e => stateAt_upd g η x₁ ω k e (s * n + m + 1) (by omega) le_rfl
  have := one_step (β := Fin T) (D := fun k : Fin T => Fin (jCard n (k.val + 1)) × Fin n) k
    (fun ω : Sample n T => hAfter g η x₁ ω (s * n + m)
        - prefixGrad g m (xIter g η x₁ ω (s * n + m + 1)))
    (fun ω : Sample n T => ((m : ℝ) / n) •
        (g (Fin.ofNat n (drawSeq ω (s * n + m)).1) (xIter g η x₁ ω (s * n + m + 1 + 1))
          - g (Fin.ofNat n (drawSeq ω (s * n + m)).1) (xIter g η x₁ ω (s * n + m + 1)))
        - (prefixGrad g m (xIter g η x₁ ω (s * n + m + 1 + 1))
          - prefixGrad g m (xIter g η x₁ ω (s * n + m + 1))))
    (fun ω : Sample n T => δ ^ 2 *
      ‖xIter g η x₁ ω (s * n + m + 1 + 1) - xIter g η x₁ ω (s * n + m + 1)‖ ^ 2)
    ?_ ?_ ?_
  · rw [EE_mul] at this
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
    · unfold AA
      congr 1; funext ω
      rw [hc2, prefixGrad_succ g m h2, h_succ g η x₁ T ω _ (by omega), hP, hc2,
        if_neg (by omega)]
      have hx := x_succ g η x₁ ω (s * n + m + 1) (by omega)
      simp only [Nat.add_sub_cancel]
      change ‖_ + _ • (g _ (xIter g η x₁ ω (s * n + m + 1) - η • vIter g η x₁ ω (s * n + m + 1))
          - g _ (xIter g η x₁ ω (s * n + m + 1)))
        + _ • g _ (xIter g η x₁ ω (s * n + m + 1) - η • vIter g η x₁ ω (s * n + m + 1)) - _‖ ^ 2 = _
      rw [← hx]
      congr 2
      simp only [hAfter]
      abel
    · unfold AA SS; rw [hc1]
  · intro ω e
    obtain ⟨a, b, c⟩ := hup ω e
    simp only [hAfter, xIter, a, c]
  · intro ω
    have hx : ∀ e, xIter g η x₁ (upd ω k e : Sample n T) (s * n + m + 1 + 1)
        = xIter g η x₁ ω (s * n + m + 1 + 1) := by
      intro e
      obtain ⟨a, b, c⟩ := hup ω e
      rw [x_succ g η x₁ (upd ω k e) (s * n + m + 1) (by omega),
        x_succ g η x₁ ω (s * n + m + 1) (by omega)]
      simp only [xIter, vIter, a, b]
    have hx' : ∀ e, xIter g η x₁ (upd ω k e : Sample n T) (s * n + m + 1)
        = xIter g η x₁ ω (s * n + m + 1) := fun e => (hup ω e).1
    have hd : ∀ e, drawSeq (upd ω k e : Sample n T) (s * n + m) = ((e.1 : ℕ), e.2) :=
      drawSeq_upd T ω k
    simp only [hx, hx', hd]
    refine (sum_fst_fin hJ (fun a => ((m : ℝ) / n) •
        (g (Fin.ofNat n a) (xIter g η x₁ ω (s * n + m + 1 + 1))
          - g (Fin.ofNat n a) (xIter g η x₁ ω (s * n + m + 1)))
        - (prefixGrad g m (xIter g η x₁ ω (s * n + m + 1 + 1))
          - prefixGrad g m (xIter g η x₁ ω (s * n + m + 1))))).trans ?_
    rw [(prefix_draw g δ hvar m h1 h2.le _ _).1, smul_zero]
  · intro ω
    have hx : ∀ e, xIter g η x₁ (upd ω k e : Sample n T) (s * n + m + 1 + 1)
        = xIter g η x₁ ω (s * n + m + 1 + 1) := by
      intro e
      obtain ⟨a, b, c⟩ := hup ω e
      rw [x_succ g η x₁ (upd ω k e) (s * n + m + 1) (by omega),
        x_succ g η x₁ ω (s * n + m + 1) (by omega)]
      simp only [xIter, vIter, a, b]
    have hx' : ∀ e, xIter g η x₁ (upd ω k e : Sample n T) (s * n + m + 1)
        = xIter g η x₁ ω (s * n + m + 1) := fun e => (hup ω e).1
    have hd : ∀ e, drawSeq (upd ω k e : Sample n T) (s * n + m) = ((e.1 : ℕ), e.2) :=
      drawSeq_upd T ω k
    simp only [hx, hx', hd]
    refine (sum_fst_fin hJ (fun a => ‖((m : ℝ) / n) •
        (g (Fin.ofNat n a) (xIter g η x₁ ω (s * n + m + 1 + 1))
          - g (Fin.ofNat n a) (xIter g η x₁ ω (s * n + m + 1)))
        - (prefixGrad g m (xIter g η x₁ ω (s * n + m + 1 + 1))
          - prefixGrad g m (xIter g η x₁ ω (s * n + m + 1)))‖ ^ 2)).trans_le ?_
    have := (prefix_draw g δ hvar m h1 h2.le (xIter g η x₁ ω (s * n + m + 1))
      (xIter g η x₁ ω (s * n + m + 1 + 1))).2
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hJ, nsmul_eq_mul]
    push_cast
    rw [mul_comm (m : ℝ) n, mul_assoc]
    exact mul_le_mul_of_nonneg_left this (by positivity)

omit hvar in
lemma VV_one : VV g η x₁ T 1 ≤ 0 := by
  simp [VV, vIter, xIter, stateAt_one, EE]

omit hvar in
lemma VV_cycle (s : ℕ) : VV g η x₁ T (s * n + n + 1) ≤ AA g η x₁ T (s * n + n) := by
  have hn := Nat.pos_of_neZero n
  have hc := cyclePos_eq n s n hn le_rfl
  unfold VV AA
  refine le_of_eq ?_
  congr 1; funext ω
  rw [hc, prefixGrad_n, hAfter, vIter, stateAt_succ g η x₁ ω _ (by omega)]
  simp [stepP, hc]

lemma VV_succ (s m : ℕ) (h1 : 1 ≤ m) (h2 : m < n) (hT : s * n + m ≤ T) :
    VV g η x₁ T (s * n + m + 1)
      ≤ VV g η x₁ T (s * n + m) + δ ^ 2 * SS g η x₁ T (s * n + m) := by
  have hc1 := cyclePos_eq n s m h1 h2.le
  obtain ⟨t, ht⟩ : ∃ t, t + 1 = s * n + m := ⟨s * n + m - 1, by omega⟩
  rw [← ht] at hT hc1 ⊢
  set k : Fin T := ⟨t, by omega⟩ with hk
  have hup := fun (ω : Sample n T) e => stateAt_upd g η x₁ ω k e (t + 1) (by omega) le_rfl
  have hx : ∀ (ω : Sample n T) e, xIter g η x₁ (upd ω k e : Sample n T) (t + 1 + 1)
      = xIter g η x₁ ω (t + 1 + 1) := by
    intro ω e
    obtain ⟨a, b, c⟩ := hup ω e
    rw [x_succ g η x₁ (upd ω k e) (t + 1) (by omega), x_succ g η x₁ ω (t + 1) (by omega)]
    simp only [xIter, vIter, a, b]
  have hx' : ∀ (ω : Sample n T) e, xIter g η x₁ (upd ω k e : Sample n T) (t + 1)
      = xIter g η x₁ ω (t + 1) := fun ω e => (hup ω e).1
  have hd : ∀ (ω : Sample n T) e, drawSeq (upd ω k e : Sample n T) t = ((e.1 : ℕ), e.2) :=
    fun ω => drawSeq_upd T ω k
  have := one_step (β := Fin T) (D := fun k : Fin T => Fin (jCard n (k.val + 1)) × Fin n) k
    (fun ω : Sample n T => vIter g η x₁ ω (t + 1) - gradAvg g (xIter g η x₁ ω (t + 1)))
    (fun ω : Sample n T =>
        (g (drawSeq ω t).2 (xIter g η x₁ ω (t + 1 + 1))
          - g (drawSeq ω t).2 (xIter g η x₁ ω (t + 1)))
        - (gradAvg g (xIter g η x₁ ω (t + 1 + 1)) - gradAvg g (xIter g η x₁ ω (t + 1))))
    (fun ω : Sample n T => δ ^ 2 *
      ‖xIter g η x₁ ω (t + 1 + 1) - xIter g η x₁ ω (t + 1)‖ ^ 2)
    ?_ ?_ ?_
  · rw [EE_mul] at this
    refine le_trans (le_of_eq ?_) this
    unfold VV
    congr 1; funext ω
    have hv : vIter g η x₁ ω (t + 1 + 1) = vIter g η x₁ ω (t + 1) +
        (g (drawSeq ω t).2 (xIter g η x₁ ω (t + 1 + 1))
          - g (drawSeq ω t).2 (xIter g η x₁ ω (t + 1))) := by
      rw [x_succ g η x₁ ω (t + 1) (by omega), vIter, stateAt_succ g η x₁ ω (t + 1) (by omega)]
      simp only [stepP, hc1, h2, if_true, Nat.add_sub_cancel, vIter, xIter]
    rw [hv]
    congr 2
    abel
  · intro ω e
    simp only [vIter, (hup ω e).2.1, hx']
  · intro ω
    simp only [hx, hx', hd]
    rw [Fintype.sum_prod_type]
    simp only [active_zero, Finset.sum_const_zero]
  · intro ω
    simp only [hx, hx', hd]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_prod,
      nsmul_eq_mul]
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (var_sum g δ hvar _ _) (by positivity)

lemma AA_window (s m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ n) (h3 : s * n + m ≤ T) :
    AA g η x₁ T (s * n + m) ≤ δ ^ 2 * ∑ u ∈ Icc (s * n + 1) (s * n + m), SS g η x₁ T u :=
  window_A n T (δ ^ 2) (SS g η x₁ T) (AA g η x₁ T) (by positivity) (SS_nonneg g η x₁ T)
    (fun s _ => AA_one g η x₁ T s) (AA_succ g η x₁ T δ hvar) s m h1 h2 h3

lemma VV_window (t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ T + 1) :
    VV g η x₁ T t ≤ δ ^ 2 * ∑ j ∈ Icc 1 (2 * n),
      (if j < t then SS g η x₁ T (t - j) else 0) :=
  window_V n T (Nat.pos_of_neZero n) (δ ^ 2) (SS g η x₁ T) (AA g η x₁ T) (VV g η x₁ T)
    (by positivity) (SS_nonneg g η x₁ T)
    (fun s _ => AA_one g η x₁ T s) (AA_succ g η x₁ T δ hvar) (VV_one g η x₁ T)
    (VV_succ g η x₁ T δ hvar) (fun s _ => VV_cycle g η x₁ T s) t h1 h2

lemma VV_sum (T' : ℕ) (h : T' ≤ T) :
    ∑ t ∈ Icc 1 T', VV g η x₁ T t ≤ 2 * n * δ ^ 2 * ∑ t ∈ Icc 1 T', SS g η x₁ T t := by
  have := window_sum (2 * n) T' (δ ^ 2) (by positivity) (SS g η x₁ T) (VV g η x₁ T)
    (SS_nonneg g η x₁ T) (fun t h1 h2 => VV_window g η x₁ T δ hvar t h1 (by omega))
  push_cast at this
  exact this

end est

end PVRAux

namespace PVRAux
open Finset PrefixVR

/-! ### Smoothness -/

lemma descent {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {β : ℝ}
    (h : ConvexOptAlg.SmoothGD.IsBetaSmooth f G β) (x y : EuclideanSpace ℝ (Fin d)) :
    f y ≤ f x + inner ℝ (G x) (y - x) + β / 2 * ‖y - x‖ ^ 2 := by
  obtain ⟨hβ, hg, hL⟩ := h
  set w := y - x with hw
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • w) w t := by
    intro t; simpa using ((hasDerivAt_id t).smul_const w).const_add x
  have hφ : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ => f (x + t • w) - t * inner ℝ (G x) w - β / 2 * ‖w‖ ^ 2 * t ^ 2)
      (inner ℝ (G (x + t • w)) w - inner ℝ (G x) w - β * ‖w‖ ^ 2 * t) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => f (x + t • w)) (inner ℝ (G (x + t • w)) w) t := by
      have := (hg (x + t • w)).hasFDerivAt.comp_hasDerivAt t (hline t)
      simp only [InnerProductSpace.toDual_apply_apply] at this
      exact this
    have h2 : HasDerivAt (fun t : ℝ => t * inner ℝ (G x) w) (inner ℝ (G x) w) t := by
      simpa using (hasDerivAt_id t).mul_const (inner ℝ (G x) w)
    have h3 : HasDerivAt (fun t : ℝ => β / 2 * ‖w‖ ^ 2 * t ^ 2) (β * ‖w‖ ^ 2 * t) t := by
      have := (hasDerivAt_pow 2 t).const_mul (β / 2 * ‖w‖ ^ 2)
      exact this.congr_deriv (by norm_num; ring)
    exact (h1.sub h2).sub h3
  have hanti : AntitoneOn
      (fun t : ℝ => f (x + t • w) - t * inner ℝ (G x) w - β / 2 * ‖w‖ ^ 2 * t ^ 2)
      (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ => (hφ t).continuousAt.continuousWithinAt)
      (fun t _ => (hφ t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hφ t).deriv, ← inner_sub_left]
    have h1 := real_inner_le_norm (G (x + t • w) - G x) w
    have h2 := hL (x + t • w) x
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1] at h2
    have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg w)
    nlinarith
  have := hanti (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [one_smul, zero_smul, add_zero, hw, add_sub_cancel] at this
  simp only [hw]
  linarith

lemma descent_step {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {β η : ℝ} (hη : 0 < η)
    (h : ConvexOptAlg.SmoothGD.IsBetaSmooth f G β) (x y v : EuclideanSpace ℝ (Fin d))
    (hy : y = x - η • v) :
    f y ≤ f x - η / 2 * ‖G x‖ ^ 2 + η / 2 * ‖v - G x‖ ^ 2
      - (1 / (2 * η) - β / 2) * ‖y - x‖ ^ 2 := by
  have h1 := descent h x y
  have e : y - x = -(η • v) := by rw [hy]; abel
  have e1 : inner ℝ (G x) (y - x) = -(η * inner ℝ v (G x)) := by
    rw [e, inner_neg_right, inner_smul_right, real_inner_comm]
  have e2 : ‖y - x‖ ^ 2 = η ^ 2 * ‖v‖ ^ 2 := by
    rw [e, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have e3 := norm_sub_sq_real v (G x)
  have e4 : 1 / (2 * η) * ‖y - x‖ ^ 2 = η / 2 * ‖v‖ ^ 2 := by
    rw [e2]; field_simp
  rw [e1] at h1
  rw [e3, sub_mul, e4]
  linarith

section smooth
variable {n d : ℕ} [NeZero n] {fi : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

lemma assumption3_of_smooth {L : ℝ} (hL : 0 < L)
    (hA1 : ∀ i, ConvexOptAlg.SmoothGD.IsBetaSmooth (fi i) (g i) L) : Assumption3 fi g L L := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_neZero n⟩⟩
  refine ⟨fun i x => (hA1 i).2.1 x, hL, ⟨hL.le, fun x => ?_, fun x y => ?_⟩, hL.le, fun x y => ?_⟩
  · rw [hasGradientAt_iff_hasFDerivAt]
    have h1 : HasFDerivAt (fun x => ∑ i, fi i x)
        (∑ i, InnerProductSpace.toDual ℝ _ (g i x)) x :=
      HasFDerivAt.fun_sum fun i _ => ((hA1 i).2.1 x).hasFDerivAt
    have h2 := h1.const_mul ((n : ℝ)⁻¹)
    have e : InnerProductSpace.toDual ℝ _ (gradAvg g x)
        = (n : ℝ)⁻¹ • ∑ i, InnerProductSpace.toDual ℝ _ (g i x) := by
      rw [gradAvg, map_smul, map_sum]
    rw [e]
    exact h2
  · unfold gradAvg
    rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hn), inv_mul_le_iff₀ hn]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => (hA1 i).2.2 x y).trans ?_
    simp
  · rw [inv_mul_le_iff₀ hn]
    have h1 := var_le (fun i => g i x - g i y) 0
    have h2 : ∑ i, ‖g i x - g i y - 0‖ ^ 2 ≤ n * (L ^ 2 * ‖x - y‖ ^ 2) := by
      refine (Finset.sum_le_sum fun i _ => (?_ : _ ≤ L ^ 2 * ‖x - y‖ ^ 2)).trans ?_
      · rw [sub_zero, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) ((hA1 i).2.2 x y) 2
      · simp
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) (h1.trans h2)
    congr 2
    simp only [gradAvg, Finset.sum_sub_distrib, smul_sub, Fintype.card_fin]
    abel

omit [NeZero n] in
lemma grad_eq {Lf δ : ℝ} (hA3 : Assumption3 fi g Lf δ) :
    gradient (KatyushaNs.favg fi) = gradAvg g :=
  funext fun x => (hA3.2.2.1.2.1 x).gradient

end smooth

/-! ### Expected descent for Algorithm 1 -/

section desc
variable {n d : ℕ} [NeZero n] (fi : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (Lf δ : ℝ)
    (hA3 : Assumption3 fi g Lf δ)
    (η : ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) (T : ℕ)

noncomputable def FF (t : ℕ) : ℝ :=
  EE (fun ω : Sample n T => KatyushaNs.favg fi (xIter g η x₁ ω t))

noncomputable def GG (t : ℕ) : ℝ :=
  EE (fun ω : Sample n T => ‖gradAvg g (xIter g η x₁ ω t)‖ ^ 2)

include hA3 in
lemma FF_succ (hη : 0 < η) (t : ℕ) (ht : 1 ≤ t) :
    FF fi g η x₁ T (t + 1) ≤ FF fi g η x₁ T t - η / 2 * GG g η x₁ T t
      + η / 2 * VV g η x₁ T t - (1 / (2 * η) - Lf / 2) * SS g η x₁ T t := by
  unfold FF GG VV SS
  rw [← EE_mul, ← EE_mul, ← EE_mul, ← EE_sub, ← EE_add, ← EE_sub]
  exact EE_mono fun ω => descent_step hη hA3.2.2.1 _ _ _ (x_succ g η x₁ ω t ht)

lemma sample_nonempty (hT : 1 ≤ T) : Nonempty (Sample n T) :=
  ⟨(⟨0, hT⟩, fun _ => (0, 0))⟩

lemma FF_one (hT : 1 ≤ T) : FF fi g η x₁ T 1 = KatyushaNs.favg fi x₁ := by
  have := sample_nonempty (n := n) T hT
  simp only [FF, xIter, stateAt_one]
  exact EE_const _

lemma FF_ge (hA2 : BddBelow (Set.range (KatyushaNs.favg fi))) (hT : 1 ≤ T) (t : ℕ) :
    ⨅ x, KatyushaNs.favg fi x ≤ FF fi g η x₁ T t := by
  have := sample_nonempty (n := n) T hT
  rw [← EE_const (α := Sample n T) (⨅ x, KatyushaNs.favg fi x)]
  exact EE_mono fun ω => ciInf_le hA2 _

include hA3 in
lemma GG_avg (hA2 : BddBelow (Set.range (KatyushaNs.favg fi))) (hη : 0 < η)
    (h44 : Lf * η + 2 * n * δ ^ 2 * η ^ 2 ≤ 1) (hT : 1 ≤ T) :
    (T : ℝ)⁻¹ * ∑ t ∈ Icc 1 T, GG g η x₁ T t
      ≤ 2 * (KatyushaNs.favg fi x₁ - ⨅ x, KatyushaNs.favg fi x) / (η * T) := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have key : ∀ N : ℕ, FF fi g η x₁ T (N + 1) ≤ FF fi g η x₁ T 1
      - η / 2 * ∑ t ∈ Icc 1 N, GG g η x₁ T t + η / 2 * ∑ t ∈ Icc 1 N, VV g η x₁ T t
      - (1 / (2 * η) - Lf / 2) * ∑ t ∈ Icc 1 N, SS g η x₁ T t := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have := FF_succ fi g Lf δ hA3 η x₁ T hη (N + 1) (by omega)
      simp only [Finset.sum_Icc_succ_top (show 1 ≤ N + 1 by omega), mul_add]
      linarith
  have h1 := key T
  have h2 := VV_sum g η x₁ T δ hA3.2.2.2.2 T le_rfl
  have h3 := FF_ge fi g η x₁ T hA2 hT (T + 1)
  rw [FF_one fi g η x₁ T hT] at h1
  set S := ∑ t ∈ Icc 1 T, SS g η x₁ T t with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => SS_nonneg g η x₁ T _
  have h4 : η / 2 * (2 * n * δ ^ 2 * S) ≤ (1 / (2 * η) - Lf / 2) * S := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hS0
    rw [← sub_nonneg]
    have : 1 / (2 * η) - Lf / 2 - η / 2 * (2 * n * δ ^ 2)
        = (1 - (Lf * η + 2 * n * δ ^ 2 * η ^ 2)) / (2 * η) := by field_simp; ring
    rw [this]
    exact div_nonneg (by linarith) (by positivity)
  have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ η / 2 by positivity)
  have h6 : η / 2 * ∑ t ∈ Icc 1 T, GG g η x₁ T t
      ≤ KatyushaNs.favg fi x₁ - ⨅ x, KatyushaNs.favg fi x := by linarith
  rw [le_div_iff₀ (by positivity)]
  calc (T : ℝ)⁻¹ * (∑ t ∈ Icc 1 T, GG g η x₁ T t) * (η * T)
      = 2 * (η / 2 * ∑ t ∈ Icc 1 T, GG g η x₁ T t) := by field_simp
    _ ≤ _ := by linarith

lemma output_avg (hT : 1 ≤ T) :
    EE (fun ω : Sample n T => ‖gradAvg g (output g η x₁ ω)‖ ^ 2)
      = (T : ℝ)⁻¹ * ∑ t ∈ Icc 1 T, GG g η x₁ T t := by
  have := EE_tau (W := (k : Fin T) → Fin (jCard n (k.val + 1)) × Fin n) hT
    (fun k (ω : Sample n T) => ‖gradAvg g (xIter g η x₁ ω (k.val + 1))‖ ^ 2) (by
      intro k a w
      have := (stateAt_congr g η x₁ (a, w) (k, w) (k.val + 1) (by omega) fun _ _ => rfl).1
      simp only [xIter, this])
  simp only [output_eq]
  refine Eq.trans this ?_
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun k => EE fun ω : Sample n T =>
    ‖gradAvg g (xIter g η x₁ ω (k + 1))‖ ^ 2) T, Finset.range_eq_Ico]
  rw [Finset.sum_Ico_add' (fun k => EE fun ω : Sample n T =>
    ‖gradAvg g (xIter g η x₁ ω k)‖ ^ 2) 0 T 1]
  rfl

end desc

/-- the stepsize condition for `η = 1/(2K)`, `K = L_f + √(2n) δ` -/
lemma param (n : ℕ) (Lf δ : ℝ) (hL : 0 < Lf) (hδ : 0 ≤ δ) :
    0 < Lf + Real.sqrt (2 * n) * δ ∧
    Lf * (1 / (2 * (Lf + Real.sqrt (2 * n) * δ)))
      + 4 * n * δ ^ 2 * (1 / (2 * (Lf + Real.sqrt (2 * n) * δ))) ^ 2 ≤ 1 := by
  set κ := Real.sqrt (2 * n) * δ with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hκ2 : 2 * n * δ ^ 2 = κ ^ 2 := by
    rw [hκ, mul_pow, Real.sq_sqrt (by positivity)]
  have hK : 0 < Lf + κ := by positivity
  refine ⟨hK, ?_⟩
  have e : 4 * n * δ ^ 2 = 2 * κ ^ 2 := by rw [← hκ2]; ring
  rw [e]
  have : Lf * (1 / (2 * (Lf + κ))) + 2 * κ ^ 2 * (1 / (2 * (Lf + κ))) ^ 2
      = (Lf * (Lf + κ) + κ ^ 2) / (2 * (Lf + κ) ^ 2) := by field_simp
  rw [this, div_le_one (by positivity)]
  nlinarith [mul_nonneg hL.le hκ0, sq_nonneg κ]

end PVRAux

namespace PVRAux
open Finset PrefixVR PrefixVR.Supplement

/-! ### Deterministic description of Algorithm 2 -/

section spec
variable {n d : ℕ}

/-- `m` returns `a`, makes at most `c` gradient queries and exactly `p` proximal calls. -/
def Spec {α : Type} (c p : ℕ) (m : LogM2 n d α) (a : α) : Prop :=
  ∀ l, ∃ L L', L.length ≤ c ∧ L'.length = p ∧ m.run l = (a, (l.1 ++ L, l.2 ++ L'))

lemma Spec.pure {α : Type} (a : α) : Spec (n := n) (d := d) 0 0 (Pure.pure a) a :=
  fun l => ⟨[], [], by simp, by simp, by simp; rfl⟩

lemma Spec.bind {α β : Type} {c p c' p' : ℕ} {m : LogM2 n d α} {a : α} {f : α → LogM2 n d β}
    {b : β} (h1 : Spec c p m a) (h2 : Spec c' p' (f a) b) :
    Spec (c + c') (p + p') (m >>= f) b := by
  intro l
  obtain ⟨L1, L1', h3, h4, h5⟩ := h1 l
  obtain ⟨L2, L2', h6, h7, h8⟩ := h2 (l.1 ++ L1, l.2 ++ L1')
  refine ⟨L1 ++ L2, L1' ++ L2', by rw [List.length_append]; omega,
    by rw [List.length_append]; omega, ?_⟩
  rw [StateT.run_bind, h5]
  change (f a).run _ = _
  rw [h8]
  simp

lemma Spec.mono {α : Type} {c c' p : ℕ} {m : LogM2 n d α} {a : α} (h : Spec c p m a)
    (hc : c ≤ c') : Spec c' p m a := by
  intro l
  obtain ⟨L, L', h1, h2, h3⟩ := h l
  exact ⟨L, L', h1.trans hc, h2, h3⟩

variable (gf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))

lemma Spec.grad (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) :
    Spec 1 0 (logGrad gf i x) (gf i x) :=
  fun l => ⟨[(i, x)], [], by simp, by simp, by simp [logGrad]; rfl⟩

lemma Spec.prox (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) : Spec (n := n) 0 1 (logProx P z) (P z) :=
  fun l => ⟨[], [z], by simp, by simp, by simp [logProx]; rfl⟩

lemma Spec.fold {ι : Type} (c : ℕ) (F : EuclideanSpace ℝ (Fin d) → ι →
      LogM2 n d (EuclideanSpace ℝ (Fin d))) (v : ι → EuclideanSpace ℝ (Fin d))
    (hF : ∀ acc i, Spec c 0 (F acc i) (acc + v i)) (Q : List ι) :
    ∀ acc, Spec (Q.length * c) 0 (Q.foldlM F acc) (acc + (Q.map v).sum) := by
  induction Q with
  | nil => intro acc; simpa using Spec.pure acc
  | cons a Q ih =>
    intro acc
    rw [List.foldlM_cons, List.map_cons, List.sum_cons, ← add_assoc]
    refine Spec.mono (c := c + Q.length * c) ?_
      (by simp only [List.length_cons]; exact le_of_eq (by ring))
    exact Spec.bind (p := 0) (p' := 0) (hF acc a) (ih _)

lemma Spec.pair (acc : EuclideanSpace ℝ (Fin d)) (i : Fin n) (x y : EuclideanSpace ℝ (Fin d)) :
    Spec 2 0 (do
        let a ← logGrad gf i y
        let c ← logGrad gf i x
        Pure.pure (acc + (a - c)) : LogM2 n d _) (acc + (gf i y - gf i x)) :=
  Spec.bind (c := 1) (p := 0) (c' := 1) (p' := 0) (Spec.grad gf i y)
    (Spec.bind (c := 1) (p := 0) (c' := 0) (p' := 0) (Spec.grad gf i x)
      (Spec.pure (acc + (gf i y - gf i x))))

lemma Spec.single (acc : EuclideanSpace ℝ (Fin d)) (i : Fin n) (y : EuclideanSpace ℝ (Fin d)) :
    Spec 1 0 (do
        let a ← logGrad gf i y
        Pure.pure (acc + a) : LogM2 n d _) (acc + gf i y) :=
  Spec.bind (c := 1) (p := 0) (c' := 0) (p' := 0) (Spec.grad gf i y) (Spec.pure (acc + gf i y))

end spec

section sem2
variable {n d : ℕ} [NeZero n]
  (gf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))

noncomputable def hP2 (b t : ℕ) (jd : Fin b → ℕ) (h x y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (if cyclePos (numBlocks n b) t = 1 then (0 : EuclideanSpace ℝ (Fin d)) else h)
    + ((blockEnd n b (cyclePos (numBlocks n b) t - 1) : ℝ) / ((n : ℝ) * b)) •
      (if 0 < blockEnd n b (cyclePos (numBlocks n b) t - 1) then
        ∑ l, (gf (Fin.ofNat n (jd l)) y - gf (Fin.ofNat n (jd l)) x) else 0)
    + (n : ℝ)⁻¹ • ((List.range' (blockEnd n b (cyclePos (numBlocks n b) t - 1))
        (blockEnd n b (cyclePos (numBlocks n b) t)
          - blockEnd n b (cyclePos (numBlocks n b) t - 1))).map
        fun i => gf (Fin.ofNat n i) y).sum

noncomputable def stepP2 (η : ℝ) (b t τ : ℕ) (jd : Fin b → ℕ) (id : Fin b → Fin n)
    (st : State d) : State d :=
  ⟨P (st.x - η • st.v),
    if cyclePos (numBlocks n b) t < numBlocks n b then
      st.v + (b : ℝ)⁻¹ • ∑ l, (gf (id l) (P (st.x - η • st.v)) - gf (id l) st.x)
    else hP2 gf b t jd st.h st.x (P (st.x - η • st.v)),
    hP2 gf b t jd st.h st.x (P (st.x - η • st.v)),
    if t = τ then P (st.x - η • st.v) else st.xout⟩

omit [NeZero n] in
lemma block_len (b r : ℕ) : blockEnd n b r - blockEnd n b (r - 1) ≤ b := by
  unfold blockEnd
  rcases r with _ | r
  · simp
  · have : (r + 1) * b = r * b + b := by ring
    simp only [Nat.add_sub_cancel, this]; omega

lemma step2_spec (η : ℝ) (b t τ : ℕ) (jd : Fin b → ℕ) (id : Fin b → Fin n) (st : State d) :
    Spec (5 * b) 1 (step2 (logGrad gf) (logProx P) η b t τ jd id st)
      (stepP2 gf P η b t τ jd id st) := by
  have hb := block_len (n := n) b (cyclePos (numBlocks n b) t)
  set y := P (st.x - η • st.v) with hy
  have s1 := Spec.fold 2 _ (fun l => gf (Fin.ofNat n (jd l)) y - gf (Fin.ofNat n (jd l)) st.x)
    (fun acc l => Spec.pair gf acc (Fin.ofNat n (jd l)) st.x y) (List.finRange b) 0
  rw [zero_add, List.length_finRange, ← Fin.sum_univ_def] at s1
  have s2 := Spec.fold 1 (fun (acc : EuclideanSpace ℝ (Fin d)) i => do
      let a ← logGrad gf (Fin.ofNat n i) y
      pure (acc + a)) (fun i => gf (Fin.ofNat n i) y)
      (fun acc i => Spec.single gf acc (Fin.ofNat n i) y)
      (List.range' (blockEnd n b (cyclePos (numBlocks n b) t - 1))
        (blockEnd n b (cyclePos (numBlocks n b) t)
          - blockEnd n b (cyclePos (numBlocks n b) t - 1))) 0
  rw [zero_add, List.length_range', mul_one] at s2
  have s3 := Spec.fold 2 _ (fun l => gf (id l) y - gf (id l) st.x)
    (fun acc l => Spec.pair gf acc (id l) st.x y) (List.finRange b) 0
  rw [zero_add, List.length_finRange, ← Fin.sum_univ_def] at s3
  set k := blockEnd n b (cyclePos (numBlocks n b) t - 1) with hk
  set k' := blockEnd n b (cyclePos (numBlocks n b) t) with hk'
  -- the four branches
  have fin : ∀ s s' : State d, s = s' → Spec (n := n) (d := d) 0 0 (pure s) s' :=
    fun s s' h => by subst h; exact Spec.pure s
  by_cases h1 : 0 < k <;> by_cases h2 : cyclePos (numBlocks n b) t < numBlocks n b
  · refine Spec.mono (c := 0 + (b * 2 + ((k' - k) + (b * 2 + (0 + 0))))) ?_ (by omega)
    unfold step2
    simp only [← hk, ← hk', if_pos h1, if_pos h2]
    refine Spec.bind (p := 1) (p' := 0) (Spec.prox (n := n) P (st.x - η • st.v)) ?_
    refine Spec.bind (p := 0) (p' := 0) s1 ?_
    refine Spec.bind (p := 0) (p' := 0) s2 ?_
    refine Spec.bind (p := 0) (p' := 0) s3 ?_
    refine Spec.bind (p := 0) (p' := 0) (Spec.pure _) ?_
    refine fin _ _ ?_
    simp only [stepP2, hP2, ← hk, ← hk', if_pos h1, if_pos h2, ← hy]
  · refine Spec.mono (c := 0 + (b * 2 + ((k' - k) + (0 + 0)))) ?_ (by omega)
    unfold step2
    simp only [← hk, ← hk', if_pos h1, if_neg h2]
    refine Spec.bind (p := 1) (p' := 0) (Spec.prox (n := n) P (st.x - η • st.v)) ?_
    refine Spec.bind (p := 0) (p' := 0) s1 ?_
    refine Spec.bind (p := 0) (p' := 0) s2 ?_
    refine Spec.bind (p := 0) (p' := 0) (Spec.pure _) ?_
    refine fin _ _ ?_
    simp only [stepP2, hP2, ← hk, ← hk', if_pos h1, if_neg h2, ← hy]
  · refine Spec.mono (c := 0 + (0 + ((k' - k) + (b * 2 + (0 + 0))))) ?_ (by omega)
    unfold step2
    simp only [← hk, ← hk', if_neg h1, if_pos h2]
    refine Spec.bind (p := 1) (p' := 0) (Spec.prox (n := n) P (st.x - η • st.v)) ?_
    refine Spec.bind (p := 0) (p' := 0) (Spec.pure _) ?_
    refine Spec.bind (p := 0) (p' := 0) s2 ?_
    refine Spec.bind (p := 0) (p' := 0) s3 ?_
    refine Spec.bind (p := 0) (p' := 0) (Spec.pure _) ?_
    refine fin _ _ ?_
    simp only [stepP2, hP2, ← hk, ← hk', if_neg h1, if_pos h2, ← hy]
  · refine Spec.mono (c := 0 + (0 + ((k' - k) + (0 + 0)))) ?_ (by omega)
    unfold step2
    simp only [← hk, ← hk', if_neg h1, if_neg h2]
    refine Spec.bind (p := 1) (p' := 0) (Spec.prox (n := n) P (st.x - η • st.v)) ?_
    refine Spec.bind (p := 0) (p' := 0) (Spec.pure _) ?_
    refine Spec.bind (p := 0) (p' := 0) s2 ?_
    refine Spec.bind (p := 0) (p' := 0) (Spec.pure _) ?_
    refine fin _ _ ?_
    simp only [stepP2, hP2, ← hk, ← hk', if_neg h1, if_neg h2, ← hy]

omit [NeZero n] in
lemma init_spec (x₁ : EuclideanSpace ℝ (Fin d)) :
    Spec n 0 (init (logGrad gf) x₁) (⟨x₁, gradAvg gf x₁, 0, x₁⟩ : State d) := by
  have := Spec.fold 1 (fun (acc : EuclideanSpace ℝ (Fin d)) i => do
      let a ← logGrad gf i x₁
      pure (acc + a)) (fun i => gf i x₁)
      (fun acc i => Spec.single gf acc i x₁) (List.finRange n) 0
  rw [zero_add, List.length_finRange, ← Fin.sum_univ_def, mul_one] at this
  exact Spec.bind (c := n) (p := 0) (c' := 0) (p' := 0) this
    (Spec.pure (⟨x₁, gradAvg gf x₁, 0, x₁⟩ : State d))

variable {b T : ℕ} (η : ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) (ω : Sample2 n b T)

lemma stateAt2_one : stateAt2 gf P η b x₁ ω 1 = ⟨x₁, gradAvg gf x₁, 0, x₁⟩ := by
  obtain ⟨L, L', -, -, h⟩ := init_spec gf x₁ ([], [])
  simp only [stateAt2, run2, runUpTo2, Nat.sub_self, h]

lemma stateAt2_succ (t : ℕ) (ht : 1 ≤ t) : stateAt2 gf P η b x₁ ω (t + 1)
    = stepP2 gf P η b t (tau2 ω) (drawSeq2 ω (t - 1)).1 (drawSeq2 ω (t - 1)).2
      (stateAt2 gf P η b x₁ ω t) := by
  obtain ⟨t, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  simp only [Nat.add_sub_cancel, stateAt2, run2, runUpTo2]
  rw [StateT.run_bind]
  obtain ⟨L, L', -, -, h⟩ := step2_spec gf P η b (t + 1) (tau2 ω) (drawSeq2 ω t).1 (drawSeq2 ω t).2
    ((runUpTo2 (logGrad gf) (logProx P) η b x₁ (tau2 ω) (drawSeq2 ω) t).run ([], [])).1
    ((runUpTo2 (logGrad gf) (logProx P) η b x₁ (tau2 ω) (drawSeq2 ω) t).run ([], [])).2
  exact congrArg Prod.fst h

lemma logs2 : (gradLog2 gf P η b x₁ ω).length ≤ n + 5 * b * T ∧
    (proxLog2 gf P η b x₁ ω).length = T := by
  have key : ∀ k, ((run2 gf P η b x₁ ω k).run ([], [])).2.1.length ≤ n + 5 * b * k ∧
      ((run2 gf P η b x₁ ω k).run ([], [])).2.2.length = k := by
    intro k
    induction k with
    | zero =>
      obtain ⟨L, L', h1, h2, h⟩ := init_spec gf x₁ ([], [])
      simp only [run2, runUpTo2, h]
      simp [h1, h2]
    | succ k ih =>
      obtain ⟨L, L', h1, h2, h⟩ := step2_spec gf P η b (k + 1) (tau2 ω) (drawSeq2 ω k).1
        (drawSeq2 ω k).2
        ((runUpTo2 (logGrad gf) (logProx P) η b x₁ (tau2 ω) (drawSeq2 ω) k).run ([], [])).1
        ((runUpTo2 (logGrad gf) (logProx P) η b x₁ (tau2 ω) (drawSeq2 ω) k).run ([], [])).2
      have e : ((run2 gf P η b x₁ ω (k + 1)).run ([], [])).2
          = (((run2 gf P η b x₁ ω k).run ([], [])).2.1 ++ L,
            ((run2 gf P η b x₁ ω k).run ([], [])).2.2 ++ L') := congrArg Prod.snd h
      rw [e]
      simp only [List.length_append]
      refine ⟨?_, by omega⟩
      have : 5 * b * (k + 1) = 5 * b * k + 5 * b := by ring
      omega
  exact key T

lemma x2_succ (t : ℕ) (ht : 1 ≤ t) :
    xIter2 gf P η b x₁ ω (t + 1)
      = P (xIter2 gf P η b x₁ ω t - η • (stateAt2 gf P η b x₁ ω t).v) := by
  simp only [xIter2, stateAt2_succ gf P η x₁ ω t ht, stepP2]

lemma output2_eq : output2 gf P η b x₁ ω = xIter2 gf P η b x₁ ω (tau2 ω + 1) := by
  have key : ∀ t, tau2 ω + 1 ≤ t →
      (stateAt2 gf P η b x₁ ω t).xout = xIter2 gf P η b x₁ ω (tau2 ω + 1) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      rw [xIter2, stateAt2_succ gf P η x₁ ω _ (by simp [tau2])]; simp [stepP2]
    | succ t ht ih =>
      rw [stateAt2_succ gf P η x₁ ω t (by omega)]
      simp only [stepP2]
      rw [if_neg (by omega), ih]
  exact key (T + 1) (by have := ω.1.2; simp only [tau2]; omega)

lemma stateAt2_congr (ω ω' : Sample2 n b T) (t : ℕ) (ht : 1 ≤ t)
    (h : ∀ k : Fin T, k.val + 1 < t → ω.2 k = ω'.2 k) :
    (stateAt2 gf P η b x₁ ω t).x = (stateAt2 gf P η b x₁ ω' t).x ∧
    (stateAt2 gf P η b x₁ ω t).v = (stateAt2 gf P η b x₁ ω' t).v ∧
    (stateAt2 gf P η b x₁ ω t).h = (stateAt2 gf P η b x₁ ω' t).h := by
  induction t, ht using Nat.le_induction with
  | base => simp [stateAt2_one]
  | succ t ht ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun k hk => h k (by omega)
    have hd : drawSeq2 ω (t - 1) = drawSeq2 ω' (t - 1) := by
      unfold drawSeq2
      split_ifs with hk
      · rw [h ⟨t - 1, hk⟩ (by simp only; omega)]
      · rfl
    rw [stateAt2_succ gf P η x₁ ω t ht, stateAt2_succ gf P η x₁ ω' t ht, hd]
    simp only [stepP2, h1, h2, h3, and_self]

lemma stateAt2_upd (ω : Sample2 n b T) (k : Fin T) (e) (t : ℕ) (ht : 1 ≤ t)
    (htk : t ≤ k.val + 1) :
    (stateAt2 gf P η b x₁ (upd ω k e) t).x = (stateAt2 gf P η b x₁ ω t).x ∧
    (stateAt2 gf P η b x₁ (upd ω k e) t).v = (stateAt2 gf P η b x₁ ω t).v ∧
    (stateAt2 gf P η b x₁ (upd ω k e) t).h = (stateAt2 gf P η b x₁ ω t).h := by
  refine stateAt2_congr gf P η x₁ _ _ t ht fun k' hk' => ?_
  have : k' ≠ k := by rintro rfl; omega
  simp [upd, this]

lemma drawSeq2_upd (ω : Sample2 n b T) (k : Fin T)
    (e : (Fin b → Fin (pCard n b (k.val + 1))) × (Fin b → Fin n)) :
    drawSeq2 (upd ω k e : Sample2 n b T) k.val = (fun l => ((e.1 l : Fin _) : ℕ), e.2) := by
  simp [drawSeq2, upd]

end sem2

end PVRAux

namespace PVRAux
open Finset PrefixVR PrefixVR.Supplement

/-! ### Batched draws -/

section batch2
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
lemma sum_coord {α : Type*} [Fintype α] [DecidableEq α] {b : ℕ} (l : Fin b) (ζ : α → H)
    (h0 : ∑ a, ζ a = 0) : ∑ J : Fin b → α, ζ (J l) = 0 := by
  have := Equiv.sum_comp (Equiv.funSplitAt l α) (fun p => ζ p.1)
  rw [Fintype.sum_prod_type_right] at this
  simp only [h0, Finset.sum_const_zero] at this
  exact this

lemma batch_avg {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] (b : ℕ) (hb : 1 ≤ b)
    (ζ : α → H) (h0 : ∑ a, ζ a = 0) (B : ℝ)
    (hB : ∑ a, ‖ζ a‖ ^ 2 ≤ (Fintype.card α : ℝ) * B) :
    ∑ J : Fin b → α, (b : ℝ)⁻¹ • ∑ l, ζ (J l) = 0 ∧
    ∑ J : Fin b → α, ‖(b : ℝ)⁻¹ • ∑ l, ζ (J l)‖ ^ 2
      ≤ (Fintype.card (Fin b → α) : ℝ) * (B / b) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  constructor
  · rw [← Finset.smul_sum, Finset.sum_comm]
    simp only [sum_coord _ ζ h0, Finset.sum_const_zero, smul_zero]
  · simp only [norm_smul, mul_pow, ← Finset.mul_sum, Real.norm_eq_abs, sq_abs]
    have := mul_le_mul_of_nonneg_left (batch b ζ h0 B hB) (show 0 ≤ ((b : ℝ)⁻¹) ^ 2 by positivity)
    refine this.trans (le_of_eq ?_)
    field_simp

lemma sum_fst_batch {J m n b : ℕ} (h : J = m) {M : Type*} [AddCommMonoid M]
    (F : (Fin b → ℕ) → M) :
    ∑ e : (Fin b → Fin J) × (Fin b → Fin n), F (fun l => (e.1 l : ℕ))
      = Fintype.card (Fin b → Fin n) • ∑ a : Fin b → Fin m, F (fun l => (a l : ℕ)) := by
  subst h
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Finset.smul_sum]

end batch2

section blocks

lemma numBlocks_spec {n b : ℕ} (hb : 1 ≤ b) (hn : 1 ≤ n) :
    1 ≤ numBlocks n b ∧ n ≤ numBlocks n b * b ∧ ∀ m, m < numBlocks n b → m * b < n := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨Nat.ceil_pos.2 (by positivity), ?_, fun m hm => ?_⟩
  · have := Nat.le_ceil ((n : ℝ) / b)
    rw [div_le_iff₀ hb'] at this
    exact_mod_cast this
  · have := Nat.lt_ceil.1 hm
    rw [lt_div_iff₀ hb'] at this
    exact_mod_cast this

variable {n d : ℕ} [NeZero n]
  (gf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))

lemma prefix_block (k j : ℕ) (h : k + j ≤ n) (y : EuclideanSpace ℝ (Fin d)) :
    prefixGrad gf (k + j) y = prefixGrad gf k y
      + (n : ℝ)⁻¹ • ((List.range' k j).map fun i => gf (Fin.ofNat n i) y).sum := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, prefixGrad_succ gf (k + j) (by omega), ih (by omega), List.range'_concat]
    simp only [List.map_append, List.sum_append, smul_add, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, one_mul, add_assoc]

end blocks

/-! ### The estimator recursions of Algorithm 2 -/

instance (n b t : ℕ) : NeZero (pCard n b t) := ⟨by unfold pCard; omega⟩

section est2
variable {n d : ℕ} [NeZero n]
  (gf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (η : ℝ) (b : ℕ) (x₁ : EuclideanSpace ℝ (Fin d)) (T : ℕ)

noncomputable def SS2 (u : ℕ) : ℝ :=
  EE (fun ω : Sample2 n b T =>
    ‖xIter2 gf P η b x₁ ω (u + 1) - xIter2 gf P η b x₁ ω u‖ ^ 2)

noncomputable def AA2 (t : ℕ) : ℝ :=
  EE (fun ω : Sample2 n b T => ‖(stateAt2 gf P η b x₁ ω (t + 1)).h
    - prefixGrad gf (blockEnd n b (cyclePos (numBlocks n b) t))
        (xIter2 gf P η b x₁ ω (t + 1))‖ ^ 2)

noncomputable def VV2 (t : ℕ) : ℝ :=
  EE (fun ω : Sample2 n b T =>
    ‖(stateAt2 gf P η b x₁ ω t).v - gradAvg gf (xIter2 gf P η b x₁ ω t)‖ ^ 2)

lemma SS2_nonneg (u : ℕ) : 0 ≤ SS2 gf P η b x₁ T u := EE_nonneg fun _ => by positivity

lemma h2_succ (ω : Sample2 n b T) (t : ℕ) (ht : 1 ≤ t) :
    (stateAt2 gf P η b x₁ ω (t + 1)).h
      = hP2 gf b t (drawSeq2 ω (t - 1)).1 (stateAt2 gf P η b x₁ ω t).h
        (xIter2 gf P η b x₁ ω t) (xIter2 gf P η b x₁ ω (t + 1)) := by
  rw [x2_succ gf P η x₁ ω t ht, stateAt2_succ gf P η x₁ ω t ht]; rfl

lemma VV2_one : VV2 gf P η b x₁ T 1 ≤ 0 := by
  simp [VV2, xIter2, stateAt2_one, EE]

variable (hb : 1 ≤ b)
include hb

lemma AA2_one (s : ℕ) : AA2 gf P η b x₁ T (s * numBlocks n b + 1) ≤ 0 := by
  obtain ⟨hq, -, -⟩ := numBlocks_spec hb (Nat.pos_of_neZero n)
  have hc := cyclePos_eq (numBlocks n b) s 1 le_rfl hq
  unfold AA2
  refine le_of_eq ?_
  have : ∀ ω : Sample2 n b T, ‖(stateAt2 gf P η b x₁ ω (s * numBlocks n b + 1 + 1)).h
    - prefixGrad gf (blockEnd n b (cyclePos (numBlocks n b) (s * numBlocks n b + 1)))
        (xIter2 gf P η b x₁ ω (s * numBlocks n b + 1 + 1))‖ ^ 2 = 0 := by
    intro ω
    rw [h2_succ gf P η b x₁ T ω _ (by omega), hP2, hc]
    have e0 : blockEnd n b (1 - 1) = 0 := by simp [blockEnd]
    have := prefix_block gf 0 (blockEnd n b 1) (by simp [blockEnd])
      (xIter2 gf P η b x₁ ω (s * numBlocks n b + 1 + 1))
    rw [prefixGrad_zero, zero_add, zero_add] at this
    rw [e0, this]
    simp
  simp only [this]
  simp [EE]

lemma VV2_cycle (s : ℕ) : VV2 gf P η b x₁ T (s * numBlocks n b + numBlocks n b + 1)
    ≤ AA2 gf P η b x₁ T (s * numBlocks n b + numBlocks n b) := by
  obtain ⟨hq, hq2, -⟩ := numBlocks_spec hb (Nat.pos_of_neZero n)
  have hc := cyclePos_eq (numBlocks n b) s (numBlocks n b) hq le_rfl
  have he : blockEnd n b (numBlocks n b) = n := by simp only [blockEnd]; omega
  unfold VV2 AA2
  refine le_of_eq ?_
  congr 1; funext ω
  rw [hc, he, prefixGrad_n, stateAt2_succ gf P η x₁ ω _ (by omega)]
  simp [stepP2, hc]

variable (δ : ℝ) (hvar : Variation gf δ)
include hvar

lemma AA2_succ (s m : ℕ) (h1 : 1 ≤ m) (h2 : m < numBlocks n b)
    (hT : s * numBlocks n b + m + 1 ≤ T) :
    AA2 gf P η b x₁ T (s * numBlocks n b + m + 1)
      ≤ AA2 gf P η b x₁ T (s * numBlocks n b + m)
        + δ ^ 2 / b * SS2 gf P η b x₁ T (s * numBlocks n b + m + 1) := by
  obtain ⟨hq, -, hq3⟩ := numBlocks_spec hb (Nat.pos_of_neZero n)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hc1 := cyclePos_eq (numBlocks n b) s m h1 h2.le
  have hc2 : cyclePos (numBlocks n b) (s * numBlocks n b + m + 1) = m + 1 :=
    cyclePos_eq (numBlocks n b) s (m + 1) (by omega) h2
  obtain ⟨t, ht⟩ : ∃ t, t = s * numBlocks n b + m := ⟨_, rfl⟩
  rw [← ht] at hc1 hc2 hT ⊢
  have ht1 : 1 ≤ t := by omega
  obtain ⟨K, hK⟩ : ∃ K, K = blockEnd n b m := ⟨_, rfl⟩
  have hKn : K ≤ n := by rw [hK]; exact min_le_right _ _
  have hK1 : 1 ≤ K := by
    have := hq3 m h2
    have h3 : 1 * 1 ≤ m * b := Nat.mul_le_mul h1 hb
    rw [hK]; simp only [blockEnd]; omega
  have hKK : ∃ j, blockEnd n b (m + 1) = K + j ∧ K + j ≤ n := by
    refine ⟨blockEnd n b (m + 1) - K, ?_, ?_⟩
    · have : (m + 1) * b = m * b + b := by ring
      rw [hK]; simp only [blockEnd, this]; omega
    · have : (m + 1) * b = m * b + b := by ring
      rw [hK]; simp only [blockEnd, this]; omega
  obtain ⟨j, hj1, hj2⟩ := hKK
  set k : Fin T := ⟨t, by omega⟩ with hk
  have hJ : pCard n b (k.val + 1) = K := by
    simp only [pCard, hk, hc2, Nat.add_sub_cancel, ← hK]; omega
  have : Nonempty (Fin K) := ⟨⟨0, hK1⟩⟩
  have hup := fun (ω : Sample2 n b T) e => stateAt2_upd gf P η x₁ ω k e (t + 1) (by omega) le_rfl
  have hx : ∀ (ω : Sample2 n b T) e, xIter2 gf P η b x₁ (upd ω k e : Sample2 n b T) (t + 1 + 1)
      = xIter2 gf P η b x₁ ω (t + 1 + 1) := by
    intro ω e
    obtain ⟨a, b, c⟩ := hup ω e
    rw [x2_succ gf P η x₁ (upd ω k e) (t + 1) (by omega),
      x2_succ gf P η x₁ ω (t + 1) (by omega)]
    simp only [xIter2, a, b]
  have hx' : ∀ (ω : Sample2 n b T) e, xIter2 gf P η b x₁ (upd ω k e : Sample2 n b T) (t + 1)
      = xIter2 gf P η b x₁ ω (t + 1) := fun ω e => (hup ω e).1
  have hd : ∀ (ω : Sample2 n b T) e, drawSeq2 (upd ω k e : Sample2 n b T) t
      = (fun l => ((e.1 l : Fin _) : ℕ), e.2) := fun ω => drawSeq2_upd ω k
  let ζ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℕ → EuclideanSpace ℝ (Fin d) :=
    fun x y a => ((K : ℝ) / n) • (gf (Fin.ofNat n a) y - gf (Fin.ofNat n a) x)
        - (prefixGrad gf K y - prefixGrad gf K x)
  have hζ : ∀ x y, _ := fun x y => batch_avg b hb (fun a : Fin K => ζ x y a)
    (prefix_draw gf δ hvar K hK1 hKn x y).1 (δ ^ 2 * ‖y - x‖ ^ 2)
    (by rw [Fintype.card_fin]; exact (prefix_draw gf δ hvar K hK1 hKn x y).2)
  have main := one_step (β := Fin T)
    (D := fun k : Fin T => (Fin b → Fin (pCard n b (k.val + 1))) × (Fin b → Fin n)) k
    (fun ω : Sample2 n b T => (stateAt2 gf P η b x₁ ω (t + 1)).h
        - prefixGrad gf K (xIter2 gf P η b x₁ ω (t + 1)))
    (fun ω : Sample2 n b T => (b : ℝ)⁻¹ • ∑ l,
      ζ (xIter2 gf P η b x₁ ω (t + 1)) (xIter2 gf P η b x₁ ω (t + 1 + 1)) ((drawSeq2 ω t).1 l))
    (fun ω : Sample2 n b T => δ ^ 2 / b *
      ‖xIter2 gf P η b x₁ ω (t + 1 + 1) - xIter2 gf P η b x₁ ω (t + 1)‖ ^ 2)
    ?_ ?_ ?_
  · rw [EE_mul] at main
    refine le_trans (le_of_eq ?_) (main.trans (le_of_eq ?_))
    · unfold AA2
      congr 1; funext ω
      rw [hc2, hj1, prefix_block gf K j hj2, h2_succ gf P η b x₁ T ω _ (by omega), hP2, hc2,
        if_neg (by omega), Nat.add_sub_cancel, ← hK, if_pos (by omega), hj1,
        Nat.add_sub_cancel_left, Nat.add_sub_cancel]
      congr 2
      simp only [ζ, Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hb'.ne',
        one_smul]
      rw [show (b : ℝ)⁻¹ * ((K : ℝ) / n) = (K : ℝ) / (n * b) by field_simp]
      abel
    · unfold AA2 SS2; rw [hc1, ← hK]
  · intro ω e
    simp only [(hup ω e).2.2, hx']
  · intro ω
    simp only [hx, hx', hd]
    refine (sum_fst_batch hJ (fun a => (b : ℝ)⁻¹ • ∑ l,
      ζ (xIter2 gf P η b x₁ ω (t + 1)) (xIter2 gf P η b x₁ ω (t + 1 + 1)) (a l))).trans ?_
    rw [(hζ _ _).1, smul_zero]
  · intro ω
    simp only [hx, hx', hd]
    refine (sum_fst_batch hJ (fun a => ‖(b : ℝ)⁻¹ • ∑ l,
      ζ (xIter2 gf P η b x₁ ω (t + 1)) (xIter2 gf P η b x₁ ω (t + 1 + 1)) (a l)‖ ^ 2)).trans_le ?_
    have h3 := (hζ (xIter2 gf P η b x₁ ω (t + 1)) (xIter2 gf P η b x₁ ω (t + 1 + 1))).2
    have hcJ : Fintype.card (Fin b → Fin (pCard n b (k.val + 1)))
        = Fintype.card (Fin b → Fin K) := by simp [hJ]
    rw [Fintype.card_prod, nsmul_eq_mul, hcJ, mul_comm (Fintype.card (Fin b → Fin K)),
      Nat.cast_mul, mul_assoc, div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)

lemma VV2_succ (s m : ℕ) (h1 : 1 ≤ m) (h2 : m < numBlocks n b)
    (hT : s * numBlocks n b + m ≤ T) :
    VV2 gf P η b x₁ T (s * numBlocks n b + m + 1)
      ≤ VV2 gf P η b x₁ T (s * numBlocks n b + m)
        + δ ^ 2 / b * SS2 gf P η b x₁ T (s * numBlocks n b + m) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hc1 := cyclePos_eq (numBlocks n b) s m h1 h2.le
  obtain ⟨t, ht⟩ : ∃ t, t + 1 = s * numBlocks n b + m := ⟨s * numBlocks n b + m - 1, by omega⟩
  rw [← ht] at hT hc1 ⊢
  have : Nonempty (Fin n) := ⟨0⟩
  set k : Fin T := ⟨t, by omega⟩ with hk
  have hup := fun (ω : Sample2 n b T) e => stateAt2_upd gf P η x₁ ω k e (t + 1) (by omega) le_rfl
  have hx : ∀ (ω : Sample2 n b T) e, xIter2 gf P η b x₁ (upd ω k e : Sample2 n b T) (t + 1 + 1)
      = xIter2 gf P η b x₁ ω (t + 1 + 1) := by
    intro ω e
    obtain ⟨a, b, c⟩ := hup ω e
    rw [x2_succ gf P η x₁ (upd ω k e) (t + 1) (by omega),
      x2_succ gf P η x₁ ω (t + 1) (by omega)]
    simp only [xIter2, a, b]
  have hx' : ∀ (ω : Sample2 n b T) e, xIter2 gf P η b x₁ (upd ω k e : Sample2 n b T) (t + 1)
      = xIter2 gf P η b x₁ ω (t + 1) := fun ω e => (hup ω e).1
  have hd : ∀ (ω : Sample2 n b T) e, drawSeq2 (upd ω k e : Sample2 n b T) t
      = (fun l => ((e.1 l : Fin _) : ℕ), e.2) := fun ω => drawSeq2_upd ω k
  let ζ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin n → EuclideanSpace ℝ (Fin d) :=
    fun x y i => gf i y - gf i x - (gradAvg gf y - gradAvg gf x)
  have hζ : ∀ x y, _ := fun x y => batch_avg b hb (ζ x y)
    (active_zero gf x y) (δ ^ 2 * ‖y - x‖ ^ 2)
    (by rw [Fintype.card_fin]; exact var_sum gf δ hvar x y)
  have main := one_step (β := Fin T)
    (D := fun k : Fin T => (Fin b → Fin (pCard n b (k.val + 1))) × (Fin b → Fin n)) k
    (fun ω : Sample2 n b T => (stateAt2 gf P η b x₁ ω (t + 1)).v
        - gradAvg gf (xIter2 gf P η b x₁ ω (t + 1)))
    (fun ω : Sample2 n b T => (b : ℝ)⁻¹ • ∑ l,
      ζ (xIter2 gf P η b x₁ ω (t + 1)) (xIter2 gf P η b x₁ ω (t + 1 + 1)) ((drawSeq2 ω t).2 l))
    (fun ω : Sample2 n b T => δ ^ 2 / b *
      ‖xIter2 gf P η b x₁ ω (t + 1 + 1) - xIter2 gf P η b x₁ ω (t + 1)‖ ^ 2)
    ?_ ?_ ?_
  · rw [EE_mul] at main
    refine le_trans (le_of_eq ?_) main
    unfold VV2
    congr 1; funext ω
    have hv : (stateAt2 gf P η b x₁ ω (t + 1 + 1)).v = (stateAt2 gf P η b x₁ ω (t + 1)).v +
        (b : ℝ)⁻¹ • ∑ l, (gf ((drawSeq2 ω t).2 l) (xIter2 gf P η b x₁ ω (t + 1 + 1))
          - gf ((drawSeq2 ω t).2 l) (xIter2 gf P η b x₁ ω (t + 1))) := by
      rw [x2_succ gf P η x₁ ω (t + 1) (by omega), stateAt2_succ gf P η x₁ ω (t + 1) (by omega)]
      simp only [stepP2, hc1, h2, if_true, Nat.add_sub_cancel, xIter2]
    rw [hv]
    congr 2
    simp only [ζ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hb'.ne',
      one_smul]
    abel
  · intro ω e
    simp only [(hup ω e).2.1, hx']
  · intro ω
    simp only [hx, hx', hd]
    rw [Fintype.sum_prod_type]
    simp only [(hζ _ _).1, Finset.sum_const_zero]
  · intro ω
    simp only [hx, hx', hd]
    rw [Fintype.sum_prod_type]
    have h3 := (hζ (xIter2 gf P η b x₁ ω (t + 1)) (xIter2 gf P η b x₁ ω (t + 1 + 1))).2
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
    rw [Nat.cast_mul, mul_assoc, div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)

lemma VV2_sum : ∑ t ∈ Icc 1 T, VV2 gf P η b x₁ T t
    ≤ 2 * numBlocks n b * (δ ^ 2 / b) * ∑ t ∈ Icc 1 T, SS2 gf P η b x₁ T t := by
  obtain ⟨hq, -, -⟩ := numBlocks_spec hb (Nat.pos_of_neZero n)
  have hw := window_V (numBlocks n b) T hq (δ ^ 2 / b) (SS2 gf P η b x₁ T) (AA2 gf P η b x₁ T)
    (VV2 gf P η b x₁ T) (by positivity) (SS2_nonneg gf P η b x₁ T)
    (fun s _ => AA2_one gf P η b x₁ T hb s) (AA2_succ gf P η b x₁ T hb δ hvar)
    (VV2_one gf P η b x₁ T) (VV2_succ gf P η b x₁ T hb δ hvar)
    (fun s _ => VV2_cycle gf P η b x₁ T hb s)
  have := window_sum (2 * numBlocks n b) T (δ ^ 2 / b) (by positivity) (SS2 gf P η b x₁ T)
    (VV2 gf P η b x₁ T) (SS2_nonneg gf P η b x₁ T) (fun t h1 h2 => hw t h1 (by omega))
  push_cast at this
  exact this

end est2

end PVRAux

namespace PVRAux
open Finset

/-! ### Proximal maps -/

section prox
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- the optimality condition of the proximal map -/
lemma prox_sub (g : H → EReal) (hg : ThreeOpSplitting.ConvexRates.IsProperClosedConvex g)
    (η : ℝ) (hη : 0 < η) (P : H → H) (hP : ThreeOpSplitting.ConvexRates.IsProx η g P) (z : H) :
    g (P z) ≠ ⊤ ∧ η⁻¹ • (z - P z) ∈ DCAExtrap.convexSubdiff g (P z) := by
  obtain ⟨hbot, ⟨y0, hy0⟩, -, hconv⟩ := hg
  have htop : g (P z) ≠ ⊤ := by
    intro h
    have h1 := hP z y0
    rw [h, EReal.top_add_coe] at h1
    have h2 := top_le_iff.1 h1
    lift g y0 to ℝ using ⟨hy0, hbot y0⟩ with c
    rw [← EReal.coe_add] at h2
    exact EReal.coe_ne_top _ h2
  refine ⟨htop, htop, fun y => ?_⟩
  by_cases hy : g y = ⊤
  · rw [hy]; exact le_top
  obtain ⟨a, ha⟩ : ∃ a : ℝ, g (P z) = a := ⟨(g (P z)).toReal, (EReal.coe_toReal htop (hbot _)).symm⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, g y = c := ⟨(g y).toReal, (EReal.coe_toReal hy (hbot _)).symm⟩
  rw [ha, hc, ← EReal.coe_add, EReal.coe_le_coe_iff]
  set p := P z with hp
  have key : ∀ l : ℝ, 0 < l → l ≤ 1 →
      0 ≤ (c - a - inner ℝ (η⁻¹ • (z - p)) (y - p)) + l * (‖y - p‖ ^ 2 / (2 * η)) := by
    intro l hl0 hl1
    have h1 := hconv (x := (p, a)) (by simp [ha]) (y := (y, c)) (by simp [hc])
      (show 0 ≤ 1 - l by linarith) hl0.le (by ring)
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h1
    have h2 := (hP z ((1 - l) • p + l • y)).trans (add_le_add_left h1 _)
    rw [← hp, ha, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h2
    have e1 : (1 - l) • p + l • y - z = (p - z) + l • (y - p) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have e2 : inner ℝ (η⁻¹ • (z - p)) (y - p) = -(η⁻¹ * inner ℝ (p - z) (y - p)) := by
      rw [real_inner_smul_left, ← neg_sub p z, inner_neg_left]; ring
    rw [e1, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h2
    rw [e2]
    set I := inner ℝ (p - z) (y - p)
    have h3 : 0 ≤ l * ((c - a - -(η⁻¹ * I)) + l * (‖y - p‖ ^ 2 / (2 * η))) := by
      have : l * ((c - a - -(η⁻¹ * I)) + l * (‖y - p‖ ^ 2 / (2 * η)))
          = ((1 - l) * a + l * c + (‖p - z‖ ^ 2 + 2 * (l * I) + l ^ 2 * ‖y - p‖ ^ 2) / (2 * η))
            - (a + ‖p - z‖ ^ 2 / (2 * η)) := by field_simp; ring
      rw [this]; linarith
    exact nonneg_of_mul_nonneg_right h3 hl0
  set X := c - a - inner ℝ (η⁻¹ • (z - p)) (y - p) with hX
  set M := ‖y - p‖ ^ 2 / (2 * η) with hM
  have hM0 : 0 ≤ M := by positivity
  have hX0 : 0 ≤ X := by
    by_contra hneg
    push Not at hneg
    have h1 := key (-X / (-X + M)) (div_pos (by linarith) (by linarith))
      ((div_le_one (by linarith)).2 (by linarith))
    have h2 : -X / (-X + M) * M = -X * M / (-X + M) := by ring
    have h3 : -X * M / (-X + M) < -X := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    linarith
  linarith

/-- the subgradient inequality in real numbers -/
lemma sub_real (g : H → EReal) (hbot : ∀ x, g x ≠ ⊥) {x y s : H}
    (hs : s ∈ DCAExtrap.convexSubdiff g x) (hy : g y ≠ ⊤) :
    (g x).toReal + inner ℝ s (y - x) ≤ (g y).toReal := by
  have h := hs.2 y
  rw [← EReal.coe_toReal hs.1 (hbot x), ← EReal.coe_toReal hy (hbot y), ← EReal.coe_add,
    EReal.coe_le_coe_iff] at h
  exact h

/-- the gradient mapping is bounded by every element of the subdifferential -/
lemma gradMap_le (g : H → EReal) (hg : ThreeOpSplitting.ConvexRates.IsProperClosedConvex g)
    (η : ℝ) (hη : 0 < η) (P : H → H) (hP : ThreeOpSplitting.ConvexRates.IsProx η g P)
    (x G s : H) (hs : s ∈ DCAExtrap.convexSubdiff g x) :
    ‖(1 / η) • (x - P (x - η • G))‖ ≤ ‖G + s‖ := by
  obtain ⟨h1, h2⟩ := prox_sub g hg η hη P hP (x - η • G)
  set p := P (x - η • G) with hp
  have h3 := sub_real g hg.1 h2 hs.1
  have h4 := sub_real g hg.1 hs h1
  have e : η⁻¹ • (x - η • G - p) = η⁻¹ • (x - p) - G := by
    rw [show x - η • G - p = (x - p) - η • G by abel, smul_sub, inv_smul_smul₀ hη.ne']
  rw [e, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h3
  rw [← neg_sub x p, inner_neg_right] at h4
  have h5 : η⁻¹ * ‖x - p‖ ^ 2 ≤ inner ℝ (G + s) (x - p) := by
    rw [inner_add_left]; linarith
  have h6 := h5.trans (real_inner_le_norm _ _)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), one_div]
  rcases eq_or_lt_of_le (norm_nonneg (x - p)) with h | h
  · rw [← h, mul_zero]; exact norm_nonneg _
  · refine le_of_mul_le_mul_right ?_ h
    calc _ = η⁻¹ * ‖x - p‖ ^ 2 := by ring
      _ ≤ _ := h6

end prox

end PVRAux

open PrefixVR PrefixVR.Supplement in
theorem solution {n d : ℕ} [NeZero n] (fi : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (Lf δ : ℝ)
    (hA3 : Assumption3 fi gf Lf δ)
    (g : EuclideanSpace ℝ (Fin d) → EReal)
    (hg : ThreeOpSplitting.ConvexRates.IsProperClosedConvex g)
    (hFstar : compositeStar fi g ≠ ⊥)
    (x₁ : EuclideanSpace ℝ (Fin d)) (hx₁ : g x₁ ≠ ⊤)
    (b : ℕ) (hb1 : 1 ≤ b) (hbn : b ≤ Nat.sqrt n)
    (η : ℝ) (hη : η = 1 / (4 * (Lf + δ * Real.sqrt ((numBlocks n b : ℝ) / b))))
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hP : ThreeOpSplitting.ConvexRates.IsProx η g P)
    (T : ℕ) (hT : 1 ≤ T) :
    (∀ ω : Sample2 n b T, (subdiffF fi g (output2 gf P η b x₁ ω)).Nonempty) ∧
    expect2 (fun ω : Sample2 n b T =>
        ‖NesterovFB.Rates.gradMap (KatyushaNs.favg fi) P η (output2 gf P η b x₁ ω)‖ ^ 2)
      ≤ expect2 (fun ω : Sample2 n b T =>
        Metric.infDist 0 (subdiffF fi g (output2 gf P η b x₁ ω)) ^ 2) ∧
    expect2 (fun ω : Sample2 n b T =>
        Metric.infDist 0 (subdiffF fi g (output2 gf P η b x₁ ω)) ^ 2)
      ≤ 228 * (Lf + δ * Real.sqrt ((numBlocks n b : ℝ) / b))
          * (compositeObj fi g x₁ - compositeStar fi g).toReal / (5 * T) ∧
    ∀ ω : Sample2 n b T,
      (gradLog2 gf P η b x₁ ω).length ≤ n + 5 * b * T ∧
      (proxLog2 gf P η b x₁ ω).length = T := by
  obtain ⟨-, hL, hsm, hδ, hvar⟩ := id hA3
  have hgrad := PVRAux.grad_eq hA3
  have hn : 1 ≤ n := Nat.pos_of_neZero n
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb1
  have hbot := hg.1
  set κ := δ * Real.sqrt ((numBlocks n b : ℝ) / b) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hκ2 : (numBlocks n b : ℝ) * (δ ^ 2 / b) = κ ^ 2 := by
    rw [hκ, mul_pow, Real.sq_sqrt (by positivity)]; ring
  set K := Lf + κ with hK
  have hK0 : 0 < K := by positivity
  have hη0 : 0 < η := by rw [hη]; positivity
  have hηi : η⁻¹ = 4 * K := by rw [hη, one_div, inv_inv]
  -- one step of the method, on a fixed outcome
  let X : Sample2 n b T → ℕ → EuclideanSpace ℝ (Fin d) := fun ω t => xIter2 gf P η b x₁ ω t
  let V : Sample2 n b T → ℕ → EuclideanSpace ℝ (Fin d) :=
    fun ω t => (stateAt2 gf P η b x₁ ω t).v
  have hX : ∀ ω t, 1 ≤ t → X ω (t + 1) = P (X ω t - η • V ω t) :=
    fun ω t ht => PVRAux.x2_succ gf P η x₁ ω t ht
  have hX1 : ∀ ω, X ω 1 = x₁ := fun ω => by
    change (stateAt2 gf P η b x₁ ω 1).x = x₁
    rw [PVRAux.stateAt2_one]
  have hfin : ∀ ω t, 1 ≤ t → g (X ω t) ≠ ⊤ := by
    intro ω t ht
    rcases Nat.lt_or_ge 1 t with h | h
    · obtain ⟨t, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
      rw [hX ω t (by omega)]
      exact (PVRAux.prox_sub g hg η hη0 P hP _).1
    · rw [show t = 1 by omega, hX1]; exact hx₁
  let w : Sample2 n b T → ℕ → EuclideanSpace ℝ (Fin d) := fun ω t =>
    gradAvg gf (X ω (t + 1)) + η⁻¹ • (X ω t - η • V ω t - X ω (t + 1))
  have hwmem : ∀ ω t, 1 ≤ t → w ω t ∈ subdiffF fi g (X ω (t + 1)) := by
    intro ω t ht
    refine ⟨η⁻¹ • (X ω t - η • V ω t - X ω (t + 1)), ?_, by rw [hgrad]⟩
    rw [hX ω t ht]
    exact (PVRAux.prox_sub g hg η hη0 P hP _).2
  have hout : ∀ ω : Sample2 n b T, output2 gf P η b x₁ ω = X ω (tau2 ω + 1) :=
    fun ω => PVRAux.output2_eq gf P η x₁ ω
  have hne : ∀ ω : Sample2 n b T, (subdiffF fi g (output2 gf P η b x₁ ω)).Nonempty := by
    intro ω
    rw [hout]
    exact ⟨_, hwmem ω (tau2 ω) (by simp [tau2])⟩
  refine ⟨hne, ?_, ?_, fun ω => PVRAux.logs2 gf P η x₁ ω⟩
  · refine PVRAux.EE_mono (α := Sample2 n b T) fun ω => ?_
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    refine (Metric.le_infDist (hne ω)).2 ?_
    rintro _ ⟨s, hs, rfl⟩
    rw [dist_zero_left]
    exact PVRAux.gradMap_le g hg η hη0 P hP _ _ s hs
  -- the objective in real numbers
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun x => KatyushaNs.favg fi x + (g x).toReal
  have hF : ∀ x, g x ≠ ⊤ → compositeObj fi g x = ((F x : ℝ) : EReal) := by
    intro x hx
    change _ = ((KatyushaNs.favg fi x + (g x).toReal : ℝ) : EReal)
    rw [EReal.coe_add, EReal.coe_toReal hx (hbot x)]; rfl
  have hstar : ∀ x, compositeStar fi g ≤ compositeObj fi g x := fun x => iInf_le _ x
  have hstop : compositeStar fi g ≠ ⊤ := by
    intro h
    have h1 := hstar x₁
    rw [h, hF x₁ hx₁] at h1
    exact EReal.coe_ne_top _ (top_le_iff.1 h1)
  obtain ⟨m, hm⟩ : ∃ m : ℝ, compositeStar fi g = m :=
    ⟨_, (EReal.coe_toReal hstop hFstar).symm⟩
  have hmF : ∀ x, g x ≠ ⊤ → m ≤ F x := by
    intro x hx
    have h1 := hstar x
    rw [hm, hF x hx] at h1
    exact_mod_cast h1
  rw [hm, hF x₁ hx₁, ← EReal.coe_sub, EReal.toReal_coe]
  -- pathwise inequalities
  let D : Sample2 n b T → ℕ → ℝ := fun ω t => ‖X ω (t + 1) - X ω t‖ ^ 2
  let E : Sample2 n b T → ℕ → ℝ := fun ω t => ‖V ω t - gradAvg gf (X ω t)‖ ^ 2
  have hstep : ∀ ω t, 1 ≤ t →
      F (X ω (t + 1)) ≤ F (X ω t) - 3 * K * D ω t + (1 / (2 * K)) * E ω t := by
    intro ω t ht
    have h1 := PVRAux.descent hsm (X ω t) (X ω (t + 1))
    have hs := (PVRAux.prox_sub g hg η hη0 P hP (X ω t - η • V ω t)).2
    rw [← hX ω t ht] at hs
    have h2 := PVRAux.sub_real g hbot hs (hfin ω t ht)
    change KatyushaNs.favg fi (X ω (t + 1)) + (g (X ω (t + 1))).toReal
      ≤ KatyushaNs.favg fi (X ω t) + (g (X ω t)).toReal
        - 3 * K * ‖X ω (t + 1) - X ω t‖ ^ 2
        + (1 / (2 * K)) * ‖V ω t - gradAvg gf (X ω t)‖ ^ 2
    set x := X ω t
    set y := X ω (t + 1)
    set v := V ω t
    set e := v - gradAvg gf x with he
    have h3 : inner ℝ (gradAvg gf x) (y - x)
        - inner ℝ (η⁻¹ • (x - η • v - y)) (x - y)
        = - inner ℝ e (y - x) - 4 * K * ‖y - x‖ ^ 2 := by
      have e1 : η⁻¹ • (x - η • v - y) = -(η⁻¹ • (y - x)) - v := by
        rw [show x - η • v - y = -(y - x) - η • v by abel, smul_sub, inv_smul_smul₀ hη0.ne',
          smul_neg]
      rw [e1, ← neg_sub y x, inner_neg_right, inner_sub_left, inner_neg_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, he, inner_sub_left, hηi]
      ring
    have h4 : - inner ℝ e (y - x) ≤ 1 / (2 * K) * ‖e‖ ^ 2 + K / 2 * ‖y - x‖ ^ 2 := by
      have h5 := (neg_le_abs _).trans (abs_real_inner_le_norm e (y - x))
      have h6 : 0 ≤ 1 / (2 * K) * (‖e‖ - K * ‖y - x‖) ^ 2 := by positivity
      have h7 : 1 / (2 * K) * (‖e‖ - K * ‖y - x‖) ^ 2
          = 1 / (2 * K) * ‖e‖ ^ 2 + K / 2 * ‖y - x‖ ^ 2 - ‖e‖ * ‖y - x‖ := by
        field_simp; ring
      linarith
    have h8 : Lf / 2 * ‖y - x‖ ^ 2 ≤ K / 2 * ‖y - x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hw2 : ∀ ω t, 1 ≤ t → Metric.infDist 0 (subdiffF fi g (X ω (t + 1))) ^ 2
      ≤ 50 * K ^ 2 * D ω t + 2 * E ω t := by
    intro ω t ht
    have h1 := Metric.infDist_le_dist_of_mem (x := 0) (hwmem ω t ht)
    rw [dist_zero_left] at h1
    have h2 : ‖w ω t‖ ≤ 5 * K * ‖X ω (t + 1) - X ω t‖ + ‖V ω t - gradAvg gf (X ω t)‖ := by
      have e1 : w ω t = (gradAvg gf (X ω (t + 1)) - gradAvg gf (X ω t))
          - (V ω t - gradAvg gf (X ω t)) - η⁻¹ • (X ω (t + 1) - X ω t) := by
        change _ + η⁻¹ • (X ω t - η • V ω t - X ω (t + 1)) = _
        rw [show X ω t - η • V ω t - X ω (t + 1) = -(X ω (t + 1) - X ω t) - η • V ω t by abel,
          smul_sub, inv_smul_smul₀ hη0.ne', smul_neg]
        abel
      have h3 := hsm.2.2 (X ω (t + 1)) (X ω t)
      have h4 : Lf * ‖X ω (t + 1) - X ω t‖ ≤ K * ‖X ω (t + 1) - X ω t‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      have h5 : ‖η⁻¹ • (X ω (t + 1) - X ω t)‖ = 4 * K * ‖X ω (t + 1) - X ω t‖ := by
        rw [norm_smul, hηi, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [e1]
      refine (norm_sub_le _ _).trans ?_
      have h6 := norm_sub_le (gradAvg gf (X ω (t + 1)) - gradAvg gf (X ω t))
        (V ω t - gradAvg gf (X ω t))
      linarith
    refine (pow_le_pow_left₀ Metric.infDist_nonneg (h1.trans h2) 2).trans ?_
    change _ ≤ 50 * K ^ 2 * ‖X ω (t + 1) - X ω t‖ ^ 2 + 2 * ‖V ω t - gradAvg gf (X ω t)‖ ^ 2
    nlinarith [sq_nonneg (5 * K * ‖X ω (t + 1) - X ω t‖ - ‖V ω t - gradAvg gf (X ω t)‖)]
  -- expectations
  have hne' : Nonempty (Sample2 n b T) := ⟨(⟨0, hT⟩, fun _ => (fun _ => 0, fun _ => 0))⟩
  have hsum : PVRAux.EE (fun ω : Sample2 n b T => F (X ω (T + 1)))
      ≤ F x₁ - 3 * K * ∑ t ∈ Finset.Icc 1 T, PVRAux.SS2 gf P η b x₁ T t
        + (1 / (2 * K)) * ∑ t ∈ Finset.Icc 1 T, PVRAux.VV2 gf P η b x₁ T t := by
    have key : ∀ N : ℕ, PVRAux.EE (fun ω : Sample2 n b T => F (X ω (N + 1)))
      ≤ F x₁ - 3 * K * ∑ t ∈ Finset.Icc 1 N, PVRAux.SS2 gf P η b x₁ T t
        + (1 / (2 * K)) * ∑ t ∈ Finset.Icc 1 N, PVRAux.VV2 gf P η b x₁ T t := by
      intro N
      induction N with
      | zero =>
        simp only [zero_add, hX1]
        rw [PVRAux.EE_const]; simp
      | succ N ih =>
        have h1 : PVRAux.EE (fun ω : Sample2 n b T => F (X ω (N + 1 + 1)))
            ≤ PVRAux.EE (fun ω : Sample2 n b T => F (X ω (N + 1)))
              - 3 * K * PVRAux.SS2 gf P η b x₁ T (N + 1)
              + (1 / (2 * K)) * PVRAux.VV2 gf P η b x₁ T (N + 1) := by
          refine (PVRAux.EE_mono (fun ω : Sample2 n b T => hstep ω (N + 1) (by omega))).trans
            (le_of_eq ?_)
          rw [PVRAux.EE_add (fun ω : Sample2 n b T => F (X ω (N + 1)) - 3 * K * D ω (N + 1))
              (fun ω => 1 / (2 * K) * E ω (N + 1)),
            PVRAux.EE_sub (fun ω : Sample2 n b T => F (X ω (N + 1)))
              (fun ω => 3 * K * D ω (N + 1)),
            PVRAux.EE_mul (3 * K), PVRAux.EE_mul (1 / (2 * K))]
          rfl
        simp only [Finset.sum_Icc_succ_top (show 1 ≤ N + 1 by omega), mul_add]
        linarith
    exact key T
  have hlow : m ≤ PVRAux.EE (fun ω : Sample2 n b T => F (X ω (T + 1))) := by
    rw [← PVRAux.EE_const (α := Sample2 n b T) m]
    exact PVRAux.EE_mono fun ω => hmF _ (hfin ω _ (by omega))
  have hVV := PVRAux.VV2_sum gf P η b x₁ T hb1 δ hvar
  rw [mul_assoc (2 : ℝ), hκ2] at hVV
  set S := ∑ t ∈ Finset.Icc 1 T, PVRAux.SS2 gf P η b x₁ T t with hS
  set W := ∑ t ∈ Finset.Icc 1 T, PVRAux.VV2 gf P η b x₁ T t with hW
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => PVRAux.SS2_nonneg gf P η b x₁ T _
  have hW2 : W ≤ 2 * K ^ 2 * S := by
    refine hVV.trans (mul_le_mul_of_nonneg_right ?_ hS0)
    have : κ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ hκ0 (by linarith) 2
    linarith
  have hKS : 2 * K * S ≤ F x₁ - m := by
    have h1 := mul_le_mul_of_nonneg_left hW2 (show 0 ≤ 1 / (2 * K) by positivity)
    have h2 : 1 / (2 * K) * (2 * K ^ 2 * S) = K * S := by field_simp
    linarith
  -- the output
  have havg : expect2 (fun ω : Sample2 n b T =>
        Metric.infDist 0 (subdiffF fi g (output2 gf P η b x₁ ω)) ^ 2)
      = (T : ℝ)⁻¹ * ∑ k : Fin T, PVRAux.EE (fun ω : Sample2 n b T =>
          Metric.infDist 0 (subdiffF fi g (X ω (k.val + 1 + 1))) ^ 2) := by
    simp only [hout]
    exact PVRAux.EE_tau
      (W := (k : Fin T) → (Fin b → Fin (pCard n b (k.val + 1))) × (Fin b → Fin n)) hT
      (fun k (ω : Sample2 n b T) =>
        Metric.infDist 0 (subdiffF fi g (X ω (k.val + 1 + 1))) ^ 2) (by
        intro k a u
        have := (PVRAux.stateAt2_congr gf P η x₁ (a, u) (k, u) (k.val + 1 + 1) (by omega)
          fun _ _ => rfl).1
        simp only [X, xIter2, this])
  have hbound : ∑ k : Fin T, PVRAux.EE (fun ω : Sample2 n b T =>
          Metric.infDist 0 (subdiffF fi g (X ω (k.val + 1 + 1))) ^ 2)
      ≤ 50 * K ^ 2 * S + 2 * W := by
    have h1 : ∀ k : Fin T, PVRAux.EE (fun ω : Sample2 n b T =>
          Metric.infDist 0 (subdiffF fi g (X ω (k.val + 1 + 1))) ^ 2)
        ≤ 50 * K ^ 2 * PVRAux.SS2 gf P η b x₁ T (k.val + 1)
          + 2 * PVRAux.VV2 gf P η b x₁ T (k.val + 1) := by
      intro k
      have h2 := PVRAux.EE_mono (fun ω : Sample2 n b T => hw2 ω (k.val + 1) (by omega))
      rw [PVRAux.EE_add, PVRAux.EE_mul, PVRAux.EE_mul] at h2
      exact h2
    refine (Finset.sum_le_sum fun k _ => h1 k).trans (le_of_eq ?_)
    rw [Fin.sum_univ_eq_sum_range (fun k => 50 * K ^ 2 * PVRAux.SS2 gf P η b x₁ T (k + 1)
          + 2 * PVRAux.VV2 gf P η b x₁ T (k + 1)) T, Finset.range_eq_Ico,
      Finset.sum_Ico_add' (fun k => 50 * K ^ 2 * PVRAux.SS2 gf P η b x₁ T k
          + 2 * PVRAux.VV2 gf P η b x₁ T k) 0 T 1, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    rfl
  rw [havg, inv_mul_le_iff₀ hT']
  have hΔ : 0 ≤ F x₁ - m := le_trans (by positivity) hKS
  have h54 : 50 * K ^ 2 * S + 2 * W ≤ 27 * K * (F x₁ - m) := by
    have h1 := mul_le_mul_of_nonneg_left hKS (show 0 ≤ 27 * K by positivity)
    linarith
  have hfinal : (T : ℝ) * (228 * K * (F x₁ - m) / (5 * T)) = 228 / 5 * (K * (F x₁ - m)) := by
    field_simp
  rw [hfinal]
  have := mul_nonneg hK0.le hΔ
  linarith
