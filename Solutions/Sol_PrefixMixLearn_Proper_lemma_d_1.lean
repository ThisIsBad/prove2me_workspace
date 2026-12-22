import Mathlib
import Definitions.Def_PrefixMixLearn_Proper_Laws
import Definitions.Def_PrefixMixLearn_Proper_Geometry
import Definitions.Def_PrefixMixLearn_Proper_Unmixing

namespace PMLaux
open PrefixMixLearn.Proper

noncomputable def Psi (l y : ℝ) : ℝ := if |y| ≤ l then y ^ 2 else 2 * l * |y| - l ^ 2

lemma Psi_nonneg {l : ℝ} (hl : 0 < l) (y : ℝ) : 0 ≤ Psi l y := by
  unfold Psi; split_ifs with h
  · positivity
  · nlinarith [abs_nonneg y]

lemma Psi_neg (l y : ℝ) : Psi l (-y) = Psi l y := by
  unfold Psi; simp

lemma Psi_le {l : ℝ} (hl : 0 < l) (y : ℝ) : Psi l y ≤ 2 * l * |y| := by
  unfold Psi; split_ifs with h
  · rw [← sq_abs]; nlinarith [abs_nonneg y]
  · nlinarith [abs_nonneg y]

lemma Psi_lt {l : ℝ} (hl : 0 < l) {y : ℝ} (h : Psi l y < l ^ 2) : Psi l y = y ^ 2 := by
  unfold Psi at *; split_ifs at * with h1
  · rfl
  · nlinarith [abs_nonneg y]

/-- lower bounds of `Psi` by tangent-type minorants -/
lemma Psi_ge_sq_form {l : ℝ} (hl : 0 < l) (y s : ℝ) (hs : |s| ≤ l) :
    2 * s * y - s ^ 2 ≤ Psi l y := by
  unfold Psi; split_ifs with h
  · nlinarith [sq_nonneg (y - s)]
  · push Not at h
    have h1 : s * y ≤ |s| * |y| := by rw [← abs_mul]; exact le_abs_self _
    rw [← sq_abs s]
    nlinarith [abs_nonneg s, abs_nonneg y]

/-- `Psi` attains the sup of the minorants -/
lemma Psi_attain {l : ℝ} (hl : 0 < l) (y : ℝ) (hy : 0 ≤ y) :
    ∃ s, 0 ≤ s ∧ s ≤ l ∧ Psi l y = 2 * s * y - s ^ 2 := by
  unfold Psi; split_ifs with h
  · rw [abs_of_nonneg hy] at h; exact ⟨y, hy, h, by ring⟩
  · exact ⟨l, hl.le, le_rfl, by rw [abs_of_nonneg hy]⟩

lemma step_aux {l : ℝ} (hl : 0 < l) {p y y1 y2 : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hy0 : 0 ≤ y) (hy : y ≤ l) (hav : p * y1 + (1 - p) * y2 = y) (h12 : y1 ≤ y) :
    Psi l y + Psi l (p * (y1 - y)) ≤ p * Psi l y1 + (1 - p) * Psi l y2 := by
  have e1 : Psi l (p * (y1 - y)) = Psi l (p * (y - y1)) := by
    rw [← Psi_neg]; congr 1; ring
  obtain ⟨s, hs0, hs1, hs⟩ := Psi_attain hl (p * (y - y1)) (by nlinarith)
  have hy' : Psi l y = y ^ 2 := by unfold Psi; rw [if_pos (by rwa [abs_of_nonneg hy0])]
  rw [e1, hs, hy']
  have h2 := Psi_ge_sq_form hl y2 y (by rwa [abs_of_nonneg hy0])
  have h1 := Psi_ge_sq_form hl y1 (y - s) (by rw [abs_le]; constructor <;> linarith)
  have h1' := mul_le_mul_of_nonneg_left h1 hp0.le
  have h2' := mul_le_mul_of_nonneg_left h2 (by linarith : (0:ℝ) ≤ 1 - p)
  have : (1 - p) * y2 = y - p * y1 := by linarith
  have e3 : (1 - p) * (2 * y * y2 - y ^ 2) = 2 * y * (y - p * y1) - (1 - p) * y ^ 2 := by
    rw [← this]; ring
  rw [e3] at h2'
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - p) (sq_nonneg s)]

lemma step_aux2 {l : ℝ} (hl : 0 < l) {p y y1 y2 : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hy0 : 0 ≤ y) (hy : y ≤ l) (hav : p * y1 + (1 - p) * y2 = y) :
    Psi l y + Psi l (p * (y1 - y)) ≤ p * Psi l y1 + (1 - p) * Psi l y2 := by
  rcases le_total y1 y with h | h
  · exact step_aux hl hp0 hp1 hy0 hy hav h
  · have h2 : y2 ≤ y := by
      by_contra hc; push Not at hc
      nlinarith
    have := step_aux hl (p := 1 - p) (y := y) (y1 := y2) (y2 := y1) (by linarith) (by linarith)
      hy0 hy (by linarith) h2
    have e : Psi l ((1 - p) * (y2 - y)) = Psi l (p * (y1 - y)) := by
      rw [← Psi_neg]; congr 1; linarith
    rw [e] at this
    linarith [this, (by ring : (1 - (1 - p)) = p) ▸ this]

lemma step_ineq {l : ℝ} (hl : 0 < l) {p y y1 y2 : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hy : |y| ≤ l) (hav : p * y1 + (1 - p) * y2 = y) :
    Psi l y + Psi l (p * (y1 - y)) ≤ p * Psi l y1 + (1 - p) * Psi l y2 := by
  rw [abs_le] at hy
  rcases le_total 0 y with h | h
  · exact step_aux2 hl hp0 hp1 h hy.2 hav
  · have := step_aux2 hl (y := -y) (y1 := -y1) (y2 := -y2) hp0 hp1 (by linarith) (by linarith)
      (by linarith)
    rw [Psi_neg, Psi_neg, Psi_neg] at this
    have e : Psi l (p * (-y1 - -y)) = Psi l (p * (y1 - y)) := by
      rw [← Psi_neg]; congr 1; ring
    rwa [e] at this

/-! prefix recursion -/

def sub {n : ℕ} (F : Cube (n+1) → ℝ) (b : Bool) : Cube n → ℝ := fun x => F (Fin.cons b x)

lemma sum_cube_succ {n : ℕ} (F : Cube (n+1) → ℝ) :
    ∑ x, F x = ∑ x, sub F true x + ∑ x, sub F false x := by
  rw [← (Fin.consEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

lemma prefMass_zero {n : ℕ} (F : Cube n → ℝ) (x : Cube n) : prefMass F x 0 = ∑ y, F y := by
  simp [prefMass]

lemma prefMass_cons {n : ℕ} (F : Cube (n+1) → ℝ) (b : Bool) (x : Cube n) (t : ℕ) :
    prefMass F (Fin.cons b x) (t+1) = prefMass (sub F b) x t := by
  unfold prefMass
  rw [sum_cube_succ]
  have key : ∀ c : Bool, ∀ y : Cube n,
      (∀ i : Fin (n+1), i.val < t+1 → (Fin.cons c y : Cube (n+1)) i = (Fin.cons b x : Cube (n+1)) i)
        ↔ (c = b ∧ ∀ i : Fin n, i.val < t → y i = x i) := by
    intro c y
    constructor
    · intro h
      refine ⟨by simpa using h 0 (by simp), fun i hi => by simpa using h i.succ (by simpa using hi)⟩
    · rintro ⟨h0, h⟩ i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using h0
      · intro hi; simpa using h i (by simpa using hi)
  unfold sub
  simp only [key]
  cases b <;> simp

lemma condOne_cons_zero {n : ℕ} (F : Cube (n+1) → ℝ) (b : Bool) (x : Cube n) :
    condOne F (Fin.cons b x) 0 = (∑ y, sub F true y) / ∑ y, F y := by
  unfold condOne
  rw [Fin.update_cons_zero]
  simp only [Fin.val_zero, prefMass_zero]
  rw [show (0+1:ℕ) = 0+1 from rfl, prefMass_cons, prefMass_zero]

lemma condOne_cons_succ {n : ℕ} (F : Cube (n+1) → ℝ) (b : Bool) (x : Cube n) (i : Fin n) :
    condOne F (Fin.cons b x) i.succ = condOne (sub F b) x i := by
  unfold condOne
  rw [← Fin.cons_update]
  simp only [Fin.val_succ, prefMass_cons]

noncomputable def VV (l : ℝ) : (d : ℕ) → (F M : Cube d → ℝ) → Cube d → ℝ
  | 0, F, M, _ => if |(∑ y, F y) / (∑ y, M y) - 1| ≤ l then 0 else l ^ 2
  | n+1, F, M, x => if |(∑ y, F y) / (∑ y, M y) - 1| ≤ l then
      Psi l ((∑ y, sub F true y) / (∑ y, M y) - (∑ y, sub M true y) / (∑ y, M y) *
        ((∑ y, F y) / (∑ y, M y)))
        + VV l n (sub F (x 0)) (sub M (x 0)) (Fin.tail x) else l ^ 2

lemma VV_nonneg {l : ℝ} (hl : 0 < l) : ∀ (d : ℕ) (F M : Cube d → ℝ) (x : Cube d), 0 ≤ VV l d F M x
  | 0, F, M, x => by unfold VV; split_ifs <;> positivity
  | n+1, F, M, x => by
      unfold VV; split_ifs
      · exact add_nonneg (Psi_nonneg hl _) (VV_nonneg hl n _ _ _)
      · positivity

lemma VV_stop {l : ℝ} (hl : 0 < l) {d : ℕ} (F M : Cube d → ℝ) (hM : ∀ x, 0 < M x)
    (h : ¬ |(∑ y, F y) / (∑ y, M y) - 1| ≤ l) :
    ∑ x, M x * l ^ 2 + (∑ x, M x) * Psi l ((∑ y, F y) / (∑ y, M y) - 1) ≤
      2 * l * ∑ x, |F x - M x| := by
  have hm : 0 < ∑ x, M x := Finset.sum_pos (fun x _ => hM x) Finset.univ_nonempty
  unfold Psi; rw [if_neg h, ← Finset.sum_mul]
  have h1 : (∑ x, M x) * |(∑ y, F y) / (∑ y, M y) - 1| ≤ ∑ x, |F x - M x| := by
    rw [← abs_of_pos hm, ← abs_mul, abs_of_pos hm]
    have : (∑ x, M x) * ((∑ y, F y) / (∑ y, M y) - 1) = ∑ x, (F x - M x) := by
      rw [Finset.sum_sub_distrib]; field_simp
    rw [this]; exact Finset.abs_sum_le_sum_abs _ _
  nlinarith

lemma VV_main {l : ℝ} (hl : 0 < l) : ∀ (d : ℕ) (F M : Cube d → ℝ) (_ : ∀ x, 0 < M x),
    ∑ x, M x * VV l d F M x + (∑ x, M x) * Psi l ((∑ y, F y) / (∑ y, M y) - 1) ≤
      2 * l * ∑ x, |F x - M x|
  | 0, F, M, hM => by
      by_cases h : |(∑ y, F y) / (∑ y, M y) - 1| ≤ l
      · have hm : 0 < ∑ x, M x := Finset.sum_pos (fun x _ => hM x) Finset.univ_nonempty
        have h1 : (∑ x, M x) * |(∑ y, F y) / (∑ y, M y) - 1| ≤ ∑ x, |F x - M x| := by
          rw [← abs_of_pos hm, ← abs_mul, abs_of_pos hm]
          have : (∑ x, M x) * ((∑ y, F y) / (∑ y, M y) - 1) = ∑ x, (F x - M x) := by
            rw [Finset.sum_sub_distrib]; field_simp
          rw [this]; exact Finset.abs_sum_le_sum_abs _ _
        have h2 := mul_le_mul_of_nonneg_left (Psi_le hl ((∑ y, F y) / (∑ y, M y) - 1)) hm.le
        simp only [VV, if_pos h, mul_zero, Finset.sum_const_zero, zero_add]
        nlinarith
      · have := VV_stop hl F M hM h
        simpa only [VV, if_neg h] using this
  | n+1, F, M, hM => by
      by_cases h : |(∑ y, F y) / (∑ y, M y) - 1| ≤ l
      swap
      · have := VV_stop hl F M hM h
        simpa only [VV, if_neg h] using this
      have hM1 : ∀ b x, 0 < sub M b x := fun b x => hM _
      have m1 : 0 < ∑ x, sub M true x := Finset.sum_pos (fun x _ => hM1 _ x) Finset.univ_nonempty
      have m2 : 0 < ∑ x, sub M false x := Finset.sum_pos (fun x _ => hM1 _ x) Finset.univ_nonempty
      have i1 := VV_main hl n (sub F true) (sub M true) (hM1 _)
      have i2 := VV_main hl n (sub F false) (sub M false) (hM1 _)
      have eR : ∑ x, |F x - M x| = ∑ x, |sub F true x - sub M true x|
          + ∑ x, |sub F false x - sub M false x| := sum_cube_succ (fun x => |F x - M x|)
      set B := Psi l ((∑ y, sub F true y) / (∑ y, M y) - (∑ y, sub M true y) / (∑ y, M y) *
        ((∑ y, F y) / (∑ y, M y))) with hB
      have eL : ∑ x, M x * VV l (n+1) F M x = (∑ x, M x) * B +
          (∑ x, sub M true x * VV l n (sub F true) (sub M true) x +
           ∑ x, sub M false x * VV l n (sub F false) (sub M false) x) := by
        rw [sum_cube_succ (fun x => M x * VV l (n+1) F M x), sum_cube_succ M]
        have : ∀ b x, sub (fun x => M x * VV l (n+1) F M x) b x =
            sub M b x * B + sub M b x * VV l n (sub F b) (sub M b) x := by
          intro b x
          have : VV l (n+1) F M (Fin.cons b x) = B + VV l n (sub F b) (sub M b) x := by
            simp only [VV, if_pos h, Fin.cons_zero, Fin.tail_cons, hB]
          simp only [sub] at this ⊢
          rw [this]; ring
        simp only [this, Finset.sum_add_distrib, ← Finset.sum_mul]
        ring
      have key : (∑ x, M x) * Psi l ((∑ y, F y) / (∑ y, M y) - 1) + (∑ x, M x) * B ≤
          (∑ x, sub M true x) * Psi l ((∑ y, sub F true y) / (∑ y, sub M true y) - 1) +
          (∑ x, sub M false x) * Psi l ((∑ y, sub F false y) / (∑ y, sub M false y) - 1) := by
        have eM := sum_cube_succ M
        have eF := sum_cube_succ F
        have hm : 0 < ∑ x, M x := by rw [eM]; linarith
        generalize (∑ x, M x) = m at *
        generalize (∑ x, F x) = f at *
        generalize (∑ x, sub M true x) = a at *
        generalize (∑ x, sub M false x) = b at *
        generalize (∑ x, sub F true x) = c at *
        generalize (∑ x, sub F false x) = e at *
        have hs := step_ineq hl (p := a / m) (y := f / m - 1) (y1 := c / a - 1) (y2 := e / b - 1)
          (by positivity) (by rw [div_lt_one hm]; linarith) h (by
            have : 1 - a / m = b / m := by field_simp; linarith
            rw [this]; subst eF; subst eM; field_simp; ring)
        have e1 : B = Psi l (a / m * (c / a - 1 - (f / m - 1))) := by
          rw [hB]
          congr 1; field_simp; try ring
        have e2 : 1 - a / m = b / m := by field_simp; linarith
        rw [e1]
        rw [e2] at hs
        have := mul_le_mul_of_nonneg_left hs hm.le
        calc _ = m * (Psi l (f / m - 1) + Psi l (a / m * (c / a - 1 - (f / m - 1)))) := by ring
          _ ≤ _ := this
          _ = _ := by field_simp
      rw [eL, eR]
      linarith
end PMLaux

namespace PMLaux
open PrefixMixLearn.Proper

lemma ratio_zero {l : ℝ} {d : ℕ} {F M : Cube d → ℝ} {x : Cube d}
    (h : VV l d F M x < l ^ 2) : |(∑ y, F y) / (∑ y, M y) - 1| ≤ l := by
  by_contra hc
  cases d with
  | zero => simp only [VV, if_neg hc] at h; exact lt_irrefl _ h
  | succ n => simp only [VV, if_neg hc] at h; exact lt_irrefl _ h

lemma VV_good {l : ℝ} (hl : 0 < l) : ∀ (d : ℕ) (F M : Cube d → ℝ) (x : Cube d)
    (_ : VV l d F M x < l ^ 2) (t : ℕ), t ≤ d → |prefMass F x t / prefMass M x t - 1| ≤ l
  | d, F, M, x, h, 0, _ => by rw [prefMass_zero, prefMass_zero]; exact ratio_zero h
  | n+1, F, M, x, h, t+1, ht => by
      have h0 := ratio_zero h
      rw [← Fin.cons_self_tail x, prefMass_cons, prefMass_cons]
      refine VV_good hl n _ _ _ ?_ t (by omega)
      simp only [VV, if_pos h0] at h
      exact lt_of_le_of_lt (le_add_of_nonneg_left (Psi_nonneg hl _)) h

lemma VV_sum {l : ℝ} (hl : 0 < l) (hl1 : l < 1) : ∀ (d : ℕ) (F M : Cube d → ℝ) (x : Cube d)
    (_ : VV l d F M x < l ^ 2),
    ∑ i : Fin d, ((condOne F x i - condOne M x i) * (prefMass F x i.val / prefMass M x i.val)) ^ 2
      ≤ VV l d F M x
  | 0, F, M, x, h => by simpa using VV_nonneg hl 0 F M x
  | n+1, F, M, x, h => by
      have h0 := ratio_zero h
      have h' := h
      simp only [VV, if_pos h0] at h ⊢
      have hP := Psi_lt hl (lt_of_le_of_lt (le_add_of_nonneg_right (VV_nonneg hl _ _ _ _)) h)
      have hV := lt_of_le_of_lt (le_add_of_nonneg_left (Psi_nonneg hl _)) h
      have ih := VV_sum hl hl1 n _ _ _ hV
      have hf : (∑ y, F y) ≠ 0 := by
        intro h1; rw [h1] at h0; norm_num at h0; linarith
      rw [hP, Fin.sum_univ_succ]
      refine add_le_add (le_of_eq ?_) (le_trans (le_of_eq ?_) ih)
      · conv_lhs => rw [← Fin.cons_self_tail x]
        rw [condOne_cons_zero, condOne_cons_zero, Fin.val_zero, prefMass_zero, prefMass_zero]
        congr 1
        rw [sub_mul]; congr 1; field_simp
      · refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => rw [← Fin.cons_self_tail x]
        rw [condOne_cons_succ, condOne_cons_succ, Fin.val_succ, prefMass_cons, prefMass_cons]

lemma path_l2sq {l : ℝ} (hl : 0 < l) (hl1 : l < 1) {d : ℕ} {F M : Cube d → ℝ} {x : Cube d}
    (h : VV l d F M x < l ^ 2) :
    ∑ i : Fin d, (condOne F x i - condOne M x i) ^ 2 ≤ (l / (1 - l)) ^ 2 := by
  have h1 := (VV_sum hl hl1 d F M x h).trans h.le
  have h1l : 0 < 1 - l := by linarith
  rw [div_pow, le_div_iff₀ (by positivity), Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) h1
  have h2 := VV_good hl d F M x h i.val i.isLt.le
  rw [abs_le] at h2
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact pow_le_pow_left₀ h1l.le (by linarith) 2

lemma path_l2 {l : ℝ} (hl : 0 < l) (hl1 : l < 1) {d : ℕ} {F M : Cube d → ℝ} {x : Cube d}
    (h : VV l d F M x < l ^ 2) :
    l2 (fun i => condOne F x i - condOne M x i) ≤ l / (1 - l) :=
  Real.sqrt_le_iff.2 ⟨div_nonneg hl.le (by linarith), path_l2sq hl hl1 h⟩

/-! masses -/
section
variable {Ω : Type*} [Fintype Ω]

lemma massOf_compl (R : Ω → ℝ) (S : Set Ω) : massOf R S + massOf R Sᶜ = ∑ x, R x := by
  classical
  unfold massOf; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : x ∈ S <;> simp [h]

lemma massOf_inter (R : Ω → ℝ) (hR : ∀ x, 0 ≤ R x) (S T : Set Ω) :
    massOf R S + massOf R T - ∑ x, R x ≤ massOf R (S ∩ T) := by
  classical
  unfold massOf; rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have := hR x
  by_cases h : x ∈ S <;> by_cases h' : x ∈ T <;> simp [h, h', this]

lemma massOf_mono (R : Ω → ℝ) (hR : ∀ x, 0 ≤ R x) {S T : Set Ω} (hST : S ⊆ T) :
    massOf R S ≤ massOf R T := by
  classical
  unfold massOf
  refine Finset.sum_le_sum fun x _ => ?_
  have := hR x
  by_cases h : x ∈ S
  · simp [h, hST h]
  · by_cases h' : x ∈ T <;> simp [h, h', this]

lemma massOf_nonneg (R : Ω → ℝ) (hR : ∀ x, 0 ≤ R x) (S : Set Ω) : 0 ≤ massOf R S := by
  classical
  unfold massOf
  exact Finset.sum_nonneg fun x _ => by split_ifs <;> simp [hR x]

lemma massOf_univ (R : Ω → ℝ) : massOf R Set.univ = ∑ x, R x := by
  simp [massOf]

lemma massOf_tv (P M : Ω → ℝ) (h : ∑ x, P x = ∑ x, M x) (S : Set Ω) :
    massOf M S - tv P M ≤ massOf P S := by
  classical
  have h1 : massOf M S - massOf P S ≤ massOf (fun x => |P x - M x|) S := by
    unfold massOf; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs
    · show M x - P x ≤ |P x - M x|
      rw [abs_sub_comm]; exact le_abs_self _
    · simp
  have h2 : massOf P Sᶜ - massOf M Sᶜ ≤ massOf (fun x => |P x - M x|) Sᶜ := by
    unfold massOf; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs
    · exact le_abs_self _
    · simp
  have h3 : massOf (fun x => |P x - M x|) S + massOf (fun x => |P x - M x|) Sᶜ
      = ∑ x, |P x - M x| := massOf_compl _ S
  have h4 := massOf_compl P S
  have h5 := massOf_compl M S
  unfold tv
  linarith

lemma tv_symm (P M : Ω → ℝ) : tv P M = tv M P := by
  unfold tv; congr 1; exact Finset.sum_congr rfl fun x _ => abs_sub_comm _ _

lemma tv_tri (P M R : Ω → ℝ) : tv P R ≤ tv P M + tv M R := by
  unfold tv; rw [← mul_add, ← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => abs_sub_le _ _ _) (by norm_num)

lemma tv_nonneg (P M : Ω → ℝ) : 0 ≤ tv P M := by
  unfold tv; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => abs_nonneg _)

lemma sum_abs_eq (P M : Ω → ℝ) : ∑ x, |P x - M x| = 2 * tv P M := by unfold tv; ring

lemma eq_of_tv {P M : Ω → ℝ} (h : tv P M = 0) : P = M := by
  have := sum_abs_eq P M
  rw [h, mul_zero, Finset.sum_eq_zero_iff_of_nonneg (fun x _ => abs_nonneg _)] at this
  funext x; have := this x (Finset.mem_univ _); rwa [abs_eq_zero, sub_eq_zero] at this
end

lemma path_mass {l : ℝ} (hl : 0 < l) {d : ℕ} (F M : Cube d → ℝ) (hM : ∀ x, 0 < M x) :
    ∑ x, M x - 2 * (∑ x, |F x - M x|) / l ≤ massOf M {x | VV l d F M x < l ^ 2} := by
  have h1 := VV_main hl d F M hM
  have hm : 0 < ∑ x, M x := Finset.sum_pos (fun x _ => hM x) Finset.univ_nonempty
  have h2 := mul_nonneg hm.le (Psi_nonneg hl ((∑ y, F y) / (∑ y, M y) - 1))
  have h3 := massOf_compl M {x | VV l d F M x < l ^ 2}
  have h4 : massOf M {x | VV l d F M x < l ^ 2}ᶜ * l ^ 2 ≤ ∑ x, M x * VV l d F M x := by
    unfold massOf; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with h
    · simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at h
      exact mul_le_mul_of_nonneg_left h (hM x).le
    · rw [zero_mul]; exact mul_nonneg (hM x).le (VV_nonneg hl _ _ _ _)
  have h5 : massOf M {x | VV l d F M x < l ^ 2}ᶜ ≤ 2 * (∑ x, |F x - M x|) / l := by
    rw [le_div_iff₀ hl]
    by_contra hc
    push Not at hc
    nlinarith
  linarith

/-! product laws -/
lemma sub_prodLaw {n : ℕ} (μ : Fin (n+1) → ℝ) (b : Bool) :
    sub (prodLaw μ) b = fun x => (if b then μ 0 else 1 - μ 0) * prodLaw (Fin.tail μ) x := by
  funext x
  unfold sub prodLaw
  rw [Fin.prod_univ_succ]
  simp [Fin.tail]

lemma sum_prodLaw : ∀ {n : ℕ} (μ : Fin n → ℝ), ∑ x, prodLaw μ x = 1
  | 0, μ => by simp [prodLaw]
  | n+1, μ => by
      rw [sum_cube_succ, sub_prodLaw, sub_prodLaw, ← Finset.mul_sum, ← Finset.mul_sum,
        sum_prodLaw]; simp

lemma prodLaw_pos {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i ∧ μ i < 1) (x : Cube n) :
    0 < prodLaw μ x :=
  Finset.prod_pos fun i _ => by split_ifs <;> linarith [hμ i]

lemma prodLaw_nonneg {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ i, 0 ≤ μ i ∧ μ i ≤ 1) (x : Cube n) :
    0 ≤ prodLaw μ x :=
  Finset.prod_nonneg fun i _ => by split_ifs <;> linarith [hμ i]

lemma prefMass_smul {n : ℕ} (c : ℝ) (F : Cube n → ℝ) (x : Cube n) (t : ℕ) :
    prefMass (fun y => c * F y) x t = c * prefMass F x t := by
  unfold prefMass; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp

lemma prefMass_add {n : ℕ} (F G : Cube n → ℝ) (x : Cube n) (t : ℕ) :
    prefMass (fun y => F y + G y) x t = prefMass F x t + prefMass G x t := by
  unfold prefMass; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp

lemma condOne_smul {n : ℕ} {c : ℝ} (hc : c ≠ 0) (F : Cube n → ℝ) (x : Cube n) (i : Fin n) :
    condOne (fun y => c * F y) x i = condOne F x i := by
  unfold condOne; rw [prefMass_smul, prefMass_smul, mul_div_mul_left _ _ hc]

lemma prefMass_pos {n : ℕ} {F : Cube n → ℝ} (hF : ∀ x, 0 < F x) (x : Cube n) (t : ℕ) :
    0 < prefMass F x t := by
  unfold prefMass
  refine Finset.sum_pos' (fun y _ => by split_ifs <;> simp [(hF y).le]) ⟨x, Finset.mem_univ _, ?_⟩
  simp [hF x]

lemma condOne_prodLaw : ∀ {n : ℕ} (μ : Fin n → ℝ) (_ : ∀ i, 0 < μ i ∧ μ i < 1) (x : Cube n)
    (i : Fin n), condOne (prodLaw μ) x i = μ i
  | 0, μ, h, x, i => i.elim0
  | n+1, μ, h, x, i => by
      rw [← Fin.cons_self_tail x]
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [condOne_cons_zero, sum_prodLaw, sub_prodLaw, ← Finset.mul_sum, sum_prodLaw]; simp
      · rw [condOne_cons_succ, sub_prodLaw, condOne_smul]
        · exact condOne_prodLaw _ (fun i => h i.succ) _ _
        · have := h 0; split_ifs <;> linarith
end PMLaux

open PrefixMixLearn.Proper PMLaux in
theorem solution (d : ℕ) (μ : Fin d → ℝ) (hμ : ∀ i, 0 < μ i ∧ μ i < 1) (F : Cube d → ℝ)
    (hD : ∑ x, |F x - prodLaw μ x| ≤ 1 / 256) :
    ∃ G : Set (Cube d), 31 / 32 ≤ massOf (prodLaw μ) G ∧
      ∀ x ∈ G,
        (∀ t : ℕ, t ≤ d → 0 < prefMass F x t) ∧
        (∀ t : ℕ, t ≤ d →
          |prefMass F x t / prefMass (prodLaw μ) x t - 1| ≤ 64 * ∑ y, |F y - prodLaw μ y|) ∧
        l2 (fun i => condOne F x i - μ i) ≤
          256 * Real.sqrt (Real.exp 1) / 3 * ∑ y, |F y - prodLaw μ y| := by
  have hQ := prodLaw_pos hμ
  rcases (Finset.sum_nonneg fun x _ => abs_nonneg _ : 0 ≤ ∑ x, |F x - prodLaw μ x|).eq_or_lt
    with h0 | h0
  · have : F = prodLaw μ := eq_of_tv (by unfold tv; rw [← h0]; simp)
    subst this
    refine ⟨Set.univ, by rw [massOf_univ, sum_prodLaw]; norm_num, fun x _ =>
      ⟨fun t _ => prefMass_pos hQ x t, fun t _ => ?_, ?_⟩⟩
    · rw [div_self (prefMass_pos hQ x t).ne']; simp
    · simp [condOne_prodLaw μ hμ, l2]
  · set D := ∑ x, |F x - prodLaw μ x| with hDd
    have hl : 0 < 64 * D := by linarith
    have hm := path_mass hl F _ hQ
    rw [sum_prodLaw, ← hDd] at hm
    have e : 1 - 2 * D / (64 * D) = 31 / 32 := by field_simp; norm_num
    rw [e] at hm
    refine ⟨_, hm, fun x hx => ⟨fun t ht => ?_, fun t ht => VV_good hl d F _ x hx t ht, ?_⟩⟩
    · have h1 := VV_good hl d F _ x hx t ht
      rw [abs_le] at h1
      have h2 : 0 < prefMass F x t / prefMass (prodLaw μ) x t := by linarith
      have h3 := prefMass_pos hQ x t
      rw [← div_mul_cancel₀ (prefMass F x t) h3.ne']
      exact mul_pos h2 h3
    · have h1 := path_l2 hl (by linarith) hx
      simp only [condOne_prodLaw μ hμ] at h1
      refine h1.trans ?_
      have h2 : 64 * D / (1 - 64 * D) ≤ 256 / 3 * D := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have h3 : 1 ≤ Real.sqrt (Real.exp 1) := by
        rw [Real.one_le_sqrt]; exact Real.one_le_exp (by norm_num)
      nlinarith
