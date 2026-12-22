import Definitions.Def_NavierStokes
import Mathlib

section
open MeasureTheory Set Filter Topology ENNReal
namespace NSF

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

noncomputable def lconv (f g : V n → ℝ≥0∞) (ξ : V n) : ℝ≥0∞ := ∫⁻ η, f η * g (ξ - η)
noncomputable def ker (κ τ : ℝ) (ξ : V n) : ℝ := Real.exp (-(κ * τ * ‖ξ‖ ^ 2))
noncomputable def W (K : ℕ) (ξ : V n) : ℝ := (1 + ‖ξ‖) ^ K

noncomputable def maj (κ c : ℝ) (a : V n → ℝ≥0∞) : ℕ → ℝ → V n → ℝ≥0∞
  | 0 => fun _ _ => 0
  | k + 1 => fun t ξ => ENNReal.ofReal (ker κ t ξ) * a ξ +
      ∫⁻ s in Ioo 0 t, ENNReal.ofReal (c * ‖ξ‖ * ker κ (t - s) ξ) *
        lconv (maj κ c a k s) (maj κ c a k s) ξ

lemma ker_pos (κ τ : ℝ) (ξ : V n) : 0 < ker κ τ ξ := Real.exp_pos _
lemma ker_le_one {κ τ : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (ξ : V n) : ker κ τ ξ ≤ 1 := by
  unfold ker; rw [Real.exp_le_one_iff]; have : 0 ≤ κ * τ * ‖ξ‖ ^ 2 := by positivity
  linarith
lemma W_pos (K : ℕ) (ξ : V n) : 0 < W K ξ := by unfold W; positivity
lemma one_le_W (K : ℕ) (ξ : V n) : 1 ≤ W K ξ := by
  unfold W; exact one_le_pow₀ (by linarith [norm_nonneg ξ])

lemma W_cont (K : ℕ) : Continuous (W K : V n → ℝ) := by unfold W; fun_prop

lemma W_le (K : ℕ) (ξ η : V n) : W K ξ ≤ 2 ^ K * (W K η + W K (ξ - η)) := by
  unfold W
  have h1 : ‖ξ‖ ≤ ‖η‖ + ‖ξ - η‖ := by
    have := norm_add_le η (ξ - η); simpa using this
  have h2 : (1 + ‖ξ‖) ^ K ≤ ((1 + ‖η‖) + (1 + ‖ξ - η‖)) ^ K := by
    apply pow_le_pow_left₀ (by positivity); linarith
  refine h2.trans ((add_pow_le (by positivity) (by positivity) K).trans ?_)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma measurable_lconv_param {f g : ℝ → V n → ℝ≥0∞} (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry g)) :
    Measurable (fun p : ℝ × V n => lconv (f p.1) (g p.1) p.2) := by
  unfold lconv
  apply Measurable.lintegral_prod_right'
    (f := fun q : (ℝ × V n) × V n => f q.1.1 q.2 * g q.1.1 (q.1.2 - q.2))
  apply Measurable.mul
  · exact hf.comp (by fun_prop : Measurable fun q : (ℝ × V n) × V n => (q.1.1, q.2))
  · exact hg.comp (by fun_prop : Measurable fun q : (ℝ × V n) × V n => (q.1.1, q.1.2 - q.2))

lemma measurable_duh (κ c : ℝ) {F : ℝ → V n → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    Measurable (fun p : ℝ × V n => ∫⁻ s in Ioo 0 p.1,
      ENNReal.ofReal (c * ‖p.2‖ * ker κ (p.1 - s) p.2) * F s p.2) := by
  have : (fun p : ℝ × V n => ∫⁻ s in Ioo 0 p.1,
      ENNReal.ofReal (c * ‖p.2‖ * ker κ (p.1 - s) p.2) * F s p.2) =
      fun p => ∫⁻ s, ({q : (ℝ × V n) × ℝ | 0 < q.2 ∧ q.2 < q.1.1}.indicator
        (fun q => ENNReal.ofReal (c * ‖q.1.2‖ * ker κ (q.1.1 - q.2) q.1.2) * F q.2 q.1.2)) (p, s) := by
    ext p
    rw [← lintegral_indicator measurableSet_Ioo]
    rfl
  rw [this]
  apply Measurable.lintegral_prod_right'
  apply Measurable.indicator
  · apply Measurable.mul
    · unfold ker; fun_prop
    · exact hF.comp (by fun_prop : Measurable fun q : (ℝ × V n) × ℝ => (q.2, q.1.2))
  · exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst))

lemma measurable_maj (κ c : ℝ) {a : V n → ℝ≥0∞} (ha : Measurable a) (k : ℕ) :
    Measurable (Function.uncurry (maj κ c a k)) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have h1 := measurable_duh κ c (F := fun s ξ => lconv (maj κ c a k s) (maj κ c a k s) ξ)
      (measurable_lconv_param ih ih)
    have h2 : Measurable (fun p : ℝ × V n => ENNReal.ofReal (ker κ p.1 p.2) * a p.2) := by
      apply Measurable.mul
      · unfold ker; fun_prop
      · exact ha.comp measurable_snd
    exact h2.add h1

lemma measurable_maj' (κ c : ℝ) {a : V n → ℝ≥0∞} (ha : Measurable a) (k : ℕ) (t : ℝ) :
    Measurable (maj κ c a k t) :=
  (measurable_maj κ c ha k).comp (by fun_prop : Measurable fun ξ : V n => (t, ξ))

lemma lconv_mono {f g f' g' : V n → ℝ≥0∞} (h : ∀ x, f x ≤ f' x) (h' : ∀ x, g x ≤ g' x) (ξ : V n) :
    lconv f g ξ ≤ lconv f' g' ξ := lintegral_mono fun η => mul_le_mul' (h _) (h' _)

lemma maj_mono_succ (κ c : ℝ) (a : V n → ℝ≥0∞) (k : ℕ) (t : ℝ) (ξ : V n) :
    maj κ c a k t ξ ≤ maj κ c a (k + 1) t ξ := by
  induction k generalizing t ξ with
  | zero => exact bot_le
  | succ k ih =>
    show _ + _ ≤ _ + _
    gcongr with s
    exact lconv_mono (ih s) (ih s) ξ

lemma lconv_comm (f g : V n → ℝ≥0∞) (ξ : V n) : lconv f g ξ = lconv g f ξ := by
  unfold lconv
  rw [← lintegral_sub_left_eq_self _ ξ]
  apply lintegral_congr; intro η
  rw [mul_comm]; congr 2; abel

/-- total mass of a convolution -/
lemma lintegral_lconv {f g : V n → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ ξ, lconv f g ξ = (∫⁻ ξ, f ξ) * ∫⁻ ξ, g ξ := by
  unfold lconv
  rw [lintegral_lintegral_swap]
  · have : ∀ η, ∫⁻ ξ, f η * g (ξ - η) = f η * ∫⁻ ξ, g ξ := by
      intro η
      rw [lintegral_const_mul _ (show Measurable fun ξ => g (ξ - η) from hg.comp (measurable_id.sub_const η)),
        lintegral_sub_right_eq_self]
    simp_rw [this]
    rw [lintegral_mul_const _ hf]
  · apply Measurable.aemeasurable
    apply Measurable.mul
    · exact hf.comp measurable_snd
    · exact hg.comp (measurable_fst.sub measurable_snd)

/-- weighted sup bound for a convolution -/
lemma W_lconv {f : V n → ℝ≥0∞} (K : ℕ) {B : ℝ≥0∞}
    (hf : ∀ ξ, ENNReal.ofReal (W K ξ) * f ξ ≤ B) (hm : Measurable f) (ξ : V n) :
    ENNReal.ofReal (W K ξ) * lconv f f ξ ≤ 2 ^ (K + 1) * B * ∫⁻ η, f η := by
  have hm2 : Measurable fun η => f (ξ - η) := hm.comp (measurable_const.sub measurable_id)
  have e2 : ∫⁻ η, f (ξ - η) = ∫⁻ η, f η := lintegral_sub_left_eq_self f ξ
  calc ENNReal.ofReal (W K ξ) * lconv f f ξ
      = ∫⁻ η, ENNReal.ofReal (W K ξ) * (f η * f (ξ - η)) := by
        unfold lconv; rw [lintegral_const_mul _ (show Measurable fun η => f η * f (ξ - η) from hm.mul hm2)]
    _ ≤ ∫⁻ η, 2 ^ K * (B * f (ξ - η) + B * f η) := by
        apply lintegral_mono; intro η
        have h := ENNReal.ofReal_le_ofReal (W_le K ξ η)
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (W_pos _ _).le (W_pos _ _).le,
          ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat] at h
        calc ENNReal.ofReal (W K ξ) * (f η * f (ξ - η))
            ≤ 2 ^ K * (ENNReal.ofReal (W K η) + ENNReal.ofReal (W K (ξ - η))) *
              (f η * f (ξ - η)) := mul_le_mul_left h _
          _ = 2 ^ K * ((ENNReal.ofReal (W K η) * f η) * f (ξ - η) +
              (ENNReal.ofReal (W K (ξ - η)) * f (ξ - η)) * f η) := by ring
          _ ≤ _ := mul_le_mul_right (add_le_add (mul_le_mul_left (hf _) _) (mul_le_mul_left (hf _) _)) _
    _ = _ := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop),
          lintegral_const_mul _ hm2, lintegral_const_mul _ hm, e2]
        ring

lemma lint_exp_le {b t : ℝ} (hb : 0 < b) :
    ∫⁻ s in Ioo 0 t, ENNReal.ofReal (Real.exp (-(b * (t - s)))) ≤ ENNReal.ofReal (1 / b) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [Ioo_eq_empty (by linarith)]; simp
  have hi : IntervalIntegrable (fun s => Real.exp (-(b * (t - s)))) volume 0 t :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · apply ENNReal.ofReal_le_ofReal
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le]
    have hd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun s => Real.exp (-(b * (t - s))) / b)
        (Real.exp (-(b * (t - s)))) s := by
      intro s _
      have h1 : HasDerivAt (fun s => -(b * (t - s))) b s := by
        have h := (((hasDerivAt_id' s).const_sub t).const_mul b).fun_neg
        simpa using h
      exact (h1.exp.div_const b).congr_deriv (by field_simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    have : 0 ≤ Real.exp (-(b * (t - 0))) / b := by positivity
    simp at this ⊢; exact this
  · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).1 hi).mono_set Ioo_subset_Ioc_self
  · exact Eventually.of_forall fun s => (Real.exp_pos _).le

/-- Duhamel sup bound with exponential weight, `λ = κ Λ²`. -/
lemma duh_exp {κ c Λ D t : ℝ} (hκ : 0 < κ) (hc : 0 ≤ c) (hΛ : 0 < Λ) (hD : 0 ≤ D) (ξ : V n)
    {F : ℝ → ℝ≥0∞}
    (hF : ∀ s ∈ Ioo 0 t, F s ≤ ENNReal.ofReal (D * Real.exp (κ * Λ ^ 2 * s))) :
    ∫⁻ s in Ioo 0 t, ENNReal.ofReal (c * ‖ξ‖ * ker κ (t - s) ξ) * F s ≤
      ENNReal.ofReal (c * D / (κ * Λ) * Real.exp (κ * Λ ^ 2 * t)) := by
  have hb : 0 < κ * (‖ξ‖ ^ 2 + Λ ^ 2) := by positivity
  calc _ ≤ ∫⁻ s in Ioo 0 t, ENNReal.ofReal (c * ‖ξ‖ * D * Real.exp (κ * Λ ^ 2 * t)) *
        ENNReal.ofReal (Real.exp (-(κ * (‖ξ‖ ^ 2 + Λ ^ 2) * (t - s)))) := by
        apply setLIntegral_mono' measurableSet_Ioo
        intro s hs
        refine (mul_le_mul_right (hF s hs) _).trans ?_
        rw [← ENNReal.ofReal_mul (by unfold ker; positivity), ← ENNReal.ofReal_mul (by positivity)]
        apply le_of_eq; congr 1
        unfold ker
        rw [show c * ‖ξ‖ * Real.exp (-(κ * (t - s) * ‖ξ‖ ^ 2)) * (D * Real.exp (κ * Λ ^ 2 * s)) =
          c * ‖ξ‖ * D * (Real.exp (-(κ * (t - s) * ‖ξ‖ ^ 2)) * Real.exp (κ * Λ ^ 2 * s)) by ring,
          mul_assoc (c * ‖ξ‖ * D), ← Real.exp_add, ← Real.exp_add]
        congr 2; ring
    _ ≤ ENNReal.ofReal (c * ‖ξ‖ * D * Real.exp (κ * Λ ^ 2 * t)) *
        ENNReal.ofReal (1 / (κ * (‖ξ‖ ^ 2 + Λ ^ 2))) := by
        rw [lintegral_const_mul _ (by fun_prop)]
        exact mul_le_mul_right (lint_exp_le hb) _
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have : ‖ξ‖ * (1 / (κ * (‖ξ‖ ^ 2 + Λ ^ 2))) ≤ 1 / (κ * Λ) := by
          rw [mul_one_div, div_le_div_iff₀ hb (by positivity)]
          have : ‖ξ‖ * Λ ≤ ‖ξ‖ ^ 2 + Λ ^ 2 := by nlinarith [sq_nonneg (‖ξ‖ - Λ), sq_nonneg ‖ξ‖, sq_nonneg Λ]
          nlinarith
        calc _ = c * D * Real.exp (κ * Λ ^ 2 * t) * (‖ξ‖ * (1 / (κ * (‖ξ‖ ^ 2 + Λ ^ 2)))) := by ring
          _ ≤ c * D * Real.exp (κ * Λ ^ 2 * t) * (1 / (κ * Λ)) := by gcongr
          _ = _ := by ring

end NSF
end

section
open MeasureTheory Set Filter Topology ENNReal
namespace NSF
variable {n : ℕ}

/-- One step for weighted sup bounds with growing exponential. -/
lemma step_W {κ c : ℝ} (hκ : 0 < κ) (hc : 0 ≤ c) (K : ℕ) {A : ℝ} (hA : 0 ≤ A) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbig : c * (2 ^ (K + 1) * A) * 2 ≤ κ * Λ) {B : ℝ} (hB : 0 ≤ B) {t : ℝ} (ht : 0 ≤ t)
    {a : V n → ℝ≥0∞} (ha : ∀ ξ, ENNReal.ofReal (W K ξ) * a ξ ≤ ENNReal.ofReal B)
    {m : ℝ → V n → ℝ≥0∞} (hm : ∀ s, Measurable (m s))
    (hA' : ∀ s ∈ Ioo 0 t, ∫⁻ ξ, m s ξ ≤ ENNReal.ofReal A)
    (hW : ∀ s ∈ Ioo 0 t, ∀ ξ, ENNReal.ofReal (W K ξ) * m s ξ ≤
      ENNReal.ofReal (2 * B * Real.exp (κ * Λ ^ 2 * s))) (ξ : V n) :
    ENNReal.ofReal (W K ξ) * (ENNReal.ofReal (ker κ t ξ) * a ξ +
      ∫⁻ s in Ioo 0 t, ENNReal.ofReal (c * ‖ξ‖ * ker κ (t - s) ξ) * lconv (m s) (m s) ξ) ≤
      ENNReal.ofReal (2 * B * Real.exp (κ * Λ ^ 2 * t)) := by
  have hE : 1 ≤ Real.exp (κ * Λ ^ 2 * t) := Real.one_le_exp (by positivity)
  have h1 : ENNReal.ofReal (W K ξ) * (ENNReal.ofReal (ker κ t ξ) * a ξ) ≤
      ENNReal.ofReal (B * Real.exp (κ * Λ ^ 2 * t)) := by
    calc _ = ENNReal.ofReal (ker κ t ξ) * (ENNReal.ofReal (W K ξ) * a ξ) := by ring
      _ ≤ 1 * ENNReal.ofReal B := by
        apply mul_le_mul' _ (ha ξ)
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (ker_le_one hκ.le ht ξ)
      _ ≤ _ := by rw [one_mul]; apply ENNReal.ofReal_le_ofReal; nlinarith
  have h2 : ENNReal.ofReal (W K ξ) *
      ∫⁻ s in Ioo 0 t, ENNReal.ofReal (c * ‖ξ‖ * ker κ (t - s) ξ) * lconv (m s) (m s) ξ ≤
      ENNReal.ofReal (B * Real.exp (κ * Λ ^ 2 * t)) := by
    calc _ = ∫⁻ s in Ioo 0 t, ENNReal.ofReal (c * ‖ξ‖ * ker κ (t - s) ξ) *
          (ENNReal.ofReal (W K ξ) * lconv (m s) (m s) ξ) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1; ext s; ring
      _ ≤ ENNReal.ofReal (c * (2 ^ (K + 1) * (2 * B) * A) / (κ * Λ) *
            Real.exp (κ * Λ ^ 2 * t)) := by
          apply duh_exp hκ hc hΛ (by positivity)
          intro s hs
          refine (W_lconv K (hW s hs) (hm s) ξ).trans ?_
          refine (mul_le_mul_right (hA' s hs) _).trans ?_
          rw [show (2 : ℝ≥0∞) ^ (K + 1) = ENNReal.ofReal (2 ^ (K + 1)) by
            rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat],
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          apply le_of_eq; congr 1; ring
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          rw [div_le_iff₀ (by positivity)]
          nlinarith
  rw [mul_add]
  refine (add_le_add h1 h2).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply le_of_eq; congr 1; ring

/-- Time domain: an interval starting at `0`. -/
def TD (S : Set ℝ) : Prop := ∀ t ∈ S, 0 ≤ t ∧ Icc 0 t ⊆ S

lemma TD_Ico (T : ℝ) : TD (Ico 0 T) := fun _ ht => ⟨ht.1, fun _ hs => ⟨hs.1, hs.2.trans_lt ht.2⟩⟩
lemma TD_Ici : TD (Ici 0) := fun _ ht => ⟨ht, fun _ hs => hs.1⟩

/-- rapid decay of a nonnegative datum -/
def Rap (a : V n → ℝ≥0∞) : Prop := ∀ K, ∃ B : ℝ, 0 ≤ B ∧ ∀ ξ, ENNReal.ofReal (W K ξ) * a ξ ≤ ENNReal.ofReal B

/-- uniform-in-`k` rapid decay of the majorants on `S` -/
def MajB (κ c : ℝ) (a : V n → ℝ≥0∞) (S : Set ℝ) : Prop :=
  ∀ K, ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧ ∀ k, ∀ t ∈ S, ∀ ξ,
    ENNReal.ofReal (W K ξ) * maj κ c a k t ξ ≤ ENNReal.ofReal (B * Real.exp (L * t))

lemma persist {κ c : ℝ} (hκ : 0 < κ) (hc : 0 ≤ c) {S : Set ℝ} (hS : TD S) {a : V n → ℝ≥0∞}
    (ham : Measurable a) (ha : Rap a) {A : ℝ} (hA : 0 ≤ A)
    (hm : ∀ k, ∀ t ∈ S, ∫⁻ ξ, maj κ c a k t ξ ≤ ENNReal.ofReal A) : MajB κ c a S := by
  intro K
  obtain ⟨B, hB, haB⟩ := ha K
  set Λ := c * (2 ^ (K + 1) * A) * 2 / κ + 1 with hΛ
  have hΛ0 : 0 < Λ := by positivity
  have hbig : c * (2 ^ (K + 1) * A) * 2 ≤ κ * Λ := by
    rw [hΛ, mul_add, mul_div_cancel₀ _ hκ.ne']; linarith
  refine ⟨2 * B, κ * Λ ^ 2, by positivity, by positivity, fun k => ?_⟩
  induction k with
  | zero => intro t _ ξ; simp [maj]
  | succ k ih =>
    intro t ht ξ
    have hsub : ∀ s ∈ Ioo 0 t, s ∈ S := fun s hs => (hS t ht).2 ⟨hs.1.le, hs.2.le⟩
    exact step_W hκ hc K hA hΛ0 hbig hB (hS t ht).1 haB (measurable_maj' κ c ham k)
      (fun s hs => hm k s (hsub s hs)) (fun s hs => ih s (hsub s hs)) ξ

/-- `∫ (1+|ξ|)^{-(n+1)}` -/
lemma I0_fin : ∃ I : ℝ, 0 < I ∧ ∫⁻ ξ : V n, ENNReal.ofReal ((W (n + 1) ξ)⁻¹) ≤ ENNReal.ofReal I := by
  have h := integrable_one_add_norm (E := V n) (μ := volume) (r := (n : ℝ) + 1)
    (by simp)
  have h2 : Integrable (fun ξ : V n => (W (n + 1) ξ)⁻¹) := by
    refine h.congr (Eventually.of_forall fun ξ => ?_)
    show (1 + ‖ξ‖) ^ (-((n : ℝ) + 1)) = _
    rw [Real.rpow_neg (by positivity)]
    unfold W; congr 1
    exact_mod_cast Real.rpow_natCast (1 + ‖ξ‖) (n + 1)
  refine ⟨(∫ ξ : V n, (W (n + 1) ξ)⁻¹) + 1, ?_, ?_⟩
  · have : 0 ≤ ∫ ξ : V n, (W (n + 1) ξ)⁻¹ := integral_nonneg fun ξ => (inv_pos.2 (W_pos _ _)).le
    linarith
  · rw [← ofReal_integral_eq_lintegral_ofReal h2
      (Eventually.of_forall fun ξ => (inv_pos.2 (W_pos _ _)).le)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

lemma mass_of_W {f : V n → ℝ≥0∞} {K : ℕ} {B : ℝ} (hB : 0 ≤ B) {I : ℝ}
    (hI : ∫⁻ ξ : V n, ENNReal.ofReal ((W K ξ)⁻¹) ≤ ENNReal.ofReal I)
    (hf : ∀ ξ, ENNReal.ofReal (W K ξ) * f ξ ≤ ENNReal.ofReal B) :
    ∫⁻ ξ, f ξ ≤ ENNReal.ofReal (B * I) := by
  calc _ ≤ ∫⁻ ξ : V n, ENNReal.ofReal B * ENNReal.ofReal ((W K ξ)⁻¹) := by
        apply lintegral_mono; intro ξ
        show f ξ ≤ ENNReal.ofReal B * ENNReal.ofReal ((W K ξ)⁻¹)
        rw [ENNReal.ofReal_inv_of_pos (W_pos K ξ), ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le
          (Or.inl (by simpa using W_pos K ξ)) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
        exact hf ξ
    _ = ENNReal.ofReal B * ∫⁻ ξ : V n, ENNReal.ofReal ((W K ξ)⁻¹) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by rw [ENNReal.ofReal_mul hB]; exact mul_le_mul_right hI _

/-- Local in time bounds; the time of existence depends only on `B`. -/
lemma local_maj (n : ℕ) {κ c : ℝ} (hκ : 0 < κ) (hc : 0 ≤ c) (B : ℝ) (hB : 0 ≤ B) :
    ∃ T : ℝ, 0 < T ∧ ∀ a : V n → ℝ≥0∞, Measurable a → Rap a →
      (∀ ξ, ENNReal.ofReal (W (n + 1) ξ) * a ξ ≤ ENNReal.ofReal B) → MajB κ c a (Icc 0 T) := by
  obtain ⟨I, hI, hI'⟩ := I0_fin (n := n)
  set A := 2 * B * Real.exp 1 * I with hA
  have hA0 : 0 ≤ A := by positivity
  set Λ := c * (2 ^ (n + 1 + 1) * A) * 2 / κ + 1 with hΛ
  have hΛ0 : 0 < Λ := by positivity
  have hbig : c * (2 ^ (n + 1 + 1) * A) * 2 ≤ κ * Λ := by
    rw [hΛ, mul_add, mul_div_cancel₀ _ hκ.ne']; linarith
  have hS : TD (Icc 0 (1 / (κ * Λ ^ 2))) :=
    fun _ ht => ⟨ht.1, fun _ hs => ⟨hs.1, hs.2.trans ht.2⟩⟩
  refine ⟨1 / (κ * Λ ^ 2), by positivity, fun a ham ha haB => ?_⟩
  have mass : ∀ k, (∀ t ∈ Icc 0 (1 / (κ * Λ ^ 2)), ∀ ξ, ENNReal.ofReal (W (n + 1) ξ) * maj κ c a k t ξ ≤
      ENNReal.ofReal (2 * B * Real.exp (κ * Λ ^ 2 * t))) →
      ∀ t ∈ Icc 0 (1 / (κ * Λ ^ 2)), ∫⁻ ξ, maj κ c a k t ξ ≤ ENNReal.ofReal A := by
    intro k hk t ht
    apply mass_of_W (by positivity) hI'
    intro ξ
    refine (hk t ht ξ).trans (ENNReal.ofReal_le_ofReal ?_)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.2
    have := ht.2
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have key : ∀ k, ∀ t ∈ Icc 0 (1 / (κ * Λ ^ 2)), ∀ ξ, ENNReal.ofReal (W (n + 1) ξ) * maj κ c a k t ξ ≤
      ENNReal.ofReal (2 * B * Real.exp (κ * Λ ^ 2 * t)) := by
    intro k
    induction k with
    | zero => intro t _ ξ; simp [maj]
    | succ k ih =>
      intro t ht ξ
      have hsub : ∀ s ∈ Ioo 0 t, s ∈ Icc 0 (1 / (κ * Λ ^ 2)) :=
        fun s hs => (hS t ht).2 ⟨hs.1.le, hs.2.le⟩
      exact step_W hκ hc (n + 1) hA0 hΛ0 hbig hB ht.1 haB (measurable_maj' κ c ham k)
        (fun s hs => mass k ih s (hsub s hs)) (fun s hs => ih s (hsub s hs)) ξ
  exact persist hκ hc hS ham ha hA0 fun k => mass k (key k)

end NSF
end

section
open MeasureTheory Set Filter Topology ENNReal
namespace NSF
variable {n : ℕ}

noncomputable def N1 (ξ : V n) : ℝ≥0∞ := ENNReal.ofReal ‖ξ‖
noncomputable def Nm (ξ : V n) : ℝ≥0∞ := ENNReal.ofReal (‖ξ‖⁻¹)

lemma meas_N1 : Measurable (N1 : V n → ℝ≥0∞) := by unfold N1; fun_prop
lemma meas_Nm : Measurable (Nm : V n → ℝ≥0∞) := by unfold Nm; fun_prop

lemma lint_exp_Ioi {b s : ℝ} (hb : 0 < b) :
    ∫⁻ t in Ioi s, ENNReal.ofReal (Real.exp (-(b * (t - s)))) = ENNReal.ofReal (1 / b) := by
  have e : ∀ t, Real.exp (-(b * (t - s))) = Real.exp (b * s) * Real.exp (-b * t) := by
    intro t; rw [← Real.exp_add]; congr 1; ring
  simp_rw [e]
  have hi : IntegrableOn (fun t => Real.exp (b * s) * Real.exp (-b * t)) (Ioi s) :=
    (integrableOn_exp_mul_Ioi (by linarith) s).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun t => by positivity)]
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith)]
  congr 1
  rw [neg_div_neg_eq, ← mul_div_assoc, ← Real.exp_add]; congr 1
  rw [← Real.exp_zero]; congr 1; ring

lemma swap_tri {G : ℝ → ℝ → ℝ≥0∞} (hG : Measurable (Function.uncurry G)) :
    ∫⁻ t in Ioi 0, ∫⁻ s in Ioo 0 t, G t s = ∫⁻ s in Ioi (0:ℝ), ∫⁻ t in Ioi s, G t s := by
  have hset : MeasurableSet {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_snd measurable_fst)
  calc _ = ∫⁻ t, ∫⁻ s, ({q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1}.indicator (Function.uncurry G)) (t, s) := by
        rw [← lintegral_indicator measurableSet_Ioi]
        apply lintegral_congr; intro t
        by_cases ht : t ∈ Ioi (0:ℝ)
        · rw [indicator_of_mem ht, ← lintegral_indicator measurableSet_Ioo]; rfl
        · rw [indicator_of_notMem ht]
          symm
          refine (lintegral_congr fun s => ?_).trans lintegral_zero
          apply indicator_of_notMem
          rintro ⟨h1, h2⟩; exact ht (h1.trans h2)
    _ = ∫⁻ s, ∫⁻ t, ({q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1}.indicator (Function.uncurry G)) (t, s) :=
        lintegral_lintegral_swap (hG.indicator hset).aemeasurable
    _ = _ := by
        symm
        rw [← lintegral_indicator measurableSet_Ioi]
        apply lintegral_congr; intro s
        by_cases hs : s ∈ Ioi (0:ℝ)
        · rw [indicator_of_mem hs, ← lintegral_indicator measurableSet_Ioi]
          apply lintegral_congr; intro t
          have hs' : 0 < s := hs
          simp [indicator, hs', Function.uncurry]
        · rw [indicator_of_notMem hs]
          symm
          refine (lintegral_congr fun t => ?_).trans lintegral_zero
          apply indicator_of_notMem
          rintro ⟨h1, h2⟩; exact hs h1

/-- interpolation `(∫ f)² ≤ (∫ |ξ|⁻¹ f)(∫ |ξ| f)` -/
lemma interp [NeZero n] {f : V n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ξ, f ξ) * ∫⁻ ξ, f ξ ≤ (∫⁻ ξ, Nm ξ * f ξ) * ∫⁻ ξ, N1 ξ * f ξ := by
  have h1 := meas_N1 (n := n); have h2 := meas_Nm (n := n)
  have prod : ∀ (g h : V n → ℝ≥0∞), Measurable g → Measurable h →
      (∫⁻ ξ, g ξ) * ∫⁻ ξ, h ξ = ∫⁻ η, ∫⁻ ζ, g η * h ζ := by
    intro g h hg hh
    simp_rw [lintegral_const_mul _ hh]
    rw [lintegral_mul_const _ hg]
  have key : ∀ᵐ η : V n, ∀ᵐ ζ : V n, 2 * (f η * f ζ) ≤
      (Nm η * f η) * (N1 ζ * f ζ) + (N1 η * f η) * (Nm ζ * f ζ) := by
    have h0 : ∀ᵐ η : V n, η ≠ 0 := by simp [ae_iff]
    filter_upwards [h0] with η hη
    filter_upwards [h0] with ζ hζ
    have hp : 0 < ‖η‖ := norm_pos_iff.2 hη
    have hq : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
    have : (2 : ℝ≥0∞) ≤ Nm η * N1 ζ + N1 η * Nm ζ := by
      unfold Nm N1
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine le_trans (le_of_eq (ENNReal.ofReal_ofNat 2).symm) (ENNReal.ofReal_le_ofReal ?_)
      have : ‖η‖⁻¹ * ‖ζ‖ + ‖η‖ * ‖ζ‖⁻¹ - 2 = (‖η‖ - ‖ζ‖) ^ 2 / (‖η‖ * ‖ζ‖) := by field_simp; ring
      have h3 : 0 ≤ (‖η‖ - ‖ζ‖) ^ 2 / (‖η‖ * ‖ζ‖) := by positivity
      linarith
    calc 2 * (f η * f ζ) ≤ (Nm η * N1 ζ + N1 η * Nm ζ) * (f η * f ζ) := mul_le_mul_left this _
      _ = _ := by ring
  have h2' : 2 * ((∫⁻ ξ, f ξ) * ∫⁻ ξ, f ξ) ≤ 2 * ((∫⁻ ξ, Nm ξ * f ξ) * ∫⁻ ξ, N1 ξ * f ξ) := by
    calc _ = ∫⁻ η, ∫⁻ ζ, 2 * (f η * f ζ) := by
          rw [prod f f hf hf, ← lintegral_const_mul' _ _ (by norm_num)]
          apply lintegral_congr; intro η; exact (lintegral_const_mul' _ _ (by norm_num)).symm
      _ ≤ ∫⁻ η, ∫⁻ ζ, ((Nm η * f η) * (N1 ζ * f ζ) + (N1 η * f η) * (Nm ζ * f ζ)) := by
          apply lintegral_mono_ae
          filter_upwards [key] with η hη
          exact lintegral_mono_ae hη
      _ = (∫⁻ ξ, Nm ξ * f ξ) * (∫⁻ ξ, N1 ξ * f ξ) + (∫⁻ ξ, N1 ξ * f ξ) * (∫⁻ ξ, Nm ξ * f ξ) := by
          rw [prod (fun ξ => Nm ξ * f ξ) (fun ξ => N1 ξ * f ξ) (h2.mul hf) (h1.mul hf),
            prod (fun ξ => N1 ξ * f ξ) (fun ξ => Nm ξ * f ξ) (h1.mul hf) (h2.mul hf),
            ← lintegral_add_left]
          · apply lintegral_congr; intro η
            exact lintegral_add_left (by fun_prop) _
          · apply Measurable.lintegral_prod_right' (f := fun p : V n × V n => (Nm p.1 * f p.1) * (N1 p.2 * f p.2))
            fun_prop
      _ = _ := by ring
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h2'

lemma N1_lconv (f : V n → ℝ≥0∞) (ξ : V n) :
    N1 ξ * lconv f f ξ ≤ ∫⁻ η, ((N1 η * f η) * f (ξ - η) + f η * (N1 (ξ - η) * f (ξ - η))) := by
  unfold lconv
  rw [← lintegral_const_mul' _ _ (by unfold N1; exact ENNReal.ofReal_ne_top)]
  apply lintegral_mono; intro η
  have : N1 ξ ≤ N1 η + N1 (ξ - η) := by
    unfold N1; rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    simpa using norm_add_le η (ξ - η)
  calc N1 ξ * (f η * f (ξ - η)) ≤ (N1 η + N1 (ξ - η)) * (f η * f (ξ - η)) := mul_le_mul_left this _
    _ = _ := by ring

lemma N1_lconv_mass {f : V n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ξ, N1 ξ * lconv f f ξ ≤ 2 * (∫⁻ ξ, N1 ξ * f ξ) * ∫⁻ ξ, f ξ := by
  have h1 := meas_N1 (n := n)
  have hN : Measurable fun ξ => N1 ξ * f ξ := h1.mul hf
  calc _ ≤ ∫⁻ ξ, (lconv (fun ξ => N1 ξ * f ξ) f ξ + lconv f (fun ξ => N1 ξ * f ξ) ξ) := by
        apply lintegral_mono; intro ξ
        refine (N1_lconv f ξ).trans (le_of_eq ?_)
        rw [lintegral_add_left]; · rfl
        exact hN.mul (hf.comp (measurable_const.sub measurable_id))
    _ = _ := by
        rw [lintegral_add_left, lintegral_lconv hN hf, lintegral_lconv hf hN]
        · ring
        · have := measurable_lconv_param (n := n) (f := fun _ ξ => N1 ξ * f ξ) (g := fun _ => f)
            (hN.comp measurable_snd) (hf.comp measurable_snd)
          exact this.comp (measurable_prodMk_left (x := (0:ℝ)))

lemma N1_lconv_sup {f : V n → ℝ≥0∞} (hf : Measurable f) {S : ℝ≥0∞} (hS : ∀ ξ, f ξ ≤ S) (ξ : V n) :
    N1 ξ * lconv f f ξ ≤ 2 * (∫⁻ ξ, N1 ξ * f ξ) * S := by
  have h1 := meas_N1 (n := n)
  have hN : Measurable fun ξ => N1 ξ * f ξ := h1.mul hf
  have hN' : Measurable fun η => N1 (ξ - η) * f (ξ - η) := hN.comp (measurable_const.sub measurable_id)
  calc _ ≤ ∫⁻ η, ((N1 η * f η) * S + S * (N1 (ξ - η) * f (ξ - η))) := by
        refine (N1_lconv f ξ).trans (lintegral_mono fun η => ?_)
        exact add_le_add (mul_le_mul_right (hS _) _) (mul_le_mul_left (hS _) _)
    _ = _ := by
        rw [lintegral_add_left (hN.mul_const _), lintegral_mul_const _ hN, lintegral_const_mul _ hN',
          lintegral_sub_left_eq_self (fun ξ => N1 ξ * f ξ) ξ]
        ring

end NSF
end

section
open MeasureTheory Set Filter Topology ENNReal
namespace NSF
variable {n : ℕ}

lemma ofReal_c {c x y : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) :
    ENNReal.ofReal (c * x * y) = ENNReal.ofReal c * (ENNReal.ofReal x * ENNReal.ofReal y) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hc, mul_assoc]

lemma ofker_le_one {κ τ : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (ξ : V n) : ENNReal.ofReal (ker κ τ ξ) ≤ 1 := by
  rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (ker_le_one hκ hτ ξ)

lemma Nm_N1 (ξ : V n) : Nm ξ * N1 ξ ≤ 1 := by
  unfold Nm N1; rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by by_cases h : ‖ξ‖ = 0 <;> simp [h])

/-- pointwise bound dropping the kernel -/
lemma maj_succ_le {κ c : ℝ} (hκ : 0 ≤ κ) (hc : 0 ≤ c) (a : V n → ℝ≥0∞) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (ξ : V n) :
    maj κ c a (k+1) t ξ ≤ a ξ + ENNReal.ofReal c * ∫⁻ s in Ioo 0 t, N1 ξ * lconv (maj κ c a k s) (maj κ c a k s) ξ := by
  show _ + _ ≤ _
  apply add_le_add
  · calc _ ≤ 1 * a ξ := mul_le_mul_left (ofker_le_one hκ ht ξ) _
      _ = _ := one_mul _
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_mono' measurableSet_Ioo
    intro s hs
    rw [ofReal_c hc (norm_nonneg _), mul_assoc]
    apply mul_le_mul_right
    calc _ = ENNReal.ofReal (ker κ (t-s) ξ) * (ENNReal.ofReal ‖ξ‖ * lconv (maj κ c a k s) (maj κ c a k s) ξ) := by ring
      _ ≤ 1 * (ENNReal.ofReal ‖ξ‖ * lconv (maj κ c a k s) (maj κ c a k s) ξ) :=
        mul_le_mul_left (ofker_le_one hκ (by linarith [hs.2]) ξ) _
      _ = _ := one_mul _

lemma meas_conv_maj (κ c : ℝ) {a : V n → ℝ≥0∞} (ha : Measurable a) (k : ℕ) :
    Measurable (fun p : ℝ × V n => lconv (maj κ c a k p.1) (maj κ c a k p.1) p.2) :=
  measurable_lconv_param (measurable_maj κ c ha k) (measurable_maj κ c ha k)

/-- mass with a weight `w` of the next iterate -/
lemma maj_succ_weight {κ c : ℝ} (hκ : 0 ≤ κ) (hc : 0 ≤ c) {a : V n → ℝ≥0∞} (ha : Measurable a) (k : ℕ)
    {t : ℝ} (ht : 0 ≤ t) {w : V n → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ ξ, w ξ * maj κ c a (k+1) t ξ ≤ (∫⁻ ξ, w ξ * a ξ) + ENNReal.ofReal c * ∫⁻ s in Ioo 0 t,
      ∫⁻ ξ, w ξ * (N1 ξ * lconv (maj κ c a k s) (maj κ c a k s) ξ) := by
  have hC := meas_conv_maj κ c ha k
  have hN := meas_N1 (n := n)
  have hG : Measurable (fun p : V n × ℝ => w p.1 * (N1 p.1 * lconv (maj κ c a k p.2) (maj κ c a k p.2) p.1)) :=
    (hw.comp measurable_fst).mul ((hN.comp measurable_fst).mul (hC.comp measurable_swap))
  calc _ ≤ ∫⁻ ξ, (w ξ * a ξ + ENNReal.ofReal c * ∫⁻ s in Ioo 0 t,
        w ξ * (N1 ξ * lconv (maj κ c a k s) (maj κ c a k s) ξ)) := by
        apply lintegral_mono; intro ξ
        refine (mul_le_mul_right (maj_succ_le hκ hc a k ht ξ) _).trans (le_of_eq ?_)
        have hs : Measurable fun s => N1 ξ * lconv (maj κ c a k s) (maj κ c a k s) ξ :=
          (hC.comp (measurable_prodMk_right (y := ξ))).const_mul _
        have e : ∫⁻ s in Ioo 0 t, w ξ * (N1 ξ * lconv (maj κ c a k s) (maj κ c a k s) ξ) =
            w ξ * ∫⁻ s in Ioo 0 t, N1 ξ * lconv (maj κ c a k s) (maj κ c a k s) ξ :=
          lintegral_const_mul _ hs
        show _ = w ξ * a ξ + ENNReal.ofReal c * ∫⁻ s in Ioo 0 t, w ξ * (N1 ξ * lconv (maj κ c a k s) (maj κ c a k s) ξ)
        rw [e, mul_add]; ring
    _ = _ := by
        have hwa : Measurable fun ξ => w ξ * a ξ := hw.mul ha
        rw [lintegral_add_left hwa, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_lintegral_swap hG.aemeasurable]

/-- space-time dissipation norm of the next iterate -/
lemma maj_succ_diss {κ c : ℝ} (hκ : 0 < κ) (hc : 0 ≤ c) {a : V n → ℝ≥0∞} (ha : Measurable a) (k : ℕ) :
    ∫⁻ t in Ioi (0:ℝ), ∫⁻ ξ, N1 ξ * maj κ c a (k+1) t ξ ≤ ENNReal.ofReal (1/κ) *
      ((∫⁻ ξ, Nm ξ * a ξ) + ENNReal.ofReal c * ∫⁻ s in Ioi (0:ℝ),
        ∫⁻ ξ, lconv (maj κ c a k s) (maj κ c a k s) ξ) := by
  have hC := meas_conv_maj κ c ha k
  have hN := meas_N1 (n := n)
  have hM := measurable_maj κ c ha (k+1)
  have kerint : ∀ (s : ℝ) (ξ : V n), N1 ξ * ∫⁻ t in Ioi s, ENNReal.ofReal (ker κ (t - s) ξ) ≤
      ENNReal.ofReal (1/κ) * Nm ξ := by
    intro s ξ
    by_cases hξ : ξ = 0
    · simp [hξ, N1]
    have hp : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    have : ∀ t, ker κ (t - s) ξ = Real.exp (-((κ * ‖ξ‖^2) * (t - s))) := by
      intro t; unfold ker; congr 1; ring
    simp_rw [this]
    rw [lint_exp_Ioi (by positivity)]
    unfold N1 Nm
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply le_of_eq; congr 1; field_simp
  have hker : Measurable fun q : ℝ × V n => ENNReal.ofReal (ker κ q.1 q.2) := by unfold ker; fun_prop
  rw [lintegral_lintegral_swap ((hN.comp measurable_snd).mul hM).aemeasurable]
  have h1 : ∀ ξ, ∫⁻ t in Ioi (0:ℝ), N1 ξ * maj κ c a (k+1) t ξ ≤
      ENNReal.ofReal (1/κ) * (Nm ξ * a ξ) + ENNReal.ofReal (1/κ) * (ENNReal.ofReal c *
        ∫⁻ s in Ioi (0:ℝ), lconv (maj κ c a k s) (maj κ c a k s) ξ) := by
    intro ξ
    have hCξ : Measurable fun s => lconv (maj κ c a k s) (maj κ c a k s) ξ :=
      hC.comp (measurable_prodMk_right (y := ξ))
    have hkξ : Measurable fun s => ENNReal.ofReal (ker κ s ξ) := hker.comp (measurable_prodMk_right (y := ξ))
    have hG : Measurable (Function.uncurry fun t s : ℝ => ENNReal.ofReal (c * ‖ξ‖ * ker κ (t - s) ξ) *
        lconv (maj κ c a k s) (maj κ c a k s) ξ) := by
      apply Measurable.mul
      · unfold ker; fun_prop
      · exact hCξ.comp measurable_snd
    rw [lintegral_const_mul' _ _ (by unfold N1; exact ENNReal.ofReal_ne_top)]
    show N1 ξ * ∫⁻ t in Ioi (0:ℝ), (ENNReal.ofReal (ker κ t ξ) * a ξ + ∫⁻ s in Ioo 0 t,
      ENNReal.ofReal (c * ‖ξ‖ * ker κ (t - s) ξ) * lconv (maj κ c a k s) (maj κ c a k s) ξ) ≤ _
    rw [lintegral_add_left (hkξ.mul_const _), lintegral_mul_const _ hkξ, swap_tri hG, mul_add]
    apply add_le_add
    · have := kerint 0 ξ
      simp only [sub_zero] at this
      calc _ = (N1 ξ * ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (ker κ t ξ)) * a ξ := by ring
        _ ≤ _ := mul_le_mul_left this _
        _ = _ := by ring
    · have hin : ∀ s, ∫⁻ t in Ioi s, ENNReal.ofReal (c * ‖ξ‖ * ker κ (t - s) ξ) *
          lconv (maj κ c a k s) (maj κ c a k s) ξ = ENNReal.ofReal c * (N1 ξ *
          ∫⁻ t in Ioi s, ENNReal.ofReal (ker κ (t - s) ξ)) * lconv (maj κ c a k s) (maj κ c a k s) ξ := by
        intro s
        have hks : Measurable fun t => ENNReal.ofReal (ker κ (t - s) ξ) :=
          hkξ.comp (measurable_id.sub_const s)
        rw [lintegral_mul_const _ (by unfold ker; fun_prop)]
        congr 1
        rw [← lintegral_const_mul _ hks, ← lintegral_const_mul _ (hks.const_mul _)]
        congr 1; ext t; exact ofReal_c hc (norm_nonneg _)
      simp_rw [hin]
      calc _ ≤ N1 ξ * ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal c * (ENNReal.ofReal (1/κ) * Nm ξ) *
            lconv (maj κ c a k s) (maj κ c a k s) ξ := by
            apply mul_le_mul_right; apply lintegral_mono; intro s
            exact mul_le_mul_left (mul_le_mul_right (kerint s ξ) _) _
        _ = (Nm ξ * N1 ξ) * (ENNReal.ofReal (1/κ) * (ENNReal.ofReal c *
            ∫⁻ s in Ioi (0:ℝ), lconv (maj κ c a k s) (maj κ c a k s) ξ)) := by
            rw [lintegral_const_mul _ hCξ]; ring
        _ ≤ 1 * _ := mul_le_mul_left (Nm_N1 ξ) _
        _ = _ := one_mul _
  refine (lintegral_mono h1).trans (le_of_eq ?_)
  have hwa : Measurable fun ξ => Nm ξ * a ξ := meas_Nm.mul ha
  rw [lintegral_add_left (hwa.const_mul _), lintegral_const_mul _ hwa,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_lintegral_swap (f := fun ξ s => lconv (maj κ c a k s) (maj κ c a k s) ξ)
      (hC.comp measurable_swap).aemeasurable, mul_add]

/-- Global bounds for small critical norm. -/
lemma small_maj [NeZero n] {κ c α A M₀ : ℝ} (hκ : 0 < κ) (hc : 0 ≤ c) (hα : 0 ≤ α) (hA : 0 ≤ A) (hS : 0 ≤ M₀)
    (hsm : 8 * c * α ≤ κ) {a : V n → ℝ≥0∞} (ha : Measurable a)
    (h1 : ∫⁻ ξ, Nm ξ * a ξ ≤ ENNReal.ofReal α) (h2 : ∫⁻ ξ, a ξ ≤ ENNReal.ofReal A)
    (h3 : ∀ ξ, a ξ ≤ ENNReal.ofReal M₀) (k : ℕ) :
    (∀ t, 0 ≤ t → ∫⁻ ξ, maj κ c a k t ξ ≤ ENNReal.ofReal (2 * A)) ∧
    (∀ t, 0 ≤ t → ∀ ξ, maj κ c a k t ξ ≤ ENNReal.ofReal (2 * M₀)) := by
  have hN := meas_N1 (n := n); have hNm := meas_Nm (n := n)
  have hmk := measurable_maj' κ c ha
  have crit : ∀ k, (∀ t, 0 ≤ t → ∫⁻ ξ, Nm ξ * maj κ c a k t ξ ≤ ENNReal.ofReal (2 * α)) ∧
      ∫⁻ t in Ioi (0:ℝ), ∫⁻ ξ, N1 ξ * maj κ c a k t ξ ≤ ENNReal.ofReal (2 * α / κ) := by
    intro k
    induction k with
    | zero => constructor <;> simp [maj]
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hconv : ∀ s, 0 ≤ s → ∫⁻ ξ, lconv (maj κ c a k s) (maj κ c a k s) ξ ≤
          ENNReal.ofReal (2 * α) * ∫⁻ ξ, N1 ξ * maj κ c a k s ξ := by
        intro s hs
        rw [lintegral_lconv (hmk k s) (hmk k s)]
        exact (interp (hmk k s)).trans (mul_le_mul_left (ih1 s hs) _)
      have hnl : ENNReal.ofReal c * ∫⁻ s in Ioi (0:ℝ), ∫⁻ ξ, lconv (maj κ c a k s) (maj κ c a k s) ξ ≤
          ENNReal.ofReal α := by
        calc _ ≤ ENNReal.ofReal c * (ENNReal.ofReal (2 * α) * ENNReal.ofReal (2 * α / κ)) := by
              apply mul_le_mul_right
              refine le_trans ?_ (mul_le_mul_right ih2 _)
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              exact setLIntegral_mono' measurableSet_Ioi fun s hs => hconv s (le_of_lt hs)
          _ ≤ _ := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc]
              apply ENNReal.ofReal_le_ofReal
              rw [show c * (2 * α * (2 * α / κ)) = (4 * c * α) * α / κ by ring, div_le_iff₀ hκ]
              nlinarith [mul_nonneg hc hα]
      constructor
      · intro t ht
        refine (maj_succ_weight hκ.le hc ha k ht hNm).trans ?_
        rw [two_mul, ENNReal.ofReal_add hα hα]
        refine add_le_add h1 (le_trans ?_ hnl)
        apply mul_le_mul_right
        refine le_trans ?_ (lintegral_mono_set (show Ioo (0:ℝ) t ⊆ Ioi 0 from fun x hx => hx.1))
        apply lintegral_mono; intro s; apply lintegral_mono; intro ξ
        show Nm ξ * (N1 ξ * _) ≤ _
        rw [← mul_assoc]
        exact (mul_le_mul_left (Nm_N1 ξ) _).trans (le_of_eq (one_mul _))
      · refine (maj_succ_diss hκ hc ha k).trans ?_
        refine (mul_le_mul_right (add_le_add h1 hnl) _).trans ?_
        rw [← ENNReal.ofReal_add hα hα, ← ENNReal.ofReal_mul (by positivity)]
        apply le_of_eq; congr 1; ring
  -- the generic closing estimate
  have close : ∀ (k : ℕ) (t : ℝ) (M : ℝ), 0 ≤ M → ENNReal.ofReal c * ∫⁻ s in Ioo 0 t,
      (2 * (∫⁻ ξ, N1 ξ * maj κ c a k s ξ) * ENNReal.ofReal (2 * M)) ≤ ENNReal.ofReal M := by
    intro k t M hM
    calc _ = ENNReal.ofReal c * (2 * ENNReal.ofReal (2 * M) * ∫⁻ s in Ioo 0 t, ∫⁻ ξ, N1 ξ * maj κ c a k s ξ) := by
          rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)]
          congr 2; ext s; ring
      _ ≤ ENNReal.ofReal c * (ENNReal.ofReal 2 * ENNReal.ofReal (2 * M) * ENNReal.ofReal (2 * α / κ)) := by
          rw [ENNReal.ofReal_ofNat]
          apply mul_le_mul_right; apply mul_le_mul_right
          exact (lintegral_mono_set (show Ioo (0:ℝ) t ⊆ Ioi 0 from fun x hx => hx.1)).trans (crit k).2
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul hc]
          apply ENNReal.ofReal_le_ofReal
          rw [show c * (2 * (2 * M) * (2 * α / κ)) = (8 * c * α) * M / κ by ring, div_le_iff₀ hκ]
          nlinarith
  constructor
  · induction k with
    | zero => intro t _; simp [maj]
    | succ k ih =>
      intro t ht
      have := maj_succ_weight hκ.le hc ha k ht (w := fun _ => 1) measurable_const
      simp only [one_mul] at this
      refine this.trans ?_
      rw [two_mul, ENNReal.ofReal_add hA hA]
      refine add_le_add h2 (le_trans ?_ (close k t A hA))
      apply mul_le_mul_right
      apply setLIntegral_mono' measurableSet_Ioo
      intro s hs
      exact (N1_lconv_mass (hmk k s)).trans (mul_le_mul_right (ih s hs.1.le) _)
  · induction k with
    | zero => intro t _ ξ; simp [maj]
    | succ k ih =>
      intro t ht ξ
      refine (maj_succ_le hκ.le hc a k ht ξ).trans ?_
      rw [two_mul, ENNReal.ofReal_add hS hS]
      refine add_le_add (h3 ξ) (le_trans ?_ (close k t M₀ hS))
      apply mul_le_mul_right
      apply setLIntegral_mono' measurableSet_Ioo
      intro s hs
      exact N1_lconv_sup (hmk k s) (ih s hs.1.le) ξ

end NSF
end

section
open MeasureTheory Set Filter Topology ENNReal
namespace NSF
variable {n : ℕ}

noncomputable def cconv (f g : V n → ℂ) (ξ : V n) : ℂ := ∫ η, f η * g (ξ - η)
abbrev QT (n : ℕ) := Fin n → Fin n → Fin n → V n → ℂ
noncomputable def NL (q : QT n) (u v : Fin n → V n → ℂ) (i : Fin n) (ξ : V n) : ℂ :=
  ∑ j, ∑ k, q i j k ξ * cconv (u j) (v k) ξ

structure QB (q : QT n) (c : ℝ) : Prop where
  c0 : 0 ≤ c
  meas : ∀ i j k, Measurable (q i j k)
  bd : ∀ i ξ, ∑ j, ∑ k, ‖q i j k ξ‖ ≤ c * ‖ξ‖
  sym : ∀ i j k ξ, q i j k (-ξ) = starRingEnd ℂ (q i j k ξ)

noncomputable def pic (κ : ℝ) (q : QT n) (u0 : Fin n → V n → ℂ) : ℕ → ℝ → Fin n → V n → ℂ
  | 0 => fun _ _ _ => 0
  | k + 1 => fun t i ξ => (ker κ t ξ : ℂ) * u0 i ξ +
      ∫ s in Ioo 0 t, (ker κ (t - s) ξ : ℂ) * NL q (pic κ q u0 k s) (pic κ q u0 k s) i ξ

lemma measurable_cconv_param {f g : ℝ → V n → ℂ} (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry g)) :
    Measurable (fun p : ℝ × V n => cconv (f p.1) (g p.1) p.2) := by
  unfold cconv
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right'
    (f := fun q : (ℝ × V n) × V n => f q.1.1 q.2 * g q.1.1 (q.1.2 - q.2))
  apply Measurable.stronglyMeasurable
  apply Measurable.mul
  · exact hf.comp (by fun_prop : Measurable fun q : (ℝ × V n) × V n => (q.1.1, q.2))
  · exact hg.comp (by fun_prop : Measurable fun q : (ℝ × V n) × V n => (q.1.1, q.1.2 - q.2))

lemma measurable_NL_param {q : QT n} {c : ℝ} (hq : QB q c) {u v : ℝ → Fin n → V n → ℂ}
    (hu : ∀ i, Measurable (fun p : ℝ × V n => u p.1 i p.2))
    (hv : ∀ i, Measurable (fun p : ℝ × V n => v p.1 i p.2)) (i : Fin n) :
    Measurable (fun p : ℝ × V n => NL q (u p.1) (v p.1) i p.2) := by
  unfold NL
  refine Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun k _ => ?_
  exact ((hq.meas i j k).comp measurable_snd).mul
    (measurable_cconv_param (f := fun t => u t j) (g := fun t => v t k) (hu j) (hv k))

lemma measurable_cduh (κ : ℝ) {F : ℝ → V n → ℂ} (hF : Measurable (Function.uncurry F)) :
    Measurable (fun p : ℝ × V n => ∫ s in Ioo 0 p.1, (ker κ (p.1 - s) p.2 : ℂ) * F s p.2) := by
  have : (fun p : ℝ × V n => ∫ s in Ioo 0 p.1, (ker κ (p.1 - s) p.2 : ℂ) * F s p.2) =
      fun p => ∫ s, ({q : (ℝ × V n) × ℝ | 0 < q.2 ∧ q.2 < q.1.1}.indicator
        (fun q => (ker κ (q.1.1 - q.2) q.1.2 : ℂ) * F q.2 q.1.2)) (p, s) := by
    ext p
    rw [← integral_indicator measurableSet_Ioo]
    rfl
  rw [this]
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right'
  apply Measurable.stronglyMeasurable
  apply Measurable.indicator
  · apply Measurable.mul
    · unfold ker; fun_prop
    · exact hF.comp (by fun_prop : Measurable fun q : (ℝ × V n) × ℝ => (q.2, q.1.2))
  · exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst))

lemma measurable_pic (κ : ℝ) {q : QT n} {c : ℝ} (hq : QB q c) {u0 : Fin n → V n → ℂ}
    (h0 : ∀ i, Measurable (u0 i)) (k : ℕ) (i : Fin n) :
    Measurable (fun p : ℝ × V n => pic κ q u0 k p.1 i p.2) := by
  induction k generalizing i with
  | zero => exact measurable_const
  | succ k ih =>
    have h1 := measurable_cduh κ (F := fun s ξ => NL q (pic κ q u0 k s) (pic κ q u0 k s) i ξ)
      (measurable_NL_param hq ih ih i)
    have h2 : Measurable (fun p : ℝ × V n => (ker κ p.1 p.2 : ℂ) * u0 i p.2) := by
      apply Measurable.mul
      · unfold ker; fun_prop
      · exact (h0 i).comp measurable_snd
    exact h2.add h1

lemma slice {u : ℝ → Fin n → V n → ℂ} {i : Fin n}
    (hu : Measurable (fun p : ℝ × V n => u p.1 i p.2)) (t : ℝ) : Measurable (u t i) :=
  hu.comp (by fun_prop : Measurable fun ξ : V n => (t, ξ))

lemma enorm_cconv_le {f g : V n → ℂ} {F G : V n → ℝ≥0∞} (hf : ∀ ξ, ‖f ξ‖ₑ ≤ F ξ) (hg : ∀ ξ, ‖g ξ‖ₑ ≤ G ξ)
    (ξ : V n) : ‖cconv f g ξ‖ₑ ≤ lconv F G ξ := by
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun η => ?_)
  rw [enorm_mul]; exact mul_le_mul' (hf _) (hg _)

lemma sum_enorm_le {q : QT n} {c : ℝ} (hq : QB q c) (i : Fin n) (ξ : V n) {z : Fin n → Fin n → ℂ}
    {Z : ℝ≥0∞} (hz : ∀ j k, ‖z j k‖ₑ ≤ Z) :
    ‖∑ j, ∑ k, q i j k ξ * z j k‖ₑ ≤ ENNReal.ofReal (c * ‖ξ‖) * Z := by
  calc _ ≤ ∑ j, ∑ k, ‖q i j k ξ‖ₑ * Z := by
        refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [enorm_mul]; exact mul_le_mul_right (hz j k) _
    _ = (∑ j, ∑ k, ‖q i j k ξ‖ₑ) * Z := by simp_rw [Finset.sum_mul]
    _ ≤ _ := by
        apply mul_le_mul_left
        refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (hq.bd i ξ))
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ => Finset.sum_nonneg fun k _ => norm_nonneg _]
        congr 1; ext j
        rw [ENNReal.ofReal_sum_of_nonneg fun k _ => norm_nonneg _]
        congr 1; ext k; rw [ofReal_norm_eq_enorm]

lemma enorm_ker (κ τ : ℝ) (ξ : V n) : ‖(ker κ τ ξ : ℂ)‖ₑ = ENNReal.ofReal (ker κ τ ξ) := by
  rw [← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_of_nonneg (ker_pos _ _ _).le]

lemma ofc {c : ℝ} (hc : 0 ≤ c) (κ τ : ℝ) (ξ : V n) : ENNReal.ofReal (c * ‖ξ‖ * ker κ τ ξ) =
    ENNReal.ofReal (ker κ τ ξ) * ENNReal.ofReal (c * ‖ξ‖) := by
  rw [mul_comm, ENNReal.ofReal_mul (ker_pos _ _ _).le]

lemma pic_le_maj (κ : ℝ) {q : QT n} {c : ℝ} (hq : QB q c) {u0 : Fin n → V n → ℂ} {a : V n → ℝ≥0∞}
    (ha : ∀ i ξ, ‖u0 i ξ‖ₑ ≤ a ξ) (k : ℕ) (t : ℝ) (i : Fin n) (ξ : V n) :
    ‖pic κ q u0 k t i ξ‖ₑ ≤ maj κ c a k t ξ := by
  induction k generalizing t i ξ with
  | zero => simp [pic]
  | succ k ih =>
    refine (enorm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [enorm_mul, enorm_ker]; exact mul_le_mul_right (ha i ξ) _
    · refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun s => ?_)
      rw [enorm_mul, enorm_ker, ofc hq.c0, mul_assoc]
      apply mul_le_mul_right
      exact sum_enorm_le hq i ξ fun j k' => enorm_cconv_le (ih s j) (ih s k') ξ

/-- difference estimate for the convolution -/
lemma cconv_diff {f g f' g' : V n → ℂ} (hf : Measurable f) (hg : Measurable g) (hf' : Measurable f')
    (hg' : Measurable g') {m m' : V n → ℝ≥0∞} (hm : Measurable m)
    (h1 : ∀ ξ, ‖f ξ‖ₑ ≤ m ξ) (h2 : ∀ ξ, ‖g ξ‖ₑ ≤ m ξ) (h1' : ∀ ξ, ‖f' ξ‖ₑ ≤ m' ξ) (h2' : ∀ ξ, ‖g' ξ‖ₑ ≤ m' ξ)
    (d1 : ∀ ξ, ‖f' ξ - f ξ‖ₑ + m ξ ≤ m' ξ) (d2 : ∀ ξ, ‖g' ξ - g ξ‖ₑ + m ξ ≤ m' ξ) (ξ : V n)
    (hfin : lconv m' m' ξ ≠ ∞) :
    ‖cconv f' g' ξ - cconv f g ξ‖ₑ + lconv m m ξ ≤ lconv m' m' ξ := by
  have hmm : ∀ ξ, m ξ ≤ m' ξ := fun ξ => le_trans le_add_self (d1 ξ)
  have cs : Measurable fun η : V n => ξ - η := measurable_const.sub measurable_id
  have i1 : Integrable fun η => f' η * g' (ξ - η) := by
    refine ⟨(hf'.mul (hg'.comp cs)).aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun η => ?_) (lt_top_iff_ne_top.2 hfin)
    rw [enorm_mul]; exact mul_le_mul' (h1' _) (h2' _)
  have i2 : Integrable fun η => f η * g (ξ - η) := by
    refine ⟨(hf.mul (hg.comp cs)).aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun η => ?_) (lt_top_iff_ne_top.2 hfin)
    rw [enorm_mul]; exact mul_le_mul' ((h1 _).trans (hmm _)) ((h2 _).trans (hmm _))
  have hmm2 : Measurable fun η => m η * m (ξ - η) := hm.mul (hm.comp cs)
  unfold cconv lconv
  rw [← integral_sub i1 i2]
  refine (add_le_add_left (enorm_integral_le_lintegral_enorm _) _).trans ?_
  rw [← lintegral_add_right _ hmm2]
  apply lintegral_mono; intro η
  show ‖f' η * g' (ξ - η) - f η * g (ξ - η)‖ₑ + m η * m (ξ - η) ≤ m' η * m' (ξ - η)
  have e : f' η * g' (ξ - η) - f η * g (ξ - η) =
    (f' η - f η) * g' (ξ - η) + f η * (g' (ξ - η) - g (ξ - η)) := by ring
  rw [e]
  calc _ ≤ (‖f' η - f η‖ₑ * m' (ξ - η) + m η * ‖g' (ξ - η) - g (ξ - η)‖ₑ) + m η * m (ξ - η) := by
        apply add_le_add_left
        refine (enorm_add_le _ _).trans ?_
        rw [enorm_mul, enorm_mul]
        exact add_le_add (mul_le_mul_right (h2' _) _) (mul_le_mul_left (h1 _) _)
    _ = ‖f' η - f η‖ₑ * m' (ξ - η) + m η * (‖g' (ξ - η) - g (ξ - η)‖ₑ + m (ξ - η)) := by ring
    _ ≤ ‖f' η - f η‖ₑ * m' (ξ - η) + m η * m' (ξ - η) := by gcongr; exact d2 _
    _ = (‖f' η - f η‖ₑ + m η) * m' (ξ - η) := by ring
    _ ≤ _ := mul_le_mul_left (d1 _) _

lemma NL_diff {q : QT n} {c : ℝ} (hq : QB q c) {u v : Fin n → V n → ℂ} (hu : ∀ i, Measurable (u i))
    (hv : ∀ i, Measurable (v i)) {m m' : V n → ℝ≥0∞} (hm : Measurable m)
    (h1 : ∀ i ξ, ‖u i ξ‖ₑ ≤ m ξ) (h1' : ∀ i ξ, ‖v i ξ‖ₑ ≤ m' ξ)
    (d1 : ∀ i ξ, ‖v i ξ - u i ξ‖ₑ + m ξ ≤ m' ξ) (i : Fin n) (ξ : V n)
    (hfin : lconv m' m' ξ ≠ ∞) :
    ‖NL q v v i ξ - NL q u u i ξ‖ₑ + ENNReal.ofReal (c * ‖ξ‖) * lconv m m ξ ≤
      ENNReal.ofReal (c * ‖ξ‖) * lconv m' m' ξ := by
  have hd := fun j k => cconv_diff (hu j) (hu k) (hv j) (hv k) hm (h1 j) (h1 k) (h1' j) (h1' k)
    (d1 j) (d1 k) ξ hfin
  have hmm : lconv m m ξ ≤ lconv m' m' ξ := le_trans le_add_self (hd i i)
  have hf2 : lconv m m ξ ≠ ∞ := ne_top_of_le_ne_top hfin hmm
  have e : NL q v v i ξ - NL q u u i ξ =
      ∑ j, ∑ k, q i j k ξ * (cconv (v j) (v k) ξ - cconv (u j) (u k) ξ) := by
    unfold NL; simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [e]
  have := sum_enorm_le hq i ξ (z := fun j k => cconv (v j) (v k) ξ - cconv (u j) (u k) ξ)
    (Z := lconv m' m' ξ - lconv m m ξ) fun j k => ENNReal.le_sub_of_add_le_right hf2 (hd j k)
  refine (add_le_add_left this _).trans (le_of_eq ?_)
  rw [← mul_add, tsub_add_cancel_of_le hmm]

end NSF
end

section
open MeasureTheory Set Filter Topology ENNReal
namespace NSF
variable {n : ℕ}

lemma MajB.fin {κ c : ℝ} {a : V n → ℝ≥0∞} {S : Set ℝ} (h : MajB κ c a S) (k : ℕ) {t : ℝ} (ht : t ∈ S)
    (ξ : V n) : maj κ c a k t ξ ≠ ∞ := by
  obtain ⟨B, L, _, _, hb⟩ := h 0
  have := hb k t ht ξ
  simp only [W, pow_zero, ENNReal.ofReal_one, one_mul] at this
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top this

lemma MajB.mass {κ c : ℝ} {a : V n → ℝ≥0∞} {S : Set ℝ} (h : MajB κ c a S) (k : ℕ) {t : ℝ} (ht : t ∈ S) :
    ∫⁻ ξ, maj κ c a k t ξ ≠ ∞ := by
  obtain ⟨B, L, hB, _, hb⟩ := h (n + 1)
  obtain ⟨I, _, hI⟩ := I0_fin (n := n)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (mass_of_W (by positivity) hI (hb k t ht))

lemma MajB.conv_fin {κ c : ℝ} {a : V n → ℝ≥0∞} (ham : Measurable a) {S : Set ℝ} (h : MajB κ c a S) (k : ℕ)
    {t : ℝ} (ht : t ∈ S)
    (ξ : V n) : lconv (maj κ c a k t) (maj κ c a k t) ξ ≠ ∞ := by
  obtain ⟨B, L, _, _, hb⟩ := h 0
  have h0 : ∀ ξ, maj κ c a k t ξ ≤ ENNReal.ofReal (B * Real.exp (L * t)) := by
    intro ξ
    have := hb k t ht ξ
    simpa only [W, pow_zero, ENNReal.ofReal_one, one_mul] using this
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (h.mass k ht) (ENNReal.ofReal_ne_top (r := B * Real.exp (L * t)))) ?_
  unfold lconv
  rw [← lintegral_mul_const _ (measurable_maj' κ c ham k t)]
  exact lintegral_mono fun η => mul_le_mul_right (h0 _) _

variable {κ c : ℝ} {q : QT n} {u0 : Fin n → V n → ℂ} {a : V n → ℝ≥0∞} {S : Set ℝ}

lemma meas_ker_t (κ t : ℝ) (ξ : V n) : Measurable fun s : ℝ => (ker κ (t - s) ξ : ℂ) := by
  unfold ker; fun_prop

lemma meas_NL_slice (hq : QB q c) {u : ℝ → Fin n → V n → ℂ}
    (hu : ∀ i, Measurable (fun p : ℝ × V n => u p.1 i p.2)) (i : Fin n) (ξ : V n) :
    Measurable fun s : ℝ => NL q (u s) (u s) i ξ := by
  have hm0 := measurable_NL_param (u := u) (v := u) hq hu hu i
  have hp : Measurable (fun s : ℝ => (s, ξ)) := measurable_prodMk_right
  have h := hm0.comp hp
  simpa only [Function.comp_def] using h

lemma meas_NL_pic (hq : QB q c) (h0 : ∀ i, Measurable (u0 i)) (k : ℕ) (i : Fin n) (ξ : V n) :
    Measurable fun s : ℝ => NL q (pic κ q u0 k s) (pic κ q u0 k s) i ξ :=
  meas_NL_slice hq (measurable_pic κ hq h0 k) i ξ

lemma lint_duh (hq : QB q c) (ha : ∀ i ξ, ‖u0 i ξ‖ₑ ≤ a ξ)
    (k : ℕ) (t : ℝ) (i : Fin n) (ξ : V n) :
    ∫⁻ s in Ioo 0 t, ‖(ker κ (t - s) ξ : ℂ) * NL q (pic κ q u0 k s) (pic κ q u0 k s) i ξ‖ₑ ≤
      maj κ c a (k+1) t ξ := by
  have hle : ∫⁻ s in Ioo 0 t, ENNReal.ofReal (c * ‖ξ‖ * ker κ (t - s) ξ) *
        lconv (maj κ c a k s) (maj κ c a k s) ξ ≤ maj κ c a (k+1) t ξ := by
    show _ ≤ _ + _
    exact le_add_self
  refine le_trans (lintegral_mono fun s => ?_) hle
  rw [enorm_mul, enorm_ker, ofc hq.c0, mul_assoc]
  apply mul_le_mul_right
  exact sum_enorm_le hq i ξ fun j k' => enorm_cconv_le (pic_le_maj κ hq ha k s j) (pic_le_maj κ hq ha k s k') ξ

lemma int_duh (hq : QB q c) (h0 : ∀ i, Measurable (u0 i)) (ha : ∀ i ξ, ‖u0 i ξ‖ₑ ≤ a ξ) (h : MajB κ c a S)
    (k : ℕ) {t : ℝ} (ht : t ∈ S) (i : Fin n) (ξ : V n) :
    IntegrableOn (fun s => (ker κ (t - s) ξ : ℂ) * NL q (pic κ q u0 k s) (pic κ q u0 k s) i ξ) (Ioo 0 t) := by
  have h1 := (meas_ker_t κ t ξ).mul (meas_NL_pic (κ := κ) hq h0 k i ξ)
  have h2 := lt_of_le_of_lt (lint_duh (κ := κ) hq ha k t i ξ) (lt_top_iff_ne_top.2 (h.fin (k+1) ht ξ))
  exact ⟨h1.aestronglyMeasurable, h2⟩

lemma pic_diff (hq : QB q c) (hS : TD S) (ham : Measurable a) (h0 : ∀ i, Measurable (u0 i))
    (ha : ∀ i ξ, ‖u0 i ξ‖ₑ ≤ a ξ) (h : MajB κ c a S) (k : ℕ) {t : ℝ} (ht : t ∈ S) (i : Fin n) (ξ : V n) :
    ‖pic κ q u0 (k+1) t i ξ - pic κ q u0 k t i ξ‖ₑ + maj κ c a k t ξ ≤ maj κ c a (k+1) t ξ := by
  induction k generalizing t i ξ with
  | zero =>
    have := pic_le_maj κ hq ha 1 t i ξ
    simpa [pic, maj] using this
  | succ k ih =>
    have hsub : ∀ s ∈ Ioo 0 t, s ∈ S := fun s hs => (hS t ht).2 ⟨hs.1.le, hs.2.le⟩
    have e : pic κ q u0 (k+1+1) t i ξ - pic κ q u0 (k+1) t i ξ = ∫ s in Ioo 0 t, (ker κ (t - s) ξ : ℂ) *
        (NL q (pic κ q u0 (k+1) s) (pic κ q u0 (k+1) s) i ξ - NL q (pic κ q u0 k s) (pic κ q u0 k s) i ξ) := by
      show (_ + _) - (_ + _) = _
      rw [add_sub_add_left_eq_sub, ← integral_sub (int_duh hq h0 ha h (k+1) ht i ξ) (int_duh hq h0 ha h k ht i ξ)]
      congr 1; ext s; ring
    rw [e]
    have hC : Measurable fun s => ENNReal.ofReal (c * ‖ξ‖ * ker κ (t - s) ξ) *
        lconv (maj κ c a k s) (maj κ c a k s) ξ :=
      Measurable.mul (by unfold ker; fun_prop) ((meas_conv_maj κ c ham k).comp (measurable_prodMk_right (y := ξ)))
    show _ + (_ + _) ≤ _ + _
    rw [add_left_comm]
    apply add_le_add_right
    refine (add_le_add_left (enorm_integral_le_lintegral_enorm _) _).trans ?_
    rw [← lintegral_add_right _ hC]
    apply setLIntegral_mono' measurableSet_Ioo
    intro s hs
    rw [enorm_mul, enorm_ker, ofc hq.c0, mul_assoc, mul_assoc, ← mul_add]
    apply mul_le_mul_right
    exact NL_diff hq (fun i => slice (measurable_pic κ hq h0 k i) s) (fun i => slice (measurable_pic κ hq h0 (k+1) i) s)
      (measurable_maj' κ c ham k s) (fun i ξ => pic_le_maj κ hq ha k s i ξ) (fun i ξ => pic_le_maj κ hq ha (k+1) s i ξ)
      (fun i ξ => ih (hsub s hs) i ξ) i ξ (h.conv_fin ham (k+1) (hsub s hs) ξ)

lemma pic_tendsto (hq : QB q c) (hS : TD S) (ham : Measurable a) (h0 : ∀ i, Measurable (u0 i))
    (ha : ∀ i ξ, ‖u0 i ξ‖ₑ ≤ a ξ) (h : MajB κ c a S) {t : ℝ} (ht : t ∈ S) (i : Fin n) (ξ : V n) :
    ∃ z, Tendsto (fun k => pic κ q u0 k t i ξ) atTop (𝓝 z) := by
  obtain ⟨B, L, _, _, hb⟩ := h 0
  have hB : ∀ k, maj κ c a k t ξ ≤ ENNReal.ofReal (B * Real.exp (L * t)) := by
    intro k
    have := hb k t ht ξ
    simpa only [W, pow_zero, ENNReal.ofReal_one, one_mul] using this
  have hsum : ∀ N, ∑ k ∈ Finset.range N, ‖pic κ q u0 (k+1) t i ξ - pic κ q u0 k t i ξ‖ₑ ≤ maj κ c a N t ξ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, add_comm]
      exact (add_le_add_right ih _).trans (pic_diff hq hS ham h0 ha h N ht i ξ)
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_edist_le_of_tsum_ne_top (fun k => ‖pic κ q u0 (k+1) t i ξ - pic κ q u0 k t i ξ‖ₑ)
  · intro k; rw [edist_comm, edist_eq_enorm_sub]
  · refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := B * Real.exp (L * t))) ?_
    exact ENNReal.tsum_le_of_sum_range_le fun N => (hsum N).trans (hB N)

/-- Mild solutions of the abstract Fourier-side equation. -/
structure Mild (κ : ℝ) (q : QT n) (u0 : Fin n → V n → ℂ) (u : ℝ → Fin n → V n → ℂ) (S : Set ℝ) : Prop where
  meas : ∀ i, Measurable (fun p : ℝ × V n => u p.1 i p.2)
  decay : ∀ K τ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ S, t ≤ τ → ∀ i ξ, W K ξ * ‖u t i ξ‖ ≤ B
  eq : ∀ t ∈ S, ∀ i ξ, u t i ξ = (ker κ t ξ : ℂ) * u0 i ξ +
    ∫ s in Ioo 0 t, (ker κ (t - s) ξ : ℂ) * NL q (u s) (u s) i ξ
  conj : ∀ t ∈ S, ∀ i ξ, u t i (-ξ) = starRingEnd ℂ (u t i ξ)

lemma ker_neg (κ τ : ℝ) (ξ : V n) : ker κ τ (-ξ) = ker κ τ ξ := by unfold ker; rw [norm_neg]

lemma cconv_neg {f g : V n → ℂ} (hf : ∀ ξ, f (-ξ) = starRingEnd ℂ (f ξ)) (hg : ∀ ξ, g (-ξ) = starRingEnd ℂ (g ξ))
    (ξ : V n) : cconv f g (-ξ) = starRingEnd ℂ (cconv f g ξ) := by
  unfold cconv
  rw [← integral_conj, ← integral_neg_eq_self]
  congr 1; ext η
  rw [map_mul, ← hf, ← hg]; congr 2; abel

lemma NL_neg (hq : QB q c) {u : Fin n → V n → ℂ} (hu : ∀ i ξ, u i (-ξ) = starRingEnd ℂ (u i ξ)) (i : Fin n) (ξ : V n) :
    NL q u u i (-ξ) = starRingEnd ℂ (NL q u u i ξ) := by
  unfold NL
  simp_rw [map_sum, map_mul, hq.sym, cconv_neg (hu _) (hu _)]

lemma pic_neg (hq : QB q c) (hu : ∀ i ξ, u0 i (-ξ) = starRingEnd ℂ (u0 i ξ)) (k : ℕ) (t : ℝ) (i : Fin n) (ξ : V n) :
    pic κ q u0 k t i (-ξ) = starRingEnd ℂ (pic κ q u0 k t i ξ) := by
  induction k generalizing t i ξ with
  | zero => simp [pic]
  | succ k ih =>
    show _ + _ = starRingEnd ℂ (_ + _)
    rw [map_add, map_mul, ← integral_conj, Complex.conj_ofReal, ker_neg, hu]
    congr 2; ext s
    rw [map_mul, Complex.conj_ofReal, ker_neg, NL_neg hq (ih s)]

lemma W_int : Integrable (fun ξ : V n => (W (n + 1) ξ)⁻¹) := by
  have h := integrable_one_add_norm (E := V n) (μ := volume) (r := (n : ℝ) + 1)
    (by simp)
  refine h.congr (Eventually.of_forall fun ξ => ?_)
  show (1 + ‖ξ‖) ^ (-((n : ℝ) + 1)) = _
  rw [Real.rpow_neg (by positivity)]
  unfold W; congr 1
  exact_mod_cast Real.rpow_natCast (1 + ‖ξ‖) (n + 1)

lemma le_W_inv {K : ℕ} {ξ : V n} {x B : ℝ} (h : W K ξ * x ≤ B) : x ≤ B * (W K ξ)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (W_pos K ξ), mul_comm]; exact h

lemma cconv_tendsto {f g : ℕ → V n → ℂ} {f' g' : V n → ℂ} (hf : ∀ k, Measurable (f k)) (hg : ∀ k, Measurable (g k))
    {B : ℝ} (h1 : ∀ k ξ, W (n+1) ξ * ‖f k ξ‖ ≤ B) (h2 : ∀ k ξ, ‖g k ξ‖ ≤ B)
    (t1 : ∀ ξ, Tendsto (fun k => f k ξ) atTop (𝓝 (f' ξ))) (t2 : ∀ ξ, Tendsto (fun k => g k ξ) atTop (𝓝 (g' ξ))) (ξ : V n) :
    Tendsto (fun k => cconv (f k) (g k) ξ) atTop (𝓝 (cconv f' g' ξ)) := by
  unfold cconv
  apply tendsto_integral_of_dominated_convergence (fun η => B * (W (n+1) η)⁻¹ * B)
  · intro k; exact ((hf k).mul ((hg k).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  · exact (W_int.const_mul B).mul_const B
  · intro k; refine Eventually.of_forall fun η => ?_
    rw [norm_mul]
    exact mul_le_mul (le_W_inv (h1 k η)) (h2 k _) (norm_nonneg _) ((norm_nonneg _).trans (le_W_inv (h1 k η)))
  · exact Eventually.of_forall fun η => (t1 η).mul (t2 _)

lemma real_of_enorm {z : ℂ} {x B : ℝ} (hx : 0 ≤ x) (hB : 0 ≤ B) {m : ℝ≥0∞} (h : ‖z‖ₑ ≤ m)
    (h' : ENNReal.ofReal x * m ≤ ENNReal.ofReal B) : x * ‖z‖ ≤ B := by
  rw [← ENNReal.ofReal_le_ofReal_iff hB, ENNReal.ofReal_mul hx, ofReal_norm]
  exact (mul_le_mul_right h _).trans h'

lemma norm_NL_le (hq : QB q c) {u v : Fin n → V n → ℂ} {B : ℝ}
    (h1 : ∀ i ξ, W (n+1) ξ * ‖u i ξ‖ ≤ B) (h2 : ∀ i ξ, ‖v i ξ‖ ≤ B) (i : Fin n) (ξ : V n) :
    ‖NL q u v i ξ‖ ≤ c * ‖ξ‖ * (B * B * ∫ ξ : V n, (W (n + 1) ξ)⁻¹) := by
  have hc : ∀ j k, ‖cconv (u j) (v k) ξ‖ ≤ B * B * ∫ ξ : V n, (W (n + 1) ξ)⁻¹ := by
    intro j k
    calc _ ≤ ∫ η, (B * (W (n+1) η)⁻¹ * B) := by
          apply norm_integral_le_of_norm_le ((W_int.const_mul B).mul_const B)
          refine Eventually.of_forall fun η => ?_
          rw [norm_mul]
          exact mul_le_mul (le_W_inv (h1 j η)) (h2 k _) (norm_nonneg _) ((norm_nonneg _).trans (le_W_inv (h1 j η)))
      _ = _ := by rw [integral_mul_const, integral_const_mul]; ring
  have hp : 0 ≤ B * B * ∫ ξ : V n, (W (n + 1) ξ)⁻¹ := (norm_nonneg _).trans (hc i i)
  calc _ ≤ ∑ j, ∑ k, ‖q i j k ξ‖ * (B * B * ∫ ξ : V n, (W (n + 1) ξ)⁻¹) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hc j k) (norm_nonneg _)
    _ = (∑ j, ∑ k, ‖q i j k ξ‖) * _ := by simp_rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hq.bd i ξ) hp

theorem exists_mild (hκ : 0 < κ) (hq : QB q c) (hS : TD S) (hSm : MeasurableSet S) (ham : Measurable a)
    (h0 : ∀ i, Measurable (u0 i)) (hu : ∀ i ξ, u0 i (-ξ) = starRingEnd ℂ (u0 i ξ))
    (ha : ∀ i ξ, ‖u0 i ξ‖ₑ ≤ a ξ) (h : MajB κ c a S) :
    ∃ u, Mild κ q u0 u S ∧ ∀ t ∈ S, ∀ i ξ, Tendsto (fun k => pic κ q u0 k t i ξ) atTop (𝓝 (u t i ξ)) := by
  classical
  choose! z hz using fun (t : ℝ) (ht : t ∈ S) (i : Fin n) (ξ : V n) => pic_tendsto hq hS ham h0 ha h ht i ξ
  refine ⟨fun t i ξ => if t ∈ S then z t i ξ else 0, ?_, ?_⟩
  swap
  · intro t ht i ξ; simp only [if_pos ht]; exact hz t ht i ξ
  have hdec : ∀ K τ, ∃ B : ℝ, 0 ≤ B ∧ ∀ k, ∀ t ∈ S, t ≤ τ → ∀ i ξ, W K ξ * ‖pic κ q u0 k t i ξ‖ ≤ B := by
    intro K τ
    obtain ⟨B, L, hB, hL, hb⟩ := h K
    refine ⟨B * Real.exp (L * τ), by positivity, fun k t ht htτ i ξ => ?_⟩
    apply real_of_enorm (W_pos _ _).le (by positivity) (pic_le_maj κ hq ha k t i ξ)
    refine (hb k t ht ξ).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    apply measurable_of_tendsto_metrizable (f := fun k (p : ℝ × V n) => if p.1 ∈ S then pic κ q u0 k p.1 i p.2 else 0)
    · intro k
      exact Measurable.ite (measurable_fst hSm) (measurable_pic κ hq h0 k i) measurable_const
    · rw [tendsto_pi_nhds]; intro p
      by_cases hp : p.1 ∈ S
      · simp only [if_pos hp]; exact hz p.1 hp i p.2
      · simp only [if_neg hp]; exact tendsto_const_nhds
  · intro K τ
    obtain ⟨B, hB, hb⟩ := hdec K τ
    refine ⟨B, hB, fun t ht htτ i ξ => ?_⟩
    simp only [if_pos ht]
    exact le_of_tendsto (((hz t ht i ξ).norm).const_mul _) (Eventually.of_forall fun k => hb k t ht htτ i ξ)
  · intro t ht i ξ
    have hsub : ∀ s ∈ Ioo 0 t, s ∈ S := fun s hs => (hS t ht).2 ⟨hs.1.le, hs.2.le⟩
    simp only [if_pos ht]
    refine tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 (hz t ht i ξ)) ?_
    show Tendsto (fun k => (ker κ t ξ : ℂ) * u0 i ξ + ∫ s in Ioo 0 t, (ker κ (t - s) ξ : ℂ) *
      NL q (pic κ q u0 k s) (pic κ q u0 k s) i ξ) atTop _
    apply Tendsto.const_add
    obtain ⟨B1, hB1, hb1⟩ := hdec (n+1) t
    obtain ⟨B2, hB2, hb2⟩ := hdec 0 t
    simp only [W, pow_zero, one_mul] at hb2
    set B := max B1 B2 with hBdef
    have hb1' : ∀ k, ∀ s ∈ Ioo 0 t, ∀ i ξ, W (n+1) ξ * ‖pic κ q u0 k s i ξ‖ ≤ B := fun k s hs i ξ =>
      (hb1 k s (hsub s hs) hs.2.le i ξ).trans (le_max_left _ _)
    have hb2' : ∀ k, ∀ s ∈ Ioo 0 t, ∀ i ξ, ‖pic κ q u0 k s i ξ‖ ≤ B := fun k s hs i ξ =>
      (hb2 k s (hsub s hs) hs.2.le i ξ).trans (le_max_right _ _)
    apply tendsto_integral_of_dominated_convergence (fun _ => c * ‖ξ‖ * (B * B * ∫ ξ : V n, (W (n + 1) ξ)⁻¹))
    · intro k; exact (int_duh hq h0 ha h k ht i ξ).aestronglyMeasurable
    · exact integrable_const _
    · intro k
      refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ker_pos _ _ _).le]
      calc _ ≤ 1 * ‖NL q (pic κ q u0 k s) (pic κ q u0 k s) i ξ‖ :=
            mul_le_mul_of_nonneg_right (ker_le_one hκ.le (by linarith [hs.2]) ξ) (norm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact norm_NL_le hq (hb1' k s hs) (hb2' k s hs) i ξ
    · refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs => ?_)
      apply Filter.Tendsto.const_mul
      unfold NL
      refine tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k' _ => Filter.Tendsto.const_mul _ ?_
      simp only [if_pos (hsub s hs)]
      exact cconv_tendsto (fun k => slice (measurable_pic κ hq h0 k j) s) (fun k => slice (measurable_pic κ hq h0 k k') s)
        (fun k => hb1' k s hs j) (fun k => hb2' k s hs k') (hz s (hsub s hs) j) (hz s (hsub s hs) k') ξ
  · intro t ht i ξ
    simp only [if_pos ht]
    refine tendsto_nhds_unique (hz t ht i (-ξ)) ?_
    simp_rw [pic_neg hq hu]
    exact (Complex.continuous_conj.tendsto _).comp (hz t ht i ξ)

end NSF
end

section
open MeasureTheory Set Filter Topology
namespace NSF
variable {n : ℕ}

/-- Parametric differentiation within a convex set. -/
lemma hasFDerivWithinAt_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    (hs : Convex ℝ s) {x0 : E} (hx0 : x0 ∈ s) {F : E → V n → ℂ} {F' : E → V n → (E →L[ℝ] ℂ)} {b : V n → ℝ}
    (hb : Integrable b) (hF : ∀ x ∈ s, Integrable (F x)) (hF' : AEStronglyMeasurable (F' x0) volume)
    (hd : ∀ x ∈ s, ∀ η, HasFDerivWithinAt (fun x => F x η) (F' x η) s x)
    (hbd : ∀ x ∈ s, ∀ η, ‖F' x η‖ ≤ b η) :
    HasFDerivWithinAt (fun x => ∫ η, F x η) (∫ η, F' x0 η) s x0 := by
  have hI' : Integrable (F' x0) := hb.mono' hF' (Eventually.of_forall (hbd x0 hx0))
  rw [hasFDerivWithinAt_iff_tendsto]
  have key : Tendsto (fun x => ∫ η, ‖x - x0‖⁻¹ * ‖F x η - F x0 η - F' x0 η (x - x0)‖) (𝓝[s] x0) (𝓝 (∫ _ : V n, (0:ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun η => 2 * b η)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact ((((hF x hx).sub (hF x0 hx0)).sub (hI'.apply_continuousLinearMap _)).norm.const_mul _).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with x hx
      refine Eventually.of_forall fun η => ?_
      have h1 : ‖F x η - F x0 η‖ ≤ b η * ‖x - x0‖ :=
        hs.norm_image_sub_le_of_norm_hasFDerivWithin_le (fun y hy => hd y hy η) (fun y hy => hbd y hy η) hx0 hx
      have h2 : ‖F' x0 η (x - x0)‖ ≤ b η * ‖x - x0‖ :=
        ((F' x0 η).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hbd x0 hx0 η) (norm_nonneg _))
      have h3 : ‖F x η - F x0 η - F' x0 η (x - x0)‖ ≤ 2 * b η * ‖x - x0‖ :=
        (norm_sub_le _ _).trans (by linarith)
      have hb0 : 0 ≤ b η := (norm_nonneg _).trans (hbd x0 hx0 η)
      rw [Real.norm_of_nonneg (by positivity)]
      by_cases hz : ‖x - x0‖ = 0
      · rw [hz]; simp; exact hb0
      · calc _ ≤ ‖x - x0‖⁻¹ * (2 * b η * ‖x - x0‖) := mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = _ := by field_simp
    · exact hb.const_mul 2
    · refine Eventually.of_forall fun η => ?_
      exact hasFDerivWithinAt_iff_tendsto.1 (hd x0 hx0 η)
  rw [integral_zero] at key
  refine squeeze_zero' (Eventually.of_forall fun x => by positivity) ?_ key
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have e1 : Integrable (fun η => F x η - F x0 η) := (hF x hx).sub (hF x0 hx0)
  have e2 : Integrable (fun η => F' x0 η (x - x0)) := hI'.apply_continuousLinearMap _
  rw [← integral_sub (hF x hx) (hF x0 hx0), ContinuousLinearMap.integral_apply hI', ← integral_sub e1 e2]
  exact norm_integral_le_integral_norm _

/-- time domains, with room to the right -/
def TD' (S : Set ℝ) : Prop := ∀ t ∈ S, 0 ≤ t ∧ Icc 0 t ⊆ S ∧ ∃ τ ∈ S, t < τ

lemma TD'.td {S : Set ℝ} (h : TD' S) : TD S := fun t ht => ⟨(h t ht).1, (h t ht).2.1⟩
lemma TD'_Ico (T : ℝ) : TD' (Ico 0 T) := fun t ht => ⟨ht.1, fun _ hs => ⟨hs.1, hs.2.trans_lt ht.2⟩,
  (t + T) / 2, ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩, by linarith [ht.2]⟩
lemma TD'_Ici : TD' (Ici 0) := fun t ht => ⟨ht, fun _ hs => hs.1, t + 1, by
  have : (0:ℝ) ≤ t := ht
  show (0:ℝ) ≤ t + 1; linarith, by linarith⟩

lemma TD'.convex {S : Set ℝ} (h : TD' S) : Convex ℝ S := by
  apply Set.OrdConnected.convex
  refine ⟨fun x hx y hy z hz => (h y hy).2.1 ⟨(h x hx).1.trans hz.1, hz.2⟩⟩

lemma TD'.nhds {S : Set ℝ} (h : TD' S) {t : ℝ} (ht : t ∈ S) :
    ∃ τ ∈ S, t < τ ∧ S ∩ Iio τ ∈ 𝓝[S] t ∧ 𝓝[S] t = 𝓝[Icc 0 τ] t := by
  obtain ⟨h0, h1, τ, hτ, hlt⟩ := h t ht
  have m1 : S ∩ Iio τ ∈ 𝓝[S] t := inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt))
  refine ⟨τ, hτ, hlt, m1, le_antisymm ?_ (nhdsWithin_mono _ (h τ hτ).2.1)⟩
  apply nhdsWithin_le_iff.2
  exact mem_of_superset m1 fun x hx => ⟨(h x hx.1).1, le_of_lt hx.2⟩

variable {S : Set ℝ}

structure R0 (S : Set ℝ) (f : ℝ → V n → ℂ) : Prop where
  meas : ∀ t ∈ S, Measurable (f t)
  decay : ∀ K τ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ S, t ≤ τ → ∀ ξ, W K ξ * ‖f t ξ‖ ≤ B

def Rk (S : Set ℝ) : ℕ → (ℝ → V n → ℂ) → Prop
  | 0 => R0 S
  | k + 1 => fun f => R0 S f ∧ ∃ f', Rk S k f' ∧ ∀ t ∈ S, ∀ ξ, HasDerivWithinAt (fun s => f s ξ) (f' t ξ) S t

lemma Rk.r0 {k : ℕ} {f : ℝ → V n → ℂ} (h : Rk S k f) : R0 S f := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

lemma Rk.pred {k : ℕ} {f : ℝ → V n → ℂ} (h : Rk S (k+1) f) : Rk S k f := by
  induction k generalizing f with
  | zero => exact h.1
  | succ k ih => obtain ⟨h0, f', h1, h2⟩ := h; exact ⟨h0, f', ih h1, h2⟩

lemma R0.zero : R0 S (fun _ _ => 0 : ℝ → V n → ℂ) :=
  ⟨fun _ _ => measurable_const, fun _ _ => ⟨0, le_rfl, by simp⟩⟩

lemma Rk.zero (k : ℕ) : Rk S k (fun _ _ => 0 : ℝ → V n → ℂ) := by
  induction k with
  | zero => exact R0.zero
  | succ k ih => exact ⟨R0.zero, _, ih, fun t _ ξ => hasDerivWithinAt_const _ _ _⟩

lemma R0.add {f g : ℝ → V n → ℂ} (hf : R0 S f) (hg : R0 S g) : R0 S (fun t ξ => f t ξ + g t ξ) := by
  refine ⟨fun t ht => (hf.meas t ht).add (hg.meas t ht), fun K τ => ?_⟩
  obtain ⟨B, hB, hb⟩ := hf.decay K τ
  obtain ⟨C, hC, hc⟩ := hg.decay K τ
  refine ⟨B + C, by positivity, fun t ht hτ ξ => ?_⟩
  calc _ ≤ W K ξ * (‖f t ξ‖ + ‖g t ξ‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (W_pos _ _).le
    _ = W K ξ * ‖f t ξ‖ + W K ξ * ‖g t ξ‖ := by ring
    _ ≤ _ := add_le_add (hb t ht hτ ξ) (hc t ht hτ ξ)

lemma Rk.add {k : ℕ} {f g : ℝ → V n → ℂ} (hf : Rk S k f) (hg : Rk S k g) : Rk S k (fun t ξ => f t ξ + g t ξ) := by
  induction k generalizing f g with
  | zero => exact R0.add hf hg
  | succ k ih =>
    obtain ⟨h0, f', h1, h2⟩ := hf
    obtain ⟨g0, g', g1, g2⟩ := hg
    exact ⟨h0.add g0, _, ih h1 g1, fun t ht ξ => (h2 t ht ξ).add (g2 t ht ξ)⟩

lemma Rk.sum {ι : Type*} (s : Finset ι) {k : ℕ} {f : ι → ℝ → V n → ℂ} (hf : ∀ i, Rk S k (f i)) :
    Rk S k (fun t ξ => ∑ i ∈ s, f i t ξ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Rk.zero k
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (hf i).add ih

/-- polynomially bounded multipliers -/
def Mul (g : V n → ℂ) : Prop := Measurable g ∧ ∃ C : ℝ, ∃ M : ℕ, 0 ≤ C ∧ ∀ ξ, ‖g ξ‖ ≤ C * W M ξ

lemma W_mul (K M : ℕ) (ξ : V n) : W K ξ * W M ξ = W (K + M) ξ := by unfold W; rw [pow_add]

lemma Rk.mul {g : V n → ℂ} (hg : Mul g) {k : ℕ} {f : ℝ → V n → ℂ} (hf : Rk S k f) :
    Rk S k (fun t ξ => g ξ * f t ξ) := by
  have base : ∀ f : ℝ → V n → ℂ, R0 S f → R0 S (fun t ξ => g ξ * f t ξ) := by
    intro f hf
    refine ⟨fun t ht => hg.1.mul (hf.meas t ht), fun K τ => ?_⟩
    obtain ⟨-, C, M, hC, hgb⟩ := hg
    obtain ⟨B, hB, hb⟩ := hf.decay (K + M) τ
    refine ⟨C * B, by positivity, fun t ht hτ ξ => ?_⟩
    rw [norm_mul]
    calc _ ≤ W K ξ * ((C * W M ξ) * ‖f t ξ‖) := by
          have := (W_pos K ξ).le
          gcongr; exact hgb ξ
      _ = C * (W (K + M) ξ * ‖f t ξ‖) := by rw [← W_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb t ht hτ ξ) hC
  induction k generalizing f with
  | zero => exact base f hf
  | succ k ih =>
    obtain ⟨h0, f', h1, h2⟩ := hf
    exact ⟨base f h0, _, ih h1, fun t ht ξ => (h2 t ht ξ).const_mul _⟩

lemma R0.integrable {f : ℝ → V n → ℂ} (hf : R0 S f) {t : ℝ} (ht : t ∈ S) : Integrable (f t) := by
  obtain ⟨B, hB, hb⟩ := hf.decay (n+1) t
  exact (W_int.const_mul B).mono' (hf.meas t ht).aestronglyMeasurable
    (Eventually.of_forall fun ξ => le_W_inv (hb t ht le_rfl ξ))

lemma R0.conv {f g : ℝ → V n → ℂ} (hf : R0 S f) (hg : R0 S g) : R0 S (fun t => cconv (f t) (g t)) := by
  refine ⟨fun t ht => ?_, fun K τ => ?_⟩
  · have := measurable_cconv_param (n := n) (f := fun _ => f t) (g := fun _ => g t)
      ((hf.meas t ht).comp measurable_snd) ((hg.meas t ht).comp measurable_snd)
    exact this.comp (measurable_prodMk_left (x := (0:ℝ)))
  · obtain ⟨B, hB, hb⟩ := hf.decay (K + (n+1)) τ
    obtain ⟨C, hC, hc⟩ := hg.decay (K + (n+1)) τ
    set I := ∫ ξ : V n, (W (n + 1) ξ)⁻¹
    have hI : 0 ≤ I := integral_nonneg fun ξ => (inv_pos.2 (W_pos _ _)).le
    refine ⟨2 ^ K * (2 * B * C) * I + 2 ^ K * (2 * B * C) * I, by positivity, fun t ht hτ ξ => ?_⟩
    have hb' : ∀ η, W K η * ‖f t η‖ ≤ B * (W (n+1) η)⁻¹ := fun η => by
      apply le_W_inv; rw [← mul_assoc, W_mul, add_comm]; exact hb t ht hτ η
    have hc' : ∀ η, W K η * ‖g t η‖ ≤ C * (W (n+1) η)⁻¹ := fun η => by
      apply le_W_inv; rw [← mul_assoc, W_mul, add_comm]; exact hc t ht hτ η
    have hle : ∀ (h : V n → ℂ) (D : ℝ), (∀ η, W K η * ‖h η‖ ≤ D * (W (n+1) η)⁻¹) → ∀ η, ‖h η‖ ≤ D * (W (n+1) η)⁻¹ := by
      intro h D hh η
      exact le_trans (le_mul_of_one_le_left (norm_nonneg _) (one_le_W K η)) (hh η)
    have hinv1 : ∀ η : V n, (W (n+1) η)⁻¹ ≤ 1 := fun η => inv_le_one_of_one_le₀ (one_le_W _ _)
    have hinv0 : ∀ η : V n, 0 ≤ (W (n+1) η)⁻¹ := fun η => (inv_pos.2 (W_pos _ _)).le
    have i2 : Integrable fun η => (W (n + 1) (ξ - η))⁻¹ := W_int.comp_sub_left ξ
    calc W K ξ * ‖cconv (f t) (g t) ξ‖
        ≤ W K ξ * ∫ η, ‖f t η * g t (ξ - η)‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (W_pos _ _).le
      _ = ∫ η, W K ξ * ‖f t η * g t (ξ - η)‖ := (integral_const_mul _ _).symm
      _ ≤ ∫ η, (2 ^ K * (2 * B * C) * (W (n+1) η)⁻¹ + 2 ^ K * (2 * B * C) * (W (n+1) (ξ - η))⁻¹) := by
          apply integral_mono_of_nonneg (Eventually.of_forall fun η => mul_nonneg (W_pos _ _).le (norm_nonneg _))
            ((W_int.const_mul _).add (i2.const_mul _))
          refine Eventually.of_forall fun η => ?_
          show W K ξ * ‖f t η * g t (ξ - η)‖ ≤ _
          rw [norm_mul]
          have a1 := hb' η
          have a2 := hc' (ξ - η)
          have a3 := hle _ _ hb' η
          have a4 := hle _ _ hc' (ξ - η)
          have n1 := norm_nonneg (f t η)
          have n2 := norm_nonneg (g t (ξ - η))
          have w1 := (W_pos K η).le
          have w2 := (W_pos K (ξ - η)).le
          have x0 := hinv0 η; have x1 := hinv1 η
          have y0 := hinv0 (ξ - η); have y1 := hinv1 (ξ - η)
          have p1 : (W K η * ‖f t η‖) * ‖g t (ξ - η)‖ ≤ (B * (W (n+1) η)⁻¹) * (C * (W (n+1) (ξ-η))⁻¹) :=
            mul_le_mul a1 a4 n2 (by positivity)
          have p2 : ‖f t η‖ * (W K (ξ - η) * ‖g t (ξ - η)‖) ≤ (B * (W (n+1) η)⁻¹) * (C * (W (n+1) (ξ-η))⁻¹) :=
            mul_le_mul a3 a2 (by positivity) (by positivity)
          have p3 : (B * (W (n+1) η)⁻¹) * (C * (W (n+1) (ξ-η))⁻¹) ≤ B * C * (W (n+1) η)⁻¹ := by
            calc _ = B * C * (W (n+1) η)⁻¹ * (W (n+1) (ξ-η))⁻¹ := by ring
              _ ≤ B * C * (W (n+1) η)⁻¹ * 1 := by gcongr
              _ = _ := mul_one _
          calc _ ≤ (2 ^ K * (W K η + W K (ξ - η))) * (‖f t η‖ * ‖g t (ξ - η)‖) :=
                mul_le_mul_of_nonneg_right (W_le K ξ η) (by positivity)
            _ = 2 ^ K * ((W K η * ‖f t η‖) * ‖g t (ξ - η)‖ + ‖f t η‖ * (W K (ξ - η) * ‖g t (ξ - η)‖)) := by ring
            _ ≤ 2 ^ K * (B * C * (W (n+1) η)⁻¹ + B * C * (W (n+1) η)⁻¹) := by
                exact mul_le_mul_of_nonneg_left (add_le_add (p1.trans p3) (p2.trans p3)) (by positivity)
            _ = 2 ^ K * (2 * B * C) * (W (n+1) η)⁻¹ := by ring
            _ ≤ _ := le_add_of_nonneg_right (by positivity)
      _ = _ := by
          rw [integral_add (W_int.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
            integral_sub_left_eq_self (fun η : V n => (W (n + 1) η)⁻¹) volume ξ]

end NSF
end

section
open MeasureTheory Set Filter Topology
namespace NSF
variable {n : ℕ} {S : Set ℝ}

lemma hasDerivWithinAt_param {s : Set ℝ}
    (hs : Convex ℝ s) {x0 : ℝ} (hx0 : x0 ∈ s) {F F' : ℝ → V n → ℂ} {b : V n → ℝ}
    (hb : Integrable b) (hF : ∀ x ∈ s, Integrable (F x)) (hF' : AEStronglyMeasurable (F' x0) volume)
    (hd : ∀ x ∈ s, ∀ η, HasDerivWithinAt (fun x => F x η) (F' x η) s x)
    (hbd : ∀ x ∈ s, ∀ η, ‖F' x η‖ ≤ b η) :
    HasDerivWithinAt (fun x => ∫ η, F x η) (∫ η, F' x0 η) s x0 := by
  have hcont : Continuous fun z : ℂ => ContinuousLinearMap.toSpanSingleton ℝ z :=
    (ContinuousLinearMap.toSpanSingletonLIE ℝ ℂ).continuous
  have hm : AEStronglyMeasurable (fun η => ContinuousLinearMap.toSpanSingleton ℝ (F' x0 η)) volume :=
    hcont.comp_aestronglyMeasurable hF'
  have h := hasFDerivWithinAt_param hs hx0 (F := F)
    (F' := fun x η => ContinuousLinearMap.toSpanSingleton ℝ (F' x η)) hb hF hm
    (fun x hx η => (hd x hx η).hasFDerivWithinAt)
    (fun x hx η => by rw [ContinuousLinearMap.norm_toSpanSingleton]; exact hbd x hx η)
  have h2 := h.hasDerivWithinAt
  rw [ContinuousLinearMap.integral_apply] at h2
  · simpa using h2
  · refine hb.mono' hm (Eventually.of_forall fun η => ?_)
    rw [ContinuousLinearMap.norm_toSpanSingleton]; exact hbd x0 hx0 η

lemma R0.sup {f : ℝ → V n → ℂ} (hf : R0 S f) (τ : ℝ) : ∃ B : ℝ, 0 ≤ B ∧ (∀ t ∈ S, t ≤ τ → ∀ ξ, ‖f t ξ‖ ≤ B) ∧
    ∀ t ∈ S, t ≤ τ → ∀ ξ, ‖f t ξ‖ ≤ B * (W (n+1) ξ)⁻¹ := by
  obtain ⟨B, hB, hb⟩ := hf.decay (n+1) τ
  have h2 : ∀ t ∈ S, t ≤ τ → ∀ ξ, ‖f t ξ‖ ≤ B * (W (n+1) ξ)⁻¹ := fun t ht hτ ξ => le_W_inv (hb t ht hτ ξ)
  refine ⟨B, hB, fun t ht hτ ξ => (h2 t ht hτ ξ).trans ?_, h2⟩
  exact mul_le_of_le_one_right hB (inv_le_one_of_one_le₀ (one_le_W _ _))

lemma conv_integrable {f g : ℝ → V n → ℂ} (hf : R0 S f) (hg : R0 S g) {t : ℝ} (ht : t ∈ S) (ξ : V n) :
    Integrable fun η => f t η * g t (ξ - η) := by
  obtain ⟨B, hB, -, hb⟩ := hf.sup t
  obtain ⟨C, hC, hc, -⟩ := hg.sup t
  refine ((W_int.const_mul B).mul_const C).mono' ((hf.meas t ht).mul
    ((hg.meas t ht).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    (Eventually.of_forall fun η => ?_)
  rw [norm_mul]
  exact mul_le_mul (hb t ht le_rfl η) (hc t ht le_rfl _) (norm_nonneg _) ((norm_nonneg _).trans (hb t ht le_rfl η))

lemma cconv_deriv (hS : TD' S) {f g f' g' : ℝ → V n → ℂ} (hf : R0 S f) (hg : R0 S g) (hf' : R0 S f') (hg' : R0 S g')
    (df : ∀ t ∈ S, ∀ ξ, HasDerivWithinAt (fun s => f s ξ) (f' t ξ) S t)
    (dg : ∀ t ∈ S, ∀ ξ, HasDerivWithinAt (fun s => g s ξ) (g' t ξ) S t) {t : ℝ} (ht : t ∈ S) (ξ : V n) :
    HasDerivWithinAt (fun s => cconv (f s) (g s) ξ) (cconv (f' t) (g t) ξ + cconv (f t) (g' t) ξ) S t := by
  obtain ⟨τ, hτS, htτ, hmem, -⟩ := hS.nhds ht
  obtain ⟨B1, hB1, -, hb1⟩ := hf.sup τ
  obtain ⟨B2, hB2, hb2, -⟩ := hg.sup τ
  obtain ⟨B3, hB3, -, hb3⟩ := hf'.sup τ
  obtain ⟨B4, hB4, hb4, -⟩ := hg'.sup τ
  have hsub : S ∩ Iio τ ⊆ S := inter_subset_left
  have key := hasDerivWithinAt_param (s := S ∩ Iio τ) (hS.convex.inter (convex_Iio τ)) ⟨ht, htτ⟩
    (F := fun s η => f s η * g s (ξ - η)) (F' := fun s η => f' s η * g s (ξ - η) + f s η * g' s (ξ - η))
    (b := fun η => B3 * (W (n+1) η)⁻¹ * B2 + B1 * (W (n+1) η)⁻¹ * B4)
    (((W_int.const_mul _).mul_const _).add ((W_int.const_mul _).mul_const _))
    (fun s hs => conv_integrable hf hg hs.1 ξ)
    ((conv_integrable hf' hg ht ξ).add (conv_integrable hf hg' ht ξ)).aestronglyMeasurable
    (fun s hs η => ((df s hs.1 η).mono hsub).mul ((dg s hs.1 (ξ - η)).mono hsub))
    (fun s hs η => by
      have l : s ≤ τ := le_of_lt hs.2
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      exact add_le_add
        (mul_le_mul (hb3 s hs.1 l η) (hb2 s hs.1 l _) (norm_nonneg _) ((norm_nonneg _).trans (hb3 s hs.1 l η)))
        (mul_le_mul (hb1 s hs.1 l η) (hb4 s hs.1 l _) (norm_nonneg _) ((norm_nonneg _).trans (hb1 s hs.1 l η))))
  rw [integral_add (conv_integrable hf' hg ht ξ) (conv_integrable hf hg' ht ξ)] at key
  exact key.mono_of_mem_nhdsWithin hmem

lemma Rk.conv (hS : TD' S) {k : ℕ} {f g : ℝ → V n → ℂ} (hf : Rk S k f) (hg : Rk S k g) :
    Rk S k (fun t => cconv (f t) (g t)) := by
  induction k generalizing f g with
  | zero => exact R0.conv hf hg
  | succ k ih =>
    have hf0 := hf.pred
    have hg0 := hg.pred
    obtain ⟨h0, f', h1, h2⟩ := hf
    obtain ⟨g0, g', g1, g2⟩ := hg
    refine ⟨R0.conv h0 g0, fun t ξ => cconv (f' t) (g t) ξ + cconv (f t) (g' t) ξ,
      (ih h1 hg0).add (ih hf0 g1), fun t ht ξ => ?_⟩
    exact cconv_deriv hS h0 g0 h1.r0 g1.r0 h2 g2 ht ξ

lemma cconv_cont (hS : TD' S) {f g : ℝ → V n → ℂ} (hf : R0 S f) (hg : R0 S g)
    {t : ℝ} (ht : t ∈ S) (cf : ∀ ξ, ContinuousWithinAt (fun s => f s ξ) S t)
    (cg : ∀ ξ, ContinuousWithinAt (fun s => g s ξ) S t) (ξ : V n) :
    ContinuousWithinAt (fun s => cconv (f s) (g s) ξ) S t := by
  obtain ⟨τ, hτS, htτ, hmem, -⟩ := hS.nhds ht
  obtain ⟨B, hB, -, hb⟩ := hf.sup τ
  obtain ⟨C, hC, hc, -⟩ := hg.sup τ
  apply tendsto_integral_filter_of_dominated_convergence (fun η => B * (W (n+1) η)⁻¹ * C)
  · filter_upwards [self_mem_nhdsWithin] with s hs using (conv_integrable hf hg hs ξ).aestronglyMeasurable
  · filter_upwards [hmem] with s hs
    refine Eventually.of_forall fun η => ?_
    rw [norm_mul]
    exact mul_le_mul (hb s hs.1 (le_of_lt hs.2) η) (hc s hs.1 (le_of_lt hs.2) _) (norm_nonneg _)
      ((norm_nonneg _).trans (hb s hs.1 (le_of_lt hs.2) η))
  · exact (W_int.const_mul B).mul_const C
  · exact Eventually.of_forall fun η => (cf η).mul (cg (ξ - η))

variable {κ c : ℝ} {q : QT n} {u0 : Fin n → V n → ℂ} {u : ℝ → Fin n → V n → ℂ}

lemma Mild.r0 (h : Mild κ q u0 u S) (i : Fin n) : R0 S (fun t => u t i) :=
  ⟨fun t _ => slice (h.meas i) t, fun K τ => by
    obtain ⟨B, hB, hb⟩ := h.decay K τ
    exact ⟨B, hB, fun t ht hτ ξ => hb t ht hτ i ξ⟩⟩

lemma Mild.NL_bd (hq : QB q c) (h : Mild κ q u0 u S) (i : Fin n) (ξ : V n) (τ : ℝ) :
    ∃ C : ℝ, ∀ s ∈ S, s ≤ τ → ‖NL q (u s) (u s) i ξ‖ ≤ C := by
  obtain ⟨B1, hB1, hb1⟩ := h.decay (n+1) τ
  refine ⟨_, fun s hs hτ => norm_NL_le hq (B := B1) (fun i ξ => hb1 s hs hτ i ξ) (fun i ξ => ?_) i ξ⟩
  exact le_trans (le_mul_of_one_le_left (norm_nonneg _) (one_le_W (n+1) ξ)) (hb1 s hs hτ i ξ)

lemma exp_split (κ t s : ℝ) (ξ : V n) : (ker κ (t - s) ξ : ℂ) =
    Complex.exp (-(κ * ‖ξ‖^2 : ℝ) * t) * Complex.exp ((κ * ‖ξ‖^2 : ℝ) * s) := by
  unfold ker; rw [← Complex.exp_add]; push_cast; congr 1; ring

lemma Mild.duh_form (h : Mild κ q u0 u S) (hS : TD' S) (i : Fin n) (ξ : V n) {t : ℝ} (ht : t ∈ S) :
    u t i ξ = Complex.exp (-(κ * ‖ξ‖^2 : ℝ) * t) * (u0 i ξ +
      ∫ s in (0:ℝ)..t, Complex.exp ((κ * ‖ξ‖^2 : ℝ) * s) * NL q (u s) (u s) i ξ) := by
  rw [h.eq t ht i ξ, intervalIntegral.integral_of_le (hS t ht).1, integral_Ioc_eq_integral_Ioo, mul_add,
    ← integral_const_mul]
  congr 1
  · congr 1
    have := exp_split κ t 0 ξ
    simpa using this
  · congr 1; ext s; rw [exp_split]; ring

lemma Mild.int_int (hq : QB q c) (h : Mild κ q u0 u S) (hS : TD' S) (i : Fin n) (ξ : V n) {τ : ℝ} (hτ : τ ∈ S) :
    IntegrableOn (fun s : ℝ => Complex.exp ((κ * ‖ξ‖^2 : ℝ) * s) * NL q (u s) (u s) i ξ) (Icc 0 τ) := by
  obtain ⟨C, hC⟩ := h.NL_bd hq i ξ τ
  have hcont : Continuous fun s : ℝ => Complex.exp ((κ * ‖ξ‖^2 : ℝ) * s) := by fun_prop
  have h1 : IntegrableOn (fun s : ℝ => NL q (u s) (u s) i ξ) (Icc 0 τ) := by
    apply Measure.integrableOn_of_bounded (M := C) (by simp) (meas_NL_slice hq h.meas i ξ).aestronglyMeasurable
    exact (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun s hs => hC s ((hS τ hτ).2.1 hs) hs.2)
  exact h1.continuousOn_mul hcont.continuousOn isCompact_Icc

lemma Mild.cont (hq : QB q c) (h : Mild κ q u0 u S) (hS : TD' S) (i : Fin n) (ξ : V n) {t : ℝ} (ht : t ∈ S) :
    ContinuousWithinAt (fun s => u s i ξ) S t := by
  obtain ⟨τ, hτS, htτ, hmem, hnhds⟩ := hS.nhds ht
  have h0 := (hS t ht).1
  have hprim : ContinuousOn (fun t => ∫ s in (0:ℝ)..t, Complex.exp ((κ * ‖ξ‖^2 : ℝ) * s) * NL q (u s) (u s) i ξ) (Icc 0 τ) := by
    have := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := τ) (μ := volume)
      (f := fun s : ℝ => Complex.exp ((κ * ‖ξ‖^2 : ℝ) * s) * NL q (u s) (u s) i ξ)
      (by rw [uIcc_of_le (h0.trans htτ.le)]; exact h.int_int hq hS i ξ hτS)
    rwa [uIcc_of_le (h0.trans htτ.le)] at this
  have hc : ContinuousWithinAt (fun t : ℝ => Complex.exp (-(κ * ‖ξ‖^2 : ℝ) * t) * (u0 i ξ +
      ∫ s in (0:ℝ)..t, Complex.exp ((κ * ‖ξ‖^2 : ℝ) * s) * NL q (u s) (u s) i ξ)) S t := by
    apply ContinuousWithinAt.mul
    · exact (by fun_prop : Continuous fun t : ℝ => Complex.exp (-(κ * ‖ξ‖^2 : ℝ) * t)).continuousWithinAt
    · apply continuousWithinAt_const.add
      show Tendsto _ _ _
      rw [hnhds]; exact hprim t ⟨h0, htτ.le⟩
  exact hc.congr (fun s hs => h.duh_form hS i ξ hs) (h.duh_form hS i ξ ht)

lemma Mild.deriv (hq : QB q c) (h : Mild κ q u0 u S) (hS : TD' S) (i : Fin n) (ξ : V n) {t : ℝ} (ht : t ∈ S) :
    HasDerivWithinAt (fun s => u s i ξ) (-(κ * ‖ξ‖^2 : ℝ) * u t i ξ + NL q (u t) (u t) i ξ) S t := by
  obtain ⟨τ, hτS, htτ, hmem, hnhds⟩ := hS.nhds ht
  have h0 := (hS t ht).1
  have hNc : ContinuousWithinAt (fun s => NL q (u s) (u s) i ξ) S t := by
    unfold NL
    refine tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ => Filter.Tendsto.const_mul _ ?_
    exact cconv_cont hS (h.r0 j) (h.r0 k) ht (fun ξ => h.cont hq hS j ξ ht) (fun ξ => h.cont hq hS k ξ ht) ξ
  have hec : Continuous fun s : ℝ => Complex.exp ((κ * ‖ξ‖^2 : ℝ) * s) := by fun_prop
  have hfc : ContinuousWithinAt (fun s : ℝ => Complex.exp ((κ * ‖ξ‖^2 : ℝ) * s) * NL q (u s) (u s) i ξ) (Icc 0 τ) t := by
    show Tendsto _ _ _
    rw [← hnhds]; exact hec.continuousWithinAt.mul hNc
  have : Fact (t ∈ Icc 0 τ) := ⟨⟨h0, htτ.le⟩⟩
  have hint := h.int_int hq hS i ξ hτS
  have hP : HasDerivWithinAt (fun t => ∫ s in (0:ℝ)..t, Complex.exp ((κ * ‖ξ‖^2 : ℝ) * s) * NL q (u s) (u s) i ξ)
      (Complex.exp ((κ * ‖ξ‖^2 : ℝ) * t) * NL q (u t) (u t) i ξ) (Icc 0 τ) t := by
    apply intervalIntegral.integral_hasDerivWithinAt_right
    · rw [intervalIntegrable_iff_integrableOn_Icc_of_le h0]
      exact hint.mono_set (Icc_subset_Icc le_rfl htτ.le)
    · exact (hec.measurable.mul (meas_NL_slice hq h.meas i ξ)).stronglyMeasurable.stronglyMeasurableAtFilter
    · exact hfc
  have hP' : HasDerivWithinAt (fun t => ∫ s in (0:ℝ)..t, Complex.exp ((κ * ‖ξ‖^2 : ℝ) * s) * NL q (u s) (u s) i ξ)
      (Complex.exp ((κ * ‖ξ‖^2 : ℝ) * t) * NL q (u t) (u t) i ξ) S t := by
    apply hP.mono_of_mem_nhdsWithin; rw [hnhds]; exact self_mem_nhdsWithin
  have hE : HasDerivWithinAt (fun t : ℝ => Complex.exp (-(κ * ‖ξ‖^2 : ℝ) * t))
      (Complex.exp (-(κ * ‖ξ‖^2 : ℝ) * t) * (-(κ * ‖ξ‖^2 : ℝ))) S t := by
    have h1 : HasDerivAt (fun t : ℝ => (-(κ * ‖ξ‖^2 : ℝ) : ℂ) * t) (-(κ * ‖ξ‖^2 : ℝ)) t := by
      have h2 := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-(κ * ‖ξ‖^2 : ℝ) : ℂ)
      refine (h2.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      simp
    exact h1.cexp.hasDerivWithinAt
  have hall := hE.mul (hP'.const_add (u0 i ξ))
  have hee : Complex.exp (-(κ * ‖ξ‖^2 : ℝ) * t) * Complex.exp ((κ * ‖ξ‖^2 : ℝ) * t) = 1 := by
    rw [← Complex.exp_add]; simp
  have hall2 := hall.congr (f₁ := fun s => u s i ξ) (fun s hs => h.duh_form hS i ξ hs) (h.duh_form hS i ξ ht)
  refine hall2.congr_deriv ?_
  rw [h.duh_form hS i ξ ht]
  linear_combination (NL q (u t) (u t) i ξ) * hee

lemma mul_q (hq : QB q c) (i j k : Fin n) : Mul (q i j k) := by
  refine ⟨hq.meas i j k, c, 1, hq.c0, fun ξ => ?_⟩
  have h1 : ‖q i j k ξ‖ ≤ ∑ j, ∑ k, ‖q i j k ξ‖ := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => ∑ k, ‖q i j k ξ‖)
      (fun j _ => Finset.sum_nonneg fun k _ => norm_nonneg _) (Finset.mem_univ j))
    exact Finset.single_le_sum (f := fun k => ‖q i j k ξ‖) (fun k _ => norm_nonneg _) (Finset.mem_univ k)
  refine h1.trans ((hq.bd i ξ).trans (mul_le_mul_of_nonneg_left ?_ hq.c0))
  unfold W; linarith

lemma mul_lap (κ : ℝ) : Mul (fun ξ : V n => (-(κ * ‖ξ‖^2 : ℝ) : ℂ)) := by
  refine ⟨by fun_prop, |κ|, 2, abs_nonneg _, fun ξ => ?_⟩
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖ξ‖)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  unfold W; exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2

lemma NL_Rk (hq : QB q c) (hS : TD' S) {k : ℕ} (h : ∀ i, Rk S k (fun t => u t i)) (i : Fin n) :
    Rk S k (fun t ξ => NL q (u t) (u t) i ξ) := by
  unfold NL
  exact Rk.sum _ fun j => Rk.sum _ fun k' => Rk.mul (mul_q hq i j k') ((h j).conv hS (h k'))

theorem Mild.smooth (hq : QB q c) (h : Mild κ q u0 u S) (hS : TD' S) (k : ℕ) (i : Fin n) :
    Rk S k (fun t => u t i) := by
  induction k generalizing i with
  | zero => exact h.r0 i
  | succ k ih =>
    exact ⟨h.r0 i, _, (Rk.mul (mul_lap κ) (ih i)).add (NL_Rk hq hS ih i), fun t ht ξ => h.deriv hq hS i ξ ht⟩

end NSF
end

section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace NSF
variable {n : ℕ} {S : Set ℝ}

noncomputable def ex (ξ x : V n) : ℂ := Complex.exp ((2 * Real.pi * inner ℝ ξ x : ℝ) * Complex.I)
noncomputable def U (g : V n → ℂ) (x : V n) : ℂ := ∫ ξ, ex ξ x * g ξ
noncomputable def md (j : Fin n) (ξ : V n) : ℂ := (2 * Real.pi * ξ j : ℝ) * Complex.I

lemma norm_ex (ξ x : V n) : ‖ex ξ x‖ = 1 := by unfold ex; exact Complex.norm_exp_ofReal_mul_I _
lemma ex_cont (x : V n) : Continuous fun ξ : V n => ex ξ x := by unfold ex; fun_prop
lemma ex_add (ξ η x : V n) : ex (ξ + η) x = ex ξ x * ex η x := by
  unfold ex; rw [← Complex.exp_add, inner_add_left]; congr 1; push_cast; ring
lemma ex_neg (ξ x : V n) : ex (-ξ) x = starRingEnd ℂ (ex ξ x) := by
  unfold ex; rw [← Complex.exp_conj]; congr 1
  rw [map_mul, Complex.conj_I, Complex.conj_ofReal, inner_neg_left]; push_cast; ring

lemma abs_coord_le (ξ : V n) (j : Fin n) : |ξ j| ≤ ‖ξ‖ := by
  have := PiLp.norm_apply_le ξ j; simpa using this

lemma mul_md (j : Fin n) : Mul (md j : V n → ℂ) := by
  refine ⟨by unfold md; fun_prop, 2 * Real.pi, 1, by positivity, fun ξ => ?_⟩
  unfold md
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold W; have := abs_coord_le ξ j; linarith

lemma ex_int {g : V n → ℂ} (hg : Integrable g) (x : V n) : Integrable fun ξ => ex ξ x * g ξ := by
  refine hg.norm.mono' ((ex_cont x).aestronglyMeasurable.mul hg.aestronglyMeasurable) (Eventually.of_forall fun ξ => ?_)
  rw [norm_mul, norm_ex, one_mul]

/-- coordinate functional on `ℝ × V` -/
noncomputable def cs (j : Fin n) : ℝ × V n →L[ℝ] ℝ := (EuclideanSpace.proj j).comp (ContinuousLinearMap.snd ℝ ℝ (V n))
noncomputable def ct : ℝ × V n →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (V n)

lemma cs_norm (j : Fin n) : ‖(cs j : ℝ × V n →L[ℝ] ℝ)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro p
  rw [one_mul]
  calc ‖cs j p‖ = |p.2 j| := rfl
    _ ≤ ‖p.2‖ := abs_coord_le _ _
    _ ≤ ‖p‖ := norm_snd_le p
lemma ct_norm : ‖(ct : ℝ × V n →L[ℝ] ℝ)‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ..

noncomputable def LL (f f' : ℝ → V n → ℂ) (p : ℝ × V n) : ℝ × V n →L[ℝ] ℂ :=
  ct.smulRight (U (f' p.1) p.2) + ∑ j, (cs j).smulRight (U (fun ξ => md j ξ * f p.1 ξ) p.2)

lemma ex_hasFDeriv (ξ : V n) (p : ℝ × V n) : HasFDerivAt (fun p : ℝ × V n => ex ξ p.2)
    (∑ j, (cs j).smulRight (md j ξ * ex ξ p.2)) p := by
  have h1 : HasFDerivAt (fun p : ℝ × V n => ((2 * Real.pi * inner ℝ ξ p.2 : ℝ) : ℂ) * Complex.I)
      ((((2 * Real.pi) • ((innerSL ℝ ξ).comp (ContinuousLinearMap.snd ℝ ℝ (V n))) : ℝ × V n →L[ℝ] ℝ)).smulRight Complex.I) p := by
    have h0 : HasFDerivAt (fun p : ℝ × V n => 2 * Real.pi * inner ℝ ξ p.2)
        ((2 * Real.pi) • ((innerSL ℝ ξ).comp (ContinuousLinearMap.snd ℝ ℝ (V n)))) p :=
      (((innerSL ℝ ξ).comp (ContinuousLinearMap.snd ℝ ℝ (V n))).hasFDerivAt).const_mul _
    have h2 := h0.smul_const Complex.I
    simpa only [Complex.real_smul] using h2
  have h3 := h1.cexp
  refine h3.congr_fderiv ?_
  ext v
  · simp [cs]
  · simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
      _root_.sum_apply, ContinuousLinearMap.inr_apply, ContinuousLinearMap.coe_snd', cs, innerSL_apply_apply]
    have hv : inner ℝ ξ v = ∑ j, ξ j * v j := by
      rw [PiLp.inner_apply]; apply Finset.sum_congr rfl; intro j _; simp [mul_comm]
    rw [hv]
    simp only [Complex.real_smul, smul_eq_mul, md, ex, Finset.mul_sum, Finset.sum_mul, Complex.ofReal_sum]
    apply Finset.sum_congr rfl; intro j _
    simp
    ring

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma sr_int (L : E →L[ℝ] ℝ) {g : V n → ℂ} (hg : Integrable g) : Integrable fun ξ => L.smulRight (g ξ) := by
  have h := (ContinuousLinearMap.smulRightL ℝ E ℂ L).integrable_comp hg
  exact h
lemma sr_integral (L : E →L[ℝ] ℝ) {g : V n → ℂ} (hg : Integrable g) :
    ∫ ξ, L.smulRight (g ξ) = L.smulRight (∫ ξ, g ξ) := by
  have h := (ContinuousLinearMap.smulRightL ℝ E ℂ L).integral_comp_comm hg
  exact h
lemma sr_sum_int {ι : Type} [Fintype ι] (L : ι → E →L[ℝ] ℝ) {g : ι → V n → ℂ} (hg : ∀ j, Integrable (g j)) :
    Integrable fun ξ => ∑ j, (L j).smulRight (g j ξ) :=
  integrable_finsetSum (f := fun j ξ => (L j).smulRight (g j ξ)) Finset.univ fun j _ => sr_int (L j) (hg j)
lemma sr_sum_integral {ι : Type} [Fintype ι] (L : ι → E →L[ℝ] ℝ) {g : ι → V n → ℂ} (hg : ∀ j, Integrable (g j)) :
    ∫ ξ, ∑ j, (L j).smulRight (g j ξ) = ∑ j, (L j).smulRight (∫ ξ, g j ξ) := by
  have h := integral_finsetSum (μ := volume) (f := fun j ξ => (L j).smulRight (g j ξ)) Finset.univ
    fun j _ => sr_int (L j) (hg j)
  rw [h]
  exact Finset.sum_congr rfl fun j _ => sr_integral (L j) (hg j)
lemma sr_tot_int (L0 : E →L[ℝ] ℝ) (L : Fin n → E →L[ℝ] ℝ) {g0 : V n → ℂ} {g : Fin n → V n → ℂ}
    (h0 : Integrable g0) (hg : ∀ j, Integrable (g j)) :
    Integrable fun ξ => L0.smulRight (g0 ξ) + ∑ j, (L j).smulRight (g j ξ) := by
  have h := sr_sum_int (ι := Option (Fin n)) (fun o => o.elim L0 L) (g := fun o => o.elim g0 g)
    (by rintro (_ | j); exacts [h0, hg j])
  simp only [Fintype.sum_option, Option.elim] at h
  exact h
lemma sr_tot_integral (L0 : E →L[ℝ] ℝ) (L : Fin n → E →L[ℝ] ℝ) {g0 : V n → ℂ} {g : Fin n → V n → ℂ}
    (h0 : Integrable g0) (hg : ∀ j, Integrable (g j)) :
    ∫ ξ, (L0.smulRight (g0 ξ) + ∑ j, (L j).smulRight (g j ξ)) =
      L0.smulRight (∫ ξ, g0 ξ) + ∑ j, (L j).smulRight (∫ ξ, g j ξ) := by
  have h := sr_sum_integral (ι := Option (Fin n)) (fun o => o.elim L0 L) (g := fun o => o.elim g0 g)
    (by rintro (_ | j); exacts [h0, hg j])
  simp only [Fintype.sum_option, Option.elim] at h
  exact h
end

noncomputable def DF (f f' : ℝ → V n → ℂ) (q : ℝ × V n) (ξ : V n) : ℝ × V n →L[ℝ] ℂ :=
  ct.smulRight (ex ξ q.2 * f' q.1 ξ) + ∑ j, (cs j).smulRight (ex ξ q.2 * (md j ξ * f q.1 ξ))

lemma DF_int {f f' : ℝ → V n → ℂ} {q : ℝ × V n} (h1 : Integrable fun ξ => ex ξ q.2 * f' q.1 ξ)
    (h2 : ∀ j, Integrable fun ξ => ex ξ q.2 * (md j ξ * f q.1 ξ)) : Integrable (DF f f' q) := by
  have h := sr_tot_int (E := ℝ × V n) ct cs h1 h2
  exact h

lemma DF_integral {f f' : ℝ → V n → ℂ} {q : ℝ × V n} (h1 : Integrable fun ξ => ex ξ q.2 * f' q.1 ξ)
    (h2 : ∀ j, Integrable fun ξ => ex ξ q.2 * (md j ξ * f q.1 ξ)) : ∫ ξ, DF f f' q ξ = LL f f' q := by
  have h := sr_tot_integral (E := ℝ × V n) ct cs h1 h2
  unfold DF LL U
  exact h

lemma DF_norm (f f' : ℝ → V n → ℂ) (q : ℝ × V n) (ξ : V n) :
    ‖DF f f' q ξ‖ ≤ ‖f' q.1 ξ‖ + ∑ j, ‖md j ξ * f q.1 ξ‖ := by
  unfold DF
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)))
  · rw [ContinuousLinearMap.norm_smulRight_apply, norm_mul, norm_ex, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) ct_norm
  · rw [ContinuousLinearMap.norm_smulRight_apply, norm_mul, norm_ex, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (cs_norm j)

lemma DF_deriv {f f' : ℝ → V n → ℂ} {q : ℝ × V n} {ξ : V n} {s : Set (ℝ × V n)} (hs : ∀ r ∈ s, r.1 ∈ S)
    (hd : HasDerivWithinAt (fun s => f s ξ) (f' q.1 ξ) S q.1) :
    HasFDerivWithinAt (fun q : ℝ × V n => ex ξ q.2 * f q.1 ξ) (DF f f' q ξ) s q := by
  have h1 : HasFDerivWithinAt (fun q : ℝ × V n => f q.1 ξ) ((ct : ℝ × V n →L[ℝ] ℝ).smulRight (f' q.1 ξ)) s q := by
    have a0 : HasFDerivWithinAt (fun r : ℝ × V n => r.1) (ContinuousLinearMap.fst ℝ ℝ (V n)) s q :=
      (ContinuousLinearMap.fst ℝ ℝ (V n)).hasFDerivWithinAt
    have a1 := (hd.hasFDerivWithinAt).comp q (t := S) a0 (fun r hr => hs r hr)
    refine a1.congr_fderiv ?_
    ext v <;> simp [ct]
  have h2 := ((ex_hasFDeriv ξ q).hasFDerivWithinAt (s := s)).mul h1
  refine h2.congr_fderiv ?_
  unfold DF
  ext v
  · simp [ct, cs]
  · simp [ct, cs, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring

lemma U_hasFDeriv (hS : TD' S) {f f' : ℝ → V n → ℂ} (hf : R0 S f) (hf' : R0 S f')
    (hd : ∀ t ∈ S, ∀ ξ, HasDerivWithinAt (fun s => f s ξ) (f' t ξ) S t) {p : ℝ × V n} (hp : p.1 ∈ S) :
    HasFDerivWithinAt (fun p : ℝ × V n => U (f p.1) p.2) (LL f f' p) (S ×ˢ univ) p := by
  obtain ⟨τ, hτS, htτ, hmem, -⟩ := hS.nhds hp
  have hg : ∀ j, R0 S (fun t ξ => md j ξ * f t ξ) := fun j => Rk.mul (k := 0) (mul_md j) hf
  obtain ⟨B, hB, -, hb⟩ := hf'.sup τ
  choose C hC _ hc using fun j => (hg j).sup τ
  have hps : p ∈ (S ∩ Iio τ) ×ˢ (univ : Set (V n)) := ⟨⟨hp, htτ⟩, mem_univ _⟩
  have i1 := ex_int (hf'.integrable hp) p.2
  have i2 := fun j => ex_int ((hg j).integrable hp) p.2
  have ib2 : Integrable fun ξ : V n => ∑ j, C j * (W (n+1) ξ)⁻¹ :=
    integrable_finsetSum _ fun j _ => W_int.const_mul _
  have ib : Integrable fun ξ : V n => B * (W (n+1) ξ)⁻¹ + ∑ j, C j * (W (n+1) ξ)⁻¹ :=
    (W_int.const_mul _).add ib2
  have hder : ∀ q ∈ (S ∩ Iio τ) ×ˢ (univ : Set (V n)), ∀ ξ, HasFDerivWithinAt (fun q : ℝ × V n => ex ξ q.2 * f q.1 ξ)
      (DF f f' q ξ) ((S ∩ Iio τ) ×ˢ univ) q := fun q hq ξ => DF_deriv (fun r hr => hr.1.1) (hd q.1 hq.1.1 ξ)
  have hbd : ∀ q ∈ (S ∩ Iio τ) ×ˢ (univ : Set (V n)), ∀ ξ, ‖DF f f' q ξ‖ ≤
      B * (W (n+1) ξ)⁻¹ + ∑ j, C j * (W (n+1) ξ)⁻¹ := by
    intro q hq ξ
    have l : q.1 ≤ τ := le_of_lt hq.1.2
    exact (DF_norm f f' q ξ).trans (add_le_add (hb q.1 hq.1.1 l ξ) (Finset.sum_le_sum fun j _ => hc j q.1 hq.1.1 l ξ))
  have hcv : Convex ℝ ((S ∩ Iio τ) ×ˢ (univ : Set (V n))) := (hS.convex.inter (convex_Iio τ)).prod convex_univ
  have hFi : ∀ q ∈ (S ∩ Iio τ) ×ˢ (univ : Set (V n)), Integrable (fun ξ => ex ξ q.2 * f q.1 ξ) :=
    fun q hq => ex_int (hf.integrable hq.1.1) _
  have key := hasFDerivWithinAt_param hcv hps ib hFi (DF_int i1 i2).aestronglyMeasurable hder hbd
  rw [DF_integral i1 i2] at key
  apply key.mono_of_mem_nhdsWithin
  have hp2 : p = (p.1, p.2) := rfl
  rw [hp2, nhdsWithin_prod_eq]
  exact prod_mem_prod hmem self_mem_nhdsWithin

lemma uniq (hS : TD' S) : UniqueDiffOn ℝ (S ×ˢ (univ : Set (V n))) := by
  apply UniqueDiffOn.prod _ uniqueDiffOn_univ
  rcases S.eq_empty_or_nonempty with h | ⟨t, ht⟩
  · rw [h]; exact uniqueDiffOn_empty
  · obtain ⟨h0, -, τ, hτ, hl⟩ := hS t ht
    apply uniqueDiffOn_convex hS.convex
    refine ⟨τ / 2, mem_interior_iff_mem_nhds.2 (mem_of_superset (Ioo_mem_nhds (a := 0) (b := τ) (by linarith) (by linarith)) ?_)⟩
    exact fun x hx => (hS τ hτ).2.1 ⟨hx.1.le, hx.2.le⟩

theorem U_contDiffOn (hS : TD' S) (k : ℕ) {f : ℝ → V n → ℂ} (hf : Rk S (k+1) f) :
    ContDiffOn ℝ k (fun p : ℝ × V n => U (f p.1) p.2) (S ×ˢ univ) := by
  induction k generalizing f with
  | zero =>
    obtain ⟨h0, f', h1, h2⟩ := hf
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun p hp => (U_hasFDeriv hS h0 h1.r0 h2 hp.1).continuousWithinAt
  | succ k ih =>
    have hf0 := hf.pred
    obtain ⟨h0, f', h1, h2⟩ := hf
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderivWithin (uniq hS)]
    refine ⟨fun p hp => (U_hasFDeriv hS h0 h1.r0 h2 hp.1).differentiableWithinAt, by simp, ?_⟩
    have : ContDiffOn ℝ k (LL f f') (S ×ˢ univ) := by
      unfold LL
      apply ContDiffOn.add
      · exact (ih h1).continuousLinearMap_comp (ContinuousLinearMap.smulRightL ℝ (ℝ × V n) ℂ ct)
      · apply ContDiffOn.sum; intro j _
        exact (ih (Rk.mul (mul_md j) hf0)).continuousLinearMap_comp (ContinuousLinearMap.smulRightL ℝ (ℝ × V n) ℂ (cs j))
    exact this.congr fun p hp => (U_hasFDeriv hS h0 h1.r0 h2 hp.1).fderivWithin (uniq hS p hp)

end NSF
end

section
open MeasureTheory Set Filter Topology
namespace NSF
variable {n : ℕ} {S : Set ℝ}

lemma U_conv {f g : V n → ℂ} (hf : Integrable f) (hg : Integrable g) (x : V n) :
    U (cconv f g) x = U f x * U g x := by
  have h := integral_convolution (μ := volume) (ν := volume) (ContinuousLinearMap.mul ℂ ℂ) (ex_int hf x) (ex_int hg x)
  rw [ContinuousLinearMap.mul_apply'] at h
  unfold U
  rw [← h]
  congr 1; ext ξ
  rw [convolution_def]
  unfold cconv
  rw [← integral_const_mul]
  congr 1; ext η
  rw [ContinuousLinearMap.mul_apply', show ex ξ x = ex η x * ex (ξ - η) x by rw [← ex_add]; congr 1; abel]
  ring

lemma U_conjneg (g : V n → ℂ) (x : V n) : U (fun η => starRingEnd ℂ (g (-η))) x = starRingEnd ℂ (U g x) := by
  unfold U
  rw [← integral_conj, ← integral_neg_eq_self]
  congr 1; ext ξ
  simp only [map_mul, ex_neg, neg_neg]

noncomputable def gau (δ : ℝ) (x : V n) : ℝ := Real.exp (-(Real.pi * δ) * ‖x‖ ^ 2)

lemma gau_int {δ : ℝ} (hδ : 0 < δ) : Integrable (gau δ : V n → ℝ) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V n) (b := (Real.pi * δ : ℝ))
    (by simpa using mul_pos Real.pi_pos hδ) 0 0
  refine h.re.congr (Eventually.of_forall fun x => ?_)
  unfold gau
  simp only [zero_mul, add_zero]
  rw [← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
  rfl

lemma gau_hat {δ : ℝ} (hδ : 0 < δ) (ξ : V n) :
    ∫ x, ex ξ x * (gau δ x : ℂ) = ((1 / δ) ^ ((n : ℝ) / 2) * Real.exp (-(Real.pi / δ) * ‖ξ‖ ^ 2) : ℝ) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := V n) (b := (Real.pi * δ : ℝ))
    (by simpa using mul_pos Real.pi_pos hδ) (2 * Real.pi * Complex.I) ξ
  have e : ∀ x : V n, ex ξ x * (gau δ x : ℂ) =
      Complex.exp (-(Real.pi * δ : ℝ) * ‖x‖ ^ 2 + 2 * Real.pi * Complex.I * inner ℝ ξ x) := by
    intro x; unfold ex gau
    rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [e]
  rw [h]
  have hp := Real.pi_pos
  have h1 : (Real.pi : ℂ) / ((Real.pi * δ : ℝ) : ℂ) = ((1 / δ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div]; congr 1; field_simp
  rw [h1]
  conv_rhs => rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_cpow (by positivity)]
  congr 1
  · congr 1; simp
  · congr 1
    have hδ' : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
    have hp' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    push_cast; field_simp
    ring_nf; simp [Complex.I_sq]

lemma gau_hat_mass {δ : ℝ} (hδ : 0 < δ) :
    ∫ ξ : V n, (1 / δ) ^ ((n : ℝ) / 2) * Real.exp (-(Real.pi / δ) * ‖ξ‖ ^ 2) = 1 := by
  have hp := Real.pi_pos
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (V := V n) (by positivity)]
  rw [show Real.pi / (Real.pi / δ) = δ by field_simp, finrank_euclideanSpace, Fintype.card_fin,
    ← Real.mul_rpow (by positivity) hδ.le, one_div, inv_mul_cancel₀ hδ.ne', Real.one_rpow]

lemma U_L2_gau {g : V n → ℂ} (hg : Integrable g) (hg2 : Integrable fun ξ => ‖g ξ‖ ^ 2) {δ : ℝ} (hδ : 0 < δ) :
    ∫ x, ‖U g x‖ ^ 2 * gau δ x ≤ ∫ ξ, ‖g ξ‖ ^ 2 := by
  set gt : V n → ℂ := fun η => starRingEnd ℂ (g (-η)) with hgt
  have hgti : Integrable gt := by
    have h1 : Integrable fun η => g (-η) := hg.comp_neg
    exact (Complex.conjCLE.toContinuousLinearMap).integrable_comp h1
  set h := cconv g gt with hh
  have hhi : Integrable h := by
    have := hg.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hgti
    exact this
  have hUh : ∀ x, U h x = ((‖U g x‖ ^ 2 : ℝ) : ℂ) := by
    intro x; rw [hh, U_conv hg hgti, hgt, U_conjneg, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hbd : ∀ ξ, ‖h ξ‖ ≤ ∫ ξ, ‖g ξ‖ ^ 2 := by
    intro ξ
    have i2 : Integrable fun η => ‖g (η - ξ)‖ ^ 2 := hg2.comp_sub_right ξ
    have i3 : Integrable fun η => (1/2) * ‖g η‖ ^ 2 + (1/2) * ‖g (η - ξ)‖ ^ 2 := (hg2.const_mul _).add (i2.const_mul _)
    calc _ ≤ ∫ η, ((1/2) * ‖g η‖ ^ 2 + (1/2) * ‖g (η - ξ)‖ ^ 2) := by
          apply norm_integral_le_of_norm_le i3 (Eventually.of_forall fun η => ?_)
          rw [norm_mul, hgt]
          simp only [RCLike.norm_conj, neg_sub]
          nlinarith [sq_nonneg (‖g η‖ - ‖g (η - ξ)‖)]
      _ = _ := by
          rw [integral_add (hg2.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
            integral_sub_right_eq_self (fun η => ‖g η‖ ^ 2) ξ]
          ring
  have hG := gau_int (n := n) hδ
  have hGc : Integrable (fun x : V n => (gau δ x : ℂ)) := hG.ofReal
  have hswap : ∫ x, U h x * (gau δ x : ℂ) = ∫ ξ, h ξ * ∫ x, ex ξ x * (gau δ x : ℂ) := by
    unfold U
    simp_rw [← integral_mul_const, ← integral_const_mul]
    rw [integral_integral_swap]
    · congr 1; ext ξ; congr 1; ext x; ring
    · have h1 : Integrable (fun p : V n × V n => (gau δ p.1 : ℂ) * h p.2) (volume.prod volume) := hGc.mul_prod hhi
      have hexm : Measurable fun p : V n × V n => ex p.2 p.1 := by unfold ex; fun_prop
      refine h1.norm.mono' (((hexm.aestronglyMeasurable).mul h1.aestronglyMeasurable).congr
        (Eventually.of_forall fun p => ?_)) (Eventually.of_forall fun p => ?_)
      · show ex p.2 p.1 * ((gau δ p.1 : ℂ) * h p.2) = ex p.2 p.1 * h p.2 * (gau δ p.1 : ℂ); ring
      · show ‖ex p.2 p.1 * h p.2 * (gau δ p.1 : ℂ)‖ ≤ ‖(gau δ p.1 : ℂ) * h p.2‖
        rw [norm_mul, norm_mul, norm_ex, one_mul, norm_mul, mul_comm]
  have hreal : ((∫ x, ‖U g x‖ ^ 2 * gau δ x : ℝ) : ℂ) = ∫ ξ, h ξ * ∫ x, ex ξ x * (gau δ x : ℂ) := by
    rw [← hswap, ← integral_complex_ofReal]; congr 1; ext x; rw [hUh]; push_cast; rfl
  have hi2 : Integrable fun ξ : V n => (1 / δ) ^ ((n : ℝ) / 2) * Real.exp (-(Real.pi / δ) * ‖ξ‖ ^ 2) := by
    by_contra hcon
    have := gau_hat_mass (n := n) hδ
    rw [integral_undef hcon] at this; norm_num at this
  calc ∫ x, ‖U g x‖ ^ 2 * gau δ x ≤ ‖((∫ x, ‖U g x‖ ^ 2 * gau δ x : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real]; exact le_abs_self _
    _ = ‖∫ ξ, h ξ * ∫ x, ex ξ x * (gau δ x : ℂ)‖ := by rw [hreal]
    _ ≤ ∫ ξ : V n, (∫ ξ, ‖g ξ‖ ^ 2) * ((1 / δ) ^ ((n : ℝ) / 2) * Real.exp (-(Real.pi / δ) * ‖ξ‖ ^ 2)) := by
        apply norm_integral_le_of_norm_le (hi2.const_mul _) (Eventually.of_forall fun ξ => ?_)
        rw [gau_hat hδ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (hbd ξ) (by positivity)
    _ = _ := by rw [integral_const_mul, gau_hat_mass hδ, mul_one]

lemma U_cont {g : V n → ℂ} (hg : Integrable g) : Continuous (U g) := by
  unfold U
  apply continuous_of_dominated (bound := fun ξ => ‖g ξ‖)
  · intro x; exact (ex_int hg x).aestronglyMeasurable
  · intro x; exact Eventually.of_forall fun ξ => by rw [norm_mul, norm_ex, one_mul]
  · exact hg.norm
  · exact Eventually.of_forall fun ξ => by unfold ex; fun_prop

theorem U_L2 {g : V n → ℂ} (hg : Integrable g) (hg2 : Integrable fun ξ => ‖g ξ‖ ^ 2) :
    ∫⁻ x, ‖U g x‖ₑ ^ 2 ≤ ENNReal.ofReal (∫ ξ, ‖g ξ‖ ^ 2) := by
  set F : ℕ → V n → ENNReal := fun m x => ENNReal.ofReal (‖U g x‖ ^ 2 * gau (1 / ((m : ℝ) + 1)) x) with hF
  have hUc := U_cont hg
  have hgc : ∀ δ, Continuous (gau δ : V n → ℝ) := fun δ => by unfold gau; fun_prop
  have hlim : ∀ x, ‖U g x‖ₑ ^ 2 = liminf (fun m => F m x) atTop := by
    intro x
    symm; apply Tendsto.liminf_eq
    have h1 : Tendsto (fun m : ℕ => ‖U g x‖ ^ 2 * gau (1 / ((m : ℝ) + 1)) x) atTop (𝓝 (‖U g x‖ ^ 2 * 1)) := by
      apply Filter.Tendsto.const_mul
      have h2 : Tendsto (fun δ : ℝ => gau δ x) (𝓝 0) (𝓝 (gau 0 x)) := by
        have : Continuous fun δ : ℝ => gau δ x := by unfold gau; fun_prop
        exact this.tendsto 0
      have h3 : gau 0 x = 1 := by simp [gau]
      rw [h3] at h2
      exact h2.comp tendsto_one_div_add_atTop_nhds_zero_nat
    have h4 := (ENNReal.continuous_ofReal.tendsto _).comp h1
    rw [mul_one, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at h4
    exact h4
  simp_rw [hlim]
  refine (lintegral_liminf_le fun m => ?_).trans ?_
  · exact (ENNReal.continuous_ofReal.comp ((hUc.norm.pow 2).mul (hgc _))).measurable
  · apply liminf_le_of_le (by isBoundedDefault)
    intro b hb
    obtain ⟨m, hm⟩ := hb.exists
    refine hm.trans ?_
    have hδ : (0:ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have hUb : ∀ x, ‖U g x‖ ≤ ∫ ξ, ‖g ξ‖ := by
      intro x
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      congr 1; ext ξ; rw [norm_mul, norm_ex, one_mul]
    rw [hF]
    simp only
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · exact ENNReal.ofReal_le_ofReal (U_L2_gau hg hg2 hδ)
    · refine ((gau_int (n := n) hδ).const_mul ((∫ ξ, ‖g ξ‖) ^ 2)).mono' ((hUc.norm.pow 2).mul (hgc _)).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      have hg0 : 0 ≤ gau (1 / ((m : ℝ) + 1)) x := (Real.exp_pos _).le
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hUb x) 2) hg0
    · exact Eventually.of_forall fun x => mul_nonneg (by positivity) (Real.exp_pos _).le

end NSF
end

section
open MeasureTheory Set Filter Topology
open scoped ContDiff Laplacian Gradient
namespace NSF
variable {n : ℕ} {S : Set ℝ}

/-- rapidly decaying measurable functions -/
def RD (g : V n → ℂ) : Prop := R0 (Ici 0) (fun _ => g)

lemma R0.rd {f : ℝ → V n → ℂ} (hf : R0 S f) {t : ℝ} (ht : t ∈ S) : RD (f t) :=
  ⟨fun _ _ => hf.meas t ht, fun K _ => by
    obtain ⟨B, hB, hb⟩ := hf.decay K t
    exact ⟨B, hB, fun _ _ _ ξ => hb t ht le_rfl ξ⟩⟩

lemma RD.int {g : V n → ℂ} (h : RD g) : Integrable g := R0.integrable h (t := 0) (mem_Ici.2 le_rfl)
lemma RD.mul {g m : V n → ℂ} (h : RD g) (hm : Mul m) : RD (fun ξ => m ξ * g ξ) := Rk.mul (k := 0) hm h
lemma RD.conv {f g : V n → ℂ} (hf : RD f) (hg : RD g) : RD (cconv f g) := R0.conv hf hg

noncomputable def Dm (j : Fin n) (g : V n → ℂ) : V n → ℂ := fun ξ => md j ξ * g ξ
lemma RD.dm {g : V n → ℂ} (h : RD g) (j : Fin n) : RD (Dm j g) := h.mul (mul_md j)

noncomputable def pj (j : Fin n) : V n →L[ℝ] ℝ := EuclideanSpace.proj j

lemma U_space {g : V n → ℂ} (hg : RD g) (x : V n) :
    HasFDerivAt (U g) (∑ j, (pj j).smulRight (U (Dm j g) x)) x := by
  have h := U_hasFDeriv TD'_Ici hg R0.zero (fun t _ ξ => hasDerivWithinAt_const _ _ _) (p := (0, x)) (mem_Ici.2 le_rfl)
  have h2 : HasFDerivWithinAt (fun y : V n => ((0:ℝ), y)) (ContinuousLinearMap.inr ℝ ℝ (V n)) univ x :=
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0:ℝ) x).hasFDerivWithinAt
  have h3 := h.comp x h2 (fun y _ => ⟨mem_Ici.2 le_rfl, mem_univ _⟩)
  rw [hasFDerivWithinAt_univ] at h3
  refine h3.congr_fderiv ?_
  ext v
  simp [LL, cs, ct, pj]
  rfl

lemma re_hasFDeriv {g : V n → ℂ} (hg : RD g) (x : V n) :
    HasFDerivAt (fun x => (U g x).re) (∑ j, (pj j).smulRight (U (Dm j g) x).re) x := by
  have h := Complex.reCLM.hasFDerivAt.comp x (U_space hg x)
  refine h.congr_fderiv ?_
  ext v; simp

lemma sum_pj (a : Fin n → ℝ) (l : Fin n) :
    (∑ j, (pj j).smulRight (a j) : V n →L[ℝ] ℝ) (EuclideanSpace.single l 1) = a l := by
  simp [pj]

lemma re_lap {g : V n → ℂ} (hg : RD g) (x : V n) :
    Laplacian.laplacian (fun x => (U g x).re) x = ∑ j, (U (Dm j (Dm j g)) x).re := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin n) ℝ)]
  apply Finset.sum_congr rfl; intro l _
  have e : fderiv ℝ (fun x => (U g x).re) = fun y => ∑ j, (pj j).smulRight (U (Dm j g) y).re := by
    ext1 y; exact (re_hasFDeriv hg y).fderiv
  have h2 : HasFDerivAt (fun y => ∑ j, (pj j : V n →L[ℝ] ℝ).smulRight (U (Dm j g) y).re)
      (∑ j, (ContinuousLinearMap.smulRightL ℝ (V n) ℝ (pj j)).comp (∑ k, (pj k).smulRight (U (Dm k (Dm j g)) x).re)) x := by
    apply HasFDerivAt.fun_sum; intro j _
    exact (ContinuousLinearMap.smulRightL ℝ (V n) ℝ (pj j)).hasFDerivAt.comp x (re_hasFDeriv (hg.dm j) x)
  rw [iteratedFDeriv_two_apply, e, h2.fderiv]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, EuclideanSpace.basisFun_apply, _root_.sum_apply]
  have : ∀ j, (((ContinuousLinearMap.smulRightL ℝ (V n) ℝ (pj j)).comp (∑ k, (pj k).smulRight (U (Dm k (Dm j g)) x).re))
      (EuclideanSpace.single l 1)) (EuclideanSpace.single l 1) = (pj j (EuclideanSpace.single l 1)) * (U (Dm l (Dm j g)) x).re := by
    intro j
    rw [ContinuousLinearMap.comp_apply, sum_pj]
    simp
  rw [Finset.sum_congr rfl fun j _ => this j]
  simp [pj]

lemma U_real {g : V n → ℂ} (hg : ∀ ξ, g (-ξ) = starRingEnd ℂ (g ξ)) (x : V n) : ((U g x).re : ℂ) = U g x := by
  apply Complex.conj_eq_iff_re.1
  rw [← U_conjneg]; congr 1; ext ξ; rw [hg, Complex.conj_conj]

lemma U_add {f g : V n → ℂ} (hf : RD f) (hg : RD g) (x : V n) : U (fun ξ => f ξ + g ξ) x = U f x + U g x := by
  unfold U; rw [← integral_add (ex_int hf.int x) (ex_int hg.int x)]; congr 1; ext ξ; ring
lemma U_smul (c : ℂ) (f : V n → ℂ) (x : V n) : U (fun ξ => c * f ξ) x = c * U f x := by
  unfold U; rw [← integral_const_mul]; congr 1; ext ξ; ring
lemma U_sum {f : Fin n → V n → ℂ} (hf : ∀ j, RD (f j)) (x : V n) : U (fun ξ => ∑ j, f j ξ) x = ∑ j, U (f j) x := by
  unfold U; rw [← integral_finsetSum _ fun j _ => ex_int (hf j).int x]; congr 1; ext ξ; rw [Finset.mul_sum]

lemma md_add (j : Fin n) (ξ η : V n) : md j (ξ + η) = md j ξ + md j η := by
  unfold md; simp only [PiLp.add_apply]; push_cast; ring
lemma md_neg (j : Fin n) (ξ : V n) : md j (-ξ) = starRingEnd ℂ (md j ξ) := by
  unfold md; rw [map_mul, Complex.conj_I, Complex.conj_ofReal]; simp only [PiLp.neg_apply]; push_cast; ring

lemma RD.convint {f g : V n → ℂ} (hf : RD f) (hg : RD g) (ξ : V n) : Integrable fun η => f η * g (ξ - η) :=
  conv_integrable hf hg (t := 0) (mem_Ici.2 le_rfl) ξ

lemma Dm_conv (j : Fin n) {f g : V n → ℂ} (hf : RD f) (hg : RD g) (ξ : V n) :
    Dm j (cconv f g) ξ = cconv (Dm j f) g ξ + cconv f (Dm j g) ξ := by
  unfold cconv
  rw [← integral_add ((hf.dm j).convint hg ξ) (hf.convint (hg.dm j) ξ)]
  unfold Dm
  rw [← integral_const_mul]
  congr 1; ext η
  have : md j ξ = md j η + md j (ξ - η) := by rw [← md_add]; congr 1; abel
  rw [this]; ring

/-! ### The Navier–Stokes symbol -/
noncomputable def rz (j k : Fin n) (ξ : V n) : ℝ := ξ j * ξ k / ‖ξ‖ ^ 2
noncomputable def qNS (n : ℕ) : QT n := fun i j k ξ =>
  -(md j ξ * (if i = k then 1 else 0)) + md i ξ * (rz j k ξ : ℂ)

lemma rz_le (j k : Fin n) (ξ : V n) : |rz j k ξ| ≤ 1 := by
  unfold rz
  rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg ‖ξ‖)]
  apply div_le_one_of_le₀ _ (sq_nonneg _)
  rw [sq]; exact mul_le_mul (abs_coord_le ξ j) (abs_coord_le ξ k) (abs_nonneg _) (norm_nonneg _)

lemma norm_md_le (j : Fin n) (ξ : V n) : ‖md j ξ‖ ≤ 2 * Real.pi * ‖ξ‖ := by
  unfold md
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (abs_coord_le ξ j) (by positivity)

lemma meas_rz (j k : Fin n) : Measurable (rz j k : V n → ℝ) := by unfold rz; fun_prop
lemma meas_md (j : Fin n) : Measurable (md j : V n → ℂ) := (mul_md j).1

lemma qNS_QB (n : ℕ) : QB (qNS n) (n * (n * (4 * Real.pi))) := by
  refine ⟨by positivity, fun i j k => ?_, fun i ξ => ?_, fun i j k ξ => ?_⟩
  · unfold qNS
    exact ((meas_md j).mul measurable_const).neg.add ((meas_md i).mul (Complex.measurable_ofReal.comp (meas_rz j k)))
  · have : ∀ j k, ‖qNS n i j k ξ‖ ≤ 4 * Real.pi * ‖ξ‖ := by
      intro j k
      unfold qNS
      have h1 : ‖md j ξ * (if i = k then (1:ℂ) else 0)‖ ≤ 2 * Real.pi * ‖ξ‖ := by
        rw [norm_mul]
        refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (norm_md_le j ξ)
        split_ifs <;> simp
      have h2 : ‖md i ξ * (rz j k ξ : ℂ)‖ ≤ 2 * Real.pi * ‖ξ‖ := by
        rw [norm_mul, Complex.norm_real]
        exact (mul_le_of_le_one_right (norm_nonneg _) (rz_le j k ξ)).trans (norm_md_le i ξ)
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg]; linarith
    calc _ ≤ ∑ _j : Fin n, ∑ _k : Fin n, 4 * Real.pi * ‖ξ‖ :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => this j k
      _ = _ := by simp; ring
  · unfold qNS
    have hr : rz j k (-ξ) = rz j k ξ := by unfold rz; simp
    rw [md_neg, md_neg, hr, map_add, map_neg, map_mul, map_mul, Complex.conj_ofReal]
    congr 3; split_ifs <;> simp

lemma norm_sq_coord (ξ : V n) : ‖ξ‖ ^ 2 = ∑ i, ξ i * ξ i := by
  rw [EuclideanSpace.norm_sq_eq]; apply Finset.sum_congr rfl; intro i _; rw [Real.norm_eq_abs, sq_abs, sq]

lemma md_mul (i j : Fin n) (ξ : V n) : md i ξ * md j ξ = ((-(4 * Real.pi ^ 2) * (ξ i * ξ j) : ℝ) : ℂ) := by
  unfold md; push_cast; linear_combination (4 * (Real.pi:ℂ)^2 * ξ i * ξ j) * Complex.I_mul_I

lemma qNS_div (j k : Fin n) (ξ : V n) : ∑ i, md i ξ * qNS n i j k ξ = 0 := by
  unfold qNS
  simp only [mul_add, Finset.sum_add_distrib]
  have h1 : ∑ i, md i ξ * -(md j ξ * if i = k then (1:ℂ) else 0) = -(md k ξ * md j ξ) := by
    simp [Finset.sum_ite_eq']
  have h2 : ∑ i, md i ξ * (md i ξ * (rz j k ξ : ℂ)) = ((-(4 * Real.pi ^ 2) * (ξ k * ξ j) : ℝ) : ℂ) := by
    simp_rw [← mul_assoc, ← Finset.sum_mul, md_mul, ← Complex.ofReal_sum, ← Finset.mul_sum, ← norm_sq_coord]
    rw [← Complex.ofReal_mul]; congr 1
    unfold rz
    by_cases h : ‖ξ‖ = 0
    · have : ξ = 0 := norm_eq_zero.1 h
      simp [this]
    · field_simp
  rw [h1, h2, md_mul]; push_cast; ring

noncomputable def Ph (u : Fin n → V n → ℂ) (ξ : V n) : ℂ := ∑ j, ∑ k, (-(rz j k ξ) : ℂ) * cconv (u j) (u k) ξ

lemma mul_rz (j k : Fin n) : Mul (fun ξ : V n => (-(rz j k ξ) : ℂ)) := by
  refine ⟨(Complex.measurable_ofReal.comp (meas_rz j k)).neg, 1, 0, zero_le_one, fun ξ => ?_⟩
  rw [norm_neg, Complex.norm_real]; simpa [W] using rz_le j k ξ

lemma NL_eq (u : Fin n → V n → ℂ) (i : Fin n) (ξ : V n) :
    NL (qNS n) u u i ξ = -(∑ j, Dm j (cconv (u j) (u i)) ξ) - Dm i (Ph u) ξ := by
  unfold NL qNS Ph Dm
  simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  have h1 : ∑ j, ∑ k, -(md j ξ * if i = k then (1:ℂ) else 0) * cconv (u j) (u k) ξ =
      -∑ j, md j ξ * cconv (u j) (u i) ξ := by
    rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro j _
    simp [Finset.sum_ite_eq]
  rw [h1, sub_eq_add_neg]; congr 1
  rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro j _
  rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro k _
  ring

end NSF
end

section
open MeasureTheory Set Filter Topology
open scoped ContDiff Laplacian Gradient
namespace NSF
open NavierStokes
variable {n : ℕ} {S : Set ℝ}

noncomputable def vf (g : Fin n → V n → ℂ) (x : V n) : V n := WithLp.toLp 2 fun i => (U (g i) x).re

lemma vf_hasFDeriv {g : Fin n → V n → ℂ} (hg : ∀ i, RD (g i)) (x : V n) :
    DifferentiableAt ℝ (vf g) x := by
  rw [differentiableAt_euclidean]
  intro i; exact (re_hasFDeriv (hg i) x).differentiableAt

lemma vf_fderiv {g : Fin n → V n → ℂ} (hg : ∀ i, RD (g i)) (x v : V n) (i : Fin n) :
    (fderiv ℝ (vf g) x v) i = ∑ j, v j * (U (Dm j (g i)) x).re := by
  have h1 := (vf_hasFDeriv hg x).hasFDerivAt
  have h2 := (pj i : V n →L[ℝ] ℝ).hasFDerivAt.comp x h1
  have h3 : HasFDerivAt (fun x => (U (g i) x).re) ((pj i).comp (fderiv ℝ (vf g) x)) x := h2
  have h4 := h3.unique (re_hasFDeriv (hg i) x)
  have h5 := congrArg (fun L : V n →L[ℝ] ℝ => L v) h4
  simpa [pj] using h5

lemma vf_lap {g : Fin n → V n → ℂ} (hg : ∀ i, RD (g i)) {x : V n} (hc : ContDiffAt ℝ 2 (vf g) x) (i : Fin n) :
    (Laplacian.laplacian (vf g) x) i = ∑ j, (U (Dm j (Dm j (g i))) x).re := by
  have h := hc.laplacian_CLM_comp_left (l := (pj i : V n →L[ℝ] ℝ))
  rw [← re_lap (hg i) x]
  exact h.symm

lemma re_grad {g : V n → ℂ} (hg : RD g) (x : V n) (i : Fin n) :
    (∇ (fun x => (U g x).re) x) i = (U (Dm i g) x).re := by
  have h1 := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := V n) (x := EuclideanSpace.single i 1)
    (y := fderiv ℝ (fun x => (U g x).re) x)
  unfold gradient
  rw [(re_hasFDeriv hg x).fderiv] at h1 ⊢
  rw [sum_pj] at h1
  rw [← h1, EuclideanSpace.inner_single_right]
  simp

lemma Ph_RD {g : Fin n → V n → ℂ} (hg : ∀ i, RD (g i)) : RD (Ph g) := by
  have : Rk (Ici 0) 0 (fun _ => Ph g) := by
    unfold Ph
    exact Rk.sum _ fun j => Rk.sum _ fun k => Rk.mul (mul_rz j k) (RD.conv (hg j) (hg k))
  exact this

lemma Dm_conj {g : V n → ℂ} (h : ∀ ξ, g (-ξ) = starRingEnd ℂ (g ξ)) (j : Fin n) (ξ : V n) :
    Dm j g (-ξ) = starRingEnd ℂ (Dm j g ξ) := by unfold Dm; rw [md_neg, h, map_mul]

lemma NL_phys {g : Fin n → V n → ℂ} (hg : ∀ i, RD (g i)) (hr : ∀ i ξ, g i (-ξ) = starRingEnd ℂ (g i ξ))
    (hd : ∀ ξ, ∑ i, md i ξ * g i ξ = 0) (i : Fin n) (x : V n) :
    (U (NL (qNS n) g g i) x).re = -(∑ j, (U (g j) x).re * (U (Dm j (g i)) x).re) - (U (Dm i (Ph g)) x).re := by
  have e1 : NL (qNS n) g g i = fun ξ => (-1) * (∑ j, Dm j (cconv (g j) (g i)) ξ) + (-1) * Dm i (Ph g) ξ := by
    ext ξ; rw [NL_eq]; ring
  have r1 : ∀ j, RD (Dm j (cconv (g j) (g i))) := fun j => ((hg j).conv (hg i)).dm j
  have r2 : RD (fun ξ => ∑ j, Dm j (cconv (g j) (g i)) ξ) := Rk.sum (S := Ici 0) (k := 0) _ fun j => r1 j
  have mc : Mul (fun _ : V n => (-1 : ℂ)) := ⟨measurable_const, 1, 0, zero_le_one, fun ξ => by simp [W]⟩
  have r3 := r2.mul mc
  have r4 := ((Ph_RD hg).dm i).mul mc
  have e2 : ∀ j, U (Dm j (cconv (g j) (g i))) x = U (Dm j (g j)) x * U (g i) x + U (g j) x * U (Dm j (g i)) x := by
    intro j
    have : Dm j (cconv (g j) (g i)) = fun ξ => cconv (Dm j (g j)) (g i) ξ + cconv (g j) (Dm j (g i)) ξ := by
      ext ξ; exact Dm_conv j (hg j) (hg i) ξ
    rw [this, U_add (((hg j).dm j).conv (hg i)) ((hg j).conv ((hg i).dm j)),
      U_conv ((hg j).dm j).int (hg i).int, U_conv (hg j).int ((hg i).dm j).int]
  have e3 : ∑ j, U (Dm j (g j)) x = 0 := by
    rw [← U_sum fun j => (hg j).dm j]
    have : (fun ξ => ∑ j, Dm j (g j) ξ) = fun _ => 0 := by ext ξ; exact hd ξ
    rw [this]; simp [U]
  have e4 : U (NL (qNS n) g g i) x = -(∑ j, U (g j) x * U (Dm j (g i)) x) - U (Dm i (Ph g)) x := by
    rw [e1, U_add r3 r4, U_smul, U_smul, U_sum r1]
    simp_rw [e2]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, e3]; ring
  rw [e4, Complex.sub_re, Complex.neg_re, Complex.re_sum]
  congr 2; apply Finset.sum_congr rfl; intro j _
  rw [← U_real (hr j) x, ← U_real (Dm_conj (hr i) j) x, ← Complex.ofReal_mul, Complex.ofReal_re,
    Complex.ofReal_re, Complex.ofReal_re]

lemma lap_phys {g : V n → ℂ} (hg : RD g) (ν : ℝ) (x : V n) :
    U (fun ξ => (-((4 * Real.pi ^ 2 * ν) * ‖ξ‖^2 : ℝ) : ℂ) * g ξ) x = ν * ∑ j, U (Dm j (Dm j g)) x := by
  rw [← U_sum fun j => (hg.dm j).dm j, ← U_smul]
  congr 1; ext ξ
  unfold Dm
  simp_rw [← mul_assoc, md_mul]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.mul_sum, ← norm_sq_coord]
  push_cast; ring

lemma hat_div {κ : ℝ} {u0 : Fin n → V n → ℂ} {u : ℝ → Fin n → V n → ℂ} (hM : Mild κ (qNS n) u0 u S) (hS : TD' S)
    (h0 : ∀ ξ, ∑ i, md i ξ * u0 i ξ = 0) {t : ℝ} (ht : t ∈ S) (ξ : V n) : ∑ i, md i ξ * u t i ξ = 0 := by
  have hint : ∀ i, IntegrableOn (fun s => (ker κ (t - s) ξ : ℂ) * NL (qNS n) (u s) (u s) i ξ) (Ioo 0 t) := by
    intro i
    have h1 := ((hM.int_int (qNS_QB n) hS i ξ ht).mono_set Ioo_subset_Icc_self).const_mul
      (Complex.exp (-(κ * ‖ξ‖^2 : ℝ) * t))
    refine h1.congr (Eventually.of_forall fun s => ?_)
    show Complex.exp _ * (Complex.exp _ * _) = (ker κ (t - s) ξ : ℂ) * NL (qNS n) (u s) (u s) i ξ
    rw [exp_split]; ring
  have hz : ∀ v : Fin n → V n → ℂ, ∑ i, md i ξ * NL (qNS n) v v i ξ = 0 := by
    intro v
    unfold NL
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro k _
    rw [← Finset.sum_mul, qNS_div, zero_mul]
  simp_rw [hM.eq t ht _ ξ, mul_add, Finset.sum_add_distrib]
  have a1 : ∑ i, md i ξ * ((ker κ t ξ : ℂ) * u0 i ξ) = 0 := by
    calc _ = (ker κ t ξ : ℂ) * ∑ i, md i ξ * u0 i ξ := by rw [Finset.mul_sum]; congr 1; ext i; ring
      _ = 0 := by rw [h0, mul_zero]
  have a2 : ∑ i, md i ξ * ∫ s in Ioo 0 t, (ker κ (t - s) ξ : ℂ) * NL (qNS n) (u s) (u s) i ξ = 0 := by
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ => (hint i).const_mul _]
    apply integral_eq_zero_of_ae
    refine Eventually.of_forall fun s => ?_
    calc _ = (ker κ (t - s) ξ : ℂ) * ∑ i, md i ξ * NL (qNS n) (u s) (u s) i ξ := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      _ = 0 := by rw [hz, mul_zero]
  rw [a1, a2, add_zero]

lemma re_smooth (hS : TD' S) {f : ℝ → V n → ℂ} (hf : ∀ k, Rk S k f) :
    ContDiffOn ℝ ∞ (fun p : ℝ × V n => (U (f p.1) p.2).re) (S ×ˢ univ) := by
  rw [contDiffOn_infty]; intro k
  exact (U_contDiffOn hS k (hf (k+1))).continuousLinearMap_comp Complex.reCLM

theorem assemble {ν : ℝ} (hS : TD' S) (h0S : (0:ℝ) ∈ S) {u0r : Vec n → Vec n}
    {u0 : Fin n → V n → ℂ} {u : ℝ → Fin n → V n → ℂ} (hM : Mild (4 * Real.pi ^ 2 * ν) (qNS n) u0 u S)
    (hinv : ∀ i x, U (u0 i) x = ((u0r x i : ℝ) : ℂ)) (hdiv : ∀ ξ, ∑ i, md i ξ * u0 i ξ = 0)
    (hL2 : ∃ C : ℝ, ∀ t ∈ S, ∀ i, ∫ ξ, ‖u t i ξ‖ ^ 2 ≤ C) :
    ∃ (v : ℝ → Vec n → Vec n) (p : ℝ → Vec n → ℝ), IsSolutionOn ν u0r v p S := by
  have hq := qNS_QB n
  have hRk : ∀ i k, Rk S k (fun t => u t i) := fun i k => hM.smooth hq hS k i
  have hPk : ∀ k, Rk S k (fun t => Ph (u t)) := by
    intro k; unfold Ph
    exact Rk.sum _ fun j => Rk.sum _ fun k' => Rk.mul (mul_rz j k') ((hRk j k).conv hS (hRk k' k))
  have hrd : ∀ t ∈ S, ∀ i, RD (u t i) := fun t ht i => (hM.r0 i).rd ht
  have hsm : ContDiffOn ℝ ∞ (Function.uncurry fun t => vf (u t)) (S ×ˢ univ) := by
    rw [contDiffOn_euclidean]; intro i
    exact re_smooth hS (hRk i)
  have hslice : ∀ t ∈ S, ∀ x, ContDiffAt ℝ 2 (vf (u t)) x := by
    intro t ht x
    rw [← contDiffWithinAt_univ]
    have h0 : ContDiffOn ℝ 2 (Function.uncurry fun t => vf (u t)) (S ×ˢ univ) := by
      exact_mod_cast contDiffOn_infty.1 hsm 2
    have h1 := h0 (t, x) ⟨ht, mem_univ _⟩
    have h2 : ContDiffWithinAt ℝ 2 (fun y : V n => (t, y)) univ x := (by fun_prop : ContDiff ℝ 2 fun y : V n => (t, y)).contDiffWithinAt
    exact h1.comp x h2 fun y _ => ⟨ht, mem_univ _⟩
  refine ⟨fun t => vf (u t), fun t x => (U (Ph (u t)) x).re, ?_⟩
  refine ⟨hsm, re_smooth hS hPk, ?_, ?_, ?_, ?_⟩
  · intro t ht ht0 x
    obtain ⟨τ, hτS, htτ, -, -⟩ := hS.nhds ht
    have hSn : S ∈ 𝓝 t := mem_of_superset (Ioo_mem_nhds ht0 htτ) fun s hs => (hS τ hτS).2.1 ⟨hs.1.le, hs.2.le⟩
    have hderiv : ∀ i, HasDerivAt (fun s => (U (u s i) x).re)
        (U (fun ξ => (-((4 * Real.pi ^ 2 * ν) * ‖ξ‖^2 : ℝ) : ℂ) * u t i ξ + NL (qNS n) (u t) (u t) i ξ) x).re t := by
      intro i
      have hG : R0 S (fun t ξ => (-((4 * Real.pi ^ 2 * ν) * ‖ξ‖^2 : ℝ) : ℂ) * u t i ξ + NL (qNS n) (u t) (u t) i ξ) :=
        (Rk.mul (k := 0) (mul_lap _) (hRk i 0)).add (NL_Rk hq hS (k := 0) (fun i => hRk i 0) i)
      have h1 := U_hasFDeriv hS (hM.r0 i) hG (fun t ht ξ => hM.deriv hq hS i ξ ht) (p := (t, x)) ht
      have h2 : HasDerivWithinAt (fun s : ℝ => (s, x)) ((1:ℝ), (0 : V n)) S t :=
        (hasDerivWithinAt_id t S).prodMk (hasDerivWithinAt_const _ _ _)
      have h3 := h1.comp_hasDerivWithinAt t h2
        (show MapsTo (fun s : ℝ => (s, x)) S (S ×ˢ univ) from fun s hs => ⟨hs, mem_univ _⟩)
      have h4 := (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t h3).hasDerivAt hSn
      refine h4.congr_deriv ?_
      simp [LL, ct, cs]
    have hdv : HasDerivAt (fun s => vf (u s) x) (WithLp.toLp 2 fun i => (U (fun ξ => (-((4 * Real.pi ^ 2 * ν) * ‖ξ‖^2 : ℝ) : ℂ) * u t i ξ +
        NL (qNS n) (u t) (u t) i ξ) x).re) t := by
      have h1 := hasDerivAt_pi.2 hderiv
      exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t h1
    rw [hdv.deriv]
    ext i
    have e1 := vf_fderiv (hrd t ht) x (vf (u t) x) i
    have e2 := vf_lap (hrd t ht) (hslice t ht x) i
    have e3 := re_grad (Ph_RD (hrd t ht)) x i
    have r1 : RD (fun ξ => (-((4 * Real.pi ^ 2 * ν) * ‖ξ‖^2 : ℝ) : ℂ) * u t i ξ) := (hrd t ht i).mul (mul_lap _)
    have r2 : RD (NL (qNS n) (u t) (u t) i) := (NL_Rk hq hS (k := 0) (fun i => hRk i 0) i).r0.rd ht
    have e4 := NL_phys (hrd t ht) (fun i ξ => hM.conj t ht i ξ) (hat_div hM hS hdiv ht) i x
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [e1, e2, e3, U_add r1 r2, lap_phys (hrd t ht i), Complex.add_re, e4]
    rw [show ((ν : ℂ) * ∑ j, U (Dm j (Dm j (u t i))) x).re = ν * ∑ j, (U (Dm j (Dm j (u t i))) x).re by
      rw [Complex.re_ofReal_mul, Complex.re_sum]]
    unfold vf
    ring
  · intro t ht x
    unfold NavierStokes.div NavierStokes.e
    have : ∀ i, (fderiv ℝ (vf (u t)) x (EuclideanSpace.single i 1)) i = (U (Dm i (u t i)) x).re := by
      intro i
      rw [vf_fderiv (hrd t ht)]; simp
    simp_rw [this]
    rw [← Complex.re_sum, ← U_sum fun j => (hrd t ht j).dm j]
    have h : (fun ξ => ∑ j, Dm j (u t j) ξ) = fun _ => 0 := by ext ξ; exact hat_div hM hS hdiv ht ξ
    rw [h]; simp [U]
  · have h0 : ∀ i, u 0 i = u0 i := by
      intro i; ext ξ; rw [hM.eq 0 h0S]; simp [ker]
    ext x i
    show (U (u 0 i) x).re = _
    rw [h0, hinv, Complex.ofReal_re]
  · obtain ⟨C, hC⟩ := hL2
    have hC0 : 0 ≤ |C| := abs_nonneg C
    refine ⟨n * |C| + 1, fun t ht => ?_⟩
    have hint2 : ∀ i, Integrable fun ξ => ‖u t i ξ‖ ^ 2 := by
      intro i
      obtain ⟨B, hB, hb, hb'⟩ := (hM.r0 i).sup t
      refine ((W_int (n := n)).const_mul (B * B)).mono' (((hrd t ht i).int.aestronglyMeasurable.norm).pow 2) (Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_of_nonneg (by positivity), sq]
      calc _ ≤ B * (B * (W (n+1) ξ)⁻¹) := mul_le_mul (hb t ht le_rfl ξ) (hb' t ht le_rfl ξ) (norm_nonneg _) hB
        _ = _ := by ring
    have hpt : ∀ x, ‖vf (u t) x‖ₑ ^ 2 ≤ ∑ i, ‖U (u t i) x‖ₑ ^ 2 := by
      intro x
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
      apply Finset.sum_le_sum; intro i _
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      exact pow_le_pow_left₀ (norm_nonneg _) (Complex.abs_re_le_norm _) 2
    calc ∫⁻ x, ‖vf (u t) x‖ₑ ^ 2 ≤ ∫⁻ x, ∑ i, ‖U (u t i) x‖ₑ ^ 2 := lintegral_mono hpt
      _ = ∑ i, ∫⁻ x, ‖U (u t i) x‖ₑ ^ 2 := by
          apply lintegral_finsetSum; intro i _
          exact ((U_cont (hrd t ht i).int).enorm.measurable).pow_const 2
      _ ≤ ∑ _i : Fin n, ENNReal.ofReal |C| := by
          apply Finset.sum_le_sum; intro i _
          exact (U_L2 (hrd t ht i).int (hint2 i)).trans (ENNReal.ofReal_le_ofReal ((hC t ht i).trans (le_abs_self C)))
      _ = ENNReal.ofReal (n * |C|) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast]
      _ < _ := by
          rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]; linarith

end NSF
end

section
open MeasureTheory Set Filter Topology
open scoped ContDiff SchwartzMap FourierTransform LineDeriv
namespace NSF
open NavierStokes
variable {n : ℕ} {S : Set ℝ}

lemma sch_exists {u₀ : Vec n → Vec n} (h : IsInitialData u₀) : ∃ φ : Fin n → 𝓢(V n, ℂ), ∀ i x, φ i x = ((u₀ x i : ℝ) : ℂ) := by
  let f : 𝓢(V n, V n) := ⟨u₀, h.smooth, fun k m => by
    obtain ⟨C, hC⟩ := h.decay m k
    refine ⟨C, fun x => le_trans ?_ (hC x)⟩
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_nonneg x]) k⟩
  refine ⟨fun i => f.postcompCLM (Complex.ofRealCLM.comp (pj i)), fun i x => ?_⟩
  rw [SchwartzMap.postcompCLM_apply]
  rfl

lemma U_eq_inv (g : V n → ℂ) (x : V n) : U g x = 𝓕⁻ g x := by
  rw [Real.fourierInv_eq']; rfl

lemma ex_neg_right (ξ x : V n) : ex ξ (-x) = starRingEnd ℂ (ex ξ x) := by
  rw [← ex_neg]; unfold ex; rw [inner_neg_left, inner_neg_right]

/-- Fourier data of a real Schwartz field -/
lemma hat_conj {φ : 𝓢(V n, ℂ)} (hφ : ∀ x, starRingEnd ℂ (φ x) = φ x) (ξ : V n) :
    (𝓕 φ) (-ξ) = starRingEnd ℂ ((𝓕 φ) ξ) := by
  have e : ∀ ξ, (𝓕 φ) ξ = U φ (-ξ) := by
    intro ξ
    rw [U_eq_inv, Real.fourierInv_eq_fourier_neg, neg_neg]; rfl
  rw [e, e, neg_neg]
  unfold U
  rw [← integral_conj]
  congr 1; ext η
  rw [map_mul, hφ, ex_neg_right, Complex.conj_conj]

lemma hat_inv (φ : 𝓢(V n, ℂ)) (x : V n) : U (𝓕 φ : 𝓢(V n, ℂ)) x = φ x := by
  rw [U_eq_inv, ← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]

lemma hat_decay (φ : 𝓢(V n, ℂ)) (K : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ ξ, W K ξ * ‖φ ξ‖ ≤ B := by
  refine ⟨2 ^ K * (Finset.Iic (K, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) φ, by positivity, fun ξ => ?_⟩
  have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (K, 0)) le_rfl le_rfl φ ξ
  rwa [norm_iteratedFDeriv_zero] at this

lemma hat_deriv (φ : 𝓢(V n, ℂ)) (j : Fin n) (ξ : V n) :
    (𝓕 (∂_{(EuclideanSpace.single j (1:ℝ) : V n)} φ) : 𝓢(V n, ℂ)) ξ = md j ξ * (𝓕 φ : 𝓢(V n, ℂ)) ξ := by
  rw [SchwartzMap.fourier_lineDerivOp_eq]
  have ht : (fun x : V n => inner ℝ x (EuclideanSpace.single j (1:ℝ))).HasTemperateGrowth := by fun_prop
  rw [_root_.smul_apply, SchwartzMap.smulLeftCLM_apply_apply ht, EuclideanSpace.inner_single_right]
  unfold md
  simp only [smul_eq_mul, Complex.real_smul, conj_trivial, one_mul]
  push_cast; ring

/-- all the Fourier-side facts on the initial datum -/
structure FD (u₀ : Vec n → Vec n) (u0 : Fin n → V n → ℂ) : Prop where
  meas : ∀ i, Measurable (u0 i)
  conj : ∀ i ξ, u0 i (-ξ) = starRingEnd ℂ (u0 i ξ)
  inv : ∀ i x, U (u0 i) x = ((u₀ x i : ℝ) : ℂ)
  decay : ∀ K, ∃ B : ℝ, 0 ≤ B ∧ ∀ i ξ, W K ξ * ‖u0 i ξ‖ ≤ B
  div : ∀ ξ, ∑ i, md i ξ * u0 i ξ = 0
  planch : ∀ i, ∫ ξ, ‖u0 i ξ‖ ^ 2 = ∫ x, (u₀ x i) ^ 2
  planch' : ∀ i j, ∫ ξ, ‖md j ξ * u0 i ξ‖ ^ 2 = ∫ x, (fderiv ℝ u₀ x (e j) i) ^ 2

lemma FD_exists {u₀ : Vec n → Vec n} (h : IsInitialData u₀) : ∃ u0, FD u₀ u0 := by
  obtain ⟨φ, hφ⟩ := sch_exists h
  have hder : ∀ i j x, fderiv ℝ (φ i) x (e j) = ((fderiv ℝ u₀ x (e j) i : ℝ) : ℂ) := by
    intro i j x
    have h1 : HasFDerivAt u₀ (fderiv ℝ u₀ x) x := (h.smooth.differentiable (by simp) x).hasFDerivAt
    have h2 := (Complex.ofRealCLM.comp (pj i : V n →L[ℝ] ℝ)).hasFDerivAt.comp x h1
    have h3 : (φ i : V n → ℂ) = (Complex.ofRealCLM.comp (pj i : V n →L[ℝ] ℝ)) ∘ u₀ := by
      ext x; rw [hφ]; rfl
    rw [h3, h2.fderiv]; rfl
  refine ⟨fun i => (𝓕 (φ i) : 𝓢(V n, ℂ)), fun i => (SchwartzMap.continuous _).measurable, fun i ξ => ?_, fun i x => ?_, fun K => ?_, ?_, fun i => ?_, fun i j => ?_⟩
  · apply hat_conj; intro x; rw [hφ, Complex.conj_ofReal]
  · rw [hat_inv, hφ]
  · choose B hB hb using fun i => hat_decay (𝓕 (φ i) : 𝓢(V n, ℂ)) K
    exact ⟨∑ i, B i, Finset.sum_nonneg fun i _ => hB i, fun i ξ => (hb i ξ).trans
      (Finset.single_le_sum (fun i _ => hB i) (Finset.mem_univ i))⟩
  · intro ξ
    have h1 : ∑ i, ∂_{(EuclideanSpace.single i (1:ℝ) : V n)} (φ i) = (0 : 𝓢(V n, ℂ)) := by
      ext x
      rw [_root_.sum_apply]
      have : ∀ i, ∂_{(EuclideanSpace.single i (1:ℝ) : V n)} (φ i) x = ((fderiv ℝ u₀ x (e i) i : ℝ) : ℂ) := fun i => hder i i x
      simp_rw [this]
      rw [← Complex.ofReal_sum]
      have h2 := h.divFree x
      unfold NavierStokes.div at h2
      rw [h2]; rfl
    have h2 := congrArg (fun f : 𝓢(V n, ℂ) => (SchwartzMap.fourierTransformCLM ℂ f) ξ) h1
    simp only [map_sum, map_zero, _root_.sum_apply, SchwartzMap.fourierTransformCLM_apply, hat_deriv] at h2
    exact h2
  · rw [SchwartzMap.integral_norm_sq_fourier]
    congr 1; ext x; rw [hφ, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · simp_rw [← hat_deriv]
    rw [SchwartzMap.integral_norm_sq_fourier]
    congr 1; ext x
    have : ∂_{(EuclideanSpace.single j (1:ℝ) : V n)} (φ i) x = ((fderiv ℝ u₀ x (e j) i : ℝ) : ℂ) := hder i j x
    rw [this, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- scalar size of the datum -/
noncomputable def sz (u0 : Fin n → V n → ℂ) (ξ : V n) : ℝ := ∑ i, ‖u0 i ξ‖
noncomputable def am (u0 : Fin n → V n → ℂ) (ξ : V n) : ENNReal := ENNReal.ofReal (sz u0 ξ)

lemma sz_nonneg (u0 : Fin n → V n → ℂ) (ξ : V n) : 0 ≤ sz u0 ξ := Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma meas_sz {u0 : Fin n → V n → ℂ} (h : ∀ i, Measurable (u0 i)) : Measurable (sz u0) := by
  unfold sz; exact Finset.measurable_sum _ fun i _ => (h i).norm

lemma le_am (u0 : Fin n → V n → ℂ) (i : Fin n) (ξ : V n) : ‖u0 i ξ‖ₑ ≤ am u0 ξ := by
  rw [← ofReal_norm]; apply ENNReal.ofReal_le_ofReal
  exact Finset.single_le_sum (f := fun i => ‖u0 i ξ‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i)

lemma sz_decay {u0 : Fin n → V n → ℂ} (h : ∀ K, ∃ B : ℝ, 0 ≤ B ∧ ∀ i ξ, W K ξ * ‖u0 i ξ‖ ≤ B) (K : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ξ, W K ξ * sz u0 ξ ≤ B := by
  obtain ⟨B, hB, hb⟩ := h K
  refine ⟨n * B, by positivity, fun ξ => ?_⟩
  unfold sz; rw [Finset.mul_sum]
  calc _ ≤ ∑ _i : Fin n, B := Finset.sum_le_sum fun i _ => hb i ξ
    _ = _ := by simp

lemma am_rap {u0 : Fin n → V n → ℂ} (h : ∀ K, ∃ B : ℝ, 0 ≤ B ∧ ∀ i ξ, W K ξ * ‖u0 i ξ‖ ≤ B) : Rap (am u0) := by
  intro K
  obtain ⟨B, hB, hb⟩ := sz_decay h K
  refine ⟨B, hB, fun ξ => ?_⟩
  unfold am; rw [← ENNReal.ofReal_mul (W_pos _ _).le]; exact ENNReal.ofReal_le_ofReal (hb ξ)

lemma MajB.mono {κ c : ℝ} {a : V n → ENNReal} {S S' : Set ℝ} (h : MajB κ c a S') (hs : S ⊆ S') : MajB κ c a S := by
  intro K; obtain ⟨B, L, h1, h2, h3⟩ := h K
  exact ⟨B, L, h1, h2, fun k t ht => h3 k t (hs ht)⟩

lemma L2_of_decay {κ : ℝ} {q : QT n} {u0 : Fin n → V n → ℂ} {u : ℝ → Fin n → V n → ℂ} (h : Mild κ q u0 u S) (τ : ℝ) :
    ∃ C : ℝ, ∀ t ∈ S, t ≤ τ → ∀ i, ∫ ξ, ‖u t i ξ‖ ^ 2 ≤ C := by
  obtain ⟨B, hB, hb⟩ := h.decay (n+1) τ
  refine ⟨∫ ξ : V n, B * B * (W (n+1) ξ)⁻¹, fun t ht hτ i => ?_⟩
  apply integral_mono_of_nonneg (Eventually.of_forall fun ξ => by positivity) (W_int.const_mul _)
  refine Eventually.of_forall fun ξ => ?_
  have h1 := le_W_inv (hb t ht hτ i ξ)
  have h2 : ‖u t i ξ‖ ≤ B := h1.trans (mul_le_of_le_one_right hB (inv_le_one_of_one_le₀ (one_le_W _ _)))
  show ‖u t i ξ‖ ^ 2 ≤ _
  rw [sq]
  calc _ ≤ B * (B * (W (n+1) ξ)⁻¹) := mul_le_mul h2 h1 (norm_nonneg _) hB
    _ = _ := by ring

theorem local_exist {ν : ℝ} (hν : 0 < ν) {u₀ : Vec n → Vec n} (h : IsInitialData u₀) :
    ∃ T : ℝ, 0 < T ∧ ∃ (u : ℝ → Vec n → Vec n) (p : ℝ → Vec n → ℝ), IsSolutionOn ν u₀ u p (Ico 0 T) := by
  obtain ⟨u0, hF⟩ := FD_exists h
  have hκ : 0 < 4 * Real.pi ^ 2 * ν := by positivity
  have hq := qNS_QB n
  obtain ⟨B, hB, hb⟩ := am_rap hF.decay (n+1)
  obtain ⟨T, hT, hmaj⟩ := local_maj n hκ hq.c0 B hB
  have ham : Measurable (am u0) := (meas_sz hF.meas).ennreal_ofReal
  have hMB := (hmaj (am u0) ham (am_rap hF.decay) hb).mono (show Ico 0 T ⊆ Icc 0 T from fun x hx => ⟨hx.1, hx.2.le⟩)
  obtain ⟨u, hu, -⟩ := exists_mild hκ hq (TD_Ico T) measurableSet_Ico ham hF.meas hF.conj (le_am u0) hMB
  obtain ⟨C, hC⟩ := L2_of_decay hu T
  exact ⟨T, hT, assemble (TD'_Ico T) ⟨le_rfl, hT⟩ hu hF.inv hF.div ⟨C, fun t ht i => hC t ht ht.2.le i⟩⟩

end NSF
end

section
open MeasureTheory Set Filter Topology
namespace NSF
open NavierStokes
variable {n : ℕ}

noncomputable def rad (l : ℝ) (ξ : V n) : ℝ := (‖ξ‖ ^ 2)⁻¹ * (1 + (l * ‖ξ‖) ^ 2)⁻¹

lemma rad_bound : ∃ J : ℝ, 0 < J ∧ ∀ l : ℝ, 0 < l → ∫⁻ ξ : V 3, ENNReal.ofReal (rad l ξ) ≤ ENNReal.ofReal (J / l) := by
  set I := ∫ y in Ioi (0:ℝ), (1 + y ^ 2)⁻¹ with hI
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun y _ => by positivity
  set v := (volume : Measure (V 3)).real (Metric.ball 0 1) with hv
  have hv0 : 0 ≤ v := measureReal_nonneg
  refine ⟨3 * v * I + 1, by positivity, fun l hl => ?_⟩
  set f : ℝ → ℝ := fun y => (y ^ 2)⁻¹ * (1 + (l * y) ^ 2)⁻¹ with hf
  have hdim : Module.finrank ℝ (V 3) = 3 := by simp
  have hcong : ∀ y ∈ Ioi (0:ℝ), y ^ (Module.finrank ℝ (V 3) - 1) • f y = (1 + (l * y) ^ 2)⁻¹ := by
    intro y hy
    have hy' : y ≠ 0 := ne_of_gt hy
    rw [hdim, hf]; simp only [smul_eq_mul]
    rw [← mul_assoc, show 3 - 1 = 2 from rfl, mul_inv_cancel₀ (pow_ne_zero 2 hy'), one_mul]
  have hint1 : Integrable fun y : ℝ => (1 + (l * y) ^ 2)⁻¹ := integrable_inv_one_add_sq.comp_mul_left' hl.ne'
  have hint : Integrable (fun ξ : V 3 => f ‖ξ‖) := by
    rw [integrable_fun_norm_addHaar volume (f := f)]
    exact hint1.integrableOn.congr_fun (fun y hy => (hcong y hy).symm) measurableSet_Ioi
  have hval : ∫ ξ : V 3, f ‖ξ‖ = 3 * v * I / l := by
    rw [integral_fun_norm_addHaar volume f, setIntegral_congr_fun measurableSet_Ioi hcong, hdim]
    have := integral_comp_mul_left_Ioi (fun y : ℝ => (1 + y ^ 2)⁻¹) 0 hl
    rw [this, mul_zero]
    simp only [smul_eq_mul, nsmul_eq_mul]
    push_cast; ring
  have h2 : ∫⁻ ξ : V 3, ENNReal.ofReal (rad l ξ) = ENNReal.ofReal (∫ ξ : V 3, f ‖ξ‖) :=
    (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ξ => by
      show 0 ≤ (‖ξ‖ ^ 2)⁻¹ * (1 + (l * ‖ξ‖) ^ 2)⁻¹; positivity)).symm
  rw [h2, hval]
  apply ENNReal.ofReal_le_ofReal
  gcongr; linarith

lemma ptw {y b p : ℝ} (hp : 0 < p) : y * b ≤ (1/2) * (p * b ^ 2) + (1/2) * (y ^ 2 * p⁻¹) := by
  have : (1/2) * (p * b ^ 2) + (1/2) * (y ^ 2 * p⁻¹) - y * b = (1/2) * ((p * b - y) ^ 2 * p⁻¹) := by
    field_simp; ring
  have h2 : 0 ≤ (1/2) * ((p * b - y) ^ 2 * p⁻¹) := by positivity
  linarith

lemma small_alpha {J : ℝ} (hJ0 : 0 < J) (hJ : ∀ l : ℝ, 0 < l → ∫⁻ ξ : V 3, ENNReal.ofReal (rad l ξ) ≤ ENNReal.ofReal (J / l))
    {b : V 3 → ℝ} (hbm : Measurable b) {E G M : ℝ} (hE : 0 < E) (hG : 0 ≤ G) (hM : 0 < M) (hEG : E * G ≤ M ^ 4)
    (h1 : ∫⁻ ξ, ENNReal.ofReal (b ξ ^ 2) ≤ ENNReal.ofReal (3 * E))
    (h2 : ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ 2 * b ξ ^ 2) ≤ ENNReal.ofReal (3 * G)) :
    ∫⁻ ξ, Nm ξ * ENNReal.ofReal (b ξ) ≤ ENNReal.ofReal ((6 + J) / 2 * M) := by
  set ε := M / E with hε
  set l := E / M ^ 2 with hl
  have hε0 : 0 < ε := by positivity
  have hl0 : 0 < l := by positivity
  have hp : ∀ ξ : V 3, Nm ξ * ENNReal.ofReal (b ξ) ≤ ENNReal.ofReal (ε / 2) * ENNReal.ofReal (b ξ ^ 2) +
      ENNReal.ofReal (ε / 2 * l ^ 2) * ENNReal.ofReal (‖ξ‖ ^ 2 * b ξ ^ 2) + ENNReal.ofReal (ε⁻¹ / 2) * ENNReal.ofReal (rad l ξ) := by
    intro ξ
    have hr : 0 ≤ rad l ξ := by unfold rad; positivity
    unfold Nm
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have := ptw (y := ‖ξ‖⁻¹) (b := b ξ) (p := ε * (1 + (l * ‖ξ‖) ^ 2)) (by positivity)
    refine this.trans (le_of_eq ?_)
    unfold rad
    rw [mul_inv, inv_pow]; ring
  have m1 : Measurable fun ξ => ENNReal.ofReal (b ξ ^ 2) := (hbm.pow_const 2).ennreal_ofReal
  have m2 : Measurable fun ξ : V 3 => ENNReal.ofReal (‖ξ‖ ^ 2 * b ξ ^ 2) := ((measurable_norm.pow_const 2).mul (hbm.pow_const 2)).ennreal_ofReal
  calc _ ≤ _ := lintegral_mono hp
    _ = ENNReal.ofReal (ε / 2) * (∫⁻ ξ, ENNReal.ofReal (b ξ ^ 2)) +
      ENNReal.ofReal (ε / 2 * l ^ 2) * (∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ 2 * b ξ ^ 2)) +
      ENNReal.ofReal (ε⁻¹ / 2) * ∫⁻ ξ : V 3, ENNReal.ofReal (rad l ξ) := by
        have m12 : Measurable fun ξ : V 3 => ENNReal.ofReal (ε / 2) * ENNReal.ofReal (b ξ ^ 2) +
            ENNReal.ofReal (ε / 2 * l ^ 2) * ENNReal.ofReal (‖ξ‖ ^ 2 * b ξ ^ 2) := (m1.const_mul _).add (m2.const_mul _)
        rw [lintegral_add_left m12, lintegral_add_left (m1.const_mul _),
          lintegral_const_mul _ m1, lintegral_const_mul _ m2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (ε / 2) * ENNReal.ofReal (3 * E) + ENNReal.ofReal (ε / 2 * l ^ 2) * ENNReal.ofReal (3 * G) +
      ENNReal.ofReal (ε⁻¹ / 2) * ENNReal.ofReal (J / l) := by
        exact add_le_add (add_le_add (mul_le_mul_right h1 _) (mul_le_mul_right h2 _)) (mul_le_mul_right (hJ l hl0) _)
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have e1 : ε / 2 * (3 * E) = 3 / 2 * M := by rw [hε]; field_simp
        have e3 : ε⁻¹ / 2 * (J / l) = J / 2 * M := by rw [hε, hl]; field_simp
        have e2 : ε / 2 * l ^ 2 * (3 * G) ≤ 3 / 2 * M := by
          have : ε / 2 * l ^ 2 * (3 * G) = 3 / 2 * ((E * G) / M ^ 3) := by rw [hε, hl]; field_simp
          rw [this]
          have h3 : (E * G) / M ^ 3 ≤ M := by
            rw [div_le_iff₀ (by positivity)]; calc _ ≤ _ := hEG
              _ = _ := by ring
          linarith
        rw [e1, e3]; nlinarith

lemma sq_integrable {f : V n → ℝ} (hf : Continuous f) {C : ℝ} (h : ∀ x, W (n+1) x * |f x| ≤ C) :
    Integrable fun x => f x ^ 2 := by
  have hC : 0 ≤ C := le_trans (mul_nonneg (W_pos _ _).le (abs_nonneg _)) (h 0)
  refine ((W_int (n := n)).const_mul (C * C)).mono' (hf.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have h1 : |f x| ≤ C * (W (n+1) x)⁻¹ := le_W_inv (h x)
  have h2 : |f x| ≤ C := h1.trans (mul_le_of_le_one_right hC (inv_le_one_of_one_le₀ (one_le_W _ _)))
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, sq]
  calc _ ≤ C * (C * (W (n+1) x)⁻¹) := mul_le_mul h2 h1 (abs_nonneg _) hC
    _ = _ := by ring

lemma energy_eq {u₀ : Vec n → Vec n} (h : IsInitialData u₀) : ∫ x, ‖u₀ x‖ ^ 2 = ∑ i, ∫ x, (u₀ x i) ^ 2 := by
  obtain ⟨C, hC⟩ := h.decay 0 (n+1)
  rw [← integral_finsetSum]
  · congr 1; ext x; rw [EuclideanSpace.norm_sq_eq]; simp
  · intro i _
    apply sq_integrable ((pj i : V n →L[ℝ] ℝ).continuous.comp h.smooth.continuous) (C := C)
    intro x
    refine le_trans ?_ (hC x)
    rw [norm_iteratedFDeriv_zero]
    exact mul_le_mul_of_nonneg_left (abs_coord_le _ _) (W_pos _ _).le

lemma grad_eq {u₀ : Vec n → Vec n} (h : IsInitialData u₀) :
    ∫ x, gradNormSq u₀ x = ∑ j, ∑ i, ∫ x, (fderiv ℝ u₀ x (e j) i) ^ 2 := by
  obtain ⟨C, hC⟩ := h.decay 1 (n+1)
  have hi : ∀ j i, Integrable fun x => (fderiv ℝ u₀ x (e j) i) ^ 2 := by
    intro j i
    have hc : Continuous fun x => fderiv ℝ u₀ x (e j) := (h.smooth.continuous_fderiv (by simp)).clm_apply continuous_const
    apply sq_integrable ((pj i : V n →L[ℝ] ℝ).continuous.comp hc) (C := C)
    intro x
    refine le_trans ?_ (hC x)
    apply mul_le_mul_of_nonneg_left _ (W_pos _ _).le
    rw [norm_iteratedFDeriv_one]
    refine (abs_coord_le _ _).trans ?_
    refine ((fderiv ℝ u₀ x).le_opNorm _).trans ?_
    simp [e]
  simp_rw [← integral_finsetSum _ fun i _ => hi _ i]
  rw [← integral_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => hi j i]
  congr 1; ext x
  unfold gradNormSq
  apply Finset.sum_congr rfl; intro j _
  rw [EuclideanSpace.norm_sq_eq]; simp

lemma hat_sq_int {g : V n → ℂ} (hm : Measurable g) {B : ℝ} (hb : ∀ ξ, W (n+1) ξ * ‖g ξ‖ ≤ B) : Integrable fun ξ => ‖g ξ‖ ^ 2 := by
  have hB : 0 ≤ B := le_trans (mul_nonneg (W_pos _ _).le (norm_nonneg _)) (hb 0)
  refine ((W_int (n := n)).const_mul (B * B)).mono' (hm.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have h1 := le_W_inv (hb x)
  have h2 : ‖g x‖ ≤ B := h1.trans (mul_le_of_le_one_right hB (inv_le_one_of_one_le₀ (one_le_W _ _)))
  rw [Real.norm_of_nonneg (by positivity), sq]
  calc _ ≤ B * (B * (W (n+1) x)⁻¹) := mul_le_mul h2 h1 (norm_nonneg _) hB
    _ = _ := by ring

lemma sz_sq_le (u0 : Fin n → V n → ℂ) (ξ : V n) : sz u0 ξ ^ 2 ≤ n * ∑ i, ‖u0 i ξ‖ ^ 2 := by
  have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun i => ‖u0 i ξ‖)
  simpa [sz] using this

lemma FD.E_bound {u₀ : Vec n → Vec n} {u0 : Fin n → V n → ℂ} (h : IsInitialData u₀) (hF : FD u₀ u0) :
    ∫⁻ ξ, ENNReal.ofReal (sz u0 ξ ^ 2) ≤ ENNReal.ofReal (n * ∫ x, ‖u₀ x‖ ^ 2) := by
  obtain ⟨B, hB, hb⟩ := hF.decay (n+1)
  have hi : ∀ i, Integrable fun ξ => ‖u0 i ξ‖ ^ 2 := fun i => hat_sq_int (hF.meas i) (hb i)
  have hs : Integrable fun ξ => (n:ℝ) * ∑ i, ‖u0 i ξ‖ ^ 2 := (integrable_finsetSum _ fun i _ => hi i).const_mul _
  rw [energy_eq h]
  calc _ ≤ ∫⁻ ξ, ENNReal.ofReal (n * ∑ i, ‖u0 i ξ‖ ^ 2) := lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal (sz_sq_le u0 ξ)
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hs (Eventually.of_forall fun ξ => by positivity), integral_const_mul,
        integral_finsetSum _ fun i _ => hi i]
      simp_rw [hF.planch]

lemma FD.G_bound {u₀ : Vec n → Vec n} {u0 : Fin n → V n → ℂ} (h : IsInitialData u₀) (hF : FD u₀ u0) :
    ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ 2 * sz u0 ξ ^ 2) ≤ ENNReal.ofReal (n * ∫ x, gradNormSq u₀ x) := by
  obtain ⟨B, hB, hb⟩ := hF.decay (n+1+1)
  have hi : ∀ j i, Integrable fun ξ => ‖md j ξ * u0 i ξ‖ ^ 2 := by
    intro j i
    apply hat_sq_int ((meas_md j).mul (hF.meas i)) (B := 2 * Real.pi * B)
    intro ξ
    show W (n+1) ξ * ‖md j ξ * u0 i ξ‖ ≤ _
    rw [norm_mul]
    have h1 : ‖md j ξ‖ ≤ 2 * Real.pi * W 1 ξ := (norm_md_le j ξ).trans (by
      apply mul_le_mul_of_nonneg_left _ (by positivity); unfold W; linarith)
    have h2 := hb i ξ
    rw [← W_mul] at h2
    have := (W_pos (n+1) ξ).le
    calc _ ≤ W (n+1) ξ * ((2 * Real.pi * W 1 ξ) * ‖u0 i ξ‖) := by gcongr
      _ = 2 * Real.pi * (W (n+1) ξ * W 1 ξ * ‖u0 i ξ‖) := by ring
      _ ≤ _ := by gcongr
  have hs1 : ∀ j, Integrable fun ξ => ∑ i, ‖md j ξ * u0 i ξ‖ ^ 2 := fun j => integrable_finsetSum _ fun i _ => hi j i
  have hs : Integrable fun ξ => (n:ℝ) * ∑ j, ∑ i, ‖md j ξ * u0 i ξ‖ ^ 2 := (integrable_finsetSum _ fun j _ => hs1 j).const_mul _
  rw [grad_eq h]
  have hpt : ∀ ξ : V n, ‖ξ‖ ^ 2 * sz u0 ξ ^ 2 ≤ n * ∑ j, ∑ i, ‖md j ξ * u0 i ξ‖ ^ 2 := by
    intro ξ
    have e1 : ∑ j, ∑ i, ‖md j ξ * u0 i ξ‖ ^ 2 = 4 * Real.pi ^ 2 * (‖ξ‖ ^ 2 * ∑ i, ‖u0 i ξ‖ ^ 2) := by
      have : ∀ j, ‖md j ξ‖ ^ 2 = 4 * Real.pi ^ 2 * (ξ j * ξ j) := by
        intro j; unfold md
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
      simp_rw [norm_mul, mul_pow, this, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [← Finset.mul_sum, ← norm_sq_coord]; ring
    rw [e1]
    have hp : 1 ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have h0 : 0 ≤ (n:ℝ) * (‖ξ‖ ^ 2 * ∑ i, ‖u0 i ξ‖ ^ 2) := by positivity
    calc _ ≤ ‖ξ‖ ^ 2 * (n * ∑ i, ‖u0 i ξ‖ ^ 2) := mul_le_mul_of_nonneg_left (sz_sq_le u0 ξ) (sq_nonneg _)
      _ = 1 * (n * (‖ξ‖ ^ 2 * ∑ i, ‖u0 i ξ‖ ^ 2)) := by ring
      _ ≤ 4 * Real.pi ^ 2 * (n * (‖ξ‖ ^ 2 * ∑ i, ‖u0 i ξ‖ ^ 2)) := mul_le_mul_of_nonneg_right hp h0
      _ = _ := by ring
  calc _ ≤ ∫⁻ ξ, ENNReal.ofReal (n * ∑ j, ∑ i, ‖md j ξ * u0 i ξ‖ ^ 2) := lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal (hpt ξ)
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hs (Eventually.of_forall fun ξ => by positivity), integral_const_mul,
        integral_finsetSum _ fun j _ => hs1 j]
      simp_rw [integral_finsetSum _ fun i _ => hi _ i, hF.planch']

theorem global_of_small {ν : ℝ} (hν : 0 < ν) {u₀ : Vec 3 → Vec 3} {u0 : Fin 3 → V 3 → ℂ} (hF : FD u₀ u0) {α : ℝ} (hα : 0 ≤ α)
    (hsm : 8 * (((3:ℕ):ℝ) * (((3:ℕ):ℝ) * (4 * Real.pi))) * α ≤ 4 * Real.pi ^ 2 * ν)
    (h1 : ∫⁻ ξ, Nm ξ * am u0 ξ ≤ ENNReal.ofReal α) :
    ∃ (u : ℝ → Vec 3 → Vec 3) (p : ℝ → Vec 3 → ℝ), IsSolutionOn ν u₀ u p (Ici 0) := by
  have hκ : 0 < 4 * Real.pi ^ 2 * ν := by positivity
  have hq := qNS_QB 3
  have ham : Measurable (am u0) := (meas_sz hF.meas).ennreal_ofReal
  obtain ⟨B, hB, hb⟩ := am_rap hF.decay (3+1)
  obtain ⟨M, hM, hm⟩ := am_rap hF.decay 0
  obtain ⟨I, hI, hI'⟩ := I0_fin (n := 3)
  have hA := mass_of_W hB hI' hb
  have hA0 : 0 ≤ B * I := by positivity
  have hm' : ∀ ξ, am u0 ξ ≤ ENNReal.ofReal M := by
    intro ξ; simpa only [W, pow_zero, ENNReal.ofReal_one, one_mul] using hm ξ
  have hsmall := small_maj hκ hq.c0 hα hA0 hM hsm ham h1 hA hm'
  have hMB : MajB (4 * Real.pi ^ 2 * ν) (((3:ℕ):ℝ) * (((3:ℕ):ℝ) * (4 * Real.pi))) (am u0) (Ici 0) :=
    persist hκ hq.c0 TD_Ici ham (am_rap hF.decay) (A := 2 * (B * I)) (by positivity) fun k t ht => (hsmall k).1 t ht
  obtain ⟨u, hu, hlim⟩ := exists_mild hκ hq TD_Ici measurableSet_Ici ham hF.meas hF.conj (le_am u0) hMB
  refine assemble TD'_Ici (mem_Ici.2 le_rfl) hu hF.inv hF.div ⟨2 * M * (2 * (B * I)), fun t ht i => ?_⟩
  have b1 : ∀ ξ, ‖u t i ξ‖ₑ ≤ ENNReal.ofReal (2 * M) := by
    intro ξ
    refine le_of_tendsto ((hlim t ht i ξ).enorm) (Eventually.of_forall fun k => ?_)
    exact (pic_le_maj _ hq (le_am u0) k t i ξ).trans ((hsmall k).2 t ht ξ)
  have b2 : ∫⁻ ξ, ‖u t i ξ‖ₑ ≤ ENNReal.ofReal (2 * (B * I)) := by
    have e : ∀ ξ, ‖u t i ξ‖ₑ = liminf (fun k => ‖pic (4 * Real.pi ^ 2 * ν) (qNS 3) u0 k t i ξ‖ₑ) atTop :=
      fun ξ => ((hlim t ht i ξ).enorm).liminf_eq.symm
    simp_rw [e]
    refine (lintegral_liminf_le fun k => (slice (measurable_pic _ hq hF.meas k i) t).enorm).trans ?_
    apply liminf_le_of_le (by isBoundedDefault)
    intro b hb
    obtain ⟨k, hk⟩ := hb.exists
    exact hk.trans ((lintegral_mono fun ξ => pic_le_maj _ hq (le_am u0) k t i ξ).trans ((hsmall k).1 t ht))
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ξ => by positivity)
    ((slice (hu.meas i) t).norm.pow_const 2).aestronglyMeasurable]
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  calc _ ≤ ∫⁻ ξ, ENNReal.ofReal (2 * M) * ‖u t i ξ‖ₑ := by
        apply lintegral_mono; intro ξ
        show ENNReal.ofReal (‖u t i ξ‖ ^ 2) ≤ _
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, sq]
        exact mul_le_mul_left (b1 ξ) _
    _ = ENNReal.ofReal (2 * M) * ∫⁻ ξ, ‖u t i ξ‖ₑ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by
        rw [ENNReal.ofReal_mul (p := 2 * M) (q := 2 * (B * I)) (by positivity)]; exact mul_le_mul_right b2 _

theorem small_data : ∃ c : ℝ, 0 < c ∧ ∀ (ν : ℝ), 0 < ν → ∀ (u₀ : Vec 3 → Vec 3), IsInitialData u₀ →
      (∫ x, ‖u₀ x‖ ^ 2) * (∫ x, gradNormSq u₀ x) ≤ c * ν ^ 4 →
      ∃ (u : ℝ → Vec 3 → Vec 3) (p : ℝ → Vec 3 → ℝ), IsSolution ν u₀ u p := by
  obtain ⟨J, hJ, hJ'⟩ := rad_bound
  have hpi := Real.pi_pos
  set c3 : ℝ := ((3:ℕ):ℝ) * (((3:ℕ):ℝ) * (4 * Real.pi)) with hc3
  have hc : 0 < c3 := by positivity
  set μ := Real.pi ^ 2 / (c3 * (6 + J)) with hμ
  have hμ0 : 0 < μ := by positivity
  refine ⟨μ ^ 4, by positivity, fun ν hν u₀ h hsm => ?_⟩
  obtain ⟨u0, hF⟩ := FD_exists h
  set E := ∫ x, ‖u₀ x‖ ^ 2 with hE
  set G := ∫ x, gradNormSq u₀ x with hG
  have hE0 : 0 ≤ E := integral_nonneg fun x => by positivity
  have hG0 : 0 ≤ G := integral_nonneg fun x => Finset.sum_nonneg fun j _ => by positivity
  have hM : 0 < μ * ν := by positivity
  have hsm' : E * G ≤ (μ * ν) ^ 4 := by rw [mul_pow]; exact hsm
  obtain ⟨E', hE', hEE', hE'G⟩ : ∃ E' : ℝ, 0 < E' ∧ E ≤ E' ∧ E' * G ≤ (μ * ν) ^ 4 := by
    rcases hE0.lt_or_eq with h1 | h1
    · exact ⟨E, h1, le_rfl, hsm'⟩
    · refine ⟨(μ * ν) ^ 4 / (G + 1), by positivity, by rw [← h1]; positivity, ?_⟩
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have : 0 < (μ * ν) ^ 4 := by positivity
      nlinarith
  have hα := small_alpha hJ hJ' (b := sz u0) (meas_sz hF.meas) hE' hG0 hM hE'G
    ((hF.E_bound h).trans (ENNReal.ofReal_le_ofReal (by push_cast; linarith)))
    ((hF.G_bound h).trans (ENNReal.ofReal_le_ofReal (by push_cast; linarith)))
  refine global_of_small hν hF (α := (6 + J) / 2 * (μ * ν)) (by positivity) ?_ hα
  apply le_of_eq
  rw [← hc3, hμ]; field_simp; ring

end NSF
end

section
open MeasureTheory Set Filter Topology
namespace NSF
variable {n : ℕ} {S : Set ℝ}

/-! ### singular time integrals and local existence in terms of the `L¹` norm -/

lemma lint_sing {l t : ℝ} (hl : 0 < l) :
    ∫⁻ s in Ioo 0 t, ENNReal.ofReal ((t - s) ^ ((1/2:ℝ) - 1) * Real.exp (-(l * (t - s)))) ≤ ENNReal.ofReal (2 / √l) := by
  set g : ℝ → ENNReal := fun x => ENNReal.ofReal (x ^ ((1/2:ℝ) - 1) * Real.exp (-(l * x))) with hg
  have h1 : ∫⁻ s in Ioo 0 t, g (t - s) = ∫⁻ s in Ioo 0 t, g s := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
      ← lintegral_sub_left_eq_self ((Ioo 0 t).indicator g) t]
    apply lintegral_congr; intro s
    by_cases hs : s ∈ Ioo 0 t
    · have hs' : t - s ∈ Ioo 0 t := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      rw [indicator_of_mem hs, indicator_of_mem hs']
    · have hs' : t - s ∉ Ioo 0 t := fun h => hs ⟨by linarith [h.2], by linarith [h.1]⟩
      rw [indicator_of_notMem hs, indicator_of_notMem hs']
  have hval := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1/2) (r := l) (by norm_num) hl
  have hpos : 0 < (1 / l) ^ (1/2:ℝ) * Real.Gamma (1/2) := mul_pos (by positivity) (Real.Gamma_pos_of_pos (by norm_num))
  have hint : IntegrableOn (fun x : ℝ => x ^ ((1/2:ℝ) - 1) * Real.exp (-(l * x))) (Ioi 0) := by
    by_contra hcon
    rw [integral_undef hcon] at hval
    exact absurd hval hpos.ne
  calc _ = ∫⁻ s in Ioo 0 t, g s := h1
    _ ≤ ∫⁻ s in Ioi (0:ℝ), g s := lintegral_mono_set fun x hx => hx.1
    _ = ENNReal.ofReal ((1 / l) ^ (1/2:ℝ) * Real.Gamma (1/2)) := by
        rw [← hval, ofReal_integral_eq_lintegral_ofReal hint]
        exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => by
          have : (0:ℝ) < x := hx
          show 0 ≤ x ^ ((1/2:ℝ) - 1) * Real.exp (-(l * x)); positivity)
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div, div_eq_mul_inv, mul_comm]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_lt_four]

lemma ker_sqrt {κ τ : ℝ} (hκ : 0 < κ) (hτ : 0 < τ) (ξ : V n) : ‖ξ‖ * ker κ τ ξ ≤ (√κ)⁻¹ * τ ^ ((1/2:ℝ) - 1) := by
  have e : τ ^ ((1/2:ℝ) - 1) = (√τ)⁻¹ := by
    rw [show (1/2:ℝ) - 1 = -(1/2) by norm_num, Real.rpow_neg hτ.le, ← Real.sqrt_eq_rpow]
  rw [e, ← mul_inv]
  have hk : 0 < √κ * √τ := by positivity
  set y := √κ * √τ * ‖ξ‖ with hy
  have hy2 : y ^ 2 = κ * τ * ‖ξ‖ ^ 2 := by
    rw [hy, mul_pow, mul_pow, Real.sq_sqrt hκ.le, Real.sq_sqrt hτ.le]
  have h1 : y ≤ Real.exp (y ^ 2) := by nlinarith [Real.add_one_le_exp (y ^ 2), sq_nonneg (y - 1)]
  have h2 : y * ker κ τ ξ ≤ 1 := by
    unfold ker; rw [← hy2, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; exact h1
  calc ‖ξ‖ * ker κ τ ξ = (√κ * √τ)⁻¹ * (y * ker κ τ ξ) := by rw [hy]; field_simp
    _ ≤ (√κ * √τ)⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := mul_one _

/-- the time of existence depends only on the `L¹` norm of the datum -/
lemma local_maj' (n : ℕ) {κ c : ℝ} (hκ : 0 < κ) (hc : 0 ≤ c) (A : ℝ) (hA : 0 ≤ A) :
    ∃ T : ℝ, 0 < T ∧ ∀ a : V n → ENNReal, Measurable a → Rap a →
      (∫⁻ ξ, a ξ ≤ ENNReal.ofReal A) → MajB κ c a (Icc 0 T) := by
  set D := 8 * Real.exp 1 * c * A * (√κ)⁻¹ + 1 with hD
  have hsκ : 0 < √κ := Real.sqrt_pos.2 hκ
  have hD0 : 0 < D := by positivity
  set l := D ^ 2 with hl
  have hl0 : 0 < l := by positivity
  have hsl : √l = D := Real.sqrt_sq hD0.le
  have hS : TD (Icc 0 (1 / l)) := fun _ ht => ⟨ht.1, fun _ hs => ⟨hs.1, hs.2.trans ht.2⟩⟩
  refine ⟨1 / l, by positivity, fun a ham ha haA => ?_⟩
  refine persist hκ hc hS ham ha (A := 2 * A) (by positivity) fun k => ?_
  induction k with
  | zero => intro t _; simp [maj]
  | succ k ih =>
    intro t ht
    have hC := meas_conv_maj κ c ham k
    have hsub : ∀ s ∈ Ioo 0 t, s ∈ Icc 0 (1 / l) := fun s hs => (hS t ht).2 ⟨hs.1.le, hs.2.le⟩
    have h1 : ∫⁻ ξ, ENNReal.ofReal (ker κ t ξ) * a ξ ≤ ENNReal.ofReal A := by
      refine le_trans (lintegral_mono fun ξ => ?_) haA
      exact (mul_le_mul_left (ofker_le_one hκ.le ht.1 ξ) _).trans (le_of_eq (one_mul _))
    have hG : Measurable (Function.uncurry fun (ξ : V n) (s : ℝ) => ENNReal.ofReal (c * ‖ξ‖ * ker κ (t - s) ξ) *
        lconv (maj κ c a k s) (maj κ c a k s) ξ) := by
      apply Measurable.mul
      · unfold ker; fun_prop
      · exact hC.comp measurable_swap
    have h2 : ∫⁻ ξ, ∫⁻ s in Ioo 0 t, ENNReal.ofReal (c * ‖ξ‖ * ker κ (t - s) ξ) *
        lconv (maj κ c a k s) (maj κ c a k s) ξ ≤ ENNReal.ofReal A := by
      rw [lintegral_lintegral_swap hG.aemeasurable]
      calc _ ≤ ∫⁻ s in Ioo 0 t, ENNReal.ofReal (c * (√κ)⁻¹ * (Real.exp 1 * (2 * A * (2 * A)))) *
            ENNReal.ofReal ((t - s) ^ ((1/2:ℝ) - 1) * Real.exp (-(l * (t - s)))) := by
            apply setLIntegral_mono' measurableSet_Ioo
            intro s hs
            have hts : 0 < t - s := by linarith [hs.2]
            have hr : 0 ≤ (t - s) ^ ((1/2:ℝ) - 1) := by positivity
            have hexp : 1 ≤ Real.exp 1 * Real.exp (-(l * (t - s))) := by
              rw [← Real.exp_add]; apply Real.one_le_exp
              have h3 : t - s ≤ 1 / l := by linarith [hs.1, ht.2]
              rw [le_div_iff₀ hl0] at h3; linarith
            calc _ ≤ ∫⁻ ξ, ENNReal.ofReal (c * ((√κ)⁻¹ * (t - s) ^ ((1/2:ℝ) - 1))) *
                  lconv (maj κ c a k s) (maj κ c a k s) ξ := by
                  apply lintegral_mono; intro ξ
                  apply mul_le_mul_left; apply ENNReal.ofReal_le_ofReal
                  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (ker_sqrt hκ hts ξ) hc
              _ = ENNReal.ofReal (c * ((√κ)⁻¹ * (t - s) ^ ((1/2:ℝ) - 1))) *
                  ((∫⁻ ξ, maj κ c a k s ξ) * ∫⁻ ξ, maj κ c a k s ξ) := by
                  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                    lintegral_lconv (measurable_maj' κ c ham k s) (measurable_maj' κ c ham k s)]
              _ ≤ ENNReal.ofReal (c * ((√κ)⁻¹ * (t - s) ^ ((1/2:ℝ) - 1))) *
                  (ENNReal.ofReal (2 * A) * ENNReal.ofReal (2 * A)) :=
                  mul_le_mul_right (mul_le_mul' (ih s (hsub s hs)) (ih s (hsub s hs))) _
              _ ≤ _ := by
                  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
                    ← ENNReal.ofReal_mul (by positivity)]
                  apply ENNReal.ofReal_le_ofReal
                  have hq : 0 ≤ c * (√κ)⁻¹ * (2 * A * (2 * A)) * (t - s) ^ ((1/2:ℝ) - 1) := by positivity
                  calc _ = c * (√κ)⁻¹ * (2 * A * (2 * A)) * (t - s) ^ ((1/2:ℝ) - 1) * 1 := by ring
                    _ ≤ c * (√κ)⁻¹ * (2 * A * (2 * A)) * (t - s) ^ ((1/2:ℝ) - 1) * (Real.exp 1 * Real.exp (-(l * (t - s)))) :=
                      mul_le_mul_of_nonneg_left hexp hq
                    _ = _ := by ring
        _ ≤ ENNReal.ofReal (c * (√κ)⁻¹ * (Real.exp 1 * (2 * A * (2 * A)))) * ENNReal.ofReal (2 / √l) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; exact mul_le_mul_right (lint_sing hl0) _
        _ ≤ _ := by
            rw [← ENNReal.ofReal_mul (by positivity), hsl]
            apply ENNReal.ofReal_le_ofReal
            rw [← mul_div_assoc, div_le_iff₀ hD0, hD]
            nlinarith
    have hm1 : Measurable fun ξ => ENNReal.ofReal (ker κ t ξ) * a ξ :=
      Measurable.mul (by unfold ker; fun_prop) ham
    show ∫⁻ ξ, (ENNReal.ofReal (ker κ t ξ) * a ξ + ∫⁻ s in Ioo 0 t, ENNReal.ofReal (c * ‖ξ‖ * ker κ (t - s) ξ) *
        lconv (maj κ c a k s) (maj κ c a k s) ξ) ≤ _
    rw [lintegral_add_left hm1, two_mul, ENNReal.ofReal_add hA hA]
    exact add_le_add h1 h2

/-! ### energy identities on the Fourier side -/

lemma cconv0_comm (f g : V n → ℂ) : cconv f g 0 = cconv g f 0 := by
  unfold cconv; rw [← integral_neg_eq_self]; congr 1; ext η; simp [mul_comm]

lemma cconv_comm (f g : V n → ℂ) (ξ : V n) : cconv f g ξ = cconv g f ξ := by
  unfold cconv; rw [← integral_sub_left_eq_self _ volume ξ]; congr 1; ext η
  rw [mul_comm]; congr 2; abel

lemma cconv_self {θ : V n → ℂ} (h : ∀ ξ, θ (-ξ) = starRingEnd ℂ (θ ξ)) : cconv θ θ 0 = ((∫ ξ, ‖θ ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  unfold cconv; congr 1; ext η
  rw [zero_sub, h, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma cconv_add_left {f g h : V n → ℂ} (hf : RD f) (hg : RD g) (hh : RD h) (ξ : V n) :
    cconv (fun ξ => f ξ + g ξ) h ξ = cconv f h ξ + cconv g h ξ := by
  unfold cconv; rw [← integral_add (hf.convint hh ξ) (hg.convint hh ξ)]; congr 1; ext η; ring
lemma cconv_smul_left (c : ℂ) (f h : V n → ℂ) (ξ : V n) :
    cconv (fun ξ => c * f ξ) h ξ = c * cconv f h ξ := by
  unfold cconv; rw [← integral_const_mul]; congr 1; ext η; ring
lemma cconv_sum_left {f : Fin n → V n → ℂ} {h : V n → ℂ} (hf : ∀ j, RD (f j)) (hh : RD h) (ξ : V n) :
    cconv (fun ξ => ∑ j, f j ξ) h ξ = ∑ j, cconv (f j) h ξ := by
  unfold cconv; rw [← integral_finsetSum _ fun j _ => (hf j).convint hh ξ]; congr 1; ext η; rw [Finset.sum_mul]
lemma cconv_zero_left (h : V n → ℂ) (ξ : V n) : cconv (fun _ => 0) h ξ = 0 := by simp [cconv]

lemma RD.bdd {f : V n → ℂ} (hf : RD f) : ∃ B : ℝ, 0 ≤ B ∧ ∀ ξ, ‖f ξ‖ ≤ B := by
  obtain ⟨B, hB, hb, -⟩ := R0.sup hf 0
  exact ⟨B, hB, fun ξ => hb 0 (mem_Ici.2 le_rfl) le_rfl ξ⟩

lemma RD.negg {f : V n → ℂ} (hf : RD f) : RD (fun ξ => f (-ξ)) :=
  ⟨fun t ht => (hf.meas t ht).comp measurable_neg, fun K τ => by
    obtain ⟨B, hB, hb⟩ := hf.decay K τ
    refine ⟨B, hB, fun t ht hτ ξ => ?_⟩
    have := hb t ht hτ (-ξ)
    unfold W at *; rwa [norm_neg] at this⟩

lemma RD.mulbdd {f g : V n → ℂ} (hf : RD f) (hg : RD g) (η : V n) : Integrable fun ξ => f ξ * g (ξ - η) := by
  obtain ⟨B, hB, hb⟩ := hg.bdd
  have hgm : Measurable g := hg.meas 0 (mem_Ici.2 le_rfl)
  refine (hf.int.norm.mul_const B).mono' (hf.int.aestronglyMeasurable.mul
    (hgm.comp (measurable_id.sub_const η)).aestronglyMeasurable) (Eventually.of_forall fun ξ => ?_)
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)

/-- one derivative moved around -/
lemma tri_I {θ : V n → ℂ} (hθ : RD θ) (j : Fin n) (η : V n) :
    2 * ∫ ξ, (md j ξ * θ (-ξ)) * θ (ξ - η) = md j η * ∫ ξ, θ (-ξ) * θ (ξ - η) := by
  have i1 : Integrable fun ξ => (md j ξ * θ (-ξ)) * θ (ξ - η) := RD.mulbdd (hθ.negg.dm j) hθ η
  have i2 : Integrable fun ξ => θ (-ξ) * θ (ξ - η) := RD.mulbdd hθ.negg hθ η
  have h1 : ∫ ξ, (md j ξ * θ (-ξ)) * θ (ξ - η) = md j η * (∫ ξ, θ (-ξ) * θ (ξ - η)) - ∫ ξ, (md j ξ * θ (-ξ)) * θ (ξ - η) := by
    conv_lhs => rw [← integral_sub_left_eq_self _ volume η]
    rw [← integral_const_mul, ← integral_sub (i2.const_mul _) i1]
    congr 1; ext ξ
    have e : md j (η - ξ) = md j η - md j ξ := by
      rw [sub_eq_add_neg, md_add]; unfold md; simp only [PiLp.neg_apply]; push_cast; ring
    rw [e, show -(η - ξ) = ξ - η by abel, show η - ξ - η = -ξ by abel]; ring
  linear_combination h1

lemma tri {θ : V n → ℂ} (hθ : RD θ) {v : Fin n → V n → ℂ} (hv : ∀ j, RD (v j)) (hd : ∀ ξ, ∑ j, md j ξ * v j ξ = 0) :
    cconv (fun ξ => ∑ j, Dm j (cconv (v j) θ) ξ) θ 0 = 0 := by
  have hr : ∀ j, RD (Dm j (cconv (v j) θ)) := fun j => ((hv j).conv hθ).dm j
  rw [cconv_sum_left hr hθ]
  have key : ∀ j, cconv (Dm j (cconv (v j) θ)) θ 0 = ∫ η, v j η * ∫ ξ, (md j ξ * θ (-ξ)) * θ (ξ - η) := by
    intro j
    obtain ⟨B, hB, hb⟩ := hθ.bdd
    have hθm : Measurable θ := hθ.meas 0 (mem_Ici.2 le_rfl)
    have hvm : Measurable (v j) := (hv j).meas 0 (mem_Ici.2 le_rfl)
    have hd1 : Integrable fun ξ => md j ξ * θ (-ξ) := (hθ.negg.dm j).int
    unfold cconv Dm
    simp_rw [← integral_const_mul, ← integral_mul_const]
    rw [integral_integral_swap]
    · congr 1; ext η; congr 1; ext ξ; rw [zero_sub]; ring
    · have h1 : Integrable (fun p : V n × V n => (‖md j p.1 * θ (-p.1)‖ * ‖v j p.2‖) * B) (volume.prod volume) :=
        (hd1.norm.mul_prod (hv j).int.norm).mul_const B
      refine h1.mono' ?_ (Eventually.of_forall fun p => ?_)
      · apply Measurable.aestronglyMeasurable
        show Measurable fun p : V n × V n => md j p.1 * (v j p.2 * θ (p.1 - p.2)) * θ (0 - p.1)
        exact (((meas_md j).comp measurable_fst).mul ((hvm.comp measurable_snd).mul
          (hθm.comp (measurable_fst.sub measurable_snd)))).mul (hθm.comp (measurable_const.sub measurable_fst))
      · show ‖md j p.1 * (v j p.2 * θ (p.1 - p.2)) * θ (0 - p.1)‖ ≤ _
        rw [zero_sub, show md j p.1 * (v j p.2 * θ (p.1 - p.2)) * θ (-p.1) =
          (md j p.1 * θ (-p.1)) * v j p.2 * θ (p.1 - p.2) by ring, norm_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left (hb _) (by positivity)
  simp_rw [key]
  have hQ : ∀ j, ∀ η, v j η * ∫ ξ, (md j ξ * θ (-ξ)) * θ (ξ - η) =
      (1/2) * ((md j η * v j η) * ∫ ξ, θ (-ξ) * θ (ξ - η)) := by
    intro j η; linear_combination (1/2) * v j η * tri_I hθ j η
  have hint : ∀ j, Integrable fun η => v j η * ∫ ξ, (md j ξ * θ (-ξ)) * θ (ξ - η) := by
    intro j
    obtain ⟨B, hB, hb⟩ := hθ.bdd
    have hθm : Measurable θ := hθ.meas 0 (mem_Ici.2 le_rfl)
    have hd1 : Integrable fun ξ => md j ξ * θ (-ξ) := (hθ.negg.dm j).int
    refine ((hv j).int.norm.mul_const (∫ ξ, ‖md j ξ * θ (-ξ)‖ * B)).mono' ?_ (Eventually.of_forall fun η => ?_)
    · apply (hv j).int.aestronglyMeasurable.mul
      apply StronglyMeasurable.aestronglyMeasurable
      apply StronglyMeasurable.integral_prod_right' (f := fun p : V n × V n => (md j p.2 * θ (-p.2)) * θ (p.2 - p.1))
      apply Measurable.stronglyMeasurable
      exact (((meas_md j).comp measurable_snd).mul (hθm.comp measurable_snd.neg)).mul (hθm.comp (measurable_snd.sub measurable_fst))
    · rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply norm_integral_le_of_norm_le (hd1.norm.mul_const B) (Eventually.of_forall fun ξ => ?_)
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  rw [← integral_finsetSum _ fun j _ => hint j]
  simp_rw [hQ]
  apply integral_eq_zero_of_ae
  refine Eventually.of_forall fun η => ?_
  show ∑ j, (1/2 : ℂ) * ((md j η * v j η) * ∫ ξ, θ (-ξ) * θ (ξ - η)) = 0
  rw [← Finset.mul_sum, ← Finset.sum_mul, hd, zero_mul, mul_zero]

/-- abstract energy inequality -/
lemma energy_mono (hS : TD' S) {ι : Type} [Fintype ι] {θ N : ι → ℝ → V n → ℂ} {κ : ℝ} (hκ : 0 ≤ κ)
    (h1 : ∀ i, R0 S (θ i)) (h2 : ∀ i, R0 S (N i))
    (hc : ∀ i, ∀ t ∈ S, ∀ ξ, θ i t (-ξ) = starRingEnd ℂ (θ i t ξ))
    (hd : ∀ i, ∀ t ∈ S, ∀ ξ, HasDerivWithinAt (fun s => θ i s ξ) (-(κ * ‖ξ‖^2 : ℝ) * θ i t ξ + N i t ξ) S t)
    (h0 : ∀ t ∈ S, ∑ i, cconv (N i t) (θ i t) 0 = 0) {t : ℝ} (ht : t ∈ S) :
    ∑ i, ∫ ξ, ‖θ i t ξ‖ ^ 2 ≤ ∑ i, ∫ ξ, ‖θ i 0 ξ‖ ^ 2 := by
  have hl : ∀ i, R0 S (fun t ξ => (-(κ * ‖ξ‖^2 : ℝ) : ℂ) * θ i t ξ) := fun i => Rk.mul (k := 0) (mul_lap κ) (h1 i)
  have hD : ∀ i, R0 S (fun t ξ => (-(κ * ‖ξ‖^2 : ℝ) : ℂ) * θ i t ξ + N i t ξ) := fun i => (hl i).add (h2 i)
  set G : ℝ → ℝ := fun t => (∑ i, cconv (θ i t) (θ i t) 0).re with hG
  have hGe : ∀ t ∈ S, G t = ∑ i, ∫ ξ, ‖θ i t ξ‖ ^ 2 := by
    intro t ht
    rw [hG]; simp only
    rw [Finset.sum_congr rfl fun i _ => cconv_self (hc i t ht), ← Complex.ofReal_sum, Complex.ofReal_re]
  set D : ℝ → ℝ := fun t => ∑ i, 2 * -(κ * ∫ ξ, ‖ξ‖ ^ 2 * ‖θ i t ξ‖ ^ 2) with hDd
  have hder : ∀ t ∈ S, HasDerivWithinAt G (D t) S t := by
    intro t ht
    have a1 := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
      cconv_deriv hS (h1 i) (h1 i) (hD i) (hD i) (hd i) (hd i) ht 0
    have a2 := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t a1
    refine a2.congr_deriv ?_
    have e1 : ∀ i, cconv (fun ξ => (-(κ * ‖ξ‖^2 : ℝ) : ℂ) * θ i t ξ) (θ i t) 0 = ((-(κ * ∫ ξ, ‖ξ‖ ^ 2 * ‖θ i t ξ‖ ^ 2) : ℝ) : ℂ) := by
      intro i
      rw [← integral_const_mul, ← integral_neg, ← integral_complex_ofReal]
      unfold cconv; congr 1; ext ξ
      rw [zero_sub, hc i t ht, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    have e2 : ∀ i, cconv (fun ξ => (-(κ * ‖ξ‖^2 : ℝ) : ℂ) * θ i t ξ + N i t ξ) (θ i t) 0 +
        cconv (θ i t) (fun ξ => (-(κ * ‖ξ‖^2 : ℝ) : ℂ) * θ i t ξ + N i t ξ) 0 =
        ((2 * -(κ * ∫ ξ, ‖ξ‖ ^ 2 * ‖θ i t ξ‖ ^ 2) : ℝ) : ℂ) + 2 * cconv (N i t) (θ i t) 0 := by
      intro i
      rw [cconv0_comm (θ i t), cconv_add_left ((hl i).rd ht) ((h2 i).rd ht) ((h1 i).rd ht), e1]
      push_cast; ring
    show (∑ i, _ : ℂ).re = _
    rw [Finset.sum_congr rfl fun i _ => e2 i, Finset.sum_add_distrib, ← Finset.mul_sum, h0 t ht, mul_zero, add_zero,
      ← Complex.ofReal_sum, Complex.ofReal_re]
  have hDn : ∀ t, D t ≤ 0 := by
    intro t; apply Finset.sum_nonpos; intro i _
    have : 0 ≤ ∫ ξ, ‖ξ‖ ^ 2 * ‖θ i t ξ‖ ^ 2 := integral_nonneg fun ξ => by positivity
    have := mul_nonneg hκ this
    linarith
  have hanti : AntitoneOn G S := by
    apply antitoneOn_of_deriv_nonpos hS.convex (fun t ht => (hder t ht).continuousWithinAt)
    · intro t ht
      exact ((hder t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.1 ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [((hder t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.1 ht)).deriv]; exact hDn t
  have h0S : (0:ℝ) ∈ S := (hS t ht).2.1 ⟨le_rfl, (hS t ht).1⟩
  rw [← hGe t ht, ← hGe 0 h0S]
  exact hanti h0S ht (hS t ht).1

/-- energy inequality for mild solutions -/
lemma Mild.energy {κ : ℝ} (hκ : 0 ≤ κ) {u0 : Fin n → V n → ℂ} {u : ℝ → Fin n → V n → ℂ} (hM : Mild κ (qNS n) u0 u S)
    (hS : TD' S) (hdiv : ∀ ξ, ∑ i, md i ξ * u0 i ξ = 0) {t : ℝ} (ht : t ∈ S) :
    ∑ i, ∫ ξ, ‖u t i ξ‖ ^ 2 ≤ ∑ i, ∫ ξ, ‖u 0 i ξ‖ ^ 2 := by
  have hq := qNS_QB n
  have hRk : ∀ i k, Rk S k (fun t => u t i) := fun i k => hM.smooth hq hS k i
  have hN : ∀ i, R0 S (fun t ξ => NL (qNS n) (u t) (u t) i ξ) := fun i => NL_Rk hq hS (k := 0) (fun i => hRk i 0) i
  apply energy_mono hS (θ := fun i t => u t i) (N := fun i t ξ => NL (qNS n) (u t) (u t) i ξ) hκ (fun i => hM.r0 i) hN
    (fun i t ht ξ => hM.conj t ht i ξ) (fun i t ht ξ => hM.deriv hq hS i ξ ht) _ ht
  intro t ht
  have hrd : ∀ i, RD (u t i) := fun i => (hM.r0 i).rd ht
  have hd := hat_div hM hS hdiv ht
  have r1 : ∀ i, RD (fun ξ => ∑ j, Dm j (cconv (u t j) (u t i)) ξ) := fun i =>
    Rk.sum (S := Ici 0) (k := 0) _ fun j => ((hrd j).conv (hrd i)).dm j
  have mc : Mul (fun _ : V n => (-1 : ℂ)) := ⟨measurable_const, 1, 0, zero_le_one, fun ξ => by simp [W]⟩
  have hP := Ph_RD hrd
  have e1 : ∀ i, cconv (fun ξ => NL (qNS n) (u t) (u t) i ξ) (u t i) 0 = -cconv (Dm i (Ph (u t))) (u t i) 0 := by
    intro i
    have : (fun ξ => NL (qNS n) (u t) (u t) i ξ) = fun ξ => (-1) * (∑ j, Dm j (cconv (u t j) (u t i)) ξ) + (-1) * Dm i (Ph (u t)) ξ := by
      ext ξ; rw [NL_eq]; ring
    rw [this, cconv_add_left ((r1 i).mul mc) ((hP.dm i).mul mc) (hrd i), cconv_smul_left, cconv_smul_left,
      tri (hrd i) hrd hd]; ring
  simp_rw [e1]
  rw [Finset.sum_neg_distrib, neg_eq_zero]
  unfold cconv
  rw [← integral_finsetSum _ fun i _ => (hP.dm i).convint (hrd i) 0]
  apply integral_eq_zero_of_ae
  refine Eventually.of_forall fun η => ?_
  show ∑ i, Dm i (Ph (u t)) η * u t i (0 - η) = 0
  have h3 := hd (-η)
  have h4 : ∀ i, Dm i (Ph (u t)) η * u t i (0 - η) = -(Ph (u t) η) * (md i (-η) * u t i (-η)) := by
    intro i; rw [zero_sub]; unfold Dm md; simp only [PiLp.neg_apply]; push_cast; ring
  rw [Finset.sum_congr rfl fun i _ => h4 i, ← Finset.mul_sum, h3, mul_zero]

end NSF
end

section
open MeasureTheory Set Filter Topology
namespace NSF
variable {n : ℕ} {S : Set ℝ}

lemma cconv_add_right {f g h : V n → ℂ} (hf : RD f) (hg : RD g) (hh : RD h) (ξ : V n) :
    cconv h (fun ξ => f ξ + g ξ) ξ = cconv h f ξ + cconv h g ξ := by
  rw [cconv_comm, cconv_add_left hf hg hh, cconv_comm f, cconv_comm g]
lemma cconv_smul_right (c : ℂ) (f h : V n → ℂ) (ξ : V n) :
    cconv h (fun ξ => c * f ξ) ξ = c * cconv h f ξ := by
  rw [cconv_comm, cconv_smul_left, cconv_comm f]

lemma NL_div (v : Fin n → V n → ℂ) (ξ : V n) : ∑ i, md i ξ * NL (qNS n) v v i ξ = 0 := by
  unfold NL
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero; intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero; intro k _
  rw [← Finset.sum_mul, qNS_div, zero_mul]

noncomputable def wv (g : Fin 2 → V 2 → ℂ) (ξ : V 2) : ℂ := Dm 0 (g 1) ξ + (-1) * Dm 1 (g 0) ξ

lemma mul_neg1 : Mul (fun _ : V n => (-1 : ℂ)) := ⟨measurable_const, 1, 0, zero_le_one, fun ξ => by simp [W]⟩

lemma RD.add {f g : V n → ℂ} (hf : RD f) (hg : RD g) : RD (fun ξ => f ξ + g ξ) := R0.add hf hg

lemma wv_RD {g : Fin 2 → V 2 → ℂ} (hg : ∀ i, RD (g i)) : RD (wv g) :=
  ((hg 1).dm 0).add (((hg 0).dm 1).mul mul_neg1)

section two
variable {g : Fin 2 → V 2 → ℂ} (hg : ∀ i, RD (g i)) (hd : ∀ ξ, ∑ i, md i ξ * g i ξ = 0)
include hg hd

lemma D11 : Dm 1 (g 1) = fun ξ => (-1) * Dm 0 (g 0) ξ := by
  ext ξ; have := hd ξ; rw [Fin.sum_univ_two] at this; unfold Dm; linear_combination this

lemma cwv (j : Fin 2) (ξ : V 2) : cconv (g j) (wv g) ξ = cconv (g j) (Dm 0 (g 1)) ξ - cconv (g j) (Dm 1 (g 0)) ξ := by
  have h := cconv_add_right ((hg 1).dm 0) (((hg 0).dm 1).mul mul_neg1) (hg j) ξ
  have h2 := cconv_smul_right (-1) (Dm 1 (g 0)) (g j) ξ
  unfold wv; rw [h, h2]; ring

lemma vort_eq (ξ : V 2) : md 0 ξ * NL (qNS 2) g g 1 ξ + (-1) * (md 1 ξ * NL (qNS 2) g g 0 ξ) =
    (-1) * ∑ j, Dm j (cconv (g j) (wv g)) ξ := by
  have c1 : ∀ i j k : Fin 2, md i ξ * cconv (g j) (g k) ξ = cconv (Dm i (g j)) (g k) ξ + cconv (g j) (Dm i (g k)) ξ :=
    fun i j k => Dm_conv i (hg j) (hg k) ξ
  have c2 : ∀ l i j k : Fin 2, md l ξ * cconv (Dm i (g j)) (g k) ξ =
      cconv (Dm l (Dm i (g j))) (g k) ξ + cconv (Dm i (g j)) (Dm l (g k)) ξ :=
    fun l i j k => Dm_conv l ((hg j).dm i) (hg k) ξ
  have z : ∀ i k : Fin 2, cconv (Dm 0 (Dm i (g 0))) (g k) ξ + cconv (Dm 1 (Dm i (g 1))) (g k) ξ = 0 := by
    intro i k
    rw [← cconv_add_left (((hg 0).dm i).dm 0) (((hg 1).dm i).dm 1) (hg k)]
    have : (fun ξ => Dm 0 (Dm i (g 0)) ξ + Dm 1 (Dm i (g 1)) ξ) = fun _ => 0 := by
      ext η; have := hd η; rw [Fin.sum_univ_two] at this; unfold Dm; linear_combination md i η * this
    rw [this, cconv_zero_left]
  have e11 := D11 hg hd
  have k1 : cconv (Dm 0 (g 1)) (Dm 1 (g 1)) ξ = -cconv (Dm 0 (g 0)) (Dm 0 (g 1)) ξ := by
    rw [e11, cconv_smul_right, cconv_comm]; ring
  have k2 : cconv (Dm 1 (g 1)) (Dm 1 (g 0)) ξ = -cconv (Dm 1 (g 0)) (Dm 0 (g 0)) ξ := by
    rw [e11, cconv_smul_left, cconv_comm]; ring
  rw [NL_eq, NL_eq]
  simp only [Fin.sum_univ_two]
  have d : ∀ (j : Fin 2) (f : V 2 → ℂ), Dm j f ξ = md j ξ * f ξ := fun _ _ => rfl
  rw [d 0 (cconv (g 0) (g 1)), d 1 (cconv (g 1) (g 1)), d 0 (Ph g), d 0 (cconv (g 0) (g 0)), d 1 (cconv (g 1) (g 0)),
    d 1 (Ph g), d 0 (cconv (g 0) (wv g)), d 1 (cconv (g 1) (wv g)), cwv hg hd 0 ξ, cwv hg hd 1 ξ]
  linear_combination (-1) * md 0 ξ * c1 0 0 1 - md 1 ξ * c1 0 1 1 + md 0 ξ * c1 1 0 0 + md 1 ξ * c1 1 1 0
    - c2 0 0 0 1 - c2 1 0 1 1 + c2 0 1 0 0 + c2 1 1 1 0 - z 0 1 + z 1 0 - k1 + k2

lemma NL_two (ξ : V 2) : ∃ s : ℂ, NL (qNS 2) g g 0 ξ = cconv (g 1) (wv g) ξ - md 0 ξ * s ∧
    NL (qNS 2) g g 1 ξ = -cconv (g 0) (wv g) ξ - md 1 ξ * s := by
  have c1 : ∀ i j k : Fin 2, md i ξ * cconv (g j) (g k) ξ = cconv (Dm i (g j)) (g k) ξ + cconv (g j) (Dm i (g k)) ξ :=
    fun i j k => Dm_conv i (hg j) (hg k) ξ
  have e11 := D11 hg hd
  have k1 : cconv (Dm 1 (g 1)) (g 0) ξ = -cconv (Dm 0 (g 0)) (g 0) ξ := by rw [e11, cconv_smul_left]; ring
  have k2 : cconv (Dm 1 (g 1)) (g 1) ξ = -cconv (Dm 0 (g 0)) (g 1) ξ := by rw [e11, cconv_smul_left]; ring
  have cm : ∀ i j k : Fin 2, cconv (g j) (Dm i (g k)) ξ = cconv (Dm i (g k)) (g j) ξ := fun i j k => cconv_comm _ _ _
  have d : ∀ (j : Fin 2) (f : V 2 → ℂ), Dm j f ξ = md j ξ * f ξ := fun _ _ => rfl
  refine ⟨(1/2) * (cconv (g 0) (g 0) ξ + cconv (g 1) (g 1) ξ) + Ph g ξ, ?_, ?_⟩
  · rw [NL_eq, Fin.sum_univ_two, d 0 (cconv (g 0) (g 0)), d 1 (cconv (g 1) (g 0)), d 0 (Ph g), cwv hg hd 1 ξ]
    have a1 := c1 0 0 0; have a2 := c1 1 1 0; have a3 := c1 0 1 1
    rw [cm] at a1 a2 a3
    rw [cm, cm]
    linear_combination (-1/2) * a1 - a2 + (1/2) * a3 - k1
  · rw [NL_eq, Fin.sum_univ_two, d 0 (cconv (g 0) (g 1)), d 1 (cconv (g 1) (g 1)), d 1 (Ph g), cwv hg hd 0 ξ]
    have a1 := c1 0 0 1; have a2 := c1 1 1 1; have a3 := c1 1 0 0
    rw [cm] at a1 a2 a3
    rw [cm, cm]
    linear_combination (-1) * a1 - (1/2) * a2 + (1/2) * a3 - k2

end two

lemma proj_bd (r0 r1 : ℝ) (a b s : ℂ) (h : (r0 * Complex.I) * (a - (r0 * Complex.I) * s) + (r1 * Complex.I) * (b - (r1 * Complex.I) * s) = 0) :
    ‖a - (r0 * Complex.I) * s‖ ≤ 2 * (‖a‖ + ‖b‖) ∧ ‖b - (r1 * Complex.I) * s‖ ≤ 2 * (‖a‖ + ‖b‖) := by
  have e : ((r0 ^ 2 + r1 ^ 2 : ℝ) : ℂ) * s = -Complex.I * (r0 * a + r1 * b) := by
    push_cast
    linear_combination h + ((r0:ℂ)^2 * s + (r1:ℂ)^2 * s) * Complex.I_mul_I
  have hn : (r0 ^ 2 + r1 ^ 2) * ‖s‖ ≤ |r0| * ‖a‖ + |r1| * ‖b‖ := by
    have h1 := congrArg norm e
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, norm_neg, Complex.norm_I, one_mul] at h1
    rw [h1]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have ha := norm_nonneg a
  have hb := norm_nonneg b
  have hs := norm_nonneg s
  have gen : ∀ r : ℝ, |r| ≤ |r0| ∨ |r| ≤ |r1| → r ^ 2 ≤ r0 ^ 2 + r1 ^ 2 → |r| * ‖s‖ ≤ ‖a‖ + ‖b‖ := by
    intro r _ hr
    by_cases hR : r0 ^ 2 + r1 ^ 2 = 0
    · have : r = 0 := by nlinarith [sq_nonneg r]
      rw [this]; simp; positivity
    · have hRp : 0 < r0 ^ 2 + r1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hR)
      set q := √(r0 ^ 2 + r1 ^ 2) with hq
      have hqp : 0 < q := Real.sqrt_pos.2 hRp
      have hq2 : q ^ 2 = r0 ^ 2 + r1 ^ 2 := Real.sq_sqrt hRp.le
      have l1 : |r| ≤ q := Real.abs_le_sqrt hr
      have l2 : |r0| ≤ q := Real.abs_le_sqrt (by nlinarith [sq_nonneg r1])
      have l3 : |r1| ≤ q := Real.abs_le_sqrt (by nlinarith [sq_nonneg r0])
      have h4 : q * (q * ‖s‖) ≤ q * (‖a‖ + ‖b‖) := by
        calc _ = (r0 ^ 2 + r1 ^ 2) * ‖s‖ := by rw [← hq2]; ring
          _ ≤ |r0| * ‖a‖ + |r1| * ‖b‖ := hn
          _ ≤ q * ‖a‖ + q * ‖b‖ := by gcongr
          _ = _ := by ring
      have h5 := le_of_mul_le_mul_left h4 hqp
      exact (mul_le_mul_of_nonneg_right l1 hs).trans h5
  have g0 := gen r0 (Or.inl le_rfl) (by nlinarith [sq_nonneg r1])
  have g1 := gen r1 (Or.inr le_rfl) (by nlinarith [sq_nonneg r0])
  constructor
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; linarith
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; linarith

lemma NL_bd2 {g : Fin 2 → V 2 → ℂ} (hg : ∀ i, RD (g i)) (hd : ∀ ξ, ∑ i, md i ξ * g i ξ = 0) (i : Fin 2) (ξ : V 2) :
    ‖NL (qNS 2) g g i ξ‖ ≤ 2 * (‖cconv (g 1) (wv g) ξ‖ + ‖cconv (g 0) (wv g) ξ‖) := by
  obtain ⟨s, h0, h1⟩ := NL_two hg hd ξ
  have h2 := NL_div g ξ
  rw [Fin.sum_univ_two, h0, h1] at h2
  have h3 := proj_bd (2 * Real.pi * ξ 0) (2 * Real.pi * ξ 1) (cconv (g 1) (wv g) ξ) (-cconv (g 0) (wv g) ξ) s h2
  rw [norm_neg] at h3
  fin_cases i
  · show ‖NL (qNS 2) g g 0 ξ‖ ≤ _
    rw [h0]; exact h3.1
  · show ‖NL (qNS 2) g g 1 ξ‖ ≤ _
    rw [h1]; exact h3.2

lemma ker_sq_mass {κ τ : ℝ} (hκ : 0 < κ) (hτ : 0 < τ) :
    ∫⁻ ξ : V 2, ENNReal.ofReal (ker κ τ ξ ^ 2) = ENNReal.ofReal (Real.pi / (2 * κ) * τ⁻¹) := by
  have e : ∀ ξ : V 2, ker κ τ ξ ^ 2 = Real.exp (-(2 * κ * τ) * ‖ξ‖ ^ 2) := by
    intro ξ; unfold ker; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  simp_rw [e]
  have hb : 0 < 2 * κ * τ := by positivity
  have hv := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := V 2) hb
  have hpos : (0:ℝ) < (Real.pi / (2 * κ * τ)) ^ (((Module.finrank ℝ (V 2) : ℕ) : ℝ) / 2) := by positivity
  have hint : Integrable fun ξ : V 2 => Real.exp (-(2 * κ * τ) * ‖ξ‖ ^ 2) := by
    by_contra hcon
    rw [integral_undef hcon] at hv
    exact absurd hv hpos.ne
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ξ => (Real.exp_pos _).le), hv]
  congr 1
  rw [finrank_euclideanSpace, Fintype.card_fin]
  norm_num
  field_simp

lemma ker_lconv {κ τ Ω : ℝ} (hκ : 0 < κ) (hτ : 0 < τ) (hΩ : 0 ≤ Ω) {f : V 2 → ENNReal} {γ : V 2 → ℂ} (hf : Measurable f)
    (hγ : Measurable γ) (h : ∫⁻ ξ, ENNReal.ofReal (‖γ ξ‖ ^ 2) ≤ ENNReal.ofReal Ω) :
    ∫⁻ ξ, ENNReal.ofReal (ker κ τ ξ) * lconv f (fun ξ => ‖γ ξ‖ₑ) ξ ≤
      ENNReal.ofReal ((Ω + Real.pi / (2 * κ)) / 2 * τ ^ ((1/2:ℝ) - 1)) * ∫⁻ ξ, f ξ := by
  have hk : Measurable fun ξ : V 2 => ENNReal.ofReal (ker κ τ ξ) := by unfold ker; fun_prop
  have hk2 : Measurable fun ξ : V 2 => ENNReal.ofReal (ker κ τ ξ ^ 2) := by unfold ker; fun_prop
  set μ := τ ^ ((1/2:ℝ) - 1) with hμ
  have hμ0 : 0 < μ := by positivity
  have hμ2 : μ⁻¹ * τ⁻¹ = μ := by
    rw [hμ, ← Real.rpow_neg hτ.le, ← Real.rpow_neg_one, ← Real.rpow_add hτ]; norm_num
  have inner : ∀ η, ∫⁻ ξ, ENNReal.ofReal (ker κ τ ξ) * ‖γ (ξ - η)‖ₑ ≤ ENNReal.ofReal ((Ω + Real.pi / (2 * κ)) / 2 * μ) := by
    intro η
    have hm : Measurable fun ξ => ENNReal.ofReal (‖γ (ξ - η)‖ ^ 2) :=
      ((hγ.comp (measurable_id.sub_const η)).norm.pow_const 2).ennreal_ofReal
    calc _ ≤ ∫⁻ ξ, (ENNReal.ofReal (μ / 2) * ENNReal.ofReal (‖γ (ξ - η)‖ ^ 2) + ENNReal.ofReal (μ⁻¹ / 2) * ENNReal.ofReal (ker κ τ ξ ^ 2)) := by
          apply lintegral_mono; intro ξ
          have hk0 := (ker_pos κ τ ξ).le
          show ENNReal.ofReal (ker κ τ ξ) * ‖γ (ξ - η)‖ₑ ≤ ENNReal.ofReal (μ / 2) * ENNReal.ofReal (‖γ (ξ - η)‖ ^ 2) +
            ENNReal.ofReal (μ⁻¹ / 2) * ENNReal.ofReal (ker κ τ ξ ^ 2)
          rw [← ofReal_norm, ← ENNReal.ofReal_mul hk0, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have : μ / 2 * ‖γ (ξ - η)‖ ^ 2 + μ⁻¹ / 2 * ker κ τ ξ ^ 2 - ker κ τ ξ * ‖γ (ξ - η)‖ =
            (μ * ‖γ (ξ - η)‖ - ker κ τ ξ) ^ 2 * μ⁻¹ / 2 := by field_simp; ring
          have h2 : 0 ≤ (μ * ‖γ (ξ - η)‖ - ker κ τ ξ) ^ 2 * μ⁻¹ / 2 := by positivity
          linarith
      _ = ENNReal.ofReal (μ / 2) * (∫⁻ ξ, ENNReal.ofReal (‖γ ξ‖ ^ 2)) + ENNReal.ofReal (μ⁻¹ / 2) * ENNReal.ofReal (Real.pi / (2 * κ) * τ⁻¹) := by
          rw [lintegral_add_left (hm.const_mul _), lintegral_const_mul _ hm, lintegral_const_mul _ hk2, ker_sq_mass hκ hτ,
            lintegral_sub_right_eq_self (fun ξ => ENNReal.ofReal (‖γ ξ‖ ^ 2)) η]
      _ ≤ ENNReal.ofReal (μ / 2) * ENNReal.ofReal Ω + ENNReal.ofReal (μ⁻¹ / 2) * ENNReal.ofReal (Real.pi / (2 * κ) * τ⁻¹) :=
          add_le_add_left (mul_le_mul_right h _) _
      _ = _ := by
          have hpi := Real.pi_pos
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          calc _ = Ω * μ / 2 + Real.pi / (2 * κ) * (μ⁻¹ * τ⁻¹) / 2 := by ring
            _ = _ := by rw [hμ2]; ring
  have hγm : Measurable fun ξ => ‖γ ξ‖ₑ := hγ.enorm
  calc _ = ∫⁻ ξ, ∫⁻ η, ENNReal.ofReal (ker κ τ ξ) * (f η * ‖γ (ξ - η)‖ₑ) := by
        apply lintegral_congr; intro ξ; unfold lconv
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ∫⁻ η, ∫⁻ ξ, ENNReal.ofReal (ker κ τ ξ) * (f η * ‖γ (ξ - η)‖ₑ) := by
        apply lintegral_lintegral_swap
        apply Measurable.aemeasurable
        exact (hk.comp measurable_fst).mul ((hf.comp measurable_snd).mul (hγm.comp (measurable_fst.sub measurable_snd)))
    _ ≤ ∫⁻ η, ENNReal.ofReal ((Ω + Real.pi / (2 * κ)) / 2 * μ) * f η := by
        apply lintegral_mono; intro η
        have hm : Measurable fun ξ => ENNReal.ofReal (ker κ τ ξ) * ‖γ (ξ - η)‖ₑ := hk.mul (hγm.comp (measurable_id.sub_const η))
        calc _ = ∫⁻ ξ, f η * (ENNReal.ofReal (ker κ τ ξ) * ‖γ (ξ - η)‖ₑ) := by apply lintegral_congr; intro ξ; ring
          _ = f η * ∫⁻ ξ, ENNReal.ofReal (ker κ τ ξ) * ‖γ (ξ - η)‖ₑ := lintegral_const_mul _ hm
          _ ≤ f η * _ := mul_le_mul_right (inner η) _
          _ = _ := mul_comm _ _
    _ = _ := lintegral_const_mul _ hf

end NSF
end

section
open MeasureTheory Set Filter Topology
namespace NSF
variable {n : ℕ} {S : Set ℝ}

lemma am_eq (g : Fin n → V n → ℂ) (ξ : V n) : am g ξ = ∑ i, ‖g i ξ‖ₑ := by
  unfold am sz; rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
  exact Finset.sum_congr rfl fun i _ => ofReal_norm _

lemma am_W {g : Fin n → V n → ℂ} {K : ℕ} {B : ℝ} (h : ∀ i ξ, W K ξ * ‖g i ξ‖ ≤ B) (ξ : V n) :
    ENNReal.ofReal (W K ξ) * am g ξ ≤ ENNReal.ofReal (n * B) := by
  unfold am; rw [← ENNReal.ofReal_mul (W_pos _ _).le]
  apply ENNReal.ofReal_le_ofReal
  unfold sz; rw [Finset.mul_sum]
  calc _ ≤ ∑ _i : Fin n, B := Finset.sum_le_sum fun i _ => h i ξ
    _ = _ := by simp

lemma RD.sq_int {f : V n → ℂ} (hf : RD f) : Integrable fun ξ => ‖f ξ‖ ^ 2 := by
  obtain ⟨B, hB, hb⟩ := hf.bdd
  refine (hf.int.norm.const_mul B).mono' (hf.int.aestronglyMeasurable.norm.pow 2) (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (by positivity), sq]
  exact mul_le_mul_of_nonneg_right (hb ξ) (norm_nonneg _)

lemma Mild.at0 {κ : ℝ} {q : QT n} {u0 : Fin n → V n → ℂ} {u : ℝ → Fin n → V n → ℂ} (h : Mild κ q u0 u S)
    (h0 : (0:ℝ) ∈ S) : u 0 = u0 := by
  ext i ξ; rw [h.eq 0 h0 i ξ]; simp [ker]

lemma Mild.vort {κ : ℝ} (hκ : 0 ≤ κ) {u0 : Fin 2 → V 2 → ℂ} {u : ℝ → Fin 2 → V 2 → ℂ} (hM : Mild κ (qNS 2) u0 u S)
    (hS : TD' S) (hdiv : ∀ ξ, ∑ i, md i ξ * u0 i ξ = 0) {t : ℝ} (ht : t ∈ S) :
    ∫ ξ, ‖wv (u t) ξ‖ ^ 2 ≤ ∫ ξ, ‖wv (u 0) ξ‖ ^ 2 := by
  have hq := qNS_QB 2
  have hN : ∀ i, R0 S (fun t ξ => NL (qNS 2) (u t) (u t) i ξ) := fun i =>
    NL_Rk hq hS (k := 0) (fun i => hM.smooth hq hS 0 i) i
  have hm : ∀ f : ℝ → Fin 2 → V 2 → ℂ, (∀ i, R0 S (fun t => f t i)) → R0 S (fun t => wv (f t)) := fun f h =>
    R0.add (Rk.mul (k := 0) (mul_md 0) (h 1)) (Rk.mul (k := 0) mul_neg1 (Rk.mul (k := 0) (mul_md 1) (h 0)))
  have key := energy_mono hS (ι := Unit) (θ := fun _ t => wv (u t))
    (N := fun _ t => wv (fun i ξ => NL (qNS 2) (u t) (u t) i ξ)) hκ (fun _ => hm u hM.r0)
    (fun _ => hm (fun t i ξ => NL (qNS 2) (u t) (u t) i ξ) hN) ?_ ?_ ?_ ht
  · simpa using key
  · intro _ t ht ξ
    unfold wv Dm
    rw [md_neg, md_neg, hM.conj t ht, hM.conj t ht]
    simp only [map_add, map_mul, map_neg, map_one]
  · intro _ t ht ξ
    have a := (hM.deriv hq hS 1 ξ ht).const_mul (md 0 ξ)
    have b := ((hM.deriv hq hS 0 ξ ht).const_mul (md 1 ξ)).const_mul (-1 : ℂ)
    refine (a.fun_add b).congr_deriv ?_
    unfold wv Dm; ring
  · intro t ht
    have hrd : ∀ i, RD (u t i) := fun i => (hM.r0 i).rd ht
    have hd := hat_div hM hS hdiv ht
    have e : wv (fun i ξ => NL (qNS 2) (u t) (u t) i ξ) = fun ξ => (-1) * ∑ j, Dm j (cconv (u t j) (wv (u t))) ξ :=
      funext fun ξ => vort_eq hrd hd ξ
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [e, cconv_smul_left, tri (wv_RD hrd) hrd hd, mul_zero]

lemma NL_enorm {g : Fin 2 → V 2 → ℂ} (hg : ∀ i, RD (g i)) (hd : ∀ ξ, ∑ i, md i ξ * g i ξ = 0) (i : Fin 2) (ξ : V 2) :
    ‖NL (qNS 2) g g i ξ‖ₑ ≤ 2 * lconv (am g) (fun ξ => ‖wv g ξ‖ₑ) ξ := by
  have hwm : Measurable (wv g) := (wv_RD hg).meas 0 (mem_Ici.2 le_rfl)
  have hgm : ∀ i, Measurable (g i) := fun i => (hg i).meas 0 (mem_Ici.2 le_rfl)
  have h1 : ‖NL (qNS 2) g g i ξ‖ₑ ≤ 2 * (‖cconv (g 1) (wv g) ξ‖ₑ + ‖cconv (g 0) (wv g) ξ‖ₑ) := by
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
      show (2:ENNReal) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (NL_bd2 hg hd i ξ)
  refine h1.trans (mul_le_mul_right ?_ _)
  have h2 : ∀ j, ‖cconv (g j) (wv g) ξ‖ₑ ≤ ∫⁻ η, ‖g j η‖ₑ * ‖wv g (ξ - η)‖ₑ := fun j =>
    enorm_cconv_le (F := fun ξ => ‖g j ξ‖ₑ) (G := fun ξ => ‖wv g ξ‖ₑ) (fun _ => le_rfl) (fun _ => le_rfl) ξ
  refine (add_le_add (h2 1) (h2 0)).trans (le_of_eq ?_)
  have hm : Measurable fun η => ‖g 1 η‖ₑ * ‖wv g (ξ - η)‖ₑ :=
    (hgm 1).enorm.mul (hwm.comp (measurable_const.sub measurable_id)).enorm
  rw [← lintegral_add_left hm]
  unfold lconv
  apply lintegral_congr; intro η
  rw [am_eq, Fin.sum_univ_two]; ring

set_option maxHeartbeats 1000000 in
lemma duh_am {κ Ω : ℝ} (hκ : 0 < κ) (hΩ : 0 ≤ Ω) {u0 : Fin 2 → V 2 → ℂ} {u : ℝ → Fin 2 → V 2 → ℂ} (hM : Mild κ (qNS 2) u0 u S)
    (hS : TD' S) (hu0 : ∀ i, Measurable (u0 i)) (hdiv : ∀ ξ, ∑ i, md i ξ * u0 i ξ = 0)
    (hw : ∀ s ∈ S, ∫⁻ ξ, ENNReal.ofReal (‖wv (u s) ξ‖ ^ 2) ≤ ENNReal.ofReal Ω) {t : ℝ} (ht : t ∈ S) :
    ∫⁻ ξ, am (u t) ξ ≤ (∫⁻ ξ, am u0 ξ) + ∫⁻ s in Ioo 0 t,
      ENNReal.ofReal (4 * ((Ω + Real.pi / (2 * κ)) / 2) * (t - s) ^ ((1/2:ℝ) - 1)) * ∫⁻ ξ, am (u s) ξ := by
  have hsub : ∀ s ∈ Ioo 0 t, s ∈ S := fun s hs => (hS t ht).2.1 ⟨hs.1.le, hs.2.le⟩
  have ham0 : Measurable (am u0) := (meas_sz hu0).ennreal_ofReal
  have hamp : Measurable (Function.uncurry fun (s : ℝ) (ξ : V 2) => am (u s) ξ) := by
    have : (Function.uncurry fun (s : ℝ) (ξ : V 2) => am (u s) ξ) = fun p : ℝ × V 2 => ∑ i, ‖u p.1 i p.2‖ₑ :=
      funext fun p => am_eq _ _
    rw [this]; exact Finset.measurable_fun_sum _ fun i _ => (hM.meas i).enorm
  have hwp : Measurable (Function.uncurry fun (s : ℝ) (ξ : V 2) => ‖wv (u s) ξ‖ₑ) := by
    have h1 : Measurable fun p : ℝ × V 2 => md 0 p.2 * u p.1 1 p.2 + (-1) * (md 1 p.2 * u p.1 0 p.2) :=
      (((meas_md 0).comp measurable_snd).mul (hM.meas 1)).add
        ((((meas_md 1).comp measurable_snd).mul (hM.meas 0)).const_mul (-1))
    exact h1.enorm
  set F : ℝ → V 2 → ENNReal := fun s ξ => lconv (am (u s)) (fun ξ => ‖wv (u s) ξ‖ₑ) ξ with hF
  have hFm : Measurable (fun p : ℝ × V 2 => F p.1 p.2) := measurable_lconv_param hamp hwp
  have hkm : Measurable (fun p : V 2 × ℝ => ENNReal.ofReal (ker κ (t - p.2) p.1)) := by unfold ker; fun_prop
  have hGm : Measurable (Function.uncurry fun (ξ : V 2) (s : ℝ) => ENNReal.ofReal (ker κ (t - s) ξ) * F s ξ) :=
    hkm.mul (hFm.comp measurable_swap)
  have hpt : ∀ i ξ, ‖u t i ξ‖ₑ ≤ ‖u0 i ξ‖ₑ + 2 * ∫⁻ s in Ioo 0 t, ENNReal.ofReal (ker κ (t - s) ξ) * F s ξ := by
    intro i ξ
    rw [hM.eq t ht i ξ]
    refine (enorm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [enorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (ker_pos _ _ _).le]
      exact (mul_le_mul_left (ofker_le_one hκ.le (hS t ht).1 ξ) _).trans (le_of_eq (one_mul _))
    · refine (enorm_integral_le_lintegral_enorm _).trans ?_
      rw [← lintegral_const_mul' _ _ (by simp)]
      apply setLIntegral_mono' measurableSet_Ioo
      intro s hs
      rw [enorm_mul, ← ofReal_norm (ker κ (t - s) ξ : ℂ), Complex.norm_real, Real.norm_of_nonneg (ker_pos _ _ _).le]
      have h3 := NL_enorm (fun i => (hM.r0 i).rd (hsub s hs)) (hat_div hM hS hdiv (hsub s hs)) i ξ
      refine (mul_le_mul_right h3 _).trans (le_of_eq ?_)
      show _ * (2 * F s ξ) = _
      ring
  calc _ ≤ ∫⁻ ξ, (am u0 ξ + 4 * ∫⁻ s in Ioo 0 t, ENNReal.ofReal (ker κ (t - s) ξ) * F s ξ) := by
        apply lintegral_mono; intro ξ
        show am (u t) ξ ≤ am u0 ξ + 4 * ∫⁻ s in Ioo 0 t, ENNReal.ofReal (ker κ (t - s) ξ) * F s ξ
        rw [am_eq, am_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        refine (add_le_add (hpt 0 ξ) (hpt 1 ξ)).trans (le_of_eq ?_)
        ring
    _ = (∫⁻ ξ, am u0 ξ) + 4 * ∫⁻ s in Ioo 0 t, ∫⁻ ξ, ENNReal.ofReal (ker κ (t - s) ξ) * F s ξ := by
        rw [lintegral_add_left ham0, lintegral_const_mul' _ _ (by simp), lintegral_lintegral_swap hGm.aemeasurable]
    _ ≤ _ := by
        refine add_le_add_right ?_ _
        rw [← lintegral_const_mul' _ _ (by simp)]
        apply setLIntegral_mono' measurableSet_Ioo
        intro s hs
        have h4 := ker_lconv (τ := t - s) hκ (by linarith [hs.2]) hΩ (hamp.comp (by fun_prop : Measurable fun ξ : V 2 => (s, ξ)))
          ((wv_RD fun i => (hM.r0 i).rd (hsub s hs)).meas 0 (mem_Ici.2 le_rfl)) (hw s (hsub s hs))
        refine (mul_le_mul_right h4 4).trans (le_of_eq ?_)
        rw [← mul_assoc, show (4:ENNReal) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num), ← mul_assoc]
        rfl

/-- Gronwall inequality with an integrable singularity -/
lemma gron {X : ℝ → ENNReal} {t0 C X0 B0 : ℝ} (hC : 0 ≤ C) (hX0 : 0 ≤ X0) (hB0 : 0 ≤ B0)
    (h0 : ∀ s ∈ Icc 0 t0, X s ≤ ENNReal.ofReal B0)
    (h : ∀ t ∈ Icc 0 t0, X t ≤ ENNReal.ofReal X0 + ∫⁻ s in Ioo 0 t, ENNReal.ofReal (C * (t - s) ^ ((1/2:ℝ) - 1)) * X s) :
    ∀ t ∈ Icc 0 t0, X t ≤ ENNReal.ofReal (2 * X0 * Real.exp ((4 * C + 1) ^ 2 * t)) := by
  set l := (4 * C + 1) ^ 2 with hl
  have hl0 : 0 < l := by positivity
  have hsl : √l = 4 * C + 1 := Real.sqrt_sq (by positivity)
  have key : ∀ k : ℕ, ∀ t ∈ Icc 0 t0, X t ≤ ENNReal.ofReal ((2 * X0 + B0 * (1/2) ^ k) * Real.exp (l * t)) := by
    intro k
    induction k with
    | zero =>
      intro t ht
      refine (h0 t ht).trans (ENNReal.ofReal_le_ofReal ?_)
      have : 1 ≤ Real.exp (l * t) := Real.one_le_exp (mul_nonneg hl0.le ht.1)
      rw [pow_zero, mul_one]; nlinarith
    | succ k ih =>
      intro t ht
      set Bk := 2 * X0 + B0 * (1/2) ^ k with hBk
      have hBk0 : 0 ≤ Bk := by positivity
      have h1 : ∫⁻ s in Ioo 0 t, ENNReal.ofReal (C * (t - s) ^ ((1/2:ℝ) - 1)) * X s ≤
          ENNReal.ofReal (Bk / 2 * Real.exp (l * t)) := by
        calc _ ≤ ∫⁻ s in Ioo 0 t, ENNReal.ofReal (C * Bk * Real.exp (l * t)) *
              ENNReal.ofReal ((t - s) ^ ((1/2:ℝ) - 1) * Real.exp (-(l * (t - s)))) := by
              apply setLIntegral_mono' measurableSet_Ioo
              intro s hs
              have hts : 0 < t - s := by linarith [hs.2]
              refine (mul_le_mul_right (ih s ⟨hs.1.le, hs.2.le.trans ht.2⟩) _).trans (le_of_eq ?_)
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              have : Real.exp (l * s) = Real.exp (l * t) * Real.exp (-(l * (t - s))) := by
                rw [← Real.exp_add]; congr 1; ring
              rw [this]; ring
          _ ≤ ENNReal.ofReal (C * Bk * Real.exp (l * t)) * ENNReal.ofReal (2 / √l) := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; exact mul_le_mul_right (lint_sing hl0) _
          _ ≤ _ := by
              rw [← ENNReal.ofReal_mul (by positivity), hsl]
              apply ENNReal.ofReal_le_ofReal
              rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
              have : 0 ≤ Bk * Real.exp (l * t) := by positivity
              nlinarith
      refine (h t ht).trans ((add_le_add_right h1 _).trans ?_)
      rw [← ENNReal.ofReal_add hX0 (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have h2 : 1 ≤ Real.exp (l * t) := Real.one_le_exp (mul_nonneg hl0.le ht.1)
      calc _ ≤ X0 * Real.exp (l * t) + Bk / 2 * Real.exp (l * t) := by nlinarith
        _ = _ := by rw [hBk, pow_succ]; ring
  intro t ht
  refine ge_of_tendsto (x := atTop) (f := fun k : ℕ => ENNReal.ofReal ((2 * X0 + B0 * (1/2) ^ k) * Real.exp (l * t))) ?_
    (Eventually.of_forall fun k => key k t ht)
  apply ENNReal.tendsto_ofReal
  have h3 : Tendsto (fun k : ℕ => ((1:ℝ)/2) ^ k) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h4 := ((h3.const_mul B0).const_add (2 * X0)).mul_const (Real.exp (l * t))
  simpa using h4

/-- a priori bound in two dimensions -/
lemma apriori {κ : ℝ} (hκ : 0 < κ) {u0 : Fin 2 → V 2 → ℂ} (hu0 : ∀ i, Measurable (u0 i))
    (hdec : ∀ K, ∃ B : ℝ, 0 ≤ B ∧ ∀ i ξ, W K ξ * ‖u0 i ξ‖ ≤ B) (hdiv : ∀ ξ, ∑ i, md i ξ * u0 i ξ = 0) :
    ∃ A L : ℝ, 0 ≤ A ∧ 0 ≤ L ∧ ∀ (S : Set ℝ) (u : ℝ → Fin 2 → V 2 → ℂ), TD' S → Mild κ (qNS 2) u0 u S →
      ∀ t ∈ S, ∫⁻ ξ, am (u t) ξ ≤ ENNReal.ofReal (A * Real.exp (L * t)) := by
  obtain ⟨I, hI, hI'⟩ := I0_fin (n := 2)
  obtain ⟨B, hB, hb⟩ := am_rap hdec (2+1)
  have hX := mass_of_W hB hI' hb
  set Ω := ∫ ξ, ‖wv u0 ξ‖ ^ 2 with hΩ
  have hΩ0 : 0 ≤ Ω := integral_nonneg fun ξ => by positivity
  have hpi := Real.pi_pos
  set C := 4 * ((Ω + Real.pi / (2 * κ)) / 2) with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨2 * (B * I), (4 * C + 1) ^ 2, by positivity, by positivity, fun S u hS hM t ht => ?_⟩
  have h0S : (0:ℝ) ∈ S := (hS t ht).2.1 ⟨le_rfl, (hS t ht).1⟩
  have hsub : ∀ s ∈ Icc 0 t, s ∈ S := fun s hs => (hS t ht).2.1 hs
  have hw : ∀ s ∈ S, ∫⁻ ξ, ENNReal.ofReal (‖wv (u s) ξ‖ ^ 2) ≤ ENNReal.ofReal Ω := by
    intro s hs
    have h1 := hM.vort hκ.le hS hdiv hs
    rw [hM.at0 h0S] at h1
    rw [← ofReal_integral_eq_lintegral_ofReal (wv_RD fun i => (hM.r0 i).rd hs).sq_int (Eventually.of_forall fun ξ => by positivity)]
    exact ENNReal.ofReal_le_ofReal h1
  obtain ⟨D, hD, hDb⟩ := hM.decay (2+1) t
  refine gron (X := fun t => ∫⁻ ξ, am (u t) ξ) (t0 := t) (B0 := ((2:ℕ) * D) * I) hC0 (by positivity) (by positivity) ?_ ?_ t
    ⟨(hS t ht).1, le_rfl⟩
  · intro s hs
    exact mass_of_W (by positivity) hI' (am_W (hDb s (hsub s hs) hs.2))
  · intro s hs
    exact (duh_am hκ hΩ0 hM hS hu0 hdiv hw (hsub s hs)).trans (add_le_add_left hX _)

/-! ### continuation -/

lemma Mild.restrict {κ : ℝ} {q : QT n} {u0 : Fin n → V n → ℂ} {u : ℝ → Fin n → V n → ℂ} {S' : Set ℝ} (h : Mild κ q u0 u S')
    (hs : S ⊆ S') : Mild κ q u0 u S :=
  ⟨h.meas, fun K τ => by
    obtain ⟨B, hB, hb⟩ := h.decay K τ
    exact ⟨B, hB, fun t ht => hb t (hs ht)⟩, fun t ht => h.eq t (hs ht), fun t ht => h.conj t (hs ht)⟩

lemma Mild.int_ker {κ c : ℝ} {q : QT n} {u0 : Fin n → V n → ℂ} {u : ℝ → Fin n → V n → ℂ} (hq : QB q c) (h : Mild κ q u0 u S)
    (hS : TD' S) (i : Fin n) (ξ : V n) (t : ℝ) {τ : ℝ} (hτ : τ ∈ S) :
    IntervalIntegrable (fun s : ℝ => (ker κ (t - s) ξ : ℂ) * NL q (u s) (u s) i ξ) volume 0 τ := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (hS τ hτ).1]
  refine IntegrableOn.congr_fun ((h.int_int hq hS i ξ hτ).const_mul (Complex.exp (-(κ * ‖ξ‖^2 : ℝ) * t))) (fun s _ => ?_)
    measurableSet_Icc
  show Complex.exp (-(κ * ‖ξ‖^2 : ℝ) * t) * (Complex.exp ((κ * ‖ξ‖^2 : ℝ) * s) * NL q (u s) (u s) i ξ) = _
  rw [← mul_assoc, ← Complex.exp_add]
  congr 1
  unfold ker; push_cast; congr 1; ring

lemma glue {κ c : ℝ} {q : QT n} (hq : QB q c) {u0 : Fin n → V n → ℂ} {u w : ℝ → Fin n → V n → ℂ} {T T' τ : ℝ} (hT : 0 ≤ T)
    (hT' : T < T') (hτ : 0 < τ) (hu : Mild κ q u0 u (Ico 0 T')) (hw : Mild κ q (u T) w (Ico 0 τ)) :
    Mild κ q u0 (fun t => if t ≤ T then u t else w (t - T)) (Ico 0 (T + τ)) := by
  have hTm : T ∈ Ico 0 T' := ⟨hT, hT'⟩
  have hw0 : w 0 = u T := hw.at0 ⟨le_rfl, hτ⟩
  refine ⟨fun i => ?_, fun K τ0 => ?_, fun t ht i ξ => ?_, fun t ht i ξ => ?_⟩
  · have e : (fun p : ℝ × V n => (if p.1 ≤ T then u p.1 else w (p.1 - T)) i p.2) =
        fun p => if p.1 ≤ T then u p.1 i p.2 else w (p.1 - T) i p.2 := by
      ext p; split_ifs <;> rfl
    show Measurable (fun p : ℝ × V n => (if p.1 ≤ T then u p.1 else w (p.1 - T)) i p.2)
    rw [e]
    exact Measurable.ite (measurableSet_le measurable_fst measurable_const) (hu.meas i)
      ((hw.meas i).comp ((measurable_fst.sub measurable_const).prodMk measurable_snd))
  · obtain ⟨B1, h1, hb1⟩ := hu.decay K T
    obtain ⟨B2, h2, hb2⟩ := hw.decay K (τ0 - T)
    refine ⟨max B1 B2, h1.trans (le_max_left _ _), fun t ht htτ i ξ => ?_⟩
    by_cases h : t ≤ T
    · simp only [if_pos h]; exact (hb1 t ⟨ht.1, h.trans_lt hT'⟩ h i ξ).trans (le_max_left _ _)
    · simp only [if_neg h]; push Not at h
      exact (hb2 (t - T) ⟨by linarith, by linarith [ht.2]⟩ (by linarith) i ξ).trans (le_max_right _ _)
  · by_cases h : t ≤ T
    · simp only [if_pos h]
      rw [hu.eq t ⟨ht.1, h.trans_lt hT'⟩ i ξ]
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      simp only [if_pos (hs.2.le.trans h)]
    · simp only [if_neg h]; push Not at h
      have htT : t - T ∈ Ico 0 τ := ⟨by linarith, by linarith [ht.2]⟩
      set F : ℝ → ℂ := fun s => (ker κ (t - s) ξ : ℂ) * NL q (if s ≤ T then u s else w (s - T)) (if s ≤ T then u s else w (s - T)) i ξ with hF
      have i1 := hu.int_ker hq (TD'_Ico T') i ξ t hTm
      have i2 := (hw.int_ker hq (TD'_Ico τ) i ξ (t - T) htT).comp_sub_right T
      rw [zero_add, sub_add_cancel] at i2
      have e1 : EqOn (fun s : ℝ => (ker κ (t - s) ξ : ℂ) * NL q (u s) (u s) i ξ) F (uIcc 0 T) := by
        intro s hs; rw [uIcc_of_le hT] at hs
        simp only [hF, if_pos hs.2]
      have e2 : EqOn (fun s : ℝ => (ker κ (t - T - (s - T)) ξ : ℂ) * NL q (w (s - T)) (w (s - T)) i ξ) F (uIcc T t) := by
        intro s hs; rw [uIcc_of_le h.le] at hs
        have e3 : t - T - (s - T) = t - s := by ring
        rcases hs.1.eq_or_lt with h5 | h5
        · subst h5; simp only [hF, if_pos le_rfl, sub_self, hw0, sub_zero]
        · simp only [hF, if_neg (not_le.2 h5), e3]
      have j1 : IntervalIntegrable F volume 0 T := i1.congr (e1.mono uIoc_subset_uIcc)
      have j2 : IntervalIntegrable F volume T t := i2.congr (e2.mono uIoc_subset_uIcc)
      have hsum := intervalIntegral.integral_add_adjacent_intervals j1 j2
      rw [← intervalIntegral.integral_congr e1, ← intervalIntegral.integral_congr e2,
        intervalIntegral.integral_comp_sub_right (fun s : ℝ => (ker κ (t - T - s) ξ : ℂ) * NL q (w s) (w s) i ξ) T, sub_self] at hsum
      have hG : ∀ (G : ℝ → ℂ) {r : ℝ}, 0 ≤ r → ∫ s in Ioo 0 r, G s = ∫ s in (0:ℝ)..r, G s := fun G r hr => by
        rw [intervalIntegral.integral_of_le hr, integral_Ioc_eq_integral_Ioo]
      show _ = (ker κ t ξ : ℂ) * u0 i ξ + ∫ s in Ioo 0 t, F s
      rw [hw.eq (t - T) htT i ξ, hu.eq T hTm i ξ, hG _ htT.1, hG _ hT, hG _ ht.1, ← hsum, mul_add,
        ← intervalIntegral.integral_const_mul]
      have k1 : ∀ a b : ℝ, (ker κ a ξ : ℂ) * (ker κ b ξ : ℂ) = (ker κ (a + b) ξ : ℂ) := by
        intro a b; rw [← Complex.ofReal_mul]; congr 1; unfold ker; rw [← Real.exp_add]; congr 1; ring
      have k2 : (ker κ (t - T) ξ : ℂ) * ((ker κ T ξ : ℂ) * u0 i ξ) = (ker κ t ξ : ℂ) * u0 i ξ := by
        rw [← mul_assoc, k1, sub_add_cancel]
      have k3 : (fun s : ℝ => (ker κ (t - T) ξ : ℂ) * ((ker κ (T - s) ξ : ℂ) * NL q (u s) (u s) i ξ)) =
          fun s => (ker κ (t - s) ξ : ℂ) * NL q (u s) (u s) i ξ := by
        ext s; rw [← mul_assoc, k1, show t - T + (T - s) = t - s by ring]
      rw [k2, k3]; ring
  · by_cases h : t ≤ T
    · simp only [if_pos h]; exact hu.conj t ⟨ht.1, h.trans_lt hT'⟩ i ξ
    · simp only [if_neg h]; push Not at h
      exact hw.conj (t - T) ⟨by linarith, by linarith [ht.2]⟩ i ξ

def Good (κ : ℝ) (q : QT n) (u0 : Fin n → V n → ℂ) (T : ℝ) (u : ℝ → Fin n → V n → ℂ) : Prop :=
  ∃ T', T < T' ∧ Mild κ q u0 u (Ico 0 T')

lemma extend {κ c A L : ℝ} (hκ : 0 < κ) {q : QT n} (hq : QB q c) {u0 : Fin n → V n → ℂ} (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hap : ∀ (S : Set ℝ) (u : ℝ → Fin n → V n → ℂ), TD' S → Mild κ q u0 u S →
      ∀ t ∈ S, ∫⁻ ξ, am (u t) ξ ≤ ENNReal.ofReal (A * Real.exp (L * t))) (M : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ T, 0 ≤ T → T ≤ M → ∀ u, Good κ q u0 T u → ∃ v, Good κ q u0 (T + δ) v ∧ ∀ t ≤ T, v t = u t := by
  obtain ⟨τ, hτ, hmaj⟩ := local_maj' n hκ hq.c0 (A * Real.exp (L * M)) (by positivity)
  refine ⟨τ / 2, by positivity, fun T hT hTM u hu => ?_⟩
  obtain ⟨T', hT', hu⟩ := hu
  have hTm : T ∈ Ico 0 T' := ⟨hT, hT'⟩
  have hdec : ∀ K, ∃ B : ℝ, 0 ≤ B ∧ ∀ i ξ, W K ξ * ‖u T i ξ‖ ≤ B := fun K => by
    obtain ⟨B, hB, hb⟩ := hu.decay K T
    exact ⟨B, hB, hb T hTm le_rfl⟩
  have hm : ∀ i, Measurable (u T i) := fun i => slice (hu.meas i) T
  have ham : Measurable (am (u T)) := (meas_sz hm).ennreal_ofReal
  have h1 : ∫⁻ ξ, am (u T) ξ ≤ ENNReal.ofReal (A * Real.exp (L * M)) :=
    (hap _ u (TD'_Ico T') hu T hTm).trans (ENNReal.ofReal_le_ofReal (by gcongr))
  have hMB := (hmaj (am (u T)) ham (am_rap hdec) h1).mono (show Ico 0 τ ⊆ Icc 0 τ from fun x hx => ⟨hx.1, hx.2.le⟩)
  obtain ⟨w, hw, -⟩ := exists_mild hκ hq (TD_Ico τ) measurableSet_Ico ham hm (hu.conj T hTm) (le_am (u T)) hMB
  exact ⟨_, ⟨T + τ, by linarith, glue hq hT hT' hτ hu hw⟩, fun t ht => if_pos ht⟩

lemma unit_step {κ c A L : ℝ} (hκ : 0 < κ) {q : QT n} (hq : QB q c) {u0 : Fin n → V n → ℂ} (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hap : ∀ (S : Set ℝ) (u : ℝ → Fin n → V n → ℂ), TD' S → Mild κ q u0 u S →
      ∀ t ∈ S, ∫⁻ ξ, am (u t) ξ ≤ ENNReal.ofReal (A * Real.exp (L * t))) (m : ℕ) (u : ℝ → Fin n → V n → ℂ)
    (hu : Good κ q u0 m u) : ∃ v, Good κ q u0 ((m + 1 : ℕ) : ℝ) v ∧ ∀ t ≤ (m : ℝ), v t = u t := by
  obtain ⟨δ, hδ, hext⟩ := extend hκ hq hA hL hap ((m:ℝ) + 1)
  have key : ∀ j : ℕ, ∃ v, Good κ q u0 (min ((m:ℝ) + j * δ) (m + 1)) v ∧ ∀ t ≤ (m : ℝ), v t = u t := by
    intro j
    induction j with
    | zero => exact ⟨u, by simpa using hu, fun _ _ => rfl⟩
    | succ j ih =>
      obtain ⟨v, hv, hvu⟩ := ih
      have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
      have hj : 0 ≤ (j:ℝ) * δ := by positivity
      have hge : (m:ℝ) ≤ min ((m:ℝ) + j * δ) (m + 1) := le_min (by linarith) (by linarith)
      obtain ⟨v', ⟨T', hT', hv'⟩, hv'v⟩ := hext _ (hm0.trans hge) (min_le_right _ _) v hv
      refine ⟨v', ⟨T', lt_of_le_of_lt ?_ hT', hv'⟩, fun t ht => by rw [hv'v t (ht.trans hge), hvu t ht]⟩
      rw [← min_add_add_right]
      push_cast
      exact min_le_min (by linarith) (by linarith)
  obtain ⟨j, hj⟩ := exists_nat_ge (1 / δ)
  obtain ⟨v, hv, h⟩ := key j
  refine ⟨v, ?_, h⟩
  rw [min_eq_right (by rw [div_le_iff₀ hδ] at hj; linarith)] at hv
  push_cast; exact hv

theorem global_mild {κ c A L : ℝ} (hκ : 0 < κ) {q : QT n} (hq : QB q c) {u0 : Fin n → V n → ℂ} (hu0 : ∀ i, Measurable (u0 i))
    (hcj : ∀ i ξ, u0 i (-ξ) = starRingEnd ℂ (u0 i ξ))
    (hdec : ∀ K, ∃ B : ℝ, 0 ≤ B ∧ ∀ i ξ, W K ξ * ‖u0 i ξ‖ ≤ B) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hap : ∀ (S : Set ℝ) (u : ℝ → Fin n → V n → ℂ), TD' S → Mild κ q u0 u S →
      ∀ t ∈ S, ∫⁻ ξ, am (u t) ξ ≤ ENNReal.ofReal (A * Real.exp (L * t))) :
    ∃ u, Mild κ q u0 u (Ici 0) := by
  have hstart : ∃ u, Good κ q u0 ((0:ℕ):ℝ) u := by
    obtain ⟨B, hB, hb⟩ := am_rap hdec (n+1)
    obtain ⟨T, hT, hmaj⟩ := local_maj n hκ hq.c0 B hB
    have ham : Measurable (am u0) := (meas_sz hu0).ennreal_ofReal
    have hMB := (hmaj (am u0) ham (am_rap hdec) hb).mono (show Ico 0 T ⊆ Icc 0 T from fun x hx => ⟨hx.1, hx.2.le⟩)
    obtain ⟨u, hu, -⟩ := exists_mild hκ hq (TD_Ico T) measurableSet_Ico ham hu0 hcj (le_am u0) hMB
    exact ⟨u, T, by simpa using hT, hu⟩
  obtain ⟨U0, hU0⟩ := hstart
  have hst := unit_step hκ hq hA hL hap
  choose! f hf using hst
  let U : ℕ → ℝ → Fin n → V n → ℂ := fun m => Nat.rec U0 (fun m u => f m u) m
  have hUs : ∀ m, U (m + 1) = f m (U m) := fun _ => rfl
  have hG : ∀ m : ℕ, Good κ q u0 (m : ℝ) (U m) := by
    intro m
    induction m with
    | zero => exact hU0
    | succ m ih => rw [hUs]; exact (hf m (U m) ih).1
  have hag : ∀ m k : ℕ, m ≤ k → ∀ t ≤ (m:ℝ), U k t = U m t := by
    intro m k hk
    induction k, hk using Nat.le_induction with
    | base => intro _ _; rfl
    | succ k hk ih =>
      intro t ht
      rw [hUs, (hf k (U k) (hG k)).2 t (ht.trans (Nat.cast_le.2 hk)), ih t ht]
  set u : ℝ → Fin n → V n → ℂ := fun t => U ⌈t⌉₊ t with hu
  have hum : ∀ (m : ℕ) (t : ℝ), t ≤ m → u t = U m t := fun m t ht =>
    (hag ⌈t⌉₊ m (Nat.ceil_le.2 ht) t (Nat.le_ceil t)).symm
  refine ⟨u, fun i => ?_, fun K τ => ?_, fun t ht i ξ => ?_, fun t ht i ξ => ?_⟩
  · apply measurable_of_tendsto_metrizable (f := fun m (p : ℝ × V n) => U m p.1 i p.2)
    · intro m; obtain ⟨T', -, h⟩ := hG m; exact h.meas i
    · rw [tendsto_pi_nhds]; intro p
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ⌈p.1⌉₊] with m hm
      rw [hum m p.1 (Nat.ceil_le.1 hm)]
  · obtain ⟨T', hT', h⟩ := hG ⌈τ⌉₊
    obtain ⟨B, hB, hb⟩ := h.decay K τ
    refine ⟨B, hB, fun t ht htτ i ξ => ?_⟩
    have h1 : t ≤ (⌈τ⌉₊ : ℝ) := htτ.trans (Nat.le_ceil τ)
    rw [hum _ t h1]; exact hb t ⟨ht, h1.trans_lt hT'⟩ htτ i ξ
  · obtain ⟨T', hT', h⟩ := hG ⌈t⌉₊
    have h1 : t ≤ (⌈t⌉₊ : ℝ) := Nat.le_ceil t
    rw [hum _ t h1, h.eq t ⟨ht, h1.trans_lt hT'⟩ i ξ]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    simp only [hum _ s (hs.2.le.trans h1)]
  · obtain ⟨T', hT', h⟩ := hG ⌈t⌉₊
    have h1 : t ≤ (⌈t⌉₊ : ℝ) := Nat.le_ceil t
    rw [hum _ t h1]; exact h.conj t ⟨ht, h1.trans_lt hT'⟩ i ξ

open NavierStokes in
theorem global_two {ν : ℝ} (hν : 0 < ν) {u₀ : Vec 2 → Vec 2} (h : IsInitialData u₀) :
    ∃ (u : ℝ → Vec 2 → Vec 2) (p : ℝ → Vec 2 → ℝ), IsSolution ν u₀ u p := by
  obtain ⟨u0, hF⟩ := FD_exists h
  have hκ : 0 < 4 * Real.pi ^ 2 * ν := by positivity
  obtain ⟨A, L, hA, hL, hap⟩ := apriori hκ hF.meas hF.decay hF.div
  obtain ⟨u, hu⟩ := global_mild hκ (qNS_QB 2) hF.meas hF.conj hF.decay hA hL hap
  refine assemble TD'_Ici (mem_Ici.2 le_rfl) hu hF.inv hF.div ⟨∑ i, ∫ ξ, ‖u 0 i ξ‖ ^ 2, fun t ht i => ?_⟩
  exact (Finset.single_le_sum (f := fun i => ∫ ξ, ‖u t i ξ‖ ^ 2) (fun i _ => integral_nonneg fun ξ => by positivity)
    (Finset.mem_univ i)).trans (hu.energy hκ.le TD'_Ici hF.div ht)

end NSF
end

theorem solution (ν : ℝ) (hν : 0 < ν) (u₀ : NavierStokes.Vec 2 → NavierStokes.Vec 2)
    (h₀ : NavierStokes.IsInitialData u₀) :
    ∃ (u : ℝ → NavierStokes.Vec 2 → NavierStokes.Vec 2) (p : ℝ → NavierStokes.Vec 2 → ℝ), NavierStokes.IsSolution ν u₀ u p :=
  NSF.global_two hν h₀
