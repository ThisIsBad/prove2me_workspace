import Mathlib
import Definitions.Def_SilverRateSC_arcK
import Definitions.Def_OrabonaOL_OGD_IsEuclideanProj
import Definitions.Def_SilverRateSC_aBeta
import Definitions.Def_SilverRateSC_etaGap
import Definitions.Def_SilverRateSC_IsTransfer
import Definitions.Def_SilverRateSC_IsLocalComponent
import Definitions.Def_SilverRateSC_envSupp

namespace P_lemma_A_2
open SilverRateSC

/-! ### Backward construction of the gap trajectory -/

noncomputable def arW (κ β τ lam h : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (y.1 + h / κ * (lam + τ / β + β) + (1 - 1 / κ) * h / 2 * β,
    y.2 - h / κ * (τ + β) - (1 - 1 / κ) * h / 2 * β)

noncomputable def arE (β : ℝ) (y : ℝ × ℝ) : ℝ :=
  max β ((1 + β) * y.2 / Real.sqrt (y.1 ^ 2 + y.2 ^ 2))

noncomputable def arX (β e : ℝ) : ℝ := Real.sqrt ((1 + β) ^ 2 - e ^ 2)

noncomputable def arStep (κ β τ lam h : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (((arW κ β τ lam h y).1 + (1 - 1 / κ) * h / 2 * arX β (arE β (arW κ β τ lam h y))) / (1 - h / κ),
    ((arW κ β τ lam h y).2 + (1 - 1 / κ) * h / 2 * arE β (arW κ β τ lam h y)) / (1 - h / κ))

noncomputable def arY (κ β τ lam : ℝ) : List ℝ → ℝ × ℝ
  | [] => (0, 1 + β)
  | h :: t => arStep κ β τ lam h (arY κ β τ lam t)

noncomputable def arEe (κ β τ lam : ℝ) : List ℝ → ℝ
  | [] => 1 + β
  | h :: t => arE β (arW κ β τ lam h (arY κ β τ lam t))

def arNrm (β a b e : ℝ) : Prop :=
  ∃ t l : ℝ, 0 ≤ t ∧ 0 ≤ l ∧ a = t * arX β e ∧ b = t * e - l ∧ l * (e - β) = 0

lemma arE_ge (β : ℝ) (y : ℝ × ℝ) : β ≤ arE β y := le_max_left _ _

lemma arE_le (β : ℝ) (hβ : 0 < β) (y : ℝ × ℝ) : arE β y ≤ 1 + β := by
  refine max_le (by linarith) ?_
  have h1 : y.2 ≤ Real.sqrt (y.1 ^ 2 + y.2 ^ 2) := by
    apply Real.le_sqrt_of_sq_le; nlinarith [sq_nonneg y.1]
  have h2 := Real.sqrt_nonneg (y.1 ^ 2 + y.2 ^ 2)
  apply div_le_of_le_mul₀ h2 (by linarith)
  exact mul_le_mul_of_nonneg_left h1 (by linarith)

lemma arX_nonneg (β e : ℝ) : 0 ≤ arX β e := Real.sqrt_nonneg _

lemma arX_sq (β e : ℝ) (hβ : 0 < β) (h1 : β ≤ e) (h2 : e ≤ 1 + β) :
    arX β e ^ 2 = (1 + β) ^ 2 - e ^ 2 := by
  unfold arX; rw [Real.sq_sqrt]; nlinarith

lemma arX_anti (β e e' : ℝ) (hβ : 0 < β) (h1 : β ≤ e) (h : e ≤ e') : arX β e' ≤ arX β e := by
  unfold arX; apply Real.sqrt_le_sqrt; nlinarith

lemma arX_top (β : ℝ) : arX β (1 + β) = 0 := by unfold arX; simp

/-- the direction bound for the cosine -/
lemma ar_cos (a b a' b' : ℝ) (ha : 0 ≤ a) (haa : a ≤ a') (hbb : b' ≤ b) (hb : 0 < b') :
    b' / Real.sqrt (a' ^ 2 + b' ^ 2) ≤ b / Real.sqrt (a ^ 2 + b ^ 2) := by
  have hb0 : 0 < b := by linarith
  have h1 : 0 < Real.sqrt (a' ^ 2 + b' ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h2 : 0 < Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [div_le_div_iff₀ h1 h2]
  refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have h3 : b' ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hb.le hbb 2
  have h4 : a ^ 2 ≤ a' ^ 2 := pow_le_pow_left₀ ha haa 2
  have h5 := mul_le_mul h3 h4 (by positivity) (by positivity)
  nlinarith

lemma arE_mono (β : ℝ) (hβ : 0 < β) (y y' : ℝ × ℝ) (ha : 0 ≤ y.1) (haa : y.1 ≤ y'.1)
    (hbb : y'.2 ≤ y.2) : arE β y' ≤ arE β y := by
  unfold arE
  rcases le_or_gt y'.2 0 with h | h
  · refine max_le (le_max_left _ _) ?_
    refine le_trans ?_ (le_max_left _ _)
    refine le_trans (div_nonpos_of_nonpos_of_nonneg ?_ (Real.sqrt_nonneg _)) hβ.le
    nlinarith
  · apply max_le_max le_rfl
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (ar_cos _ _ _ _ ha haa hbb h) (by linarith)

lemma arNrm_w (β : ℝ) (hβ : 0 < β) (y : ℝ × ℝ) (ha : 0 ≤ y.1) (hpos : 0 < y.1 ^ 2 + y.2 ^ 2) :
    arNrm β y.1 y.2 (arE β y) := by
  set a := y.1 with hae
  set b := y.2 with hbe
  set n := Real.sqrt (a ^ 2 + b ^ 2) with hn
  have hn0 : 0 < n := Real.sqrt_pos.2 hpos
  have hn2 : n ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hpos.le
  have hR : 0 < 1 + β := by linarith
  rcases le_total β ((1 + β) * b / n) with h | h
  · have e : arE β y = (1 + β) * b / n := max_eq_right h
    have ex : arX β (arE β y) = (1 + β) * a / n := by
      rw [e]
      unfold arX
      have : (1 + β) ^ 2 - ((1 + β) * b / n) ^ 2 = ((1 + β) * a / n) ^ 2 := by
        rw [div_pow, div_pow]
        field_simp
        rw [hn2]; ring
      rw [this, Real.sqrt_sq (by positivity)]
    refine ⟨n / (1 + β), 0, by positivity, le_rfl, ?_, ?_, by ring⟩
    · rw [ex]; field_simp
    · rw [e]; field_simp; ring
  · have e : arE β y = β := max_eq_left h
    rw [e]
    have hX2 := arX_sq β β hβ le_rfl (by linarith)
    have hX0 : 0 < arX β β := by
      unfold arX; apply Real.sqrt_pos.2; nlinarith
    set X := arX β β with hX
    have h3 : (1 + β) * b ≤ β * n := by rwa [div_le_iff₀ hn0] at h
    have h4 : b * X ≤ β * a := by
      rcases le_or_gt b 0 with hb | hb
      · nlinarith [mul_nonneg hβ.le ha, mul_nonneg (neg_nonneg.2 hb) hX0.le]
      · refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
        have h5 := pow_le_pow_left₀ (by positivity) h3 2
        rw [mul_pow, mul_pow, hn2] at h5
        rw [mul_pow, mul_pow, hX2]
        nlinarith
    refine ⟨a / X, a / X * β - b, by positivity, ?_, ?_, by ring, by ring⟩
    · have : a / X * β - b = (β * a - b * X) / X := by field_simp
      rw [this]; exact div_nonneg (by linarith) hX0.le
    · change a = a / X * X
      field_simp

lemma arE_le_nrm (β : ℝ) (hβ : 0 < β) (y : ℝ × ℝ) (e : ℝ) (he1 : β ≤ e) (he2 : e ≤ 1 + β)
    (hpos : 0 < y.1 ^ 2 + y.2 ^ 2) (h : arNrm β y.1 y.2 e) : arE β y ≤ e := by
  obtain ⟨t, l, ht, hl, ha, hb, hle⟩ := h
  refine max_le he1 ?_
  have hn0 : 0 < Real.sqrt (y.1 ^ 2 + y.2 ^ 2) := Real.sqrt_pos.2 hpos
  rw [div_le_iff₀ hn0]
  have hX2 := arX_sq β e hβ he1 he2
  have he0 : 0 < e := hβ.trans_le he1
  rcases le_or_gt y.2 0 with hb0 | hb0
  · have : 0 ≤ e * Real.sqrt (y.1 ^ 2 + y.2 ^ 2) := by positivity
    nlinarith
  · refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hpos.le]
    have h1 : y.2 ≤ t * e := by linarith
    have h2 : y.2 ^ 2 ≤ (t * e) ^ 2 := pow_le_pow_left₀ hb0.le h1 2
    have h3 : y.2 ^ 2 * arX β e ^ 2 ≤ (t * e) ^ 2 * arX β e ^ 2 :=
      mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    have h4 : y.1 ^ 2 = t ^ 2 * arX β e ^ 2 := by rw [ha]; ring
    nlinarith

structure ArH (κ β : ℝ) (hs : List ℝ) : Prop where
  hκ : 1 < κ
  hβ : 0 < β
  hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ

lemma ArH.tail {κ β h : ℝ} {t : List ℝ} (H : ArH κ β (h :: t)) : ArH κ β t :=
  ⟨H.hκ, H.hβ, fun x hx => H.hh x (List.mem_cons_of_mem _ hx)⟩

lemma ArH.head {κ β h : ℝ} {t : List ℝ} (H : ArH κ β (h :: t)) :
    0 ≤ h ∧ 0 ≤ h / κ ∧ 0 < 1 - h / κ ∧ 0 ≤ (1 - 1 / κ) * h / 2 ∧ 0 < 1 - 1 / κ := by
  have hκ0 : 0 < κ := by linarith [H.hκ]
  obtain ⟨a, b⟩ := H.hh h List.mem_cons_self
  have h1 := (div_lt_one hκ0).2 b
  have h2 : 0 < 1 - 1 / κ := by have := (div_lt_one hκ0).2 H.hκ; linarith
  exact ⟨a, by positivity, by linarith, by positivity, h2⟩

lemma arEe_bd {κ β : ℝ} (hβ : 0 < β) (τ lam : ℝ) (l : List ℝ) :
    β ≤ arEe κ β τ lam l ∧ arEe κ β τ lam l ≤ 1 + β := by
  cases l with
  | nil => exact ⟨by simp [arEe], le_rfl⟩
  | cons h t => exact ⟨arE_ge _ _, arE_le _ hβ _⟩

lemma arY_nn {κ β : ℝ} {l : List ℝ} (H : ArH κ β l) (τ lam : ℝ) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam) :
    0 ≤ (arY κ β τ lam l).1 ∧ 0 < (arY κ β τ lam l).1 ^ 2 + (arY κ β τ lam l).2 ^ 2 := by
  induction l with
  | nil => have := H.hβ; simp only [arY]; exact ⟨le_rfl, by positivity⟩
  | cons h t ih =>
    obtain ⟨i1, i2⟩ := ih H.tail
    obtain ⟨h1, h2, h3, h4, h5⟩ := H.head
    have hβ := H.hβ
    have hX := arX_nonneg β (arE β (arW κ β τ lam h (arY κ β τ lam t)))
    have hw : 0 ≤ (arW κ β τ lam h (arY κ β τ lam t)).1 := by simp only [arW]; positivity
    have ha : 0 ≤ (arY κ β τ lam (h :: t)).1 := by
      simp only [arY, arStep]; positivity
    refine ⟨ha, ?_⟩
    rcases h1.eq_or_lt with h0 | h0
    · subst h0
      simp only [arY, arStep, arW]
      simpa using i2
    · have h6 : 0 < (1 - 1 / κ) * h / 2 * β := by positivity
      have hw' : 0 < (arW κ β τ lam h (arY κ β τ lam t)).1 := by simp only [arW]; positivity
      have : 0 < (arY κ β τ lam (h :: t)).1 := by simp only [arY, arStep]; positivity
      positivity

lemma arW_nn {κ β h : ℝ} {t : List ℝ} (H : ArH κ β (h :: t)) (τ lam : ℝ) (hτ : 0 ≤ τ)
    (hlam : 0 ≤ lam) :
    (arY κ β τ lam t).1 ≤ (arW κ β τ lam h (arY κ β τ lam t)).1 ∧
    (arW κ β τ lam h (arY κ β τ lam t)).2 ≤ (arY κ β τ lam t).2 ∧
    0 < (arW κ β τ lam h (arY κ β τ lam t)).1 ^ 2 + (arW κ β τ lam h (arY κ β τ lam t)).2 ^ 2 := by
  obtain ⟨i1, i2⟩ := arY_nn H.tail τ lam hτ hlam
  obtain ⟨h1, h2, h3, h4, h5⟩ := H.head
  have hβ := H.hβ
  refine ⟨?_, ?_, ?_⟩
  · simp only [arW]
    have : 0 ≤ h / κ * (lam + τ / β + β) := by positivity
    have : 0 ≤ (1 - 1 / κ) * h / 2 * β := by positivity
    linarith
  · simp only [arW]
    have : 0 ≤ h / κ * (τ + β) := by positivity
    have : 0 ≤ (1 - 1 / κ) * h / 2 * β := by positivity
    linarith
  · rcases h1.eq_or_lt with h0 | h0
    · subst h0
      simp only [arW]
      simpa using i2
    · have h6 : 0 < (1 - 1 / κ) * h / 2 * β := by positivity
      have hw' : 0 < (arW κ β τ lam h (arY κ β τ lam t)).1 := by simp only [arW]; positivity
      positivity

lemma arNrm_Y {κ β : ℝ} {l : List ℝ} (H : ArH κ β l) (τ lam : ℝ) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam) :
    arNrm β (arY κ β τ lam l).1 (arY κ β τ lam l).2 (arEe κ β τ lam l) := by
  cases l with
  | nil => exact ⟨1, 0, zero_le_one, le_rfl, by simp [arY, arEe, arX_top], by simp [arY, arEe], by simp⟩
  | cons h t =>
    obtain ⟨i1, i2⟩ := arY_nn H.tail τ lam hτ hlam
    obtain ⟨w1, w2, w3⟩ := arW_nn H τ lam hτ hlam
    obtain ⟨h1, h2, h3, h4, h5⟩ := H.head
    obtain ⟨s, l, hs, hl, e1, e2, e3⟩ := arNrm_w β H.hβ _ (i1.trans w1) w3
    refine ⟨(s + (1 - 1 / κ) * h / 2) / (1 - h / κ), l / (1 - h / κ), by positivity, by positivity,
      ?_, ?_, ?_⟩
    · simp only [arY, arStep, arEe]
      rw [e1]
      ring
    · simp only [arY, arStep, arEe]
      conv_lhs => rw [e2]
      ring
    · simp only [arEe]
      rw [div_mul_eq_mul_div, e3, zero_div]

lemma arEe_mono {κ β h : ℝ} {t : List ℝ} (H : ArH κ β (h :: t)) (τ lam : ℝ) (hτ : 0 ≤ τ)
    (hlam : 0 ≤ lam) : arEe κ β τ lam (h :: t) ≤ arEe κ β τ lam t := by
  obtain ⟨i1, i2⟩ := arY_nn H.tail τ lam hτ hlam
  obtain ⟨w1, w2, w3⟩ := arW_nn H τ lam hτ hlam
  have hb := arEe_bd (κ := κ) H.hβ τ lam t
  exact (arE_mono β H.hβ _ _ i1 w1 w2).trans
    (arE_le_nrm β H.hβ _ _ hb.1 hb.2 i2 (arNrm_Y H.tail τ lam hτ hlam))

/-- the step for the second coordinate, in terms of `Y = τ + β - b` -/
lemma arY_rec2 {κ β h : ℝ} {t : List ℝ} (H : ArH κ β (h :: t)) (τ lam : ℝ) :
    (1 - h / κ) * (τ + β - (arY κ β τ lam (h :: t)).2) =
      (τ + β - (arY κ β τ lam t).2) - (1 - 1 / κ) * h / 2 * (arEe κ β τ lam (h :: t) - β) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := H.head
  have e : (1 - h / κ) * (arY κ β τ lam (h :: t)).2 =
      (arW κ β τ lam h (arY κ β τ lam t)).2 +
        (1 - 1 / κ) * h / 2 * arEe κ β τ lam (h :: t) := by
    simp only [arY, arStep, arEe]
    rw [mul_div_cancel₀ _ h3.ne']
  rw [mul_sub, e]
  simp only [arW]
  ring

lemma arY_rec1 {κ β h : ℝ} {t : List ℝ} (H : ArH κ β (h :: t)) (τ lam : ℝ) :
    (1 - h / κ) * (arY κ β τ lam (h :: t)).1 = (arY κ β τ lam t).1 +
      h / κ * (lam + τ / β + β) +
        (1 - 1 / κ) * h / 2 * (β + arX β (arEe κ β τ lam (h :: t))) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := H.head
  simp only [arY, arStep, arEe]
  rw [mul_div_cancel₀ _ h3.ne']
  simp only [arW]
  ring

/-- monotonicity in `τ` -/
lemma arY_mono {κ β : ℝ} {l : List ℝ} (H : ArH κ β l) (τ τ' lam : ℝ) (hτ : 0 ≤ τ) (hττ : τ ≤ τ')
    (hlam : 0 ≤ lam) : (arY κ β τ lam l).1 ≤ (arY κ β τ' lam l).1 ∧
      (arY κ β τ' lam l).2 ≤ (arY κ β τ lam l).2 := by
  induction l with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons h t ih =>
    obtain ⟨m1, m2⟩ := ih H.tail
    obtain ⟨i1, i2⟩ := arY_nn H.tail τ lam hτ hlam
    obtain ⟨w1, w2, w3⟩ := arW_nn H τ lam hτ hlam
    obtain ⟨h1, h2, h3, h4, h5⟩ := H.head
    have hβ := H.hβ
    have hdiv : τ / β ≤ τ' / β := div_le_div_of_nonneg_right hττ hβ.le
    have q1 : (arW κ β τ lam h (arY κ β τ lam t)).1 ≤ (arW κ β τ' lam h (arY κ β τ' lam t)).1 := by
      simp only [arW]
      have := mul_le_mul_of_nonneg_left (show lam + τ / β + β ≤ lam + τ' / β + β by linarith) h2
      linarith
    have q2 : (arW κ β τ' lam h (arY κ β τ' lam t)).2 ≤ (arW κ β τ lam h (arY κ β τ lam t)).2 := by
      simp only [arW]
      have := mul_le_mul_of_nonneg_left (show τ + β ≤ τ' + β by linarith) h2
      linarith
    have q3 := arE_mono β hβ _ _ (i1.trans w1) q1 q2
    have q4 := arX_anti β _ _ hβ (arE_ge β (arW κ β τ' lam h (arY κ β τ' lam t))) q3
    simp only [arY, arStep]
    constructor
    · apply div_le_div_of_nonneg_right _ h3.le
      have := mul_le_mul_of_nonneg_left q4 h4
      linarith
    · apply div_le_div_of_nonneg_right _ h3.le
      have := mul_le_mul_of_nonneg_left q3 h4
      linarith

/-- continuity on the quadrant of parameters -/
def arQ : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ 0 ≤ q.2}

lemma arW_cont {κ β h : ℝ} {f : ℝ × ℝ → ℝ × ℝ} (hf : ContinuousOn f arQ) :
    ContinuousOn (fun q : ℝ × ℝ => arW κ β q.1 q.2 h (f q)) arQ := by
  have h1 : ContinuousOn (fun q : ℝ × ℝ => q.1) arQ := continuous_fst.continuousOn
  have h2 : ContinuousOn (fun q : ℝ × ℝ => q.2) arQ := continuous_snd.continuousOn
  have f1 : ContinuousOn (fun q => (f q).1) arQ := continuous_fst.comp_continuousOn hf
  have f2 : ContinuousOn (fun q => (f q).2) arQ := continuous_snd.comp_continuousOn hf
  unfold arW
  apply ContinuousOn.prodMk
  · exact (f1.add (continuousOn_const.mul ((h2.add (h1.div_const _)).add continuousOn_const))).add
      continuousOn_const
  · exact (f2.sub (continuousOn_const.mul (h1.add continuousOn_const))).sub continuousOn_const

lemma arE_cont {β : ℝ} {f : ℝ × ℝ → ℝ × ℝ} (hf : ContinuousOn f arQ)
    (h0 : ∀ q ∈ arQ, 0 < (f q).1 ^ 2 + (f q).2 ^ 2) :
    ContinuousOn (fun q : ℝ × ℝ => arE β (f q)) arQ := by
  have f1 : ContinuousOn (fun q => (f q).1) arQ := continuous_fst.comp_continuousOn hf
  have f2 : ContinuousOn (fun q => (f q).2) arQ := continuous_snd.comp_continuousOn hf
  unfold arE
  refine (continuous_const.max continuous_id : Continuous fun x : ℝ => max β x).comp_continuousOn
    ((continuousOn_const.mul f2).div ((f1.pow 2).add (f2.pow 2)).sqrt ?_)
  intro q hq
  exact (Real.sqrt_pos.2 (h0 q hq)).ne'

lemma arX_cont {β : ℝ} {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f arQ) :
    ContinuousOn (fun q : ℝ × ℝ => arX β (f q)) arQ := by
  unfold arX
  exact (continuousOn_const.sub (hf.pow 2)).sqrt

lemma arY_cont {κ β : ℝ} {l : List ℝ} (H : ArH κ β l) :
    ContinuousOn (fun q : ℝ × ℝ => arY κ β q.1 q.2 l) arQ := by
  induction l with
  | nil => exact continuousOn_const
  | cons h t ih =>
    have hW := arW_cont (κ := κ) (β := β) (h := h) (ih H.tail)
    have hE := arE_cont (β := β) hW (fun q hq => (arW_nn H q.1 q.2 hq.1 hq.2).2.2)
    have hX := arX_cont (β := β) hE
    have f1 := continuous_fst.comp_continuousOn hW
    have f2 := continuous_snd.comp_continuousOn hW
    simp only [arY]
    unfold arStep
    apply ContinuousOn.prodMk
    · exact (f1.add (continuousOn_const.mul hX)).div_const _
    · exact (f2.add (continuousOn_const.mul hE)).div_const _

lemma arEe_cont {κ β : ℝ} {l : List ℝ} (H : ArH κ β l) :
    ContinuousOn (fun q : ℝ × ℝ => arEe κ β q.1 q.2 l) arQ := by
  cases l with
  | nil => exact continuousOn_const
  | cons h t =>
    exact arE_cont (β := β) (arW_cont (arY_cont H.tail))
      (fun q hq => (arW_nn H q.1 q.2 hq.1 hq.2).2.2)

/-! ### Choice of `τ` -/

lemma arY_low {κ β : ℝ} {l : List ℝ} (H : ArH κ β l) (lam : ℝ) :
    1 + β ≤ (arY κ β 1 lam l).2 := by
  induction l with
  | nil => exact le_rfl
  | cons h t ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := H.head
    have hr := arY_rec2 H 1 lam
    have hb := (arEe_bd (κ := κ) H.hβ 1 lam (h :: t)).1
    have := mul_nonneg h4 (sub_nonneg.2 hb)
    have h6 : (1 - h / κ) * (1 + β - (arY κ β 1 lam (h :: t)).2) ≤ 0 := by
      have := ih H.tail; linarith
    by_contra hcon
    push Not at hcon
    have := mul_pos h3 (sub_pos.2 hcon)
    linarith

lemma arY_high {κ β : ℝ} {l : List ℝ} (H : ArH κ β l) (τ lam : ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hτ : τ = 1 + (1 - 1 / κ) / 2 * l.sum + A) : A ≤ τ + β - (arY κ β τ lam l).2 := by
  induction l generalizing A with
  | nil => simp [arY, hτ]
  | cons h t ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := H.head
    have hr := arY_rec2 H τ lam
    have hb := (arEe_bd (κ := κ) H.hβ τ lam (h :: t)).2
    have h6 := mul_le_mul_of_nonneg_left (show arEe κ β τ lam (h :: t) - β ≤ 1 by linarith) h4
    have h7 := ih H.tail (A + (1 - 1 / κ) * h / 2) (by positivity)
      (by rw [hτ, List.sum_cons]; ring)
    have h8 : A ≤ (1 - h / κ) * (τ + β - (arY κ β τ lam (h :: t)).2) := by linarith
    by_contra hcon
    push Not at hcon
    have h9 := mul_lt_mul_of_pos_left hcon h3
    nlinarith

lemma ar_root {κ β : ℝ} {l : List ℝ} (H : ArH κ β l) (lam : ℝ) (hlam : 0 ≤ lam) :
    ∃ τ : ℝ, 1 ≤ τ ∧ τ ≤ 1 + (1 - 1 / κ) / 2 * l.sum ∧ (arY κ β τ lam l).2 = τ + β := by
  have hκ0 : 0 < κ := by linarith [H.hκ]
  have h2 : 0 < 1 - 1 / κ := by have := (div_lt_one hκ0).2 H.hκ; linarith
  have hs : 0 ≤ l.sum := List.sum_nonneg (fun x hx => (H.hh x hx).1)
  have hU : 1 ≤ 1 + (1 - 1 / κ) / 2 * l.sum := by
    have : 0 ≤ (1 - 1 / κ) / 2 * l.sum := by positivity
    linarith
  have hc : ContinuousOn (fun τ : ℝ => τ + β - (arY κ β τ lam l).2)
      (Set.Icc 1 (1 + (1 - 1 / κ) / 2 * l.sum)) := by
    apply (continuousOn_id.add continuousOn_const).sub
    have h3 := continuous_snd.comp_continuousOn (arY_cont H)
    refine h3.comp (f := fun τ : ℝ => (τ, lam))
      (continuousOn_id.prodMk continuousOn_const) ?_
    intro τ hτ
    exact ⟨by linarith [hτ.1], hlam⟩
  have h0 : (0:ℝ) ∈ Set.Icc (1 + β - (arY κ β 1 lam l).2)
      (1 + (1 - 1 / κ) / 2 * l.sum + β - (arY κ β (1 + (1 - 1 / κ) / 2 * l.sum) lam l).2) := by
    constructor
    · have := arY_low H lam; linarith
    · exact arY_high H _ lam 0 le_rfl (by ring)
  obtain ⟨τ, hτ, he⟩ := intermediate_value_Icc hU hc h0
  refine ⟨τ, hτ.1, hτ.2, ?_⟩
  simp only at he
  linarith

lemma ar_choose {κ β : ℝ} {l : List ℝ} (H : ArH κ β l) :
    ∃ T : ℝ → ℝ, ContinuousOn T (Set.Ici 0) ∧ ∀ lam, 0 ≤ lam → 1 ≤ T lam ∧
      T lam ≤ 1 + (1 - 1 / κ) / 2 * l.sum ∧ (arY κ β (T lam) lam l).2 = T lam + β := by
  have hex : ∀ lam : ℝ, ∃ τ : ℝ, 0 ≤ lam → 1 ≤ τ ∧ τ ≤ 1 + (1 - 1 / κ) / 2 * l.sum ∧
      (arY κ β τ lam l).2 = τ + β := by
    intro lam
    by_cases h : 0 ≤ lam
    · obtain ⟨τ, h1⟩ := ar_root H lam h
      exact ⟨τ, fun _ => h1⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose T hT using hex
  refine ⟨T, ?_, hT⟩
  have hcl : ∀ τ : ℝ, 0 ≤ τ → ContinuousOn (fun lam : ℝ => τ + β - (arY κ β τ lam l).2)
      (Set.Ici 0) := by
    intro τ hτ
    apply continuousOn_const.sub
    have h3 := continuous_snd.comp_continuousOn (arY_cont H)
    refine h3.comp (f := fun lam : ℝ => (τ, lam)) (continuousOn_const.prodMk continuousOn_id) ?_
    intro lam hlam
    exact ⟨hτ, hlam⟩
  intro lam0 hl0
  rw [Metric.continuousWithinAt_iff']
  intro ε hε
  obtain ⟨t1, t2, t3⟩ := hT lam0 hl0
  set δ := min (ε / 2) (1 / 2) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  have hδ2 : δ ≤ ε / 2 := min_le_left _ _
  have hup : 0 < T lam0 + δ + β - (arY κ β (T lam0 + δ) lam0 l).2 := by
    have := (arY_mono H (T lam0) (T lam0 + δ) lam0 (by linarith) (by linarith) hl0).2
    linarith
  have hlo : T lam0 - δ + β - (arY κ β (T lam0 - δ) lam0 l).2 < 0 := by
    have := (arY_mono H (T lam0 - δ) (T lam0) lam0 (by linarith) (by linarith) hl0).2
    linarith
  have e1 := (hcl (T lam0 + δ) (by linarith) lam0 hl0).eventually (lt_mem_nhds hup)
  have e2 := (hcl (T lam0 - δ) (by linarith) lam0 hl0).eventually (gt_mem_nhds hlo)
  filter_upwards [e1, e2, self_mem_nhdsWithin] with lam h1 h2 h3
  obtain ⟨s1, s2, s3⟩ := hT lam h3
  have u1 : T lam < T lam0 + δ := by
    by_contra hcon
    push Not at hcon
    have := (arY_mono H (T lam0 + δ) (T lam) lam (by linarith) hcon h3).2
    linarith
  have u2 : T lam0 - δ < T lam := by
    by_contra hcon
    push Not at hcon
    have := (arY_mono H (T lam) (T lam0 - δ) lam (by linarith) hcon h3).2
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ### The trajectory at the chosen `τ` -/

lemma ar_drop (hs : List ℝ) (j : ℕ) (hj : j < hs.length) :
    hs.drop j = hs.getD j 0 :: hs.drop (j + 1) := by
  rw [List.drop_eq_getElem_cons hj, List.getD_eq_getElem _ _ hj]

lemma ArH.drop {κ β : ℝ} {hs : List ℝ} (H : ArH κ β hs) (j : ℕ) : ArH κ β (hs.drop j) :=
  ⟨H.hκ, H.hβ, fun x hx => H.hh x (List.mem_of_mem_drop hx)⟩

lemma ar_take_sum (hs : List ℝ) (j : ℕ) (hj : j < hs.length) :
    (hs.take (j + 1)).sum = (hs.take j).sum + hs.getD j 0 := by
  rw [List.take_add_one, List.sum_append]
  simp [hj]

lemma ar_take_le {κ β : ℝ} {hs : List ℝ} (H : ArH κ β hs) (j : ℕ) :
    0 ≤ (hs.take j).sum ∧ (hs.take j).sum ≤ hs.sum := by
  have h1 : 0 ≤ (hs.take j).sum := List.sum_nonneg (fun x hx => (H.hh x (List.mem_of_mem_take hx)).1)
  have h2 : 0 ≤ (hs.drop j).sum := List.sum_nonneg (fun x hx => (H.hh x (List.mem_of_mem_drop hx)).1)
  have h3 := List.sum_append (l₁ := hs.take j) (l₂ := hs.drop j)
  rw [List.take_append_drop] at h3
  exact ⟨h1, by linarith⟩

lemma ar_fwd {κ β : ℝ} {hs : List ℝ} (H : ArH κ β hs) (τ lam : ℝ) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (hroot : (arY κ β τ lam hs).2 = τ + β) (j : ℕ) (hj : j ≤ hs.length) :
    0 ≤ τ + β - (arY κ β τ lam (hs.drop j)).2 ∧
    τ + β - (arY κ β τ lam (hs.drop j)).2 ≤
      (1 - 1 / κ) / 2 * (hs.take j).sum * (arEe κ β τ lam (hs.drop j) - β) := by
  induction j with
  | zero => simp [hroot]
  | succ j ih =>
    obtain ⟨i1, i2⟩ := ih (by omega)
    have hd := ar_drop hs j (by omega)
    have H' := H.drop j
    rw [hd] at H' i1 i2
    obtain ⟨h1, h2, h3, h4, h5⟩ := H'.head
    have hr := arY_rec2 H' τ lam
    have hb := (arEe_bd (κ := κ) H.hβ τ lam (hs.getD j 0 :: hs.drop (j + 1))).1
    have hm := arEe_mono H' τ lam hτ hlam
    have hs1 := (ar_take_le H (j + 1)).1
    rw [ar_take_sum hs j (by omega)] at hs1 ⊢
    have h6 := mul_nonneg h4 (sub_nonneg.2 hb)
    have h7 := mul_nonneg h3.le i1
    have h8 := mul_nonneg h2 i1
    refine ⟨by linarith, ?_⟩
    have h9 : 0 ≤ (1 - 1 / κ) / 2 * ((hs.take j).sum + hs.getD j 0) := by positivity
    have h10 := mul_le_mul_of_nonneg_left
      (show arEe κ β τ lam (hs.getD j 0 :: hs.drop (j + 1)) - β ≤
        arEe κ β τ lam (hs.drop (j + 1)) - β by linarith) h9
    refine le_trans ?_ h10
    linarith

lemma ar_inc {κ β : ℝ} {hs : List ℝ} (H : ArH κ β hs) (τ lam : ℝ) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (hroot : (arY κ β τ lam hs).2 = τ + β) (hsκ : hs.sum / κ ≤ 1) (j : ℕ) (hj : j < hs.length) :
    (arY κ β τ lam (hs.drop (j + 1))).2 ≤ (arY κ β τ lam (hs.drop j)).2 := by
  have hκ0 : 0 < κ := by linarith [H.hκ]
  obtain ⟨i1, i2⟩ := ar_fwd H τ lam hτ hlam hroot j hj.le
  have hd := ar_drop hs j hj
  have H' := H.drop j
  rw [hd] at H' i1 i2 ⊢
  obtain ⟨h1, h2, h3, h4, h5⟩ := H'.head
  have hr := arY_rec2 H' τ lam
  have hb := (arEe_bd (κ := κ) H.hβ τ lam (hs.getD j 0 :: hs.drop (j + 1))).1
  have hst := (ar_take_le H j)
  rw [div_le_one hκ0] at hsκ
  set q := arEe κ β τ lam (hs.getD j 0 :: hs.drop (j + 1)) - β with hq
  have hq0 : 0 ≤ q := by linarith
  set h := hs.getD j 0 with hhh
  set Y := τ + β - (arY κ β τ lam (h :: hs.drop (j + 1))).2 with hY
  have h6 : h / κ * Y ≤ (1 - 1 / κ) * h / 2 * q := by
    have h7 := mul_le_mul_of_nonneg_left i2 h2
    have h8 : (1 - 1 / κ) / 2 * (hs.take j).sum * q ≤ (1 - 1 / κ) / 2 * κ * q := by
      apply mul_le_mul_of_nonneg_right _ hq0
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h9 := mul_le_mul_of_nonneg_left h8 h2
    have h10 : h / κ * ((1 - 1 / κ) / 2 * κ * q) = (1 - 1 / κ) * h / 2 * q := by field_simp
    linarith
  have e : τ + β - (arY κ β τ lam (hs.drop (j + 1))).2 - Y = (1 - 1 / κ) * h / 2 * q - h / κ * Y := by
    linarith
  have : 0 ≤ τ + β - (arY κ β τ lam (hs.drop (j + 1))).2 - Y := by rw [e]; linarith
  linarith

lemma ar_ge {κ β : ℝ} {hs : List ℝ} (H : ArH κ β hs) (τ lam : ℝ) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (hroot : (arY κ β τ lam hs).2 = τ + β) (hsκ : hs.sum / κ ≤ 1) :
    ∀ n j, j + n = hs.length → 1 + β ≤ (arY κ β τ lam (hs.drop j)).2 := by
  intro n
  induction n with
  | zero =>
    intro j hj
    rw [List.drop_of_length_le (by omega)]
    exact le_rfl
  | succ n ih =>
    intro j hj
    exact (ih (j + 1) (by omega)).trans (ar_inc H τ lam hτ hlam hroot hsκ j (by omega))

/-! ### The exponential bound on `τ` -/

lemma ar_psi_step (β k a b a' b' t ex e η α X Y : ℝ) (hβ : 0 < β)
    (hk : β * k = Real.sqrt 2 * (1 + β))
    (he : β < e) (hex : 0 ≤ ex) (hR : ex ^ 2 + e ^ 2 = (1 + β) ^ 2) (ht : 0 < t)
    (ha' : a' = t * ex) (hb' : b' = t * e) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hη : 0 ≤ η) (hα : 0 ≤ α)
    (h1 : a' = a + η * X + α * (β + ex)) (h2 : b' = b - η * Y + α * (e - β))
    (ha : 0 ≤ a) (hb : 0 < b) :
    Real.log (a' + b') + k * (b' / (a' + b')) ≤ Real.log (a + b) + k * (b / (a + b)) := by
  have he0 : 0 < e := hβ.trans he
  have hS0 : 0 < ex + e := by linarith
  have hM : 0 < a + b := by linarith
  have hM' : 0 < a' + b' := by rw [ha', hb']; positivity
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hS : ex + e ≤ β * k := by
    rw [hk]
    refine (sq_le_sq₀ hS0.le (by positivity)).1 ?_
    rw [mul_pow, hsq]
    nlinarith [sq_nonneg (ex - e)]
  have hk0 : 0 < k := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have hke : ex + e ≤ k * e := by nlinarith
  have hr : b' / (a' + b') = e / (ex + e) := by
    rw [ha', hb', ← mul_add, mul_div_mul_left _ _ ht.ne']
  have hlog := Real.log_le_sub_one_of_pos (div_pos hM' hM)
  rw [Real.log_div hM'.ne' hM.ne'] at hlog
  have hmain : ((a' + b') - (a + b)) * ((ex + e) - k * e) + k * (ex + e) * (b' - b) ≤ 0 := by
    have e1 : ((a' + b') - (a + b)) * ((ex + e) - k * e) + k * (ex + e) * (b' - b) =
        -(η * X * (k * e - (ex + e))) - η * Y * ((ex + e) + k * ex) -
          α * ((ex + e) * (β * k - (ex + e))) := by
      rw [h1, h2]; ring
    rw [e1]
    have q1 : 0 ≤ η * X * (k * e - (ex + e)) := mul_nonneg (by positivity) (by linarith)
    have q2 : 0 ≤ η * Y * ((ex + e) + k * ex) := by positivity
    have q3 : 0 ≤ α * ((ex + e) * (β * k - (ex + e))) :=
      mul_nonneg hα (mul_nonneg hS0.le (by linarith))
    linarith
  have hfin : (a' + b') / (a + b) - 1 + k * (e / (ex + e)) - k * (b / (a + b)) ≤ 0 := by
    have e2 : (a' + b') / (a + b) - 1 + k * (e / (ex + e)) - k * (b / (a + b)) =
        (((a' + b') - (a + b)) * ((ex + e) - k * e) + k * (ex + e) * (b' - b)) /
          ((a + b) * (ex + e)) := by
      have e3 : k * (ex + e) * (b' - b) + ((a' + b') - (a + b)) * (- (k * e)) =
          k * e * (a + b) - k * b * (ex + e) := by
        rw [ha', hb']; ring
      have e4 : ((a' + b') - (a + b)) * ((ex + e) - k * e) + k * (ex + e) * (b' - b) =
          ((a' + b') - (a + b)) * (ex + e) + (k * e * (a + b) - k * b * (ex + e)) := by
        rw [← e3]; ring
      rw [e4]
      field_simp
      ring
    rw [e2]
    exact div_nonpos_of_nonpos_of_nonneg hmain (by positivity)
  rw [hr]
  linarith

lemma ar_psi {κ β : ℝ} {hs : List ℝ} (H : ArH κ β hs) (τ lam k : ℝ) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (hk : β * k = Real.sqrt 2 * (1 + β))
    (hroot : (arY κ β τ lam hs).2 = τ + β) :
    ∀ n j, j + n = hs.length → β < arEe κ β τ lam (hs.drop j) →
      Real.log ((arY κ β τ lam (hs.drop j)).1 + (arY κ β τ lam (hs.drop j)).2) +
        k * ((arY κ β τ lam (hs.drop j)).2 /
          ((arY κ β τ lam (hs.drop j)).1 + (arY κ β τ lam (hs.drop j)).2)) ≤
        Real.log (1 + β) + k := by
  have hβ := H.hβ
  -- on the open arc the point is a positive multiple of the arc vector
  have harc : ∀ i, β < arEe κ β τ lam (hs.drop i) → ∃ t, 0 < t ∧
      (arY κ β τ lam (hs.drop i)).1 = t * arX β (arEe κ β τ lam (hs.drop i)) ∧
      (arY κ β τ lam (hs.drop i)).2 = t * arEe κ β τ lam (hs.drop i) := by
    intro i hi
    obtain ⟨t, l, ht, hl, e1, e2, e3⟩ := arNrm_Y (H.drop i) τ lam hτ hlam
    have hl0 : l = 0 := by
      rcases mul_eq_zero.1 e3 with h | h
      · exact h
      · linarith
    rw [hl0, sub_zero] at e2
    refine ⟨t, lt_of_le_of_ne ht ?_, e1, e2⟩
    intro h0
    have := (arY_nn (H.drop i) τ lam hτ hlam).2
    rw [e1, e2, ← h0] at this
    simp at this
  intro n
  induction n with
  | zero =>
    intro j hj _
    rw [List.drop_of_length_le (by omega)]
    simp only [arY, zero_add]
    rw [div_self (by linarith), mul_one]
  | succ n ih =>
    intro j hj he
    have hd := ar_drop hs j (by omega)
    have hm : arEe κ β τ lam (hs.drop j) ≤ arEe κ β τ lam (hs.drop (j + 1)) := by
      rw [hd]; exact arEe_mono (hd ▸ H.drop j) τ lam hτ hlam
    have he' := he.trans_le hm
    refine le_trans ?_ (ih (j + 1) (by omega) he')
    obtain ⟨t, ht, e1, e2⟩ := harc j he
    obtain ⟨t', ht', e1', e2'⟩ := harc (j + 1) he'
    have hY := (ar_fwd H τ lam hτ hlam hroot j (by omega)).1
    have hnn := (arY_nn (H.drop j) τ lam hτ hlam).1
    have hnn' := (arY_nn (H.drop (j + 1)) τ lam hτ hlam).1
    have hbd := arEe_bd (κ := κ) hβ τ lam (hs.drop j)
    have H' : ArH κ β (hs.getD j 0 :: hs.drop (j + 1)) := hd ▸ H.drop j
    obtain ⟨h1, h2, h3, h4, h5⟩ := H'.head
    have r1 := arY_rec1 H' τ lam
    have r2 := arY_rec2 H' τ lam
    rw [← hd] at r1 r2
    have hdiv : 0 ≤ τ / β := by positivity
    refine ar_psi_step β k _ _ _ _ t (arX β (arEe κ β τ lam (hs.drop j)))
      (arEe κ β τ lam (hs.drop j)) (hs.getD j 0 / κ) ((1 - 1 / κ) * hs.getD j 0 / 2)
      ((arY κ β τ lam (hs.drop j)).1 + (lam + τ / β + β))
      (τ + β - (arY κ β τ lam (hs.drop j)).2) hβ hk he (arX_nonneg _ _) ?_ ht e1 e2 ?_ hY h2 h4
      ?_ ?_ hnn' ?_
    · rw [arX_sq β _ hβ hbd.1 hbd.2]; ring
    · positivity
    · linarith
    · linarith
    · rw [e2']; exact mul_pos ht' (hβ.trans he')

set_option maxHeartbeats 1000000 in
lemma ar_tau_bound {κ β : ℝ} {hs : List ℝ} (H : ArH κ β hs) (hβ4 : β ≤ 1 / 4) (τ lam : ℝ)
    (hτ : 0 < τ) (hlam : 0 ≤ lam) (hroot : (arY κ β τ lam hs).2 = τ + β) :
    τ ≤ β * Real.exp ((Real.sqrt 2 * RBeta β - β) / β) := by
  classical
  have hβ := H.hβ
  set k := Real.sqrt 2 * (1 + β) / β with hkdef
  have hk : β * k = Real.sqrt 2 * (1 + β) := by rw [hkdef]; field_simp
  have hex : ∃ j, j ≤ hs.length ∧ β < arEe κ β τ lam (hs.drop j) :=
    ⟨hs.length, le_rfl, by rw [List.drop_length]; simp [arEe]⟩
  set j0 := Nat.find hex with hj0
  obtain ⟨hjm, hje⟩ := Nat.find_spec hex
  have hY0 : ∀ j ≤ j0, (arY κ β τ lam (hs.drop j)).2 = τ + β := by
    intro j
    induction j with
    | zero => intro _; simpa using hroot
    | succ j ih =>
      intro hj
      have ihj := ih (by omega)
      have hlt : j < hs.length := by omega
      have hnot := Nat.find_min hex (show j < j0 by omega)
      push Not at hnot
      have hbeq : arEe κ β τ lam (hs.drop j) = β :=
        le_antisymm (hnot hlt.le) (arEe_bd (κ := κ) hβ τ lam (hs.drop j)).1
      have hd := ar_drop hs j hlt
      have r2 := arY_rec2 (hd ▸ H.drop j : ArH κ β (hs.getD j 0 :: hs.drop (j + 1))) τ lam
      rw [← hd, ihj, hbeq] at r2
      linarith
  have hb0 := hY0 j0 le_rfl
  have hψ := ar_psi H τ lam k hτ.le hlam hk hroot (hs.length - j0) j0 (by omega) hje
  obtain ⟨t, l, ht, hl, e1, e2, e3⟩ := arNrm_Y (H.drop j0) τ lam hτ.le hlam
  have hl0 : l = 0 := by
    rcases mul_eq_zero.1 e3 with h | h
    · exact h
    · linarith
  rw [hl0, sub_zero] at e2
  have hbd := arEe_bd (κ := κ) hβ τ lam (hs.drop j0)
  set e := arEe κ β τ lam (hs.drop j0) with he
  have he0 : 0 < e := hβ.trans hje
  have hexl : arX β e ≤ arX β β := arX_anti β β e hβ le_rfl hbd.1
  have hX0 := arX_nonneg β e
  set a := (arY κ β τ lam (hs.drop j0)).1 with ha
  rw [hb0] at hψ e2
  set b := τ + β with hb
  have hbp : 0 < b := by positivity
  have hann : 0 ≤ a := by rw [e1]; positivity
  -- `x = (a+b)/b = (ex+e)/e`
  set x := (a + b) / b with hx
  have hx0 : 0 < x := by positivity
  have hxe : x = (arX β e + e) / e := by
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [zero_mul] at e2
      linarith
    rw [hx, e1, e2, ← mul_add, mul_div_mul_left _ _ ht0]
  have hcX : arX β β + β = cBeta β := by
    unfold arX cBeta
    have : (1 + β) ^ 2 - β ^ 2 = 1 + 2 * β := by ring
    rw [this]; ring
  have hcp : 0 < cBeta β := by rw [← hcX]; have := arX_nonneg β β; linarith
  set xs := cBeta β / β with hxs
  have hxs0 : 0 < xs := by positivity
  have hxle : x ≤ xs := by
    rw [hxe, hxs, ← hcX, div_le_div_iff₀ he0 hβ]
    have := mul_le_mul hexl hbd.1 hβ.le (arX_nonneg β β)
    linarith
  have hsq2 : (7:ℝ) / 5 ≤ Real.sqrt 2 := by
    apply Real.le_sqrt_of_sq_le; norm_num
  have hcle : cBeta β ≤ 1 + 2 * β := by
    unfold cBeta
    have : Real.sqrt (1 + 2 * β) ≤ 1 + β := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    linarith
  have hcge : 1 + β ≤ cBeta β := by
    unfold cBeta
    have : 1 ≤ Real.sqrt (1 + 2 * β) := Real.one_le_sqrt.mpr (by linarith)
    linarith
  have hkc : cBeta β ≤ Real.sqrt 2 * (1 + β) := by
    have := mul_le_mul_of_nonneg_right hsq2 (show 0 ≤ 1 + β by linarith)
    linarith
  have hkx : xs ≤ k := by
    rw [hxs, hkdef]; exact div_le_div_of_nonneg_right hkc hβ.le
  have hk0 : 0 < k := hxs0.trans_le hkx
  have hr : b / (a + b) = 1 / x := by rw [hx, one_div_div]
  have hab : a + b = b * x := by rw [hx]; field_simp
  rw [hr, hab, Real.log_mul hbp.ne' hx0.ne'] at hψ
  -- `log x + k/x ≥ log xs + k/xs`
  have hfx : Real.log xs + k * (1 / xs) ≤ Real.log x + k * (1 / x) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hxs0 hx0)
    rw [Real.log_div hxs0.ne' hx0.ne'] at h1
    have h2 : k * (1 / x) - k * (1 / xs) = (k / xs) * (xs / x - 1) := by field_simp
    have h3 : 1 ≤ k / xs := (one_le_div hxs0).2 hkx
    have h4 : 0 ≤ xs / x - 1 := by
      have := (one_le_div hx0).2 hxle; linarith
    have h5 := mul_le_mul_of_nonneg_right h3 h4
    linarith
  have hkxs : 1 ≤ k * (1 / xs) := by
    have : k * (1 / xs) = k / xs := by ring
    rw [this]; exact (one_le_div hxs0).2 hkx
  have hlogxs : Real.log xs = Real.log (cBeta β) - Real.log β := Real.log_div hcp.ne' hβ.ne'
  have hlogR : Real.log (1 + β) ≤ Real.log (cBeta β) := Real.log_le_log (by linarith) hcge
  have hlogb : Real.log b ≤ Real.log β + (k - 1) := by linarith
  have hτb : τ ≤ b := by linarith
  calc τ ≤ b := hτb
    _ = Real.exp (Real.log b) := (Real.exp_log hbp).symm
    _ ≤ Real.exp (Real.log β + (k - 1)) := Real.exp_le_exp.2 hlogb
    _ = β * Real.exp (k - 1) := by rw [Real.exp_add, Real.exp_log hβ]
    _ = _ := by
        congr 2
        rw [hkdef]; unfold RBeta; field_simp

/-! ### The projection onto `K` -/

lemma ar_nsq (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

lemma ar_K (β e : ℝ) (hβ : 0 < β) (h1 : β ≤ e) (h2 : e ≤ 1 + β) {g : EuclideanSpace ℝ (Fin 2)}
    (hg : g ∈ arcK β) :
    (g 0 - β) * arX β e - (g 1 - β) * e ≤ (1 + β) ^ 2 ∧ g 1 ≤ 0 := by
  have hX := arX_nonneg β e
  have hX2 := arX_sq β e hβ h1 h2
  have hsub : arcK β ⊆ {g | (g 0 - β) * arX β e - (g 1 - β) * e ≤ (1 + β) ^ 2 ∧ g 1 ≤ 0} := by
    unfold arcK
    apply convexHull_min
    · intro z hz
      rcases hz with hz | hz
      · rw [Set.mem_singleton_iff] at hz
        subst hz
        have e1 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
        have e2 : (0 : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
        change (_ - β) * arX β e - (_ - β) * e ≤ (1 + β) ^ 2 ∧ _ ≤ (0:ℝ)
        rw [e1, e2]
        refine ⟨by nlinarith, le_rfl⟩
      · obtain ⟨z1, z2, z3, z4⟩ := hz
        unfold RBeta at z1
        refine ⟨?_, z4⟩
        nlinarith [sq_nonneg (z 0 - β - arX β e), sq_nonneg (z 1 - β + e)]
    · intro x hx y hy a b ha hb hab
      obtain ⟨x1, x2⟩ := hx
      obtain ⟨y1, y2⟩ := hy
      have hb' : b = 1 - a := by linarith
      change ((a • x + b • y) 0 - β) * arX β e - ((a • x + b • y) 1 - β) * e ≤ (1 + β) ^ 2 ∧
        (a • x + b • y) 1 ≤ 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      constructor
      · have t1 := mul_le_mul_of_nonneg_left x1 ha
        have t2 := mul_le_mul_of_nonneg_left y1 hb
        subst hb'
        nlinarith
      · nlinarith [mul_nonneg ha (neg_nonneg.2 x2), mul_nonneg hb (neg_nonneg.2 y2)]
  exact hsub hg

lemma ar_arc (β e : ℝ) (hβ : 0 < β) (h1 : β ≤ e) (h2 : e ≤ 1 + β) :
    !₂[β + arX β e, β - e] ∈ arcPts β := by
  have hX := arX_nonneg β e
  have hX2 := arX_sq β e hβ h1 h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, RBeta]
    have a1 : (β + arX β e - β) ^ 2 = arX β e ^ 2 := by ring
    have a2 : (β - e - β) ^ 2 = e ^ 2 := by ring
    rw [a1, a2, hX2]; ring
  · simp only [Matrix.cons_val_zero]; linarith
  · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith
  · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith

lemma ar_proj (β a b e : ℝ) (hβ : 0 < β) (h1 : β ≤ e) (h2 : e ≤ 1 + β) (hn : arNrm β a b e)
    (hb : 1 + β ≤ b) :
    OrabonaOL.OGD.IsEuclideanProj (arcK β) !₂[β + a, β - b] !₂[β + arX β e, β - e] := by
  refine ⟨subset_convexHull ℝ _ (Or.inr (ar_arc β e hβ h1 h2)), fun g hg => ?_⟩
  obtain ⟨g1, g2⟩ := ar_K β e hβ h1 h2 hg
  obtain ⟨t, l, ht, hl, e1, e2, e3⟩ := hn
  have hX := arX_nonneg β e
  have hX2 := arX_sq β e hβ h1 h2
  have he0 : 0 < e := by linarith
  have ht1 : 1 ≤ t := by
    by_contra hcon
    push Not at hcon
    nlinarith
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [ar_nsq, ar_nsq]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  set X := arX β e
  have k1 : 0 ≤ (t - 1) * ((1 + β) ^ 2 - ((g 0 - β) * X - (g 1 - β) * e)) :=
    mul_nonneg (by linarith) (by linarith)
  have k2 : 0 ≤ l * (-g 1) := mul_nonneg hl (by linarith)
  have k3 : (β + a - g 0) ^ 2 + (β - b - g 1) ^ 2 -
      ((β + a - (β + X)) ^ 2 + (β - b - (β - e)) ^ 2) =
      (g 0 - β - X) ^ 2 + (g 1 - β + e) ^ 2 +
        2 * ((t - 1) * ((1 + β) ^ 2 - ((g 0 - β) * X - (g 1 - β) * e))) + 2 * (l * (-g 1)) := by
    have e4 : l * e = l * β := by linarith
    have e5 : (1 + β) ^ 2 = X ^ 2 + e ^ 2 := by linarith
    rw [e5, e1, e2]
    linear_combination (-2 : ℝ) * e4
  nlinarith [sq_nonneg (g 0 - β - X), sq_nonneg (g 1 - β + e)]

lemma ar_sum_getD (hs : List ℝ) : ∑ i ∈ Finset.range hs.length, hs.getD i 0 = hs.sum := by
  induction hs with
  | nil => simp
  | cons h t ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [ih]; ring

lemma ar_sum_shift (f : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, f (j - 1) = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]; simp

theorem sr_A2 (κ β ℓ : ℝ) (hs : List ℝ) (hκ : 4 ≤ κ) (hβ0 : 0 < β) (hβ : β ≤ 1 / 4)
    (hℓ : 0 ≤ ℓ) (hh : ∀ h ∈ hs, 0 ≤ h) (hsκ : hs.sum / κ ≤ 1 / 16) :
    ∃ τ P : ℝ → ℝ, ContinuousOn τ (Set.Ioi 0) ∧ ContinuousOn P (Set.Ioi 0) ∧
      ∀ ρ : ℝ, 0 < ρ → 1 ≤ τ ρ ∧
        ∃ r v : ℕ → EuclideanSpace ℝ (Fin 2),
          (∀ j ∈ Finset.Icc 1 hs.length,
            r j + !₂[ℓ / ρ + τ ρ / β, τ ρ] =
              (1 - hs.getD (j - 1) 0 / κ) • (r (j - 1) + !₂[ℓ / ρ + τ ρ / β, τ ρ]) -
                ((1 - 1 / κ) * hs.getD (j - 1) 0 / 2) • v (j - 1)) ∧
          r hs.length = !₂[β, -1] ∧ v hs.length = !₂[β, -1] ∧ r 0 1 = -τ ρ ∧
          (∀ j ≤ hs.length, v j ∈ arcPts β ∧ OrabonaOL.OGD.IsEuclideanProj (arcK β) (r j) (v j) ∧
            β ≤ r j 0 ∧ -τ ρ ≤ r j 1 ∧ r j 1 ≤ -1) ∧
          P ρ = (1 - 1 / κ) / 2 * ∑ j ∈ Finset.Icc 1 hs.length,
            hs.getD (j - 1) 0 * (∏ l ∈ Finset.Ioc j hs.length, (1 - hs.getD (l - 1) 0 / κ)) *
              v (j - 1) 0 ∧
          P ρ ≤ (1 - 1 / κ) / 2 * cBeta β * hs.sum ∧
          τ ρ ≤ 1 + (1 - 1 / κ) / 2 * hs.sum ∧
          τ ρ ≤ β * Real.exp ((Real.sqrt 2 * RBeta β - β) / β) := by
  have hκ0 : 0 < κ := by linarith
  have H : ArH κ β hs := by
    refine ⟨by linarith, hβ0, fun h hm => ⟨hh h hm, ?_⟩⟩
    have h1 : h ≤ hs.sum := List.single_le_sum hh h hm
    rw [div_le_iff₀ hκ0] at hsκ
    linarith
  have hk2 : 0 < 1 - 1 / κ := by have := (div_lt_one hκ0).2 H.hκ; linarith
  obtain ⟨T, hTc, hT⟩ := ar_choose H
  have hlam : ∀ ρ : ℝ, 0 < ρ → 0 ≤ ℓ / ρ := fun ρ hρ => by positivity
  have hlc : ContinuousOn (fun ρ : ℝ => ℓ / ρ) (Set.Ioi 0) :=
    continuousOn_const.div continuousOn_id (fun ρ hρ => ne_of_gt hρ)
  have hτc : ContinuousOn (fun ρ : ℝ => T (ℓ / ρ)) (Set.Ioi 0) :=
    hTc.comp hlc (fun ρ hρ => hlam ρ hρ)
  refine ⟨fun ρ => T (ℓ / ρ), fun ρ => (1 - 1 / κ) / 2 * ∑ j ∈ Finset.Icc 1 hs.length,
      hs.getD (j - 1) 0 * (∏ l ∈ Finset.Ioc j hs.length, (1 - hs.getD (l - 1) 0 / κ)) *
        (β + arX β (arEe κ β (T (ℓ / ρ)) (ℓ / ρ) (hs.drop (j - 1)))), hτc, ?_, ?_⟩
  · apply continuousOn_const.mul
    apply continuousOn_finsetSum
    intro j _
    apply continuousOn_const.mul
    apply continuousOn_const.add
    have h1 := arX_cont (β := β) (arEe_cont (H.drop (j - 1)))
    exact h1.comp (f := fun ρ : ℝ => (T (ℓ / ρ), ℓ / ρ)) (hτc.prodMk hlc)
      (fun ρ hρ => ⟨by linarith [(hT _ (hlam ρ hρ)).1], hlam ρ hρ⟩)
  · intro ρ hρ
    obtain ⟨t1, t2, t3⟩ := hT _ (hlam ρ hρ)
    have hl := hlam ρ hρ
    simp only
    set lam := ℓ / ρ
    set τ := T lam
    have hτ0 : 0 ≤ τ := by linarith
    refine ⟨t1, fun j => !₂[β + (arY κ β τ lam (hs.drop j)).1, β - (arY κ β τ lam (hs.drop j)).2],
      fun j => !₂[β + arX β (arEe κ β τ lam (hs.drop j)), β - arEe κ β τ lam (hs.drop j)],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, t2, ?_⟩
    · intro j hj
      obtain ⟨j1, j2⟩ := Finset.mem_Icc.1 hj
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have hd := ar_drop hs i (by omega)
      have H' : ArH κ β (hs.getD i 0 :: hs.drop (i + 1)) := hd ▸ H.drop i
      have r1 := arY_rec1 H' τ lam
      have r2 := arY_rec2 H' τ lam
      rw [← hd] at r1 r2
      ext x
      fin_cases x
      · simp
        simp at r1
        linarith
      · simp
        simp at r2
        linarith
    · simp [arY]
    · simp [arEe, arX_top]
    · simp [t3]
    · intro j hj
      obtain ⟨b1, b2⟩ := arEe_bd (κ := κ) hβ0 τ lam (hs.drop j)
      have hge := ar_ge H τ lam hτ0 hl t3 (by linarith) (hs.length - j) j (by omega)
      have hY := (ar_fwd H τ lam hτ0 hl t3 j hj).1
      have hnn := (arY_nn (H.drop j) τ lam hτ0 hl).1
      refine ⟨ar_arc β _ hβ0 b1 b2, ar_proj β _ _ _ hβ0 b1 b2 (arNrm_Y (H.drop j) τ lam hτ0 hl) hge,
        ?_, ?_, ?_⟩
      · simp only [Matrix.cons_val_zero]; linarith
      · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith
      · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith
    · simp only [Matrix.cons_val_zero]
    · rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← ar_sum_getD hs, ← ar_sum_shift (fun i => hs.getD i 0), Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨j1, j2⟩ := Finset.mem_Icc.1 hj
      have hget : ∀ i, i < hs.length → 0 ≤ hs.getD i 0 ∧ hs.getD i 0 < κ := by
        intro i hi
        rw [List.getD_eq_getElem _ _ hi]
        exact H.hh _ (List.getElem_mem _)
      have g1 := (hget (j - 1) (by omega)).1
      have hfac : ∀ l ∈ Finset.Ioc j hs.length, 0 ≤ 1 - hs.getD (l - 1) 0 / κ ∧
          1 - hs.getD (l - 1) 0 / κ ≤ 1 := by
        intro l hl
        obtain ⟨l1, l2⟩ := Finset.mem_Ioc.1 hl
        obtain ⟨u1, u2⟩ := hget (l - 1) (by omega)
        have u3 := (div_lt_one hκ0).2 u2
        have u4 : 0 ≤ hs.getD (l - 1) 0 / κ := by positivity
        constructor <;> linarith
      have p0 := Finset.prod_nonneg (fun l hl => (hfac l hl).1)
      have p1 := Finset.prod_le_one (fun l hl => (hfac l hl).1) (fun l hl => (hfac l hl).2)
      obtain ⟨b1, b2⟩ := arEe_bd (κ := κ) hβ0 τ lam (hs.drop (j - 1))
      have hx := arX_anti β β _ hβ0 le_rfl b1
      have hx0 := arX_nonneg β (arEe κ β τ lam (hs.drop (j - 1)))
      have hcX : arX β β + β = cBeta β := by
        unfold arX cBeta
        have : (1 + β) ^ 2 - β ^ 2 = 1 + 2 * β := by ring
        rw [this]; ring
      have hv : β + arX β (arEe κ β τ lam (hs.drop (j - 1))) ≤ cBeta β := by linarith
      calc _ ≤ hs.getD (j - 1) 0 * 1 * cBeta β := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left p1 g1) hv (by linarith) (by positivity)
        _ = _ := by ring
    · exact ar_tau_bound H hβ τ lam (by linarith) hl t3

theorem lemma_A_2 (κ β ℓ : ℝ) (hs : List ℝ) (hκ : 4 ≤ κ) (hβ0 : 0 < β) (hβ : β ≤ 1 / 4)
    (hℓ : 0 ≤ ℓ) (hh : ∀ h ∈ hs, 0 ≤ h) (hsκ : hs.sum / κ ≤ 1 / 16) :
    ∃ τ P : ℝ → ℝ, ContinuousOn τ (Set.Ioi 0) ∧ ContinuousOn P (Set.Ioi 0) ∧
      ∀ ρ : ℝ, 0 < ρ → 1 ≤ τ ρ ∧
        ∃ r v : ℕ → EuclideanSpace ℝ (Fin 2),
          (∀ j ∈ Finset.Icc 1 hs.length,
            r j + !₂[ℓ / ρ + τ ρ / β, τ ρ] =
              (1 - hs.getD (j - 1) 0 / κ) • (r (j - 1) + !₂[ℓ / ρ + τ ρ / β, τ ρ]) -
                ((1 - 1 / κ) * hs.getD (j - 1) 0 / 2) • v (j - 1)) ∧
          r hs.length = !₂[β, -1] ∧ v hs.length = !₂[β, -1] ∧ r 0 1 = -τ ρ ∧
          (∀ j ≤ hs.length, v j ∈ arcPts β ∧ OrabonaOL.OGD.IsEuclideanProj (arcK β) (r j) (v j) ∧
            β ≤ r j 0 ∧ -τ ρ ≤ r j 1 ∧ r j 1 ≤ -1) ∧
          P ρ = (1 - 1 / κ) / 2 * ∑ j ∈ Finset.Icc 1 hs.length,
            hs.getD (j - 1) 0 * (∏ l ∈ Finset.Ioc j hs.length, (1 - hs.getD (l - 1) 0 / κ)) *
              v (j - 1) 0 ∧
          P ρ ≤ (1 - 1 / κ) / 2 * cBeta β * hs.sum ∧
          τ ρ ≤ 1 + (1 - 1 / κ) / 2 * hs.sum ∧
          τ ρ ≤ β * Real.exp ((Real.sqrt 2 * RBeta β - β) / β) :=
  sr_A2 κ β ℓ hs hκ hβ0 hβ hℓ hh hsκ

end P_lemma_A_2

open P_lemma_A_2 (lemma_A_2)
open scoped InnerProductSpace Pointwise

open SilverRateSC

lemma sr_grad {Φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (h1 : ∀ x y, Φ x + ⟪P x, y - x⟫_ℝ ≤ Φ y) (h2 : ∀ x y, ‖P x - P y‖ ≤ ‖x - y‖)
    (x : EuclideanSpace ℝ (Fin 2)) : HasGradientAt Φ (P x) x := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds x hc] with y hy
  have hy' : ‖y - x‖ < c := by rwa [Metric.mem_ball, dist_eq_norm] at hy
  have a1 := h1 x y
  have a2 := h1 y x
  have a3 : ⟪P y, x - y⟫_ℝ = - ⟪P x, y - x⟫_ℝ - ⟪P y - P x, y - x⟫_ℝ := by
    rw [inner_sub_left, ← neg_sub y x, inner_neg_right]; ring
  have a4 : ⟪P y - P x, y - x⟫_ℝ ≤ ‖y - x‖ * ‖y - x‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h2 y x) (norm_nonneg _))
  have a5 := norm_nonneg (y - x)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith

lemma sr_smooth {Φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (h1 : ∀ x y, Φ x + ⟪P x, y - x⟫_ℝ ≤ Φ y) (h2 : ∀ x y, ‖P x - P y‖ ≤ ‖x - y‖) :
    KatyushaNs.IsConvexLSmooth 1 Φ := by
  refine ⟨⟨convex_univ, ?_⟩, fun x => (sr_grad h1 h2 x).differentiableAt, ?_⟩
  · intro x _ y _ a b ha hb hab
    have e1 := mul_le_mul_of_nonneg_left (h1 (a • x + b • y) x) ha
    have e2 := mul_le_mul_of_nonneg_left (h1 (a • x + b • y) y) hb
    have e3 : a * ⟪P (a • x + b • y), x - (a • x + b • y)⟫_ℝ +
        b * ⟪P (a • x + b • y), y - (a • x + b • y)⟫_ℝ = 0 := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]
      have : a • (x - (a • x + b • y)) + b • (y - (a • x + b • y)) = 0 := by
        have hb' : b = 1 - a := by linarith
        subst hb'
        module
      rw [this, inner_zero_right]
    simp only [smul_eq_mul]
    have e4 : Φ (a • x + b • y) = a * Φ (a • x + b • y) + b * Φ (a • x + b • y) := by
      rw [← add_mul, hab, one_mul]
    rw [e4]
    linarith
  · intro x y
    rw [(sr_grad h1 h2 x).gradient, (sr_grad h1 h2 y).gradient, one_mul]
    exact h2 x y

/-- the projection onto a compact convex nonempty set, by its variational inequality -/
lemma sr_proj {K : Set (EuclideanSpace ℝ (Fin 2))} (hKc : IsCompact K) (hKcv : Convex ℝ K)
    (hK0 : K.Nonempty) : ∃ P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      ∀ x, P x ∈ K ∧ ∀ w ∈ K, ⟪x - P x, w - P x⟫_ℝ ≤ 0 := by
  have : ∀ x, ∃ p, p ∈ K ∧ ∀ w ∈ K, ⟪x - p, w - p⟫_ℝ ≤ 0 := by
    intro x
    obtain ⟨p, hp, hpe⟩ := exists_norm_eq_iInf_of_complete_convex hK0 hKc.isComplete hKcv x
    exact ⟨p, hp, (norm_eq_iInf_iff_real_inner_le_zero hKcv hp).1 hpe⟩
  choose P hP using this
  exact ⟨P, hP⟩

lemma sr_greatest {K : Set (EuclideanSpace ℝ (Fin 2))} {x p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ K) (hv : ∀ w ∈ K, ⟪x - p, w - p⟫_ℝ ≤ 0) :
    IsGreatest ((fun g => ⟪g, x⟫_ℝ - ‖g‖ ^ 2 / 2) '' K) (⟪p, x⟫_ℝ - ‖p‖ ^ 2 / 2) := by
  refine ⟨⟨p, hp, rfl⟩, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  have h := hv g hg
  have h2 : 0 ≤ ⟪g - p, g - p⟫_ℝ := real_inner_self_nonneg
  simp only [inner_sub_left, inner_sub_right] at h h2
  simp only [← real_inner_self_eq_norm_sq]
  rw [real_inner_comm x g, real_inner_comm x p]
  rw [real_inner_comm p g] at h2
  linarith

lemma sr_env_eq {K : Set (EuclideanSpace ℝ (Fin 2))} {x p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ K) (hv : ∀ w ∈ K, ⟪x - p, w - p⟫_ℝ ≤ 0) :
    envSupp K x = ⟪p, x⟫_ℝ - ‖p‖ ^ 2 / 2 := (sr_greatest hp hv).csSup_eq

lemma sr_env_ge {K : Set (EuclideanSpace ℝ (Fin 2))} {x p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ K) (hv : ∀ w ∈ K, ⟪x - p, w - p⟫_ℝ ≤ 0) {g : EuclideanSpace ℝ (Fin 2)}
    (hg : g ∈ K) : ⟪g, x⟫_ℝ - ‖g‖ ^ 2 / 2 ≤ envSupp K x := by
  rw [sr_env_eq hp hv]
  exact (sr_greatest hp hv).2 ⟨g, hg, rfl⟩

lemma sr_nonexp {K : Set (EuclideanSpace ℝ (Fin 2))} {x y p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ K) (hv : ∀ w ∈ K, ⟪x - p, w - p⟫_ℝ ≤ 0)
    (hq : q ∈ K) (hw : ∀ w ∈ K, ⟪y - q, w - q⟫_ℝ ≤ 0) : ‖p - q‖ ≤ ‖x - y‖ := by
  have h1 := hv q hq
  have h2 := hw p hp
  have h3 : ‖p - q‖ * ‖p - q‖ ≤ ⟪x - y, p - q⟫_ℝ := by
    rw [← real_inner_self_eq_norm_mul_norm]
    have e : ⟪x - y, p - q⟫_ℝ - ⟪p - q, p - q⟫_ℝ =
        - ⟪x - p, q - p⟫_ℝ - ⟪y - q, p - q⟫_ℝ := by
      rw [← neg_sub p q, inner_neg_right]
      simp only [inner_sub_left]
      ring
    linarith
  have h4 := real_inner_le_norm (x - y) (p - q)
  rcases (norm_nonneg (p - q)).eq_or_lt with h0 | h0
  · rw [← h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right (h3.trans h4) h0

lemma sr_env_sub {K : Set (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hP : ∀ x, P x ∈ K ∧ ∀ w ∈ K, ⟪x - P x, w - P x⟫_ℝ ≤ 0) (zo x y : EuclideanSpace ℝ (Fin 2)) :
    envSupp K (x - zo) + ⟪P (x - zo), y - x⟫_ℝ ≤ envSupp K (y - zo) := by
  have h := sr_env_ge (hP (y - zo)).1 (hP (y - zo)).2 (hP (x - zo)).1
  rw [sr_env_eq (hP (x - zo)).1 (hP (x - zo)).2]
  have e : ⟪P (x - zo), y - zo⟫_ℝ = ⟪P (x - zo), x - zo⟫_ℝ + ⟪P (x - zo), y - x⟫_ℝ := by
    rw [← inner_add_right]; congr 1; abel
  linarith

lemma sr_env_ne {K : Set (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hP : ∀ x, P x ∈ K ∧ ∀ w ∈ K, ⟪x - P x, w - P x⟫_ℝ ≤ 0) (zo x y : EuclideanSpace ℝ (Fin 2)) :
    ‖P (x - zo) - P (y - zo)‖ ≤ ‖x - y‖ := by
  have := sr_nonexp (hP (x - zo)).1 (hP (x - zo)).2 (hP (y - zo)).1 (hP (y - zo)).2
  simpa using this

lemma sr_env_grad {K : Set (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hP : ∀ x, P x ∈ K ∧ ∀ w ∈ K, ⟪x - P x, w - P x⟫_ℝ ≤ 0) (zo x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun z => envSupp K (z - zo)) x = P (x - zo) :=
  (sr_grad (P := fun z => P (z - zo)) (sr_env_sub hP zo) (sr_env_ne hP zo) x).gradient

lemma sr_env_nonneg {K : Set (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hP : ∀ x, P x ∈ K ∧ ∀ w ∈ K, ⟪x - P x, w - P x⟫_ℝ ≤ 0)
    (hK0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ envSupp K x := by
  have := sr_env_ge (hP x).1 (hP x).2 hK0
  simpa using this

lemma sr_inner (x y : EuclideanSpace ℝ (Fin 2)) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [real_inner_comm]
  simp [PiLp.inner_apply, Fin.sum_univ_two]

lemma sr_env_zero {K : Set (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hP : ∀ x, P x ∈ K ∧ ∀ w ∈ K, ⟪x - P x, w - P x⟫_ℝ ≤ 0)
    (hK0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K) (zo : EuclideanSpace ℝ (Fin 2))
    (hq : ∀ g ∈ K, 0 ≤ g 0 ∧ g 1 ≤ 0)
    (θ ℓ : ℝ) (h1 : ∀ g ∈ K, -g 1 ≤ g 0 / θ) (h2 : 0 ≤ zo 1)
    (h3 : ℓ + zo 1 / θ ≤ zo 0) (X Y : ℝ) (hX : X ≤ ℓ) (hY : 0 ≤ Y) :
    envSupp K (!₂[X, Y] - zo) = 0 := by
  apply le_antisymm _ (sr_env_nonneg hP hK0 _)
  obtain ⟨hp, hv⟩ := hP (!₂[X, Y] - zo)
  rw [sr_env_eq hp hv]
  set p := P (!₂[X, Y] - zo)
  have : ⟪p, !₂[X, Y] - zo⟫_ℝ ≤ 0 := by
    rw [sr_inner]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    obtain ⟨a, b⟩ := hq p hp
    have c := h1 p hp
    have e1 : p 0 * (X - zo 0) ≤ p 0 * (-(zo 1 / θ)) := mul_le_mul_of_nonneg_left (by linarith) a
    have e2 : -p 1 * zo 1 ≤ p 0 / θ * zo 1 := mul_le_mul_of_nonneg_right c h2
    have e3 : p 0 / θ * zo 1 = p 0 * (zo 1 / θ) := by ring
    nlinarith
  nlinarith [sq_nonneg ‖p‖]

lemma sr_env_flat {K : Set (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hP : ∀ x, P x ∈ K ∧ ∀ w ∈ K, ⟪x - P x, w - P x⟫_ℝ ≤ 0)
    (zo : EuclideanSpace ℝ (Fin 2)) (hq : ∀ g ∈ K, 0 ≤ g 0 ∧ g 1 ≤ 0)
    (h1 : ∀ g ∈ K, !₂[g 0, 0] ∈ K) (X Y : ℝ) (hY : zo 1 ≤ Y) :
    gradient (fun z => envSupp K (z - zo)) !₂[X, Y] 1 = 0 := by
  rw [sr_env_grad hP]
  obtain ⟨hp, hv⟩ := hP (!₂[X, Y] - zo)
  set p := P (!₂[X, Y] - zo)
  have := hv _ (h1 p hp)
  rw [sr_inner] at this
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  have h2 := (hq p hp).2
  nlinarith

lemma sr_chi_nil (κ : ℝ) : chiGap κ [] = 1 := by simp [chiGap]

lemma sr_chi_cons (κ h : ℝ) (hs : List ℝ) : chiGap κ (h :: hs) = (1 - h / κ) * chiGap κ hs := by
  simp [chiGap]

lemma sr_chi_append (κ : ℝ) (l₁ l₂ : List ℝ) :
    chiGap κ (l₁ ++ l₂) = chiGap κ l₁ * chiGap κ l₂ := by
  simp [chiGap]

lemma sr_chi_take_succ (κ : ℝ) (hs : List ℝ) (j : ℕ) (hj : j < hs.length) :
    chiGap κ (hs.take (j + 1)) = chiGap κ (hs.take j) * (1 - hs.getD j 0 / κ) := by
  rw [List.take_add_one, sr_chi_append]
  simp [chiGap, hj]

lemma sr_chi_bounds (κ : ℝ) (hκ : 0 < κ) (hs : List ℝ) (hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ) :
    0 < chiGap κ hs ∧ chiGap κ hs ≤ 1 ∧ 1 - hs.sum / κ ≤ chiGap κ hs := by
  induction hs with
  | nil => simp [chiGap]
  | cons h hs ih =>
    obtain ⟨i1, i2, i3⟩ := ih (fun x hx => hh x (List.mem_cons_of_mem _ hx))
    obtain ⟨a, b⟩ := hh h List.mem_cons_self
    have c1 : 0 ≤ h / κ := div_nonneg a hκ.le
    have c2 : h / κ < 1 := (div_lt_one hκ).2 b
    rw [sr_chi_cons]
    refine ⟨mul_pos (by linarith) i1, by nlinarith, ?_⟩
    rw [List.sum_cons, add_div]
    nlinarith

lemma sr_chi_take (κ : ℝ) (hκ : 0 < κ) (hs : List ℝ) (hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ) (j : ℕ) :
    chiGap κ hs ≤ chiGap κ (hs.take j) ∧ chiGap κ (hs.take j) ≤ 1 := by
  obtain ⟨a1, a2, _⟩ := sr_chi_bounds κ hκ (hs.take j) (fun x hx => hh x (List.mem_of_mem_take hx))
  obtain ⟨b1, b2, _⟩ := sr_chi_bounds κ hκ (hs.drop j) (fun x hx => hh x (List.mem_of_mem_drop hx))
  refine ⟨?_, a2⟩
  have := sr_chi_append κ (hs.take j) (hs.drop j)
  rw [List.take_append_drop] at this
  rw [this]; nlinarith

lemma sr_getD_lt (hs : List ℝ) (b : ℝ) (j : ℕ) (hj : j < hs.length) :
    (hs ++ [b]).getD j 0 = hs.getD j 0 := by
  rw [List.getD_append _ _ _ _ hj]

lemma sr_getD_last (hs : List ℝ) (b : ℝ) : (hs ++ [b]).getD hs.length 0 = b := by
  simp

lemma sr_step0 (κ : ℝ) (Φ : EuclideanSpace ℝ (Fin 2) → ℝ) (h f : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    localStep κ Φ h f z 0 = (1 - h / κ) * z 0 - (1 - 1 / κ) * h / 2 * gradient Φ z 0 + h * f := by
  simp [localStep]

lemma sr_step1 (κ : ℝ) (Φ : EuclideanSpace ℝ (Fin 2) → ℝ) (h f : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    localStep κ Φ h f z 1 = (1 - h / κ) * z 1 - (1 - 1 / κ) * h / 2 * gradient Φ z 1 := by
  simp [localStep]

lemma sr_nsq (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sr_inner]; ring

lemma bn_c {β : ℝ} (hβ : 0 < β) : 1 ≤ cBeta β ∧ β ≤ cBeta β ∧ (cBeta β - β) ^ 2 = 1 + 2 * β := by
  unfold cBeta
  have h1 : 1 ≤ Real.sqrt (1 + 2 * β) := Real.one_le_sqrt.mpr (by linarith)
  refine ⟨by linarith, by linarith, ?_⟩
  rw [add_sub_cancel_left, Real.sq_sqrt (by linarith)]

lemma bn_cone {β : ℝ} (hβ : 0 < β) {g : EuclideanSpace ℝ (Fin 2)} (hg : g ∈ arcK β) :
    0 ≤ g 0 ∧ g 1 ≤ 0 ∧ -g 1 * β ≤ g 0 := by
  have hsub : arcK β ⊆ {g | 0 ≤ g 0 ∧ g 1 ≤ 0 ∧ -g 1 * β ≤ g 0} := by
    unfold arcK
    apply convexHull_min
    · rintro z (hz | ⟨_, z2, z3, z4⟩)
      · rw [Set.mem_singleton_iff] at hz
        subst hz
        change (0:ℝ) ≤ 0 ∧ (0:ℝ) ≤ 0 ∧ -(0:ℝ) * β ≤ 0
        simp
      · exact ⟨by linarith, z4, by nlinarith⟩
    · rintro x ⟨x1, x2, x3⟩ y ⟨y1, y2, y3⟩ a b ha hb hab
      change 0 ≤ (a • x + b • y) 0 ∧ (a • x + b • y) 1 ≤ 0 ∧
        -(a • x + b • y) 1 * β ≤ (a • x + b • y) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      refine ⟨by positivity, ?_, ?_⟩
      · nlinarith [mul_nonneg ha (neg_nonneg.2 x2), mul_nonneg hb (neg_nonneg.2 y2)]
      · have t1 := mul_le_mul_of_nonneg_left x3 ha
        have t2 := mul_le_mul_of_nonneg_left y3 hb
        linarith
  exact hsub hg

lemma bn_flat {β : ℝ} (hβ : 0 < β) {g : EuclideanSpace ℝ (Fin 2)} (hg : g ∈ arcK β) :
    !₂[g 0, 0] ∈ arcK β := by
  obtain ⟨c1, c2, c3⟩ := bn_c hβ
  have hcv : Convex ℝ (arcK β) := convex_convexHull ℝ _
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ arcK β := subset_convexHull ℝ _ (Or.inl rfl)
  have hc : !₂[cBeta β, 0] ∈ arcK β := by
    refine subset_convexHull ℝ _ (Or.inr ⟨?_, ?_, ?_, ?_⟩)
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, RBeta]
      rw [c3]; ring
    · simpa using c2
    · simp
    · simp
  have hsub : arcK β ⊆ {g | !₂[g 0, 0] ∈ arcK β} := by
    conv_lhs => unfold arcK
    apply convexHull_min
    · rintro z (hz | ⟨z1, z2, z3, z4⟩)
      · rw [Set.mem_singleton_iff] at hz
        subst hz
        have e : !₂[(0 : EuclideanSpace ℝ (Fin 2)) 0, 0] = (0 : EuclideanSpace ℝ (Fin 2)) := by
          ext i; fin_cases i <;> simp
        change !₂[(0 : EuclideanSpace ℝ (Fin 2)) 0, 0] ∈ arcK β
        rw [e]; exact h0
      · have hz : z 0 ≤ cBeta β := by
          have h1 : (z 0 - β) ^ 2 ≤ (cBeta β - β) ^ 2 := by
            rw [c3]; unfold RBeta at z1; nlinarith
          have := (sq_le_sq₀ (by linarith) (by linarith)).1 h1
          linarith
        have hcp : 0 < cBeta β := by linarith
        have t0 : 0 ≤ z 0 / cBeta β := div_nonneg (by linarith) hcp.le
        have t1 : z 0 / cBeta β ≤ 1 := (div_le_one hcp).2 hz
        have := hcv h0 hc (sub_nonneg.2 t1) t0 (by ring)
        have e : (1 - z 0 / cBeta β) • (0 : EuclideanSpace ℝ (Fin 2)) +
            (z 0 / cBeta β) • !₂[cBeta β, 0] = !₂[z 0, 0] := by
          ext i
          fin_cases i
          · simp [hcp.ne']
          · simp
        rw [e] at this
        exact this
    · intro x hx y hy a b ha hb hab
      have := hcv hx hy ha hb hab
      have e : a • !₂[x 0, 0] + b • !₂[y 0, 0] = !₂[(a • x + b • y) 0, 0] := by
        ext i; fin_cases i <;> simp
      rw [e] at this
      exact this
  exact hsub hg

lemma bn_cone' {β : ℝ} (hβ : 0 < β) {g : EuclideanSpace ℝ (Fin 2)} (hg : g ∈ closure (arcK β)) :
    0 ≤ g 0 ∧ g 1 ≤ 0 ∧ -g 1 * β ≤ g 0 := by
  have c0 : Continuous fun z : EuclideanSpace ℝ (Fin 2) => z 0 := by fun_prop
  have c1 : Continuous fun z : EuclideanSpace ℝ (Fin 2) => z 1 := by fun_prop
  have hcl : IsClosed {g : EuclideanSpace ℝ (Fin 2) | 0 ≤ g 0 ∧ g 1 ≤ 0 ∧ -g 1 * β ≤ g 0} :=
    (isClosed_le continuous_const c0).inter ((isClosed_le c1 continuous_const).inter
      (isClosed_le (c1.neg.mul continuous_const) c0))
  exact closure_minimal (fun g hg => bn_cone hβ hg) hcl hg

lemma bn_flat' {β : ℝ} (hβ : 0 < β) {g : EuclideanSpace ℝ (Fin 2)} (hg : g ∈ closure (arcK β)) :
    !₂[g 0, 0] ∈ closure (arcK β) := by
  have hc : Continuous fun z : EuclideanSpace ℝ (Fin 2) =>
      (!₂[z 0, (0:ℝ)] : EuclideanSpace ℝ (Fin 2)) := by fun_prop
  have hsub : arcK β ⊆ (fun z : EuclideanSpace ℝ (Fin 2) =>
      (!₂[z 0, (0:ℝ)] : EuclideanSpace ℝ (Fin 2))) ⁻¹' closure (arcK β) :=
    fun g hg => subset_closure (bn_flat hβ hg)
  exact closure_minimal hsub (isClosed_closure.preimage hc) hg

lemma bn_compact {β : ℝ} (hβ : 0 < β) : IsCompact (closure (arcK β)) := by
  apply Bornology.IsBounded.isCompact_closure
  unfold arcK
  rw [isBounded_convexHull]
  apply Bornology.isBounded_singleton.union
  · refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2)))
      (r := 2 + 2 * β)).subset ?_
    rintro z ⟨z1, z2, z3, z4⟩
    rw [mem_closedBall_zero_iff]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [sr_nsq]
    unfold RBeta at z1
    have h1 : z 0 - β ≤ 1 + β := by
      refine (sq_le_sq₀ (by linarith) (by linarith)).1 ?_
      nlinarith [sq_nonneg (z 1 - β)]
    nlinarith

/-- a nearest point satisfies the variational characterisation used for the gradient -/
lemma bn_proj {K : Set (EuclideanSpace ℝ (Fin 2))}
    {P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hP : ∀ x, P x ∈ K ∧ ∀ w ∈ K, ⟪x - P x, w - P x⟫_ℝ ≤ 0) {x v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ K) (hm : ∀ y ∈ K, ‖x - v‖ ≤ ‖x - y‖) : P x = v := by
  have h1 := (hP x).2 v hv
  have h2 : ‖x - v‖ ^ 2 = ‖x - P x‖ ^ 2 - 2 * ⟪x - P x, v - P x⟫_ℝ + ‖v - P x‖ ^ 2 := by
    rw [← norm_sub_sq_real]; congr 2; abel
  have h3 := pow_le_pow_left₀ (norm_nonneg _) (hm _ (hP x).1) 2
  have h4 : ‖v - P x‖ ^ 2 ≤ 0 := by linarith
  have h5 : ‖v - P x‖ = 0 := by
    have := sq_nonneg ‖v - P x‖
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h4 this)
  exact (sub_eq_zero.1 (norm_eq_zero.1 h5)).symm

lemma bn_unroll (κ c : ℝ) (h u v : ℕ → ℝ) (m : ℕ)
    (hu : ∀ j ∈ Finset.Icc 1 m, u j = (1 - h (j - 1) / κ) * u (j - 1) - c * h (j - 1) * v (j - 1)) :
    u m = (∏ l ∈ Finset.Ioc 0 m, (1 - h (l - 1) / κ)) * u 0 -
      c * ∑ j ∈ Finset.Icc 1 m,
        h (j - 1) * (∏ l ∈ Finset.Ioc j m, (1 - h (l - 1) / κ)) * v (j - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have i1 := ih (fun j hj => hu j (Finset.mem_Icc.2
      ⟨(Finset.mem_Icc.1 hj).1, (Finset.mem_Icc.1 hj).2.trans (Nat.le_succ m)⟩))
    have i2 := hu (m + 1) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
    rw [Nat.add_sub_cancel] at i2
    rw [Finset.sum_Icc_succ_top (by omega), Finset.prod_Ioc_succ_top (by omega)]
    have e : ∑ j ∈ Finset.Icc 1 m,
        h (j - 1) * (∏ l ∈ Finset.Ioc j (m + 1), (1 - h (l - 1) / κ)) * v (j - 1) =
        (1 - h m / κ) * ∑ j ∈ Finset.Icc 1 m,
        h (j - 1) * (∏ l ∈ Finset.Ioc j m, (1 - h (l - 1) / κ)) * v (j - 1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.prod_Ioc_succ_top (by have := (Finset.mem_Icc.1 hj).2; omega), Nat.add_sub_cancel]
      ring
    rw [e, i2, i1]
    simp only [Nat.add_sub_cancel, Finset.Ioc_self, Finset.prod_empty]
    ring

lemma bn_chi (κ : ℝ) (hs : List ℝ) (j : ℕ) (hj : j ≤ hs.length) :
    ∏ l ∈ Finset.Ioc 0 j, (1 - hs.getD (l - 1) 0 / κ) = chiGap κ (hs.take j) := by
  induction j with
  | zero => simp [chiGap]
  | succ j ih =>
    rw [Finset.prod_Ioc_succ_top (by omega), ih (by omega), sr_chi_take_succ κ hs j (by omega),
      Nat.add_sub_cancel]

set_option maxHeartbeats 2000000 in
theorem solution (κ β ℓ D : ℝ) (hs : List ℝ) (hκ : 4 ≤ κ) (hβ0 : 0 < β) (hβ : β ≤ 1 / 4)
    (hℓ : 0 ≤ ℓ) (hD : 0 < D) (hh : ∀ h ∈ hs, 0 ≤ h) (hsκ : hs.sum / κ ≤ 1 / 16)
    (hη : 0 < etaGap κ hs ℓ D) :
    ∃ (Φ : EuclideanSpace ℝ (Fin 2) → ℝ) (ℓ' : ℝ), 0 ≤ ℓ' ∧ IsLocalComponent Φ ℓ ∧
      IsFlatAbove Φ ℓ' ∧
      ∀ b : ℝ, 8 < b →
        IsTransfer κ Φ hs b ℓ D ℓ' (fun _ => 0) ∧
        (b - 8) / (cBeta β * (aBeta β + hs.sum + 8)) * etaGap κ hs ℓ D * (1 - hs.sum / κ) ≤
          outExcess κ Φ hs b ℓ D ℓ' (fun _ => 0) / D ∧
        ℓ' / outExcess κ Φ hs b ℓ D ℓ' (fun _ => 0) ≤ 4 * (hs.sum + 2) / (b - 8) := by
  have hκ0 : 0 < κ := by linarith
  have hs0 : 0 ≤ hs.sum := List.sum_nonneg hh
  have hsum16 : hs.sum ≤ κ / 16 := by rw [div_le_iff₀ hκ0] at hsκ; linarith
  have hhκ : ∀ h ∈ hs, 0 ≤ h ∧ h < κ := by
    intro h hm
    have h1 : h ≤ hs.sum := List.single_le_sum hh h hm
    exact ⟨hh h hm, by linarith⟩
  obtain ⟨c1, c2, c3⟩ := bn_c hβ0
  obtain ⟨χ0, χ1, _⟩ := sr_chi_bounds κ hκ0 hs hhκ
  set θ := 1 - 1 / κ with hθ
  have hκi : 1 / κ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hκ
  have hκi0 : 0 < 1 / κ := by positivity
  have hθ1 : 3 / 4 ≤ θ := by rw [hθ]; linarith
  have hθ2 : θ ≤ 1 := by rw [hθ]; linarith
  obtain ⟨τ, P, hτc, hPc, hA⟩ := lemma_A_2 κ β ℓ hs hκ hβ0 hβ hℓ hh hsκ
  rw [← hθ] at hA
  have hget : ∀ i, 0 ≤ hs.getD i 0 ∧ hs.getD i 0 < κ := by
    intro i
    by_cases hi : i < hs.length
    · rw [List.getD_eq_getElem _ _ hi]; exact hhκ _ (List.getElem_mem _)
    · rw [List.getD_eq_default _ _ (by omega)]; exact ⟨le_rfl, hκ0⟩
  have hP0 : ∀ ρ, 0 < ρ → 0 ≤ P ρ := by
    intro ρ hρ
    obtain ⟨_, r, v, _, _, _, _, hv, hPe, _⟩ := hA ρ hρ
    rw [hPe]
    apply mul_nonneg (by linarith)
    apply Finset.sum_nonneg
    intro j hj
    obtain ⟨j1, j2⟩ := Finset.mem_Icc.1 hj
    have q1 := (hv (j - 1) (by omega)).1.2.1
    refine mul_nonneg (mul_nonneg (hget _).1 (Finset.prod_nonneg ?_)) (by linarith)
    intro l _
    have := (div_lt_one hκ0).2 (hget (l - 1)).2
    linarith
  have hDη : 0 < D * etaGap κ hs ℓ D := mul_pos hD hη
  -- choice of the scale
  obtain ⟨ρ, hρ, hG⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ * (τ ρ / β + β + P ρ) = D * etaGap κ hs ℓ D := by
    set U := (1 + θ / 2 * hs.sum) / β + β + θ / 2 * cBeta β * hs.sum with hU
    have hθs : 0 ≤ θ / 2 * hs.sum := by positivity
    have hU1 : 1 / β ≤ U := by
      have a1 : 1 / β ≤ (1 + θ / 2 * hs.sum) / β := by
        apply div_le_div_of_nonneg_right _ hβ0.le; linarith
      have a2 : 0 ≤ θ / 2 * cBeta β * hs.sum := by positivity
      linarith
    have hU0 : 0 < U := lt_of_lt_of_le (by positivity) hU1
    set ρ₀ := D * etaGap κ hs ℓ D / U with hρ₀
    set ρ₁ := D * etaGap κ hs ℓ D * β with hρ₁
    have h00 : 0 < ρ₀ := by positivity
    have h01 : ρ₀ ≤ ρ₁ := by
      rw [hρ₀, hρ₁, div_le_iff₀ hU0]
      have : 1 ≤ β * U := by
        have := mul_le_mul_of_nonneg_left hU1 hβ0.le
        rwa [mul_one_div_cancel hβ0.ne'] at this
      nlinarith
    have hsub : Set.Icc ρ₀ ρ₁ ⊆ Set.Ioi 0 := fun x hx => h00.trans_le hx.1
    have hc : ContinuousOn (fun ρ => ρ * (τ ρ / β + β + P ρ)) (Set.Icc ρ₀ ρ₁) :=
      continuousOn_id.mul ((((hτc.mono hsub).div_const _).add continuousOn_const).add
        (hPc.mono hsub))
    have hlo : ρ₀ * (τ ρ₀ / β + β + P ρ₀) ≤ D * etaGap κ hs ℓ D := by
      obtain ⟨_, _, _, _, _, _, _, _, _, q1, q2, _⟩ := hA ρ₀ h00
      have q3 : τ ρ₀ / β ≤ (1 + θ / 2 * hs.sum) / β := div_le_div_of_nonneg_right q2 hβ0.le
      calc _ ≤ ρ₀ * U := mul_le_mul_of_nonneg_left (by linarith) h00.le
        _ = _ := by rw [hρ₀]; field_simp
    have hhi : D * etaGap κ hs ℓ D ≤ ρ₁ * (τ ρ₁ / β + β + P ρ₁) := by
      have h1p : 0 < ρ₁ := h00.trans_le h01
      have q1 := (hA ρ₁ h1p).1
      have q3 : 1 / β ≤ τ ρ₁ / β := div_le_div_of_nonneg_right q1 hβ0.le
      have q4 := hP0 ρ₁ h1p
      calc _ = ρ₁ * (1 / β) := by rw [hρ₁]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) h1p.le
    obtain ⟨ρ, hm, he⟩ := intermediate_value_Icc h01 hc ⟨hlo, hhi⟩
    exact ⟨ρ, hsub hm, he⟩
  obtain ⟨t1, r, v, hrec, hrm, hvm, hr0, hrv, hPe, hPu, hτ1, hτ2⟩ := hA ρ hρ
  set T := τ ρ with hT
  set K := ρ • closure (arcK β) with hK
  set w : EuclideanSpace ℝ (Fin 2) := !₂[ℓ / ρ + T / β, T] with hw
  set zo := ρ • w with hzo
  have hKc : IsCompact K := (bn_compact hβ0).smul ρ
  have hKcv : Convex ℝ K := (convex_convexHull ℝ _).closure.smul ρ
  have hK0' : (0 : EuclideanSpace ℝ (Fin 2)) ∈ closure (arcK β) :=
    subset_closure (subset_convexHull ℝ _ (Or.inl rfl))
  have hK0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K := ⟨0, hK0', smul_zero ρ⟩
  obtain ⟨Q, hQ⟩ := sr_proj hKc hKcv ⟨0, hK0⟩
  have hcone : ∀ g ∈ K, 0 ≤ g 0 ∧ g 1 ≤ 0 ∧ -g 1 ≤ g 0 / β := by
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨g1, g2, g3⟩ := bn_cone' hβ0 hg
    simp only [PiLp.smul_apply, smul_eq_mul]
    refine ⟨by positivity, by nlinarith [mul_nonneg hρ.le (neg_nonneg.2 g2)], ?_⟩
    rw [le_div_iff₀ hβ0]
    have := mul_le_mul_of_nonneg_left g3 hρ.le
    linarith
  have hflat : ∀ g ∈ K, !₂[g 0, 0] ∈ K := by
    rintro _ ⟨g, hg, rfl⟩
    refine ⟨_, bn_flat' hβ0 hg, ?_⟩
    ext i; fin_cases i <;> simp
  have zo0 : zo 0 = ℓ + ρ * T / β := by
    rw [hzo, hw]; simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    field_simp
  have zo1 : zo 1 = ρ * T := by
    rw [hzo, hw]; simp
  have hzo1 : 0 ≤ zo 1 := by rw [zo1]; positivity
  set Φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => envSupp K (z - zo) with hΦ
  have hgr : ∀ z, gradient Φ z = Q (z - zo) := fun z => sr_env_grad hQ zo z
  have hQv : ∀ j ≤ hs.length, Q (ρ • r j) = ρ • v j := by
    intro j hj
    obtain ⟨_, ⟨p1, p2⟩, _⟩ := hrv j hj
    apply bn_proj hQ (Set.smul_mem_smul_set (subset_closure p1))
    rintro _ ⟨g, hg, rfl⟩
    have hcl : IsClosed {g : EuclideanSpace ℝ (Fin 2) | ‖r j - v j‖ ≤ ‖r j - g‖} :=
      isClosed_le continuous_const (continuous_const.sub continuous_id).norm
    have : ‖r j - v j‖ ≤ ‖r j - g‖ := closure_minimal (fun g hg => p2 g hg) hcl hg
    change ‖ρ • r j - ρ • v j‖ ≤ ‖ρ • r j - ρ • g‖
    rw [← smul_sub, ← smul_sub, norm_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
  refine ⟨Φ, zo 1, hzo1, ⟨fun z => sr_env_nonneg hQ hK0 _,
    sr_smooth (P := fun z => Q (z - zo)) (sr_env_sub hQ zo) (sr_env_ne hQ zo), ?_, ?_⟩, ?_, ?_⟩
  · intro z; rw [hgr]; exact (hcone _ (hQ _).1).2.1
  · intro X Y hX hY
    refine sr_env_zero hQ hK0 zo (fun g hg => ⟨(hcone g hg).1, (hcone g hg).2.1⟩) β ℓ
      (fun g hg => (hcone g hg).2.2) hzo1 ?_ X Y hX hY
    rw [zo0, zo1]
  · intro X Y hY
    exact sr_env_flat hQ zo (fun g hg => ⟨(hcone g hg).1, (hcone g hg).2.1⟩) hflat X Y hY
  intro b hb
  -- the starting point
  have hun := bn_unroll κ (θ / 2) (fun i => hs.getD i 0) (fun j => (r j + w) 0) (fun j => v j 0)
    hs.length (by
      intro j hj
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) (hrec j hj)
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at this
      simp only
      rw [this]; ring)
  simp only at hun
  rw [bn_chi κ hs hs.length le_rfl, List.take_length, ← hPe, hrm] at hun
  have hstart : ρ • (r 0 + w) = !₂[ℓ + D, 0] := by
    have e0 : (r 0 + w) 0 = (ℓ + D) / ρ := by
      have e1 : (!₂[β, (-1:ℝ)] + w) 0 = β + (ℓ / ρ + T / β) := by simp [hw]
      rw [e1] at hun
      have e2 : D * etaGap κ hs ℓ D = chiGap κ hs * (ℓ + D) - ℓ := by
        unfold etaGap; field_simp; ring
      rw [e2] at hG
      have e3 : chiGap κ hs * (r 0 + w) 0 = chiGap κ hs * ((ℓ + D) / ρ) := by
        rw [← mul_div_assoc, eq_div_iff hρ.ne']
        have e4 : ρ * (ℓ / ρ) = ℓ := by field_simp
        have e5 : chiGap κ hs * (r 0 + w) 0 = β + (ℓ / ρ + T / β) + P ρ := by linarith
        rw [e5]
        linear_combination hG + e4
      exact mul_left_cancel₀ χ0.ne' e3
    have e1 : (r 0 + w) 1 = 0 := by simp [hw, hr0]
    ext i
    fin_cases i
    · change ρ * (r 0 + w) 0 = ℓ + D
      rw [e0]; field_simp
    · change ρ * (r 0 + w) 1 = 0
      rw [e1, mul_zero]
  have htr : ∀ j ≤ hs.length,
      localIter κ Φ (hs ++ [b]) (fun _ => 0) !₂[ℓ + D, 0] j = ρ • (r j + w) := by
    intro j
    induction j with
    | zero => intro _; exact hstart.symm
    | succ j ih =>
      intro hj
      have e := hrec (j + 1) (Finset.mem_Icc.2 ⟨by omega, hj⟩)
      rw [Nat.add_sub_cancel] at e
      have e2 : ρ • (r j + w) - zo = ρ • r j := by rw [hzo, smul_add, add_sub_cancel_right]
      have e3 : !₂[hs.getD j 0 * 0, 0] = (0 : EuclideanSpace ℝ (Fin 2)) := by
        ext i; fin_cases i <;> simp
      rw [localIter, ih (by omega), sr_getD_lt hs b j (by omega)]
      unfold localStep
      rw [hgr, e2, hQv j (by omega), e, e3, ← hθ]
      module
  -- the checkpoint step
  have hout : outExcess κ Φ hs b ℓ D (zo 1) (fun _ => 0) =
      ρ * (θ * b / 2 - 1 - b / κ * (T - 1)) := by
    unfold outExcess
    have e2 : ρ • (r hs.length + w) - zo = ρ • r hs.length := by
      rw [hzo, smul_add, add_sub_cancel_right]
    rw [localIter, htr hs.length le_rfl, sr_getD_last, sr_step1, hgr, e2, hQv _ le_rfl, hrm, hvm,
      zo1, ← hθ]
    simp [hw]
    ring
  have hx0 : 0 ≤ hs.sum / κ := by positivity
  have hbr : ρ * (θ / 2 * (1 - hs.sum / κ) * (b - 8)) ≤
      outExcess κ Φ hs b ℓ D (zo 1) (fun _ => 0) := by
    rw [hout]
    apply mul_le_mul_of_nonneg_left _ hρ.le
    have k1 : b / κ * (T - 1) ≤ b / κ * (θ / 2 * hs.sum) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have k2 : b / κ * (θ / 2 * hs.sum) = θ * b / 2 * (hs.sum / κ) := by ring
    have k3 : (3:ℝ) / 4 * (15 / 16) ≤ θ * (1 - hs.sum / κ) :=
      mul_le_mul hθ1 (by linarith) (by norm_num) (by linarith)
    have k4 : θ / 2 * (1 - hs.sum / κ) * (b - 8) =
        θ * b / 2 - θ * b / 2 * (hs.sum / κ) - 4 * (θ * (1 - hs.sum / κ)) := by ring
    rw [k4, ← k2]
    linarith
  have hb8 : 0 < b - 8 := by linarith
  have h1x : 15 / 16 ≤ 1 - hs.sum / κ := by linarith
  have hOp : 0 < outExcess κ Φ hs b ℓ D (zo 1) (fun _ => 0) := by
    refine lt_of_lt_of_le ?_ hbr
    have : 0 < 1 - hs.sum / κ := by linarith
    positivity
  refine ⟨⟨fun j hj => ?_, hOp⟩, ?_, ?_⟩
  · obtain ⟨_, _, q1, q2, q3⟩ := hrv j hj
    rw [htr j hj]
    have e0 : (ρ • (r j + w)) 0 = ℓ + ρ * (r j 0 + T / β) := by
      have ew : w 0 = ℓ / ρ + T / β := by simp [hw]
      have e4 : ρ * (ℓ / ρ) = ℓ := by field_simp
      change ρ * (r j 0 + w 0) = _
      rw [ew, show ρ * (r j 0 + (ℓ / ρ + T / β)) = ρ * (ℓ / ρ) + ρ * (r j 0 + T / β) by ring, e4]
    have e1 : (ρ • (r j + w)) 1 = ρ * (r j 1 + T) := by simp [hw]; ring
    rw [e0, e1, zo1]
    refine ⟨?_, mul_nonneg hρ.le (by linarith), mul_le_mul_of_nonneg_left (by linarith) hρ.le⟩
    have : 0 ≤ ρ * (r j 0 + T / β) := by
      apply mul_nonneg hρ.le
      have : 0 ≤ T / β := by positivity
      linarith
    linarith
  · rw [le_div_iff₀ hD]
    set E := Real.exp ((Real.sqrt 2 * RBeta β - β) / β) with hE
    have hE0 : 0 < E := Real.exp_pos _
    have ha : aBeta β = 8 + 4 * β + 4 * E := rfl
    have hTE : T / β ≤ E := by rw [div_le_iff₀ hβ0]; linarith
    have hGle : T / β + β + P ρ ≤ θ / 2 * (cBeta β * (aBeta β + hs.sum + 8)) := by
      have k1 : (3:ℝ) / 8 * (aBeta β + 8) ≤ θ / 2 * cBeta β * (aBeta β + 8) := by
        apply mul_le_mul_of_nonneg_right _ (by rw [ha]; positivity)
        have := mul_le_mul (show (3:ℝ) / 8 ≤ θ / 2 by linarith) c1 zero_le_one (by linarith)
        linarith
      have e : θ / 2 * (cBeta β * (aBeta β + hs.sum + 8)) =
          θ / 2 * cBeta β * (aBeta β + 8) + θ / 2 * cBeta β * hs.sum := by ring
      rw [e]
      rw [ha] at k1 ⊢
      linarith
    have hden : 0 < cBeta β * (aBeta β + hs.sum + 8) := by rw [ha]; positivity
    calc _ = (b - 8) * (1 - hs.sum / κ) * (D * etaGap κ hs ℓ D) /
          (cBeta β * (aBeta β + hs.sum + 8)) := by ring
      _ ≤ ρ * (θ / 2 * (1 - hs.sum / κ) * (b - 8)) := by
          rw [div_le_iff₀ hden, ← hG]
          have h2 : 0 ≤ (b - 8) * (1 - hs.sum / κ) * ρ :=
            mul_nonneg (mul_nonneg hb8.le (by linarith)) hρ.le
          have := mul_le_mul_of_nonneg_left hGle h2
          linarith
      _ ≤ _ := hbr
  · rw [div_le_div_iff₀ hOp hb8, zo1]
    have k1 : ρ * ((b - 8) * (45 / 128)) ≤ ρ * (θ / 2 * (1 - hs.sum / κ) * (b - 8)) := by
      apply mul_le_mul_of_nonneg_left _ hρ.le
      have : (45:ℝ) / 128 ≤ θ / 2 * (1 - hs.sum / κ) := by
        have := mul_le_mul (show (3:ℝ) / 8 ≤ θ / 2 by linarith) h1x (by norm_num) (by linarith)
        linarith
      have := mul_le_mul_of_nonneg_right this hb8.le
      linarith
    have k2 := k1.trans hbr
    have k3 := mul_le_mul_of_nonneg_left k2 (show 0 ≤ 4 * (hs.sum + 2) by linarith)
    refine le_trans ?_ k3
    have k4 : T ≤ 1 + hs.sum / 2 := by
      have := mul_le_mul_of_nonneg_right hθ2 hs0
      linarith
    have k5 : 0 ≤ ρ * (b - 8) := by positivity
    have k6 := mul_le_mul_of_nonneg_left (show T ≤ 45 / 32 * (hs.sum + 2) by linarith) k5
    linarith
