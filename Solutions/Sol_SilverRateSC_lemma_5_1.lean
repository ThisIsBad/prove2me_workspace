import Mathlib
import Definitions.Def_SilverRateSC_arcK
import Definitions.Def_OrabonaOL_OGD_IsEuclideanProj
import Definitions.Def_SilverRateSC_aBeta
import Definitions.Def_SilverRateSC_etaGap
import Definitions.Def_SilverRateSC_IsTransfer
import Definitions.Def_SilverRateSC_IsLocalComponent
import Definitions.Def_SilverRateSC_envSupp
import Definitions.Def_SilverRateSC_repairPhi
import Definitions.Def_SilverRateSC_bridgePhi
import Definitions.Def_SilverRateSC_pOf
import Definitions.Def_SilverRateSC_score
import Definitions.Def_SilverRateSC_repairChain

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

namespace P_lemma_3_1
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
theorem lemma_3_1 (κ β ℓ D : ℝ) (hs : List ℝ) (hκ : 4 ≤ κ) (hβ0 : 0 < β) (hβ : β ≤ 1 / 4)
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

end P_lemma_3_1

namespace P_lemma_3_2
open scoped InnerProductSpace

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

lemma sr_delta (κ ℓ D : ℝ) (hs : List ℝ) (hκ : 1 < κ) (hD : 0 < D)
    (hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ) (hη : 0 < etaGap κ hs ℓ D) :
    0 < deltaH κ hs ℓ D ∧
    D * etaGap κ hs ℓ D = deltaH κ hs ℓ D * (2 + (κ - 1) * (1 - chiGap κ hs)) ∧
    D * etaGap κ hs ℓ D = chiGap κ hs * (ℓ + D) - ℓ := by
  obtain ⟨a1, a2, _⟩ := sr_chi_bounds κ (by linarith) hs hh
  have h1 : 0 < 2 + (κ - 1) * (1 - chiGap κ hs) := by
    have := mul_nonneg (show 0 ≤ κ - 1 by linarith) (show 0 ≤ 1 - chiGap κ hs by linarith)
    linarith
  refine ⟨div_pos (mul_pos hD hη) h1, ?_, ?_⟩
  · unfold deltaH; field_simp
  · unfold etaGap; field_simp; ring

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

lemma sr_region (κ ℓ D : ℝ) (hs : List ℝ) (hκ : 1 < κ) (hℓ : 0 ≤ ℓ) (hD : 0 < D)
    (hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ) (hη : 0 < etaGap κ hs ℓ D) (j : ℕ)
    (z : EuclideanSpace ℝ (Fin 2))
    (h1 : z 1 = (κ - 1) / 2 * deltaH κ hs ℓ D * (1 - chiGap κ (hs.take j)))
    (h0 : chiGap κ (hs.take j) * (ℓ + D) -
      (κ - 1) / 2 * deltaH κ hs ℓ D * (1 - chiGap κ (hs.take j)) ≤ z 0) :
    2 * deltaH κ hs ℓ D + ℓ ≤ z 0 - z 1 ∧ 0 ≤ z 1 ∧ z 1 ≤ repairEll κ hs ℓ D := by
  obtain ⟨d1, d2, d3⟩ := sr_delta κ ℓ D hs hκ hD hh hη
  obtain ⟨c1, c2⟩ := sr_chi_take κ (by linarith) hs hh j
  set δ := deltaH κ hs ℓ D with hδ
  set χ := chiGap κ hs
  set χj := chiGap κ (hs.take j)
  have k1 : 0 ≤ (κ - 1) * δ := mul_nonneg (by linarith) d1.le
  have k2 := mul_le_mul_of_nonneg_left c1 k1
  have k3 := mul_le_mul_of_nonneg_left c1 (show 0 ≤ ℓ + D by linarith)
  have k4 := mul_nonneg k1 (show 0 ≤ 1 - χj by linarith)
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  unfold repairEll
  rw [← hδ]
  nlinarith

lemma sr_traj (κ ℓ D : ℝ) (hs : List ℝ) (hκ : 1 < κ) (hℓ : 0 ≤ ℓ) (hD : 0 < D)
    (hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ) (hη : 0 < etaGap κ hs ℓ D)
    (Φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hΦ : ∀ z : EuclideanSpace ℝ (Fin 2), 2 * deltaH κ hs ℓ D + ℓ ≤ z 0 - z 1 → 0 ≤ z 1 →
      z 1 ≤ repairEll κ hs ℓ D → gradient Φ z = !₂[deltaH κ hs ℓ D, -deltaH κ hs ℓ D])
    (b : ℝ) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) (j : ℕ) (hj : j ≤ hs.length) :
    localIter κ Φ (hs ++ [b]) f !₂[ℓ + D, 0] j 1 =
        (κ - 1) / 2 * deltaH κ hs ℓ D * (1 - chiGap κ (hs.take j)) ∧
      chiGap κ (hs.take j) * (ℓ + D) -
        (κ - 1) / 2 * deltaH κ hs ℓ D * (1 - chiGap κ (hs.take j)) ≤
        localIter κ Φ (hs ++ [b]) f !₂[ℓ + D, 0] j 0 := by
  have hκ0 : 0 < κ := by linarith
  induction j with
  | zero => simp [localIter, sr_chi_nil]
  | succ j ih =>
    obtain ⟨i1, i0⟩ := ih (by omega)
    obtain ⟨r1, r2, r3⟩ := sr_region κ ℓ D hs hκ hℓ hD hh hη j _ i1 i0
    have hg := hΦ _ r1 r2 r3
    have hjl : j < hs.length := by omega
    have hmem : hs.getD j 0 ∈ hs := by
      rw [List.getD_eq_getElem _ _ hjl]; exact List.getElem_mem _
    obtain ⟨m1, m2⟩ := hh _ hmem
    rw [sr_chi_take_succ κ hs j hjl]
    simp only [localIter]
    rw [sr_step0, sr_step1, hg, sr_getD_lt _ _ _ hjl]
    set z := localIter κ Φ (hs ++ [b]) f !₂[ℓ + D, 0] j
    set δ := deltaH κ hs ℓ D
    set χj := chiGap κ (hs.take j)
    set h := hs.getD j 0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rw [i1]; field_simp; ring
    · have e1 : 0 ≤ 1 - h / κ := by
        have := (div_lt_one hκ0).2 m2; linarith
      have e2 := mul_le_mul_of_nonneg_left i0 e1
      have e3 := mul_nonneg m1 (hf (j + 1))
      have e4 : χj * (1 - h / κ) * (ℓ + D) - (κ - 1) / 2 * δ * (1 - χj * (1 - h / κ)) =
          (1 - h / κ) * (χj * (ℓ + D) - (κ - 1) / 2 * δ * (1 - χj)) - (1 - 1 / κ) * h / 2 * δ := by
        field_simp; ring
      rw [e4]; linarith

lemma sr_traj_reg (κ ℓ D : ℝ) (hs : List ℝ) (hκ : 1 < κ) (hℓ : 0 ≤ ℓ) (hD : 0 < D)
    (hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ) (hη : 0 < etaGap κ hs ℓ D)
    (Φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hΦ : ∀ z : EuclideanSpace ℝ (Fin 2), 2 * deltaH κ hs ℓ D + ℓ ≤ z 0 - z 1 → 0 ≤ z 1 →
      z 1 ≤ repairEll κ hs ℓ D → gradient Φ z = !₂[deltaH κ hs ℓ D, -deltaH κ hs ℓ D])
    (b : ℝ) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) (j : ℕ) (hj : j ≤ hs.length) :
    2 * deltaH κ hs ℓ D + ℓ ≤ localIter κ Φ (hs ++ [b]) f !₂[ℓ + D, 0] j 0 -
        localIter κ Φ (hs ++ [b]) f !₂[ℓ + D, 0] j 1 ∧
      0 ≤ localIter κ Φ (hs ++ [b]) f !₂[ℓ + D, 0] j 1 ∧
      localIter κ Φ (hs ++ [b]) f !₂[ℓ + D, 0] j 1 ≤ repairEll κ hs ℓ D := by
  obtain ⟨h1, h0⟩ := sr_traj κ ℓ D hs hκ hℓ hD hh hη Φ hΦ b f hf j hj
  exact sr_region κ ℓ D hs hκ hℓ hD hh hη j _ h1 h0

lemma sr_out (κ ℓ D : ℝ) (hs : List ℝ) (hκ : 1 < κ) (hℓ : 0 ≤ ℓ) (hD : 0 < D)
    (hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ) (hη : 0 < etaGap κ hs ℓ D)
    (Φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hΦ : ∀ z : EuclideanSpace ℝ (Fin 2), 2 * deltaH κ hs ℓ D + ℓ ≤ z 0 - z 1 → 0 ≤ z 1 →
      z 1 ≤ repairEll κ hs ℓ D → gradient Φ z = !₂[deltaH κ hs ℓ D, -deltaH κ hs ℓ D])
    (b ℓ' : ℝ) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    outExcess κ Φ hs b ℓ D ℓ' f = repairEll κ hs ℓ D +
      (1 - 1 / κ) * b / 2 * chiGap κ hs * deltaH κ hs ℓ D - ℓ' := by
  have hκ0 : 0 < κ := by linarith
  obtain ⟨h1, h0⟩ := sr_traj κ ℓ D hs hκ hℓ hD hh hη Φ hΦ b f hf hs.length le_rfl
  obtain ⟨r1, r2, r3⟩ := sr_traj_reg κ ℓ D hs hκ hℓ hD hh hη Φ hΦ b f hf hs.length le_rfl
  have hg := hΦ _ r1 r2 r3
  unfold outExcess
  simp only [localIter]
  rw [sr_step1, hg, h1, List.take_length, sr_getD_last]
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
  unfold repairEll
  field_simp
  ring

lemma sr_same (κ ℓ D : ℝ) (hs : List ℝ) (hκ : 1 < κ) (hℓ : 0 ≤ ℓ) (hD : 0 < D)
    (hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ) (hη : 0 < etaGap κ hs ℓ D)
    (Φ Ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hΦ : ∀ z : EuclideanSpace ℝ (Fin 2), 2 * deltaH κ hs ℓ D + ℓ ≤ z 0 - z 1 → 0 ≤ z 1 →
      z 1 ≤ repairEll κ hs ℓ D → gradient Φ z = !₂[deltaH κ hs ℓ D, -deltaH κ hs ℓ D])
    (hΨ : ∀ z : EuclideanSpace ℝ (Fin 2), 2 * deltaH κ hs ℓ D + ℓ ≤ z 0 - z 1 → 0 ≤ z 1 →
      z 1 ≤ repairEll κ hs ℓ D → gradient Ψ z = !₂[deltaH κ hs ℓ D, -deltaH κ hs ℓ D])
    (b : ℝ) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) (j : ℕ) (hj : j ≤ hs.length + 1) :
    localIter κ Φ (hs ++ [b]) f !₂[ℓ + D, 0] j = localIter κ Ψ (hs ++ [b]) f !₂[ℓ + D, 0] j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have ih := ih (by omega)
    obtain ⟨r1, r2, r3⟩ := sr_traj_reg κ ℓ D hs hκ hℓ hD hh hη Φ hΦ b f hf j (by omega)
    have g1 := hΦ _ r1 r2 r3
    have g2 := hΨ _ r1 r2 r3
    simp only [localIter]
    rw [← ih]
    unfold localStep
    rw [g1, g2]

lemma sr_nsq (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sr_inner]; ring

/-- the clamp to `[0, d]` -/
noncomputable def srClamp (d u : ℝ) : ℝ := max 0 (min d u)

lemma sr_hub (d u v : ℝ) (hd : 0 < d) : SilverRateLB.oneSidedHuber d u + srClamp d u * (v - u) ≤
    SilverRateLB.oneSidedHuber d v := by
  unfold SilverRateLB.oneSidedHuber srClamp
  rcases le_total u 0 with hu | hu
  · have e : max 0 (min d u) = 0 := max_eq_left ((min_le_right _ _).trans hu)
    rw [e, if_pos hu]
    split_ifs with h1 h2
    · simp
    · nlinarith [sq_nonneg v]
    · nlinarith
  · rcases le_total u d with hu2 | hu2
    · have e : max 0 (min d u) = u := by rw [min_eq_right hu2, max_eq_right hu]
      rw [e]
      have e2 : (if u ≤ 0 then 0 else if u ≤ d then u ^ 2 / 2 else d * u - d ^ 2 / 2) = u ^ 2 / 2 := by
        split_ifs with h1
        · have : u = 0 := le_antisymm h1 hu
          rw [this]; simp
        · rfl
      rw [e2]
      split_ifs with h1 h2
      · nlinarith [sq_nonneg u, mul_nonneg hu (neg_nonneg.2 h1)]
      · nlinarith [sq_nonneg (u - v)]
      · push Not at h1 h2
        nlinarith [mul_nonneg (sub_nonneg.2 hu2) (sub_nonneg.2 h2.le), sq_nonneg (d - u)]
    · have e : max 0 (min d u) = d := by rw [min_eq_left hu2, max_eq_right hd.le]
      rw [e]
      have e2 : (if u ≤ 0 then 0 else if u ≤ d then u ^ 2 / 2 else d * u - d ^ 2 / 2) =
          d * u - d ^ 2 / 2 := by
        split_ifs with h1 h3
        · linarith
        · have : u = d := le_antisymm h3 hu2
          rw [this]; ring
        · rfl
      rw [e2]
      split_ifs with h1 h2
      · nlinarith [mul_nonneg hd.le (neg_nonneg.2 h1), sq_nonneg d]
      · nlinarith [sq_nonneg (d - v)]
      · linarith

lemma sr_clamp_lip (d u v : ℝ) : |srClamp d u - srClamp d v| ≤ |u - v| := by
  unfold srClamp
  rw [abs_le]
  have h1 := le_abs_self (u - v)
  have h2 := neg_abs_le (u - v)
  have h3 := abs_nonneg (u - v)
  constructor
  · rw [neg_le_sub_iff_le_add]
    refine max_le (add_nonneg (le_max_left _ _) h3) ?_
    rcases le_total d u with h | h
    · rw [min_eq_left h]
      have := min_le_left d v
      have := le_max_right 0 d
      linarith
    · rw [min_eq_right h]
      have := min_le_right d v
      have := le_max_right 0 u
      linarith
  · rw [sub_le_iff_le_add]
    refine max_le (add_nonneg h3 (le_max_left _ _)) ?_
    rcases le_total d v with h | h
    · rw [min_eq_left h]
      have := min_le_left d u
      have := le_max_right 0 d
      linarith
    · rw [min_eq_right h]
      have := min_le_right d u
      have := le_max_right 0 v
      linarith

lemma sr_clamp_nonneg (d u : ℝ) : 0 ≤ srClamp d u := le_max_left _ _

noncomputable def srRP (d ℓ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[srClamp (2 * d) (z 0 - z 1 - ℓ) / 2, -(srClamp (2 * d) (z 0 - z 1 - ℓ) / 2)]

lemma sr_rep_sub (κ ℓ D : ℝ) (hs : List ℝ) (hd : 0 < deltaH κ hs ℓ D)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    repairPhi κ hs ℓ D x + ⟪srRP (deltaH κ hs ℓ D) ℓ x, y - x⟫_ℝ ≤ repairPhi κ hs ℓ D y := by
  have := sr_hub (2 * deltaH κ hs ℓ D) (x 0 - x 1 - ℓ) (y 0 - y 1 - ℓ) (by linarith)
  unfold repairPhi
  rw [sr_inner]
  simp only [srRP, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

lemma sr_rep_ne (d ℓ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖srRP d ℓ x - srRP d ℓ y‖ ≤ ‖x - y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [sr_nsq, sr_nsq]
  have h := sr_clamp_lip (2 * d) (x 0 - x 1 - ℓ) (y 0 - y 1 - ℓ)
  have h2 := sq_le_sq.2 h
  simp only [srRP, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_nonneg (x 0 - y 0 + (x 1 - y 1))]

lemma sr_rep_grad (κ ℓ D : ℝ) (hs : List ℝ) (hd : 0 < deltaH κ hs ℓ D)
    (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (repairPhi κ hs ℓ D) x = srRP (deltaH κ hs ℓ D) ℓ x :=
  (sr_grad (sr_rep_sub κ ℓ D hs hd) (sr_rep_ne _ _) x).gradient

lemma sr_rep_reg (κ ℓ D : ℝ) (hs : List ℝ) (hd : 0 < deltaH κ hs ℓ D)
    (z : EuclideanSpace ℝ (Fin 2)) (hz : 2 * deltaH κ hs ℓ D + ℓ ≤ z 0 - z 1) :
    gradient (repairPhi κ hs ℓ D) z = !₂[deltaH κ hs ℓ D, -deltaH κ hs ℓ D] := by
  rw [sr_rep_grad κ ℓ D hs hd]
  have : srClamp (2 * deltaH κ hs ℓ D) (z 0 - z 1 - ℓ) = 2 * deltaH κ hs ℓ D := by
    unfold srClamp
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  unfold srRP
  rw [this, mul_div_cancel_left₀ _ (two_ne_zero)]

lemma sr_rep_comp (κ ℓ D : ℝ) (hs : List ℝ) (hd : 0 < deltaH κ hs ℓ D) :
    IsLocalComponent (repairPhi κ hs ℓ D) ℓ := by
  refine ⟨?_, sr_smooth (sr_rep_sub κ ℓ D hs hd) (sr_rep_ne _ _), ?_, ?_⟩
  · intro z
    unfold repairPhi SilverRateLB.oneSidedHuber
    split_ifs with h1 h2
    · simp
    · positivity
    · push Not at h1 h2
      have := mul_pos hd (sub_pos.2 h2)
      nlinarith [sq_nonneg (deltaH κ hs ℓ D)]
  · intro z
    rw [sr_rep_grad κ ℓ D hs hd]
    have := sr_clamp_nonneg (2 * deltaH κ hs ℓ D) (z 0 - z 1 - ℓ)
    simp only [srRP, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  · intro X Y hX hY
    unfold repairPhi SilverRateLB.oneSidedHuber
    rw [if_pos (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith)]
    simp

theorem lemma_3_2 (κ ℓ D : ℝ) (hs : List ℝ) (hκ : 1 < κ) (hℓ : 0 ≤ ℓ) (hD : 0 < D)
    (hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ) (hη : 0 < etaGap κ hs ℓ D) :
    IsLocalComponent (repairPhi κ hs ℓ D) ℓ ∧
      ∀ b : ℝ, 0 < b → ∀ f : ℕ → ℝ, (∀ j, 0 ≤ f j) →
        IsTransfer κ (repairPhi κ hs ℓ D) hs b ℓ D (repairEll κ hs ℓ D) f ∧
        outExcess κ (repairPhi κ hs ℓ D) hs b ℓ D (repairEll κ hs ℓ D) f / D =
          (1 - 1 / κ) * b * chiGap κ hs * etaGap κ hs ℓ D /
            (2 * (2 + (κ - 1) * (1 - chiGap κ hs))) ∧
        repairEll κ hs ℓ D / outExcess κ (repairPhi κ hs ℓ D) hs b ℓ D (repairEll κ hs ℓ D) f =
          κ * (1 - chiGap κ hs) / (b * chiGap κ hs) := by
  have hκ0 : 0 < κ := by linarith
  obtain ⟨d1, d2, d3⟩ := sr_delta κ ℓ D hs hκ hD hh hη
  obtain ⟨a1, a2, _⟩ := sr_chi_bounds κ hκ0 hs hh
  refine ⟨sr_rep_comp κ ℓ D hs d1, fun b hb f hf => ?_⟩
  have hΦ : ∀ z : EuclideanSpace ℝ (Fin 2), 2 * deltaH κ hs ℓ D + ℓ ≤ z 0 - z 1 → 0 ≤ z 1 →
      z 1 ≤ repairEll κ hs ℓ D →
      gradient (repairPhi κ hs ℓ D) z = !₂[deltaH κ hs ℓ D, -deltaH κ hs ℓ D] :=
    fun z hz _ _ => sr_rep_reg κ ℓ D hs d1 z hz
  have ho := sr_out κ ℓ D hs hκ hℓ hD hh hη _ hΦ b (repairEll κ hs ℓ D) f hf
  have hk : 0 < 1 - 1 / κ := by
    have := (div_lt_one hκ0).2 hκ; linarith
  have h2 : 0 < 2 + (κ - 1) * (1 - chiGap κ hs) := by
    have := mul_nonneg (show 0 ≤ κ - 1 by linarith) (show 0 ≤ 1 - chiGap κ hs by linarith)
    linarith
  have hk1 : κ - 1 ≠ 0 := by linarith
  refine ⟨⟨fun j hj => ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨r1, r2, r3⟩ := sr_traj_reg κ ℓ D hs hκ hℓ hD hh hη _ hΦ b f hf j hj
    exact ⟨by linarith, r2, r3⟩
  · rw [ho]
    have : 0 < (1 - 1 / κ) * b / 2 * chiGap κ hs * deltaH κ hs ℓ D := by positivity
    linarith
  · rw [ho]
    unfold deltaH
    field_simp
    ring
  · rw [ho]
    unfold repairEll
    have := d1.ne'
    have e : (κ - 1) * (1 - chiGap κ hs) * deltaH κ hs ℓ D / 2 + (1 - 1 / κ) * b / 2 * chiGap κ hs *
        deltaH κ hs ℓ D - (κ - 1) * (1 - chiGap κ hs) * deltaH κ hs ℓ D / 2 =
        (κ - 1) * b * chiGap κ hs * deltaH κ hs ℓ D / (2 * κ) := by
      field_simp; ring
    rw [e]
    field_simp

end P_lemma_3_2

namespace P_lemma_3_3
open scoped InnerProductSpace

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

lemma sr_delta (κ ℓ D : ℝ) (hs : List ℝ) (hκ : 1 < κ) (hD : 0 < D)
    (hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ) (hη : 0 < etaGap κ hs ℓ D) :
    0 < deltaH κ hs ℓ D ∧
    D * etaGap κ hs ℓ D = deltaH κ hs ℓ D * (2 + (κ - 1) * (1 - chiGap κ hs)) ∧
    D * etaGap κ hs ℓ D = chiGap κ hs * (ℓ + D) - ℓ := by
  obtain ⟨a1, a2, _⟩ := sr_chi_bounds κ (by linarith) hs hh
  have h1 : 0 < 2 + (κ - 1) * (1 - chiGap κ hs) := by
    have := mul_nonneg (show 0 ≤ κ - 1 by linarith) (show 0 ≤ 1 - chiGap κ hs by linarith)
    linarith
  refine ⟨div_pos (mul_pos hD hη) h1, ?_, ?_⟩
  · unfold deltaH; field_simp
  · unfold etaGap; field_simp; ring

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

lemma sr_region (κ ℓ D : ℝ) (hs : List ℝ) (hκ : 1 < κ) (hℓ : 0 ≤ ℓ) (hD : 0 < D)
    (hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ) (hη : 0 < etaGap κ hs ℓ D) (j : ℕ)
    (z : EuclideanSpace ℝ (Fin 2))
    (h1 : z 1 = (κ - 1) / 2 * deltaH κ hs ℓ D * (1 - chiGap κ (hs.take j)))
    (h0 : chiGap κ (hs.take j) * (ℓ + D) -
      (κ - 1) / 2 * deltaH κ hs ℓ D * (1 - chiGap κ (hs.take j)) ≤ z 0) :
    2 * deltaH κ hs ℓ D + ℓ ≤ z 0 - z 1 ∧ 0 ≤ z 1 ∧ z 1 ≤ repairEll κ hs ℓ D := by
  obtain ⟨d1, d2, d3⟩ := sr_delta κ ℓ D hs hκ hD hh hη
  obtain ⟨c1, c2⟩ := sr_chi_take κ (by linarith) hs hh j
  set δ := deltaH κ hs ℓ D with hδ
  set χ := chiGap κ hs
  set χj := chiGap κ (hs.take j)
  have k1 : 0 ≤ (κ - 1) * δ := mul_nonneg (by linarith) d1.le
  have k2 := mul_le_mul_of_nonneg_left c1 k1
  have k3 := mul_le_mul_of_nonneg_left c1 (show 0 ≤ ℓ + D by linarith)
  have k4 := mul_nonneg k1 (show 0 ≤ 1 - χj by linarith)
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  unfold repairEll
  rw [← hδ]
  nlinarith

lemma sr_traj (κ ℓ D : ℝ) (hs : List ℝ) (hκ : 1 < κ) (hℓ : 0 ≤ ℓ) (hD : 0 < D)
    (hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ) (hη : 0 < etaGap κ hs ℓ D)
    (Φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hΦ : ∀ z : EuclideanSpace ℝ (Fin 2), 2 * deltaH κ hs ℓ D + ℓ ≤ z 0 - z 1 → 0 ≤ z 1 →
      z 1 ≤ repairEll κ hs ℓ D → gradient Φ z = !₂[deltaH κ hs ℓ D, -deltaH κ hs ℓ D])
    (b : ℝ) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) (j : ℕ) (hj : j ≤ hs.length) :
    localIter κ Φ (hs ++ [b]) f !₂[ℓ + D, 0] j 1 =
        (κ - 1) / 2 * deltaH κ hs ℓ D * (1 - chiGap κ (hs.take j)) ∧
      chiGap κ (hs.take j) * (ℓ + D) -
        (κ - 1) / 2 * deltaH κ hs ℓ D * (1 - chiGap κ (hs.take j)) ≤
        localIter κ Φ (hs ++ [b]) f !₂[ℓ + D, 0] j 0 := by
  have hκ0 : 0 < κ := by linarith
  induction j with
  | zero => simp [localIter, sr_chi_nil]
  | succ j ih =>
    obtain ⟨i1, i0⟩ := ih (by omega)
    obtain ⟨r1, r2, r3⟩ := sr_region κ ℓ D hs hκ hℓ hD hh hη j _ i1 i0
    have hg := hΦ _ r1 r2 r3
    have hjl : j < hs.length := by omega
    have hmem : hs.getD j 0 ∈ hs := by
      rw [List.getD_eq_getElem _ _ hjl]; exact List.getElem_mem _
    obtain ⟨m1, m2⟩ := hh _ hmem
    rw [sr_chi_take_succ κ hs j hjl]
    simp only [localIter]
    rw [sr_step0, sr_step1, hg, sr_getD_lt _ _ _ hjl]
    set z := localIter κ Φ (hs ++ [b]) f !₂[ℓ + D, 0] j
    set δ := deltaH κ hs ℓ D
    set χj := chiGap κ (hs.take j)
    set h := hs.getD j 0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rw [i1]; field_simp; ring
    · have e1 : 0 ≤ 1 - h / κ := by
        have := (div_lt_one hκ0).2 m2; linarith
      have e2 := mul_le_mul_of_nonneg_left i0 e1
      have e3 := mul_nonneg m1 (hf (j + 1))
      have e4 : χj * (1 - h / κ) * (ℓ + D) - (κ - 1) / 2 * δ * (1 - χj * (1 - h / κ)) =
          (1 - h / κ) * (χj * (ℓ + D) - (κ - 1) / 2 * δ * (1 - χj)) - (1 - 1 / κ) * h / 2 * δ := by
        field_simp; ring
      rw [e4]; linarith

lemma sr_traj_reg (κ ℓ D : ℝ) (hs : List ℝ) (hκ : 1 < κ) (hℓ : 0 ≤ ℓ) (hD : 0 < D)
    (hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ) (hη : 0 < etaGap κ hs ℓ D)
    (Φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hΦ : ∀ z : EuclideanSpace ℝ (Fin 2), 2 * deltaH κ hs ℓ D + ℓ ≤ z 0 - z 1 → 0 ≤ z 1 →
      z 1 ≤ repairEll κ hs ℓ D → gradient Φ z = !₂[deltaH κ hs ℓ D, -deltaH κ hs ℓ D])
    (b : ℝ) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) (j : ℕ) (hj : j ≤ hs.length) :
    2 * deltaH κ hs ℓ D + ℓ ≤ localIter κ Φ (hs ++ [b]) f !₂[ℓ + D, 0] j 0 -
        localIter κ Φ (hs ++ [b]) f !₂[ℓ + D, 0] j 1 ∧
      0 ≤ localIter κ Φ (hs ++ [b]) f !₂[ℓ + D, 0] j 1 ∧
      localIter κ Φ (hs ++ [b]) f !₂[ℓ + D, 0] j 1 ≤ repairEll κ hs ℓ D := by
  obtain ⟨h1, h0⟩ := sr_traj κ ℓ D hs hκ hℓ hD hh hη Φ hΦ b f hf j hj
  exact sr_region κ ℓ D hs hκ hℓ hD hh hη j _ h1 h0

lemma sr_out (κ ℓ D : ℝ) (hs : List ℝ) (hκ : 1 < κ) (hℓ : 0 ≤ ℓ) (hD : 0 < D)
    (hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ) (hη : 0 < etaGap κ hs ℓ D)
    (Φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hΦ : ∀ z : EuclideanSpace ℝ (Fin 2), 2 * deltaH κ hs ℓ D + ℓ ≤ z 0 - z 1 → 0 ≤ z 1 →
      z 1 ≤ repairEll κ hs ℓ D → gradient Φ z = !₂[deltaH κ hs ℓ D, -deltaH κ hs ℓ D])
    (b ℓ' : ℝ) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    outExcess κ Φ hs b ℓ D ℓ' f = repairEll κ hs ℓ D +
      (1 - 1 / κ) * b / 2 * chiGap κ hs * deltaH κ hs ℓ D - ℓ' := by
  have hκ0 : 0 < κ := by linarith
  obtain ⟨h1, h0⟩ := sr_traj κ ℓ D hs hκ hℓ hD hh hη Φ hΦ b f hf hs.length le_rfl
  obtain ⟨r1, r2, r3⟩ := sr_traj_reg κ ℓ D hs hκ hℓ hD hh hη Φ hΦ b f hf hs.length le_rfl
  have hg := hΦ _ r1 r2 r3
  unfold outExcess
  simp only [localIter]
  rw [sr_step1, hg, h1, List.take_length, sr_getD_last]
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
  unfold repairEll
  field_simp
  ring

lemma sr_same (κ ℓ D : ℝ) (hs : List ℝ) (hκ : 1 < κ) (hℓ : 0 ≤ ℓ) (hD : 0 < D)
    (hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ) (hη : 0 < etaGap κ hs ℓ D)
    (Φ Ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hΦ : ∀ z : EuclideanSpace ℝ (Fin 2), 2 * deltaH κ hs ℓ D + ℓ ≤ z 0 - z 1 → 0 ≤ z 1 →
      z 1 ≤ repairEll κ hs ℓ D → gradient Φ z = !₂[deltaH κ hs ℓ D, -deltaH κ hs ℓ D])
    (hΨ : ∀ z : EuclideanSpace ℝ (Fin 2), 2 * deltaH κ hs ℓ D + ℓ ≤ z 0 - z 1 → 0 ≤ z 1 →
      z 1 ≤ repairEll κ hs ℓ D → gradient Ψ z = !₂[deltaH κ hs ℓ D, -deltaH κ hs ℓ D])
    (b : ℝ) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) (j : ℕ) (hj : j ≤ hs.length + 1) :
    localIter κ Φ (hs ++ [b]) f !₂[ℓ + D, 0] j = localIter κ Ψ (hs ++ [b]) f !₂[ℓ + D, 0] j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have ih := ih (by omega)
    obtain ⟨r1, r2, r3⟩ := sr_traj_reg κ ℓ D hs hκ hℓ hD hh hη Φ hΦ b f hf j (by omega)
    have g1 := hΦ _ r1 r2 r3
    have g2 := hΨ _ r1 r2 r3
    simp only [localIter]
    rw [← ih]
    unfold localStep
    rw [g1, g2]

lemma sr_nsq (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sr_inner]; ring

/-- the clamp to `[0, d]` -/
noncomputable def srClamp (d u : ℝ) : ℝ := max 0 (min d u)

lemma sr_hub (d u v : ℝ) (hd : 0 < d) : SilverRateLB.oneSidedHuber d u + srClamp d u * (v - u) ≤
    SilverRateLB.oneSidedHuber d v := by
  unfold SilverRateLB.oneSidedHuber srClamp
  rcases le_total u 0 with hu | hu
  · have e : max 0 (min d u) = 0 := max_eq_left ((min_le_right _ _).trans hu)
    rw [e, if_pos hu]
    split_ifs with h1 h2
    · simp
    · nlinarith [sq_nonneg v]
    · nlinarith
  · rcases le_total u d with hu2 | hu2
    · have e : max 0 (min d u) = u := by rw [min_eq_right hu2, max_eq_right hu]
      rw [e]
      have e2 : (if u ≤ 0 then 0 else if u ≤ d then u ^ 2 / 2 else d * u - d ^ 2 / 2) = u ^ 2 / 2 := by
        split_ifs with h1
        · have : u = 0 := le_antisymm h1 hu
          rw [this]; simp
        · rfl
      rw [e2]
      split_ifs with h1 h2
      · nlinarith [sq_nonneg u, mul_nonneg hu (neg_nonneg.2 h1)]
      · nlinarith [sq_nonneg (u - v)]
      · push Not at h1 h2
        nlinarith [mul_nonneg (sub_nonneg.2 hu2) (sub_nonneg.2 h2.le), sq_nonneg (d - u)]
    · have e : max 0 (min d u) = d := by rw [min_eq_left hu2, max_eq_right hd.le]
      rw [e]
      have e2 : (if u ≤ 0 then 0 else if u ≤ d then u ^ 2 / 2 else d * u - d ^ 2 / 2) =
          d * u - d ^ 2 / 2 := by
        split_ifs with h1 h3
        · linarith
        · have : u = d := le_antisymm h3 hu2
          rw [this]; ring
        · rfl
      rw [e2]
      split_ifs with h1 h2
      · nlinarith [mul_nonneg hd.le (neg_nonneg.2 h1), sq_nonneg d]
      · nlinarith [sq_nonneg (d - v)]
      · linarith

lemma sr_clamp_lip (d u v : ℝ) : |srClamp d u - srClamp d v| ≤ |u - v| := by
  unfold srClamp
  rw [abs_le]
  have h1 := le_abs_self (u - v)
  have h2 := neg_abs_le (u - v)
  have h3 := abs_nonneg (u - v)
  constructor
  · rw [neg_le_sub_iff_le_add]
    refine max_le (add_nonneg (le_max_left _ _) h3) ?_
    rcases le_total d u with h | h
    · rw [min_eq_left h]
      have := min_le_left d v
      have := le_max_right 0 d
      linarith
    · rw [min_eq_right h]
      have := min_le_right d v
      have := le_max_right 0 u
      linarith
  · rw [sub_le_iff_le_add]
    refine max_le (add_nonneg h3 (le_max_left _ _)) ?_
    rcases le_total d v with h | h
    · rw [min_eq_left h]
      have := min_le_left d u
      have := le_max_right 0 d
      linarith
    · rw [min_eq_right h]
      have := min_le_right d u
      have := le_max_right 0 v
      linarith

lemma sr_clamp_nonneg (d u : ℝ) : 0 ≤ srClamp d u := le_max_left _ _

noncomputable def srRP (d ℓ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[srClamp (2 * d) (z 0 - z 1 - ℓ) / 2, -(srClamp (2 * d) (z 0 - z 1 - ℓ) / 2)]

lemma sr_rep_sub (κ ℓ D : ℝ) (hs : List ℝ) (hd : 0 < deltaH κ hs ℓ D)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    repairPhi κ hs ℓ D x + ⟪srRP (deltaH κ hs ℓ D) ℓ x, y - x⟫_ℝ ≤ repairPhi κ hs ℓ D y := by
  have := sr_hub (2 * deltaH κ hs ℓ D) (x 0 - x 1 - ℓ) (y 0 - y 1 - ℓ) (by linarith)
  unfold repairPhi
  rw [sr_inner]
  simp only [srRP, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

lemma sr_rep_ne (d ℓ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖srRP d ℓ x - srRP d ℓ y‖ ≤ ‖x - y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [sr_nsq, sr_nsq]
  have h := sr_clamp_lip (2 * d) (x 0 - x 1 - ℓ) (y 0 - y 1 - ℓ)
  have h2 := sq_le_sq.2 h
  simp only [srRP, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_nonneg (x 0 - y 0 + (x 1 - y 1))]

lemma sr_rep_grad (κ ℓ D : ℝ) (hs : List ℝ) (hd : 0 < deltaH κ hs ℓ D)
    (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (repairPhi κ hs ℓ D) x = srRP (deltaH κ hs ℓ D) ℓ x :=
  (sr_grad (sr_rep_sub κ ℓ D hs hd) (sr_rep_ne _ _) x).gradient

lemma sr_rep_reg (κ ℓ D : ℝ) (hs : List ℝ) (hd : 0 < deltaH κ hs ℓ D)
    (z : EuclideanSpace ℝ (Fin 2)) (hz : 2 * deltaH κ hs ℓ D + ℓ ≤ z 0 - z 1) :
    gradient (repairPhi κ hs ℓ D) z = !₂[deltaH κ hs ℓ D, -deltaH κ hs ℓ D] := by
  rw [sr_rep_grad κ ℓ D hs hd]
  have : srClamp (2 * deltaH κ hs ℓ D) (z 0 - z 1 - ℓ) = 2 * deltaH κ hs ℓ D := by
    unfold srClamp
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  unfold srRP
  rw [this, mul_div_cancel_left₀ _ (two_ne_zero)]

lemma sr_rep_comp (κ ℓ D : ℝ) (hs : List ℝ) (hd : 0 < deltaH κ hs ℓ D) :
    IsLocalComponent (repairPhi κ hs ℓ D) ℓ := by
  refine ⟨?_, sr_smooth (sr_rep_sub κ ℓ D hs hd) (sr_rep_ne _ _), ?_, ?_⟩
  · intro z
    unfold repairPhi SilverRateLB.oneSidedHuber
    split_ifs with h1 h2
    · simp
    · positivity
    · push Not at h1 h2
      have := mul_pos hd (sub_pos.2 h2)
      nlinarith [sq_nonneg (deltaH κ hs ℓ D)]
  · intro z
    rw [sr_rep_grad κ ℓ D hs hd]
    have := sr_clamp_nonneg (2 * deltaH κ hs ℓ D) (z 0 - z 1 - ℓ)
    simp only [srRP, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  · intro X Y hX hY
    unfold repairPhi SilverRateLB.oneSidedHuber
    rw [if_pos (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith)]
    simp

lemma sr_tri_sub (d : ℝ) (hd : 0 < d) {g : EuclideanSpace ℝ (Fin 2)}
    (hg : g ∈ convexHull ℝ ({0, !₂[d, -d], !₂[d, 0]} : Set (EuclideanSpace ℝ (Fin 2)))) :
    0 ≤ g 0 ∧ g 0 ≤ d ∧ -g 1 ≤ g 0 ∧ g 1 ≤ 0 := by
  have h1 : convexHull ℝ ({0, !₂[d, -d], !₂[d, 0]} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      {g | 0 ≤ g 0 ∧ g 0 ≤ d ∧ -g 1 ≤ g 0 ∧ g 1 ≤ 0} := by
    apply convexHull_min
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · simp [hd.le]
      · simp [hd.le]
      · simp [hd.le]
    · intro x hx y hy a b ha hb hab
      obtain ⟨x1, x2, x3, x4⟩ := hx
      obtain ⟨y1, y2, y3, y4⟩ := hy
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hb' : b = 1 - a := by linarith
      refine ⟨by positivity, ?_, ?_, ?_⟩
      · have := mul_le_mul_of_nonneg_left x2 ha
        have := mul_le_mul_of_nonneg_left y2 hb
        have : a * d + b * d = d := by rw [← add_mul, hab, one_mul]
        linarith
      · nlinarith [mul_le_mul_of_nonneg_left x3 ha, mul_le_mul_of_nonneg_left y3 hb]
      · nlinarith [mul_nonneg ha (neg_nonneg.2 x4), mul_nonneg hb (neg_nonneg.2 y4)]
  exact h1 hg

lemma sr_tri_flat (d : ℝ) (hd : 0 < d) {g : EuclideanSpace ℝ (Fin 2)}
    (hg : g ∈ convexHull ℝ ({0, !₂[d, -d], !₂[d, 0]} : Set (EuclideanSpace ℝ (Fin 2)))) :
    !₂[g 0, 0] ∈ convexHull ℝ ({0, !₂[d, -d], !₂[d, 0]} : Set (EuclideanSpace ℝ (Fin 2))) := by
  obtain ⟨h1, h2, _, _⟩ := sr_tri_sub d hd hg
  have a0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      convexHull ℝ ({0, !₂[d, -d], !₂[d, 0]} : Set (EuclideanSpace ℝ (Fin 2))) :=
    subset_convexHull ℝ _ (by simp)
  have a1 : !₂[d, 0] ∈
      convexHull ℝ ({0, !₂[d, -d], !₂[d, 0]} : Set (EuclideanSpace ℝ (Fin 2))) :=
    subset_convexHull ℝ _ (by simp)
  have := convex_convexHull ℝ ({0, !₂[d, -d], !₂[d, 0]} : Set (EuclideanSpace ℝ (Fin 2))) a0 a1
    (show 0 ≤ 1 - g 0 / d by have := (div_le_one hd).2 h2; linarith)
    (show 0 ≤ g 0 / d by positivity) (by ring)
  convert this using 1
  ext i
  fin_cases i <;> simp [hd.ne']

lemma sr_br_eq (κ ℓ D : ℝ) (hs : List ℝ) : bridgePhi κ hs ℓ D =
    fun z => envSupp (bridgeK κ hs ℓ D)
      (z - !₂[ℓ + bridgeEll κ hs ℓ D, bridgeEll κ hs ℓ D]) := by
  funext z
  unfold bridgePhi
  congr 1
  ext i
  fin_cases i
  · simp; ring
  · simp

/-- everything on the bridge -/
lemma sr_br (κ ℓ D : ℝ) (hs : List ℝ) (hκ : 1 < κ) (hD : 0 < D)
    (hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ) (hη : 0 < etaGap κ hs ℓ D) :
    IsLocalComponent (bridgePhi κ hs ℓ D) ℓ ∧
    IsFlatAbove (bridgePhi κ hs ℓ D) (bridgeEll κ hs ℓ D) ∧
    (∀ z : EuclideanSpace ℝ (Fin 2), 2 * deltaH κ hs ℓ D + ℓ ≤ z 0 - z 1 → 0 ≤ z 1 →
      z 1 ≤ repairEll κ hs ℓ D →
      gradient (bridgePhi κ hs ℓ D) z = !₂[deltaH κ hs ℓ D, -deltaH κ hs ℓ D]) := by
  obtain ⟨d1, d2, d3⟩ := sr_delta κ ℓ D hs hκ hD hh hη
  have hE : 0 < bridgeEll κ hs ℓ D := by unfold bridgeEll; positivity
  have hEe : bridgeEll κ hs ℓ D = repairEll κ hs ℓ D + deltaH κ hs ℓ D := by
    unfold bridgeEll repairEll; rw [d2]; ring
  have hK0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ bridgeK κ hs ℓ D :=
    subset_convexHull ℝ _ (by simp)
  have hKc : IsCompact (bridgeK κ hs ℓ D) := by
    unfold bridgeK
    exact (Set.toFinite _).isCompact_convexHull ℝ
  obtain ⟨P, hP⟩ := sr_proj hKc (convex_convexHull ℝ _) ⟨0, hK0⟩
  have hq : ∀ g ∈ bridgeK κ hs ℓ D, 0 ≤ g 0 ∧ g 1 ≤ 0 := fun g hg => by
    obtain ⟨a, b, c, d⟩ := sr_tri_sub _ d1 hg
    exact ⟨a, d⟩
  rw [sr_br_eq]
  refine ⟨⟨fun z => sr_env_nonneg hP hK0 _,
    sr_smooth (P := fun z => P (z - _)) (sr_env_sub hP _) (sr_env_ne hP _), ?_, ?_⟩, ?_, ?_⟩
  · intro z
    rw [sr_env_grad hP]; exact (hq _ (hP _).1).2
  · intro X Y hX hY
    refine sr_env_zero hP hK0 _ hq 1 ℓ (fun g hg => ?_) ?_ ?_ X Y hX hY
    · obtain ⟨a, b, c, d⟩ := sr_tri_sub _ d1 hg
      linarith
    · simpa using hE.le
    · simp
  · intro X Y hY
    exact sr_env_flat hP _ hq (fun g hg => sr_tri_flat _ d1 hg) X Y (by simpa using hY)
  · intro z h1 h2 h3
    rw [sr_env_grad hP]
    set x := z - !₂[ℓ + bridgeEll κ hs ℓ D, bridgeEll κ hs ℓ D] with hx
    have hw : !₂[deltaH κ hs ℓ D, -deltaH κ hs ℓ D] ∈ bridgeK κ hs ℓ D :=
      subset_convexHull ℝ _ (by simp)
    have hv : ∀ w ∈ bridgeK κ hs ℓ D, ⟪x - !₂[deltaH κ hs ℓ D, -deltaH κ hs ℓ D],
        w - !₂[deltaH κ hs ℓ D, -deltaH κ hs ℓ D]⟫_ℝ ≤ 0 := by
      intro w hw
      obtain ⟨a, b, c, d⟩ := sr_tri_sub _ d1 hw
      rw [sr_inner, hx]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      set δ := deltaH κ hs ℓ D
      set e := bridgeEll κ hs ℓ D
      have k1 : 0 ≤ (z 0 - (ℓ + e) - δ) - (z 1 - e - -δ) := by linarith
      have k2 : z 1 - e - -δ ≤ 0 := by linarith
      nlinarith [mul_nonneg k1 (sub_nonneg.2 b), mul_nonneg (neg_nonneg.2 k2) (show 0 ≤ w 0 + w 1 by linarith)]
    have := sr_nonexp (hP x).1 (hP x).2 hw hv
    rw [sub_self, norm_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

lemma sr_lt_of_sum (κ : ℝ) (hs : List ℝ) (hκ : 4 ≤ κ)
    (hh : ∀ h ∈ hs, 0 ≤ h) (hsκ : hs.sum / κ ≤ 1 / 16) : ∀ h ∈ hs, 0 ≤ h ∧ h < κ := by
  intro h hm
  refine ⟨hh h hm, ?_⟩
  have h1 : h ≤ hs.sum := List.single_le_sum hh h hm
  rw [div_le_iff₀ (by linarith)] at hsκ
  linarith

lemma sr_br_est (κ ℓ D : ℝ) (hs : List ℝ) (hκ : 4 ≤ κ) (hℓ : 0 ≤ ℓ) (hD : 0 < D)
    (hh : ∀ h ∈ hs, 0 ≤ h) (hsκ : hs.sum / κ ≤ 1 / 16) (hη : 0 < etaGap κ hs ℓ D)
    (b : ℝ) (hb : 4 < b) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) :
        IsTransfer κ (bridgePhi κ hs ℓ D) hs b ℓ D (bridgeEll κ hs ℓ D) f ∧
        1 / 4 * etaGap κ hs ℓ D * ((b - 4) / (hs.sum + 2)) ≤
          outExcess κ (bridgePhi κ hs ℓ D) hs b ℓ D (bridgeEll κ hs ℓ D) f / D ∧
        bridgeEll κ hs ℓ D / outExcess κ (bridgePhi κ hs ℓ D) hs b ℓ D (bridgeEll κ hs ℓ D) f ≤
          2 * (hs.sum + 2) / (b - 4) := by
  have hh' := sr_lt_of_sum κ hs hκ hh hsκ
  have hκ1 : 1 < κ := by linarith
  have hκ0 : 0 < κ := by linarith
  have hs0 : 0 ≤ hs.sum := List.sum_nonneg hh
  obtain ⟨d1, d2, d3⟩ := sr_delta κ ℓ D hs hκ1 hD hh' hη
  obtain ⟨a1, a2, a3⟩ := sr_chi_bounds κ hκ0 hs hh'
  obtain ⟨_, _, hΦ⟩ := sr_br κ ℓ D hs hκ1 hD hh' hη
  have hEe : bridgeEll κ hs ℓ D = repairEll κ hs ℓ D + deltaH κ hs ℓ D := by
    unfold bridgeEll repairEll; rw [d2]; ring
  have ho := sr_out κ ℓ D hs hκ1 hℓ hD hh' hη _ hΦ b (bridgeEll κ hs ℓ D) f hf
  have hEp : 0 < bridgeEll κ hs ℓ D := by unfold bridgeEll; positivity
  have hE2 : D * etaGap κ hs ℓ D = 2 * bridgeEll κ hs ℓ D := by unfold bridgeEll; ring
  set O := outExcess κ (bridgePhi κ hs ℓ D) hs b ℓ D (bridgeEll κ hs ℓ D) f
  set δ := deltaH κ hs ℓ D
  set χ := chiGap κ hs
  set s := hs.sum
  have k1 : (κ - 1) * (1 - χ) ≤ s := by
    have : (κ - 1) * (1 - χ) ≤ κ * (s / κ) := by nlinarith
    rwa [mul_div_cancel₀ _ hκ0.ne'] at this
  have k2 : 3 / 4 ≤ 1 - 1 / κ := by
    have : 1 / κ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hκ
    linarith
  have k3 : 15 / 16 ≤ χ := by linarith
  have k4 : 1 / 2 ≤ (1 - 1 / κ) * χ := by nlinarith
  have hO : δ * ((b - 4) / 4) ≤ O := by
    rw [ho, hEe]
    have : (1 - 1 / κ) * b / 2 * χ * δ = ((1 - 1 / κ) * χ) * (b * δ / 2) := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_right k4 (show 0 ≤ b * δ / 2 by positivity)
    nlinarith
  have hE3 : 2 * bridgeEll κ hs ℓ D ≤ δ * (s + 2) := by
    rw [← hE2, d2]; nlinarith
  have hOp : 0 < O := lt_of_lt_of_le (mul_pos d1 (by linarith)) hO
  have hmain : 2 * bridgeEll κ hs ℓ D * (b - 4) ≤ 4 * O * (s + 2) := by
    have := mul_le_mul_of_nonneg_right hE3 (show 0 ≤ b - 4 by linarith)
    have := mul_le_mul_of_nonneg_right hO (show 0 ≤ s + 2 by linarith)
    nlinarith
  refine ⟨⟨fun j hj => ?_, hOp⟩, ?_, ?_⟩
  · obtain ⟨r1, r2, r3⟩ := sr_traj_reg κ ℓ D hs hκ1 hℓ hD hh' hη _ hΦ b f hf j hj
    exact ⟨by linarith, r2, by linarith⟩
  · rw [le_div_iff₀ hD]
    have : 1 / 4 * etaGap κ hs ℓ D * ((b - 4) / (s + 2)) * D =
        2 * bridgeEll κ hs ℓ D * (b - 4) / (4 * (s + 2)) := by
      rw [← hE2]; field_simp
    rw [this, div_le_iff₀ (by positivity)]
    linarith
  · rw [div_le_div_iff₀ hOp (by linarith)]
    linarith

theorem lemma_3_3 (κ ℓ D : ℝ) (hs : List ℝ) (hκ : 4 ≤ κ) (hℓ : 0 ≤ ℓ) (hD : 0 < D)
    (hh : ∀ h ∈ hs, 0 ≤ h) (hsκ : hs.sum / κ ≤ 1 / 16) (hη : 0 < etaGap κ hs ℓ D) :
    IsLocalComponent (bridgePhi κ hs ℓ D) ℓ ∧ IsFlatAbove (bridgePhi κ hs ℓ D) (bridgeEll κ hs ℓ D) ∧
      (∀ b : ℝ, 4 < b → ∀ f : ℕ → ℝ, (∀ j, 0 ≤ f j) →
        IsTransfer κ (bridgePhi κ hs ℓ D) hs b ℓ D (bridgeEll κ hs ℓ D) f ∧
        1 / 4 * etaGap κ hs ℓ D * ((b - 4) / (hs.sum + 2)) ≤
          outExcess κ (bridgePhi κ hs ℓ D) hs b ℓ D (bridgeEll κ hs ℓ D) f / D ∧
        bridgeEll κ hs ℓ D / outExcess κ (bridgePhi κ hs ℓ D) hs b ℓ D (bridgeEll κ hs ℓ D) f ≤
          2 * (hs.sum + 2) / (b - 4)) ∧
      ∀ b : ℝ, ∀ f : ℕ → ℝ, (∀ j, 0 ≤ f j) → ∀ j ≤ hs.length + 1,
        localIter κ (bridgePhi κ hs ℓ D) (hs ++ [b]) f !₂[ℓ + D, 0] j =
          localIter κ (repairPhi κ hs ℓ D) (hs ++ [b]) f !₂[ℓ + D, 0] j := by
  have hh' := sr_lt_of_sum κ hs hκ hh hsκ
  have hκ1 : 1 < κ := by linarith
  obtain ⟨c1, c2, c3⟩ := sr_br κ ℓ D hs hκ1 hD hh' hη
  obtain ⟨d1, _, _⟩ := sr_delta κ ℓ D hs hκ1 hD hh' hη
  refine ⟨c1, c2, fun b hb f hf => sr_br_est κ ℓ D hs hκ hℓ hD hh hsκ hη b hb f hf,
    fun b f hf j hj => ?_⟩
  exact sr_same κ ℓ D hs hκ1 hℓ hD hh' hη _ _ c3
    (fun z hz _ _ => sr_rep_reg κ ℓ D hs d1 z hz) b f hf j hj

end P_lemma_3_3

open P_lemma_3_1 (lemma_3_1)
open P_lemma_3_2 (lemma_3_2)
open P_lemma_3_3 (lemma_3_3)
open SilverRateSC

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

/-! ### Enumeration of the checkpoint set -/

/-- the `(n+1)`-st checkpoint -/
def tsn (T : Finset ℕ) (n : ℕ) : ℕ := (T.sort (· ≤ ·)).getD n 0

lemma tsn_mem (T : Finset ℕ) (n : ℕ) (hn : n < T.card) : tsn T n ∈ T := by
  have h : n < (T.sort (· ≤ ·)).length := by rwa [Finset.length_sort]
  unfold tsn
  rw [List.getD_eq_getElem _ _ h]
  exact (Finset.mem_sort (· ≤ ·)).1 (List.getElem_mem h)

lemma tsn_lt (T : Finset ℕ) (m n : ℕ) (hmn : m < n) (hn : n < T.card) : tsn T m < tsn T n := by
  have h : n < (T.sort (· ≤ ·)).length := by rwa [Finset.length_sort]
  unfold tsn
  rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ (hmn.trans h)]
  exact (Finset.sortedLT_sort T).getElem_lt_getElem_of_lt hmn

lemma tsn_ex (T : Finset ℕ) (t : ℕ) (ht : t ∈ T) : ∃ n < T.card, tsn T n = t := by
  have h := (Finset.mem_sort (α := ℕ) (· ≤ ·)).2 ht
  obtain ⟨n, hn, he⟩ := List.getElem_of_mem h
  refine ⟨n, by rwa [Finset.length_sort] at hn, ?_⟩
  unfold tsn
  rw [List.getD_eq_getElem _ _ hn, he]

lemma tsn_le (T : Finset ℕ) (m n : ℕ) (hm : m < T.card) (h : tsn T m < tsn T n) (hn : n < T.card) :
    m < n := by
  by_contra hcon
  push Not at hcon
  rcases hcon.eq_or_lt with h1 | h1
  · subst h1; omega
  · have := tsn_lt T n m h1 hm; omega

lemma tsn_image (T : Finset ℕ) : (Finset.range T.card).image (tsn T) = T := by
  ext t
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨n, hn, rfl⟩; exact tsn_mem T n hn
  · intro ht; exact tsn_ex T t ht

lemma tsn_inj (T : Finset ℕ) : Set.InjOn (tsn T) (Finset.range T.card) := by
  intro m hm n hn h
  have hm' := Finset.mem_range.1 hm
  have hn' := Finset.mem_range.1 hn
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h1 | h1
  · have := tsn_lt T m n h1 hn'; omega
  · have := tsn_lt T n m h1 hm'; omega

lemma tsn_sum (T : Finset ℕ) (F : ℕ → ℝ) :
    ∑ n ∈ Finset.range T.card, F (tsn T n) = ∑ t ∈ T, F t := by
  conv_rhs => rw [← tsn_image T]
  rw [Finset.sum_image (tsn_inj T)]

lemma tsn_prod (T : Finset ℕ) (F : ℕ → ℝ) :
    ∏ n ∈ Finset.range T.card, F (tsn T n) = ∏ t ∈ T, F t := by
  conv_rhs => rw [← tsn_image T]
  rw [Finset.prod_image (tsn_inj T)]

lemma ts_range_sum (h : ℕ → ℝ) (s n : ℕ) :
    ((List.range' s n).map h).sum = ∑ j ∈ Finset.Ico s (s + n), h j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range'_1_concat, List.map_append, List.sum_append, ih, ← add_assoc,
      Finset.sum_Ico_succ_top (by omega)]
    simp

lemma ts_ckpt (T : Finset ℕ) (n : ℕ) : ckpt (T.sort (· ≤ ·)) (n + 1) = tsn T n := by
  simp [ckpt, tsn]

/-- the `(n+1)`-st gap, the first one preceded by the incoming tail -/
noncomputable def tsg (wl : List ℝ) (h : ℕ → ℝ) (T : Finset ℕ) (n : ℕ) : List ℝ :=
  (if n = 0 then wl else []) ++ gapList h (T.sort (· ≤ ·)) (n + 1)

lemma tsg_sum (wl : List ℝ) (r : ℕ) (h : ℕ → ℝ) (T : Finset ℕ) (hT : T ⊆ Finset.Icc 1 r) (n : ℕ)
    (hn : n < T.card) : (tsg wl h T n).sum = gapSum wl.sum h T (tsn T n) := by
  have h1 : 1 ≤ tsn T n := (Finset.mem_Icc.1 (hT (tsn_mem T n hn))).1
  unfold tsg gapSum gapList
  rw [List.sum_append, ts_range_sum, ts_ckpt, Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    have hno : ∀ t' ∈ T, ¬ t' < tsn T 0 := by
      intro t' ht' hlt
      obtain ⟨m, hm, rfl⟩ := tsn_ex T t' ht'
      exact absurd (tsn_le T m 0 hm hlt hn) (Nat.not_lt_zero m)
    rw [if_pos rfl, if_neg (by push Not; intro t' ht'; exact not_lt.1 (hno t' ht'))]
    congr 1
    have e0 : ckpt (T.sort (· ≤ ·)) 0 = 0 := by simp [ckpt]
    rw [e0]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨h2, h3⟩
      exact ⟨⟨by omega, by omega⟩, fun t' ht' hlt => absurd hlt (hno t' ht')⟩
    · rintro ⟨⟨h2, h3⟩, _⟩
      exact ⟨by omega, by omega⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hmem := tsn_mem T m (by omega)
    have hlt := tsn_lt T m (m + 1) (by omega) hn
    rw [if_neg (by omega), if_pos ⟨_, hmem, hlt⟩, List.sum_nil, zero_add, zero_add, ts_ckpt]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨h2, h3⟩
      refine ⟨⟨by omega, by omega⟩, fun t' ht' hlt' => ?_⟩
      obtain ⟨q, hq, rfl⟩ := tsn_ex T t' ht'
      have hqm := tsn_le T q (m + 1) hq hlt' hn
      rcases Nat.lt_succ_iff_lt_or_eq.1 hqm with h4 | h4
      · have := tsn_lt T q m h4 (by omega); omega
      · subst h4; omega
    · rintro ⟨⟨h2, h3⟩, h4⟩
      have := h4 _ hmem hlt
      exact ⟨by omega, by omega⟩

/-! ### The exchange inequalities -/

lemma ts_gap_nonneg (w : ℝ) (hw : 0 ≤ w) (r : ℕ) (h : ℕ → ℝ) (hh : ∀ j ∈ Finset.Icc 1 r, 0 ≤ h j)
    (T : Finset ℕ) (t : ℕ) (ht : t ≤ r) : 0 ≤ gapSum w h T t := by
  unfold gapSum
  apply add_nonneg
  · split_ifs
    · exact le_rfl
    · exact hw
  · apply Finset.sum_nonneg
    intro j hj
    have := Finset.mem_Ico.1 (Finset.mem_filter.1 hj).1
    exact hh j (Finset.mem_Icc.2 ⟨this.1, by omega⟩)

lemma ts_gap_congr (w : ℝ) (h : ℕ → ℝ) (T T' : Finset ℕ) (t : ℕ)
    (hTT : ∀ x, x < t → (x ∈ T ↔ x ∈ T')) : gapSum w h T t = gapSum w h T' t := by
  unfold gapSum
  have e1 : (∃ t' ∈ T, t' < t) ↔ (∃ t' ∈ T', t' < t) :=
    ⟨fun ⟨x, h1, h2⟩ => ⟨x, (hTT x h2).1 h1, h2⟩, fun ⟨x, h1, h2⟩ => ⟨x, (hTT x h2).2 h1, h2⟩⟩
  congr 1
  · by_cases hx : ∃ t' ∈ T, t' < t
    · rw [if_pos hx, if_pos (e1.1 hx)]
    · rw [if_neg hx, if_neg (fun h' => hx (e1.2 h'))]
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    apply Finset.filter_congr
    intro j _
    exact ⟨fun h1 x hx hxt => h1 x ((hTT x hxt).2 hx) hxt,
      fun h1 x hx hxt => h1 x ((hTT x hxt).1 hx) hxt⟩

/-- the gap sum of a later checkpoint is unchanged when `t` is removed and some selected `u`
lies strictly between -/
lemma ts_gap_erase (w : ℝ) (h : ℕ → ℝ) (T : Finset ℕ) (t u x : ℕ) (hu : u ∈ T) (htu : t < u)
    (hux : u < x) : gapSum w h (T.erase t) x = gapSum w h T x := by
  have huT : u ∈ T.erase t := Finset.mem_erase.2 ⟨by omega, hu⟩
  unfold gapSum
  rw [if_pos ⟨u, huT, hux⟩, if_pos ⟨u, hu, hux⟩]
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  apply Finset.filter_congr
  intro j _
  constructor
  · intro h1 y hy hyx
    by_cases hyt : y = t
    · have := h1 u huT hux; omega
    · exact h1 y (Finset.mem_erase.2 ⟨hyt, hy⟩) hyx
  · intro h1 y hy hyx
    exact h1 y (Finset.mem_erase.1 hy).2 hyx

lemma ts_gap_succ (w : ℝ) (r : ℕ) (h : ℕ → ℝ) (hh : ∀ j ∈ Finset.Icc 1 r, 0 ≤ h j)
    (T : Finset ℕ) (t u : ℕ) (hT : T ⊆ Finset.Icc 1 r) (ht : t ∈ T) (hu : u ∈ T) (htu : t < u)
    (hs : ∀ x ∈ T, x < u → x ≤ t) :
    gapSum w h (T.erase t) u ≤ gapSum w h T t + h t + gapSum w h T u := by
  have hur := (Finset.mem_Icc.1 (hT hu)).2
  have ht1 := (Finset.mem_Icc.1 (hT ht)).1
  have e0 : (if ∃ t' ∈ T.erase t, t' < u then 0 else w) = (if ∃ t' ∈ T, t' < t then 0 else w) := by
    by_cases hx : ∃ t' ∈ T, t' < t
    · obtain ⟨x, hx1, hx2⟩ := hx
      rw [if_pos ⟨x, Finset.mem_erase.2 ⟨by omega, hx1⟩, by omega⟩, if_pos ⟨x, hx1, hx2⟩]
    · rw [if_neg hx, if_neg]
      rintro ⟨x, hx1, hx2⟩
      obtain ⟨hx3, hx4⟩ := Finset.mem_erase.1 hx1
      have := hs x hx4 hx2
      exact hx ⟨x, hx4, by omega⟩
  unfold gapSum
  rw [e0, if_pos (⟨t, ht, htu⟩ : ∃ t' ∈ T, t' < u)]
  set S1 := (Finset.Ico 1 t).filter (fun j => ∀ t' ∈ T, t' < t → t' < j) with hS1
  set S2 := (Finset.Ico 1 u).filter (fun j => ∀ t' ∈ T, t' < u → t' < j) with hS2
  have hnn : ∀ j ∈ S1 ∪ ({t} ∪ S2), 0 ≤ h j := by
    intro j hj
    apply hh
    simp only [hS1, hS2, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico,
      Finset.mem_singleton] at hj
    rw [Finset.mem_Icc]
    omega
  have hsub : (Finset.Ico 1 u).filter (fun j => ∀ t' ∈ T.erase t, t' < u → t' < j) ⊆
      S1 ∪ ({t} ∪ S2) := by
    intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
    obtain ⟨h3, h4⟩ := Finset.mem_Ico.1 h1
    simp only [hS1, hS2, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico,
      Finset.mem_singleton]
    rcases lt_trichotomy j t with h5 | h5 | h5
    · exact Or.inl ⟨⟨h3, h5⟩, fun x hx hxt =>
        h2 x (Finset.mem_erase.2 ⟨by omega, hx⟩) (by omega)⟩
    · exact Or.inr (Or.inl h5)
    · exact Or.inr (Or.inr ⟨⟨h3, h4⟩, fun x hx hxu => by have := hs x hx hxu; omega⟩)
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => hnn j hj)
  have h2 : ∑ j ∈ S1 ∪ ({t} ∪ S2), h j = ∑ j ∈ S1, h j + (h t + ∑ j ∈ S2, h j) := by
    rw [Finset.sum_union, Finset.sum_union, Finset.sum_singleton]
    · rw [Finset.disjoint_left]
      intro j hj hj2
      rw [Finset.mem_singleton] at hj
      subst hj
      have := (Finset.mem_filter.1 hj2).2 j ht htu
      omega
    · rw [Finset.disjoint_left]
      intro j hj hj2
      have h3 := (Finset.mem_Ico.1 (Finset.mem_filter.1 hj).1).2
      rcases Finset.mem_union.1 hj2 with h4 | h4
      · rw [Finset.mem_singleton] at h4; omega
      · have := (Finset.mem_filter.1 h4).2 t ht htu; omega
  linarith

lemma ts_adm_erase {r : ℕ} {h : ℕ → ℝ} {T : Finset ℕ} (hT : IsAdmissible r h T) (t : ℕ) :
    IsAdmissible r h (T.erase t) :=
  ⟨(Finset.erase_subset _ _).trans hT.1, fun x hx => hT.2 x (Finset.mem_erase.1 hx).2⟩

/-- the last checkpoint is worth keeping -/
lemma ts_exch_last (a c w : ℝ) (ha : 0 < a) (hc : 0 < c) (hw : 0 ≤ w) (r : ℕ) (h : ℕ → ℝ)
    (hh : ∀ j ∈ Finset.Icc 1 r, 0 ≤ h j) (T : Finset ℕ) (hmax : IsMaximizing a c w r h T)
    (t : ℕ) (ht : t ∈ T) (hl : ∀ x ∈ T, x ≤ t) : c * (a + gapSum w h T t + 8) ≤ h t - 8 := by
  have hpos : ∀ x ∈ T, 0 < (h x - 8) / (c * (a + gapSum w h T x + 8)) := by
    intro x hx
    have h1 := hmax.1.2 x hx
    have h2 := ts_gap_nonneg w hw r h hh T x (Finset.mem_Icc.1 (hmax.1.1 hx)).2
    have : 0 < h x - 8 := by linarith
    positivity
  have h1 := hmax.2 _ (ts_adm_erase hmax.1 t)
  unfold score at h1
  rw [← Finset.mul_prod_erase T _ ht] at h1
  have e : ∏ x ∈ T.erase t, (h x - 8) / (c * (a + gapSum w h (T.erase t) x + 8)) =
      ∏ x ∈ T.erase t, (h x - 8) / (c * (a + gapSum w h T x + 8)) := by
    apply Finset.prod_congr rfl
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_erase.1 hx
    have := hl x hx2
    rw [ts_gap_congr w h (T.erase t) T x]
    intro y hy
    rw [Finset.mem_erase]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  rw [e] at h1
  have hP : 0 < ∏ x ∈ T.erase t, (h x - 8) / (c * (a + gapSum w h T x + 8)) :=
    Finset.prod_pos (fun x hx => hpos x (Finset.mem_erase.1 hx).2)
  have h2 : 1 ≤ (h t - 8) / (c * (a + gapSum w h T t + 8)) := by
    by_contra hcon
    push Not at hcon
    have := mul_lt_mul_of_pos_right hcon hP
    linarith
  have h3 := ts_gap_nonneg w hw r h hh T t (Finset.mem_Icc.1 (hmax.1.1 ht)).2
  rwa [one_le_div (by positivity)] at h2

/-- exchange inequality for two consecutive checkpoints `t < u` -/
lemma ts_exch (a c w : ℝ) (ha : 0 < a) (hc : 1 ≤ c) (hw : 0 ≤ w) (r : ℕ) (h : ℕ → ℝ)
    (hh : ∀ j ∈ Finset.Icc 1 r, 0 ≤ h j) (T : Finset ℕ) (hmax : IsMaximizing a c w r h T)
    (t u : ℕ) (ht : t ∈ T) (hu : u ∈ T) (htu : t < u) (hs : ∀ x ∈ T, x < u → x ≤ t) :
    (a + gapSum w h T t + 8) * (a + gapSum w h T u + 8) ≤
      (h t - 8) * ((h t - 8) + (a + gapSum w h T t + 8) + (a + gapSum w h T u + 8)) := by
  have hc0 : 0 < c := by linarith
  have hgn : ∀ S : Finset ℕ, ∀ x ∈ T, 0 ≤ gapSum w h S x := fun S x hx =>
    ts_gap_nonneg w hw r h hh S x (Finset.mem_Icc.1 (hmax.1.1 hx)).2
  have hpos : ∀ x ∈ T, 0 < (h x - 8) / (c * (a + gapSum w h T x + 8)) := by
    intro x hx
    have h1 := hmax.1.2 x hx
    have h2 := hgn T x hx
    have : 0 < h x - 8 := by linarith
    positivity
  have h1 := hmax.2 _ (ts_adm_erase hmax.1 t)
  unfold score at h1
  have huT : u ∈ T.erase t := Finset.mem_erase.2 ⟨by omega, hu⟩
  rw [← Finset.mul_prod_erase T _ ht, ← Finset.mul_prod_erase (T.erase t) _ huT,
    ← Finset.mul_prod_erase (T.erase t) _ huT] at h1
  have e : ∏ x ∈ (T.erase t).erase u, (h x - 8) / (c * (a + gapSum w h (T.erase t) x + 8)) =
      ∏ x ∈ (T.erase t).erase u, (h x - 8) / (c * (a + gapSum w h T x + 8)) := by
    apply Finset.prod_congr rfl
    intro x hx
    obtain ⟨hx1, hx3⟩ := Finset.mem_erase.1 hx
    obtain ⟨hx2, hx4⟩ := Finset.mem_erase.1 hx3
    rcases Nat.lt_or_gt_of_ne hx1 with h5 | h5
    · have := hs x hx4 h5
      rw [ts_gap_congr w h (T.erase t) T x]
      intro y hy
      rw [Finset.mem_erase]
      exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
    · rw [ts_gap_erase w h T t u x hu htu h5]
  rw [e, ← mul_assoc] at h1
  have hP : 0 < ∏ x ∈ (T.erase t).erase u, (h x - 8) / (c * (a + gapSum w h T x + 8)) :=
    Finset.prod_pos (fun x hx => hpos x (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).2)
  have h2 := le_of_mul_le_mul_right h1 hP
  have hsu := ts_gap_succ w r h hh T t u hmax.1.1 ht hu htu hs
  have g1 := hgn T t ht
  have g2 := hgn T u hu
  have g3 := hgn (T.erase t) u hu
  have b1 := hmax.1.2 t ht
  have b2 := hmax.1.2 u hu
  set A := a + gapSum w h T t + 8 with hA
  set B := a + gapSum w h T u + 8 with hB
  set C := a + gapSum w h (T.erase t) u + 8 with hC
  have hA0 : 0 < A := by positivity
  have hB0 : 0 < B := by positivity
  have hC0 : 0 < C := by positivity
  have x1 : 0 < h t - 8 := by linarith
  have x2 : 0 < h u - 8 := by linarith
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)] at h2
  have h3 : c * A * B ≤ (h t - 8) * C := by
    have h4 : ((h u - 8) * c) * (c * A * B) ≤ ((h u - 8) * c) * ((h t - 8) * C) := by linarith
    exact le_of_mul_le_mul_left h4 (by positivity)
  have h5 : A * B ≤ c * A * B := by
    have : 0 ≤ (c - 1) * (A * B) := mul_nonneg (by linarith) (by positivity)
    linarith
  have h6 : C ≤ (h t - 8) + A + B := by linarith
  exact (h5.trans h3).trans (mul_le_mul_of_nonneg_left h6 x1.le)

/-! ### The recursion of the local pairs -/

/-- the shifted sequence, `0` at `0` -/
def tsh (A : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => A n

lemma tsh_sum (A : ℕ → ℝ) (k : ℕ) (hA : ∀ n < k, 0 ≤ A n) :
    ∀ n ≤ k, ∑ j ∈ Finset.range n, tsh A j ≤ ∑ j ∈ Finset.range n, A j := by
  have : ∀ n, n + 1 ≤ k → ∑ j ∈ Finset.range (n + 1), tsh A j = ∑ j ∈ Finset.range n, A j := by
    intro n _
    rw [Finset.sum_range_succ']; simp [tsh]
  intro n hn
  cases n with
  | zero => simp
  | succ n =>
    rw [this n hn, Finset.sum_range_succ]
    have := hA n (by omega)
    linarith

lemma ts_ratio (A B x s t : ℝ) (hA : 0 < A) (hB : 0 < B) (hx : 0 < x) (hsB : s ≤ B) (hs : 0 ≤ s)
    (htA : t ≤ A) (ht : 0 ≤ t) (h : A * B ≤ x * (x + A + B)) : s * (4 * t / x) ≤ 8 * A + 4 * B := by
  have h1 : s * (4 * t / x) = 4 * (s * t / x) := by ring
  have h2 : s * t / x ≤ 2 * A + B := by
    rw [div_le_iff₀ hx]
    have h3 : s * t ≤ B * A := mul_le_mul hsB htA ht hB.le
    rcases le_total A x with h4 | h4
    · nlinarith
    · nlinarith
  rw [h1]; linarith

lemma ts_core (k : ℕ) (κ R a : ℝ) (hκ : 0 < κ) (hR : 0 ≤ R) (ha : 0 < a)
    (s x F η L D : ℕ → ℝ) (hs : ∀ n < k, 0 ≤ s n) (hx : ∀ n < k, 0 < x n) (hF : ∀ n < k, 0 ≤ F n)
    (hL0 : 0 ≤ L 0) (hD0 : 0 < D 0) (hLR : L 0 / D 0 ≤ R)
    (hη : ∀ n < k, 0 ≤ L n → 0 < D n → 1 - s n / κ * (1 + L n / D n) ≤ η n)
    (hstep : ∀ n < k, 0 ≤ L n → 0 < D n → s n / κ ≤ 1 / 16 → 0 < η n →
      0 ≤ L (n + 1) ∧ 0 < D (n + 1) ∧
      (if n = 0 then 1 / 4 else 1) * (F n * (η n * (1 - s n / κ))) ≤ D (n + 1) / D n ∧
      L (n + 1) / D (n + 1) ≤ 4 * (s n + 2) / x n)
    (hex : ∀ n, n + 1 < k → (a + s n + 8) * (a + s (n + 1) + 8) ≤
      x n * (x n + (a + s n + 8) + (a + s (n + 1) + 8)))
    (hsum : (1 + R) * ∑ j ∈ Finset.range k, (a + s j + 8) ≤ κ / 128) :
    (∀ n < k, 0 < η n) ∧ (∀ n ≤ k, 0 ≤ L n ∧ 0 < D n ∧
      (if n = 0 then 1 else 1 / 4) * ((∏ j ∈ Finset.range n, F j) * (7 / 8)) ≤ D n / D 0 ∧
      (0 < n → L n / D n ≤ 4 * (s (n - 1) + 2) / x (n - 1))) := by
  set A : ℕ → ℝ := fun n => a + s n + 8 with hA
  have hAp : ∀ n < k, 0 < A n := fun n hn => by have := hs n hn; simp only [hA]; positivity
  have hS0 : ∀ n ≤ k, 0 ≤ ∑ j ∈ Finset.range n, A j := fun n hn =>
    Finset.sum_nonneg (fun j hj => (hAp j (by have := Finset.mem_range.1 hj; omega)).le)
  have hSk : ∀ n ≤ k, ∑ j ∈ Finset.range n, A j ≤ ∑ j ∈ Finset.range k, A j := fun n hn =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hn)
      (fun j hj _ => (hAp j (Finset.mem_range.1 hj)).le)
  have hSκ : (∑ j ∈ Finset.range k, A j) * (1 + R) ≤ κ / 128 := by linarith
  set e : ℕ → ℝ := fun n => (8 * tsh A n + 6 * (1 + R) * A n) / κ with he
  have htp : ∀ n < k, 0 ≤ tsh A n := by
    intro n hn
    cases n with
    | zero => exact le_rfl
    | succ n => exact (hAp n (by omega)).le
  have hep : ∀ n < k, 0 ≤ e n := fun n hn => by
    have := htp n hn; have := (hAp n hn).le; simp only [he]; positivity
  have hes : ∀ n ≤ k, ∑ j ∈ Finset.range n, e j ≤ 1 / 8 := by
    intro n hn
    have h1 : ∑ j ∈ Finset.range n, e j = (8 * ∑ j ∈ Finset.range n, tsh A j +
        6 * (1 + R) * ∑ j ∈ Finset.range n, A j) / κ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    rw [h1, div_le_iff₀ hκ]
    have h2 := tsh_sum A k (fun n hn => (hAp n hn).le) n hn
    have h3 := hSk n hn
    have h4 := hS0 n hn
    have h5 : ∑ j ∈ Finset.range n, A j ≤ (∑ j ∈ Finset.range k, A j) * (1 + R) := by
      nlinarith [mul_nonneg hR (hS0 k le_rfl)]
    have h6 : (∑ j ∈ Finset.range n, A j) * (1 + R) ≤ (∑ j ∈ Finset.range k, A j) * (1 + R) :=
      mul_le_mul_of_nonneg_right h3 (by linarith)
    linarith
  -- the local estimate
  have hloc : ∀ n < k, 0 ≤ L n → 0 < D n → (n = 0 ∨ L n / D n ≤ 4 * (s (n - 1) + 2) / x (n - 1)) →
      1 - e n ≤ η n * (1 - s n / κ) ∧ 0 < η n ∧ s n / κ ≤ 1 / 16 := by
    intro n hn hl hd hr
    have hsn := hs n hn
    have hAn := hAp n hn
    have hρ : 0 ≤ L n / D n := by positivity
    have hsA : s n ≤ A n := by simp only [hA]; linarith
    have key : s n * (1 + L n / D n) ≤ 8 * tsh A n + 5 * (1 + R) * A n := by
      cases n with
      | zero =>
        have h1 : s 0 * (1 + L 0 / D 0) ≤ A 0 * (1 + R) :=
          mul_le_mul hsA (by linarith) (by linarith) hAn.le
        have h2 : 0 ≤ (1 + R) * A 0 := by positivity
        simp only [tsh]; linarith
      | succ m =>
        have hr' : L (m + 1) / D (m + 1) ≤ 4 * (s m + 2) / x m := by
          rcases hr with h | h
          · omega
          · simpa using h
        have h1 := ts_ratio (A m) (A (m + 1)) (x m) (s (m + 1)) (s m + 2) (hAp m (by omega)) hAn
          (hx m (by omega)) hsA hsn (by simp only [hA]; linarith)
          (by have := hs m (by omega); linarith) (hex m hn)
        have h2 := mul_le_mul_of_nonneg_left hr' hsn
        have h3 : 0 ≤ R * A (m + 1) := by positivity
        simp only [tsh]; linarith
    have h1 := hη n hn hl hd
    have hAt : A n ≤ ∑ j ∈ Finset.range k, A j :=
      Finset.single_le_sum (f := A) (fun j hj => (hAp j (Finset.mem_range.1 hj)).le)
        (Finset.mem_range.2 hn)
    have hsk : s n / κ ≤ 1 / 128 := by
      rw [div_le_iff₀ hκ]
      have : ∑ j ∈ Finset.range k, A j ≤ (∑ j ∈ Finset.range k, A j) * (1 + R) := by
        nlinarith [mul_nonneg hR (hS0 k le_rfl)]
      linarith
    have hs0 : 0 ≤ s n / κ := by positivity
    have h2 : s n / κ * (1 + L n / D n) ≤ (8 * tsh A n + 5 * (1 + R) * A n) / κ := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right key hκ.le
    set q := (8 * tsh A n + 5 * (1 + R) * A n) / κ with hq
    have h3 : q + s n / κ ≤ e n := by
      rw [hq, ← add_div]
      apply div_le_div_of_nonneg_right _ hκ.le
      have : 0 ≤ R * A n := by positivity
      linarith
    have h4 : e n ≤ 1 / 8 := by
      have h5 := hes k le_rfl
      have := Finset.single_le_sum (f := e) (fun j hj => hep j (Finset.mem_range.1 hj))
        (Finset.mem_range.2 hn)
      linarith
    have hq0 : 0 ≤ q := by
      have := htp n hn
      rw [hq]; positivity
    have hη1 : 1 - q ≤ η n := by linarith
    refine ⟨?_, by linarith, by linarith⟩
    have h6 : (1 - q) * (1 - s n / κ) ≤ η n * (1 - s n / κ) :=
      mul_le_mul_of_nonneg_right hη1 (by linarith)
    nlinarith [mul_nonneg hq0 hs0]
  have hmain : ∀ n ≤ k, 0 ≤ L n ∧ 0 < D n ∧
      (if n = 0 then 1 else 1 / 4) * ((∏ j ∈ Finset.range n, F j) *
        (1 - ∑ j ∈ Finset.range n, e j)) ≤ D n / D 0 ∧
      (0 < n → L n / D n ≤ 4 * (s (n - 1) + 2) / x (n - 1)) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨hL0, hD0, by simp [hD0.ne'], fun h => absurd h (lt_irrefl _)⟩
    | succ n ih =>
      intro hn
      obtain ⟨i1, i2, i3, i4⟩ := ih (by omega)
      obtain ⟨l1, l2, l3⟩ := hloc n (by omega) i1 i2 (by
        rcases Nat.eq_zero_or_pos n with h | h
        · exact Or.inl h
        · exact Or.inr (i4 h))
      obtain ⟨p1, p2, p3, p4⟩ := hstep n (by omega) i1 i2 l3 l2
      refine ⟨p1, p2, ?_, fun _ => by simpa using p4⟩
      rw [Finset.prod_range_succ, Finset.sum_range_succ, if_neg (by omega)]
      have hE := hes n (by omega)
      have hE0 : 0 ≤ ∑ j ∈ Finset.range n, e j :=
        Finset.sum_nonneg (fun j hj => hep j (by have := Finset.mem_range.1 hj; omega))
      have hen := hep n (by omega)
      have hen1 : e n ≤ 1 / 8 := by
        have := hes (n + 1) hn
        rw [Finset.sum_range_succ] at this; linarith
      have hFn := hF n (by omega)
      have hPi : 0 ≤ ∏ j ∈ Finset.range n, F j :=
        Finset.prod_nonneg (fun j hj => hF j (by have := Finset.mem_range.1 hj; omega))
      set E := ∑ j ∈ Finset.range n, e j
      set Pw := ∏ j ∈ Finset.range n, F j
      have e1 : D (n + 1) / D 0 = (D n / D 0) * (D (n + 1) / D n) := by
        field_simp
      have p3' : (if n = 0 then (1:ℝ) / 4 else 1) * (F n * (1 - e n)) ≤ D (n + 1) / D n := by
        refine le_trans ?_ p3
        apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l1 hFn)
        split_ifs <;> norm_num
      have h1 := mul_le_mul i3 p3'
        (mul_nonneg (by split_ifs <;> norm_num) (mul_nonneg hFn (by linarith))) (by positivity)
      rw [e1]
      refine le_trans ?_ h1
      have e2 : (if n = 0 then (1:ℝ) else 1 / 4) * (if n = 0 then (1:ℝ) / 4 else 1) = 1 / 4 := by
        split_ifs <;> norm_num
      have e3 : (if n = 0 then (1:ℝ) else 1 / 4) * (Pw * (1 - E)) *
          ((if n = 0 then (1:ℝ) / 4 else 1) * (F n * (1 - e n))) =
          1 / 4 * (Pw * F n * ((1 - E) * (1 - e n))) := by
        calc _ = ((if n = 0 then (1:ℝ) else 1 / 4) * (if n = 0 then (1:ℝ) / 4 else 1)) *
              (Pw * F n * ((1 - E) * (1 - e n))) := by ring
          _ = _ := by rw [e2]
      rw [e3]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hPi hFn)
      nlinarith [mul_nonneg hE0 hen]
  constructor
  · intro n hn
    obtain ⟨i1, i2, _, i4⟩ := hmain n hn.le
    exact (hloc n hn i1 i2 (by
        rcases Nat.eq_zero_or_pos n with h | h
        · exact Or.inl h
        · exact Or.inr (i4 h))).2.1
  · intro n hn
    obtain ⟨i1, i2, i3, i4⟩ := hmain n hn
    refine ⟨i1, i2, le_trans ?_ i3, i4⟩
    apply mul_le_mul_of_nonneg_left _ (by split_ifs <;> norm_num)
    apply mul_le_mul_of_nonneg_left _
      (Finset.prod_nonneg (fun j hj => hF j (by have := Finset.mem_range.1 hj; omega)))
    linarith [hes n hn]

lemma ts_bridge_const (κ ℓ D : ℝ) (hs : List ℝ) (hκ : 4 ≤ κ) (hℓ : 0 ≤ ℓ) (hD : 0 < D)
    (hh : ∀ h ∈ hs, 0 ≤ h) (hsκ : hs.sum / κ ≤ 1 / 16) (hη : 0 < etaGap κ hs ℓ D) (b : ℝ)
    (hb : 0 < b) (ℓ' : ℝ) (f f' : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) (hf' : ∀ j, 0 ≤ f' j) :
    outExcess κ (bridgePhi κ hs ℓ D) hs b ℓ D ℓ' f =
      outExcess κ (bridgePhi κ hs ℓ D) hs b ℓ D ℓ' f' := by
  have hκ0 : 0 < κ := by linarith
  have hhκ : ∀ h ∈ hs, 0 ≤ h ∧ h < κ := by
    intro h hm
    have h1 : h ≤ hs.sum := List.single_le_sum hh h hm
    rw [div_le_iff₀ hκ0] at hsκ
    exact ⟨hh h hm, by linarith⟩
  have h3 := (lemma_3_3 κ ℓ D hs hκ hℓ hD hh hsκ hη).2.2.2
  have h2 := (lemma_3_2 κ ℓ D hs (by linarith) hℓ hD hhκ hη).2 b hb
  have e1 := (h2 f hf).2.1
  have e2 := (h2 f' hf').2.1
  rw [← e2, div_left_inj' hD.ne'] at e1
  unfold outExcess at e1 ⊢
  rw [h3 b f hf _ le_rfl, h3 b f' hf' _ le_rfl]
  linarith

theorem solution (κ β : ℝ) (hκ : 4 ≤ κ) (hβ0 : 0 < β) (hβ : β ≤ 1 / 4) (wl : List ℝ)
    (hwl : ∀ x ∈ wl, 0 ≤ x) (r : ℕ) (h : ℕ → ℝ) (hh : ∀ j ∈ Finset.Icc 1 r, 0 ≤ h j)
    (T : Finset ℕ) (hT : T.Nonempty) (hmax : IsMaximizing (aBeta β) (cBeta β) wl.sum r h T)
    (R ℓ₁ D₁ : ℝ) (hR : 0 ≤ R) (hℓ₁ : 0 ≤ ℓ₁) (hD₁ : 0 < D₁) (hℓD : ℓ₁ / D₁ ≤ R)
    (h19 : cBeta β / κ * ∑ t ∈ T, (aBeta β + gapSum wl.sum h T t + 8) ≤ 1 / (128 * (R + 1))) :
    ∃ (ℓ D : ℕ → ℝ) (Φ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ),
      ℓ 1 = ℓ₁ ∧ D 1 = D₁ ∧
      (∀ i ∈ Finset.Icc 1 T.card, 0 < etaGap κ
          ((if i = 1 then wl else []) ++ gapList h (T.sort (· ≤ ·)) i) (ℓ i) (D i)) ∧
      Φ 1 = bridgePhi κ (wl ++ gapList h (T.sort (· ≤ ·)) 1) (ℓ 1) (D 1) ∧
      ℓ 2 = bridgeEll κ (wl ++ gapList h (T.sort (· ≤ ·)) 1) (ℓ 1) (D 1) ∧
      (∀ f : ℕ → ℝ, (∀ j, 0 ≤ f j) →
        IsTransfer κ (Φ 1) (wl ++ gapList h (T.sort (· ≤ ·)) 1) (h (ckpt (T.sort (· ≤ ·)) 1))
            (ℓ 1) (D 1) (ℓ 2) f ∧
        outExcess κ (Φ 1) (wl ++ gapList h (T.sort (· ≤ ·)) 1) (h (ckpt (T.sort (· ≤ ·)) 1))
            (ℓ 1) (D 1) (ℓ 2) f = D 2) ∧
      (∀ i ∈ Finset.Icc 2 T.card,
        0 ≤ ℓ (i + 1) ∧ IsLocalComponent (Φ i) (ℓ i) ∧ IsFlatAbove (Φ i) (ℓ (i + 1)) ∧
        IsTransfer κ (Φ i) (gapList h (T.sort (· ≤ ·)) i) (h (ckpt (T.sort (· ≤ ·)) i))
            (ℓ i) (D i) (ℓ (i + 1)) (fun _ => 0) ∧
        outExcess κ (Φ i) (gapList h (T.sort (· ≤ ·)) i) (h (ckpt (T.sort (· ≤ ·)) i))
            (ℓ i) (D i) (ℓ (i + 1)) (fun _ => 0) = D (i + 1)) ∧
      score (aBeta β) (cBeta β) wl.sum h T / 8 ≤ D (T.card + 1) / D 1 ∧
      ℓ (T.card + 1) / D (T.card + 1) ≤ 4 := by
  classical
  have hκ0 : 0 < κ := by linarith
  have c1 : 1 ≤ cBeta β := by
    unfold cBeta
    have h1 : 1 ≤ Real.sqrt (1 + 2 * β) := Real.one_le_sqrt.mpr (by linarith)
    linarith
  have ha : 8 ≤ aBeta β := by
    unfold aBeta
    have := Real.exp_pos ((Real.sqrt 2 * RBeta β - β) / β)
    linarith
  set a := aBeta β
  set c := cBeta β
  have hw : 0 ≤ wl.sum := List.sum_nonneg hwl
  have hk : 0 < T.card := Finset.card_pos.2 hT
  set g : ℕ → List ℝ := tsg wl h T with hg
  set b : ℕ → ℝ := fun n => h (tsn T n) with hbdef
  set s : ℕ → ℝ := fun n => (g n).sum with hsdef
  have hsg : ∀ n < T.card, s n = gapSum wl.sum h T (tsn T n) :=
    fun n hn => tsg_sum wl r h T hmax.1.1 n hn
  have htr : ∀ n < T.card, 1 ≤ tsn T n ∧ tsn T n ≤ r := fun n hn =>
    Finset.mem_Icc.1 (hmax.1.1 (tsn_mem T n hn))
  have hs0 : ∀ n < T.card, 0 ≤ s n := fun n hn => by
    rw [hsg n hn]; exact ts_gap_nonneg _ hw r h hh T _ (htr n hn).2
  have hb8 : ∀ n < T.card, 0 < b n - 8 := fun n hn => by
    have := hmax.1.2 _ (tsn_mem T n hn); simp only [hbdef]; linarith
  have hgl : ∀ n < T.card, ∀ x ∈ g n, 0 ≤ x := by
    intro n hn x hx
    rw [hg] at hx
    unfold tsg at hx
    rcases List.mem_append.1 hx with hx | hx
    · by_cases h0 : n = 0
      · rw [if_pos h0] at hx; exact hwl x hx
      · rw [if_neg h0] at hx; simp at hx
    · unfold gapList at hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      rw [ts_ckpt, List.mem_range'_1] at hj
      have := (htr n hn).2
      exact hh j (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  have hSum : ∑ j ∈ Finset.range T.card, (a + s j + 8) =
      ∑ t ∈ T, (a + gapSum wl.sum h T t + 8) := by
    rw [← tsn_sum T (fun t => a + gapSum wl.sum h T t + 8)]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hsg j (Finset.mem_range.1 hj)]
  rw [← hSum] at h19
  have hSpos : 0 ≤ ∑ j ∈ Finset.range T.card, (a + s j + 8) :=
    Finset.sum_nonneg (fun j hj => by have := hs0 j (Finset.mem_range.1 hj); linarith)
  have hsum : (1 + R) * ∑ j ∈ Finset.range T.card, (a + s j + 8) ≤ κ / 128 := by
    set S := ∑ j ∈ Finset.range T.card, (a + s j + 8)
    have h1 : S ≤ c * S := by nlinarith
    have h2 : c / κ * S = c * S / κ := by ring
    rw [h2, div_le_div_iff₀ hκ0 (by positivity)] at h19
    nlinarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ R + 1 by linarith)]
  have hsmall : ∀ n < T.card, s n / κ ≤ 1 / 16 := by
    intro n hn
    have h1 : a + s n + 8 ≤ ∑ j ∈ Finset.range T.card, (a + s j + 8) :=
      Finset.single_le_sum (f := fun j => a + s j + 8)
        (fun j hj => by have := hs0 j (Finset.mem_range.1 hj); change 0 ≤ a + s j + 8; linarith)
        (Finset.mem_range.2 hn)
    have h2 : 0 ≤ R * ∑ j ∈ Finset.range T.card, (a + s j + 8) := mul_nonneg hR hSpos
    rw [div_le_iff₀ hκ0]
    linarith
  -- the bending components
  have hex : ∀ (n : ℕ) (p : ℝ × ℝ), ∃ q : (EuclideanSpace ℝ (Fin 2) → ℝ) × ℝ,
      n < T.card → 0 ≤ p.1 → 0 < p.2 → 0 < etaGap κ (g n) p.1 p.2 →
        0 ≤ q.2 ∧ IsLocalComponent q.1 p.1 ∧ IsFlatAbove q.1 q.2 ∧
        IsTransfer κ q.1 (g n) (b n) p.1 p.2 q.2 (fun _ => 0) ∧
        (b n - 8) / (c * (a + s n + 8)) * etaGap κ (g n) p.1 p.2 * (1 - s n / κ) ≤
          outExcess κ q.1 (g n) (b n) p.1 p.2 q.2 (fun _ => 0) / p.2 ∧
        q.2 / outExcess κ q.1 (g n) (b n) p.1 p.2 q.2 (fun _ => 0) ≤ 4 * (s n + 2) / (b n - 8) := by
    intro n p
    by_cases hc : n < T.card ∧ 0 ≤ p.1 ∧ 0 < p.2 ∧ 0 < etaGap κ (g n) p.1 p.2
    · obtain ⟨h1, h2, h3, h4⟩ := hc
      obtain ⟨Φ, ℓ', q1, q2, q3, q4⟩ := lemma_3_1 κ β p.1 p.2 (g n) hκ hβ0 hβ h2 h3 (hgl n h1)
        (hsmall n h1) h4
      obtain ⟨q5, q6, q7⟩ := q4 (b n) (by have := hb8 n h1; linarith)
      exact ⟨(Φ, ℓ'), fun _ _ _ _ => ⟨q1, q2, q3, q5, q6, q7⟩⟩
    · exact ⟨(fun _ => 0, 0), fun h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ hc⟩
  choose S hS using hex
  let st : ℕ → ℝ × ℝ := fun n => Nat.rec (ℓ₁, D₁) (fun n p => if n = 0 then
      (bridgeEll κ (g 0) p.1 p.2, outExcess κ (bridgePhi κ (g 0) p.1 p.2) (g 0) (b 0) p.1 p.2
        (bridgeEll κ (g 0) p.1 p.2) (fun _ => 0))
    else ((S n p).2, outExcess κ (S n p).1 (g n) (b n) p.1 p.2 (S n p).2 (fun _ => 0))) n
  have st0 : st 0 = (ℓ₁, D₁) := rfl
  have st1 : st 1 = (bridgeEll κ (g 0) ℓ₁ D₁, outExcess κ (bridgePhi κ (g 0) ℓ₁ D₁) (g 0) (b 0)
      ℓ₁ D₁ (bridgeEll κ (g 0) ℓ₁ D₁) (fun _ => 0)) := rfl
  have stS : ∀ n, n ≠ 0 → st (n + 1) = ((S n (st n)).2, outExcess κ (S n (st n)).1 (g n) (b n)
      (st n).1 (st n).2 (S n (st n)).2 (fun _ => 0)) := fun n hn => if_neg hn
  clear_value st
  have hb0 := hb8 0 hk
  have hs00 := hs0 0 hk
  have hexch : ∀ n, n + 1 < T.card → (a + s n + 8) * (a + s (n + 1) + 8) ≤
      (b n - 8) * ((b n - 8) + (a + s n + 8) + (a + s (n + 1) + 8)) := by
    intro n hn
    rw [hsg n (by omega), hsg (n + 1) hn]
    refine ts_exch a c _ (by linarith) c1 hw r h hh T hmax _ _ (tsn_mem T n (by omega))
      (tsn_mem T (n + 1) hn) (tsn_lt T _ _ (by omega) hn) ?_
    intro x hx hxu
    obtain ⟨m, hm, rfl⟩ := tsn_ex T x hx
    have := tsn_le T m (n + 1) hm hxu hn
    rcases Nat.lt_succ_iff_lt_or_eq.1 this with h4 | h4
    · exact (tsn_lt T m n h4 (by omega)).le
    · subst h4; exact le_rfl
  obtain ⟨cη, cm⟩ := ts_core T.card κ R a hκ0 hR (by linarith) s (fun n => b n - 8)
    (fun n => (b n - 8) / (c * (a + s n + 8)))
    (fun n => etaGap κ (g n) (st n).1 (st n).2) (fun n => (st n).1) (fun n => (st n).2) hs0 hb8
    (fun n hn => by have := hs0 n hn; have := (hb8 n hn).le; positivity)
    (by simp only [st0]; exact hℓ₁) (by simp only [st0]; exact hD₁) (by simp only [st0]; exact hℓD)
    (by
      intro n hn hL hD
      try simp only at hL hD ⊢
      obtain ⟨x0, x1, x2⟩ := sr_chi_bounds κ hκ0 (g n) (by
        intro x hx
        have h1 : x ≤ (g n).sum := List.single_le_sum (hgl n hn) x hx
        have h2 := hsmall n hn
        rw [div_le_iff₀ hκ0] at h2
        exact ⟨hgl n hn x hx, by simp only [hsdef] at h2; linarith⟩)
      have hρ : 0 ≤ (st n).1 / (st n).2 := by positivity
      unfold etaGap
      have x3 : 1 - chiGap κ (g n) ≤ s n / κ := by simp only [hsdef]; linarith
      have := mul_le_mul_of_nonneg_right x3 (show 0 ≤ 1 + (st n).1 / (st n).2 by linarith)
      have e : (1 - chiGap κ (g n)) * (st n).1 / (st n).2 =
        (1 - chiGap κ (g n)) * ((st n).1 / (st n).2) := by ring
      rw [e]; linarith)
    (by
      intro n hn hL hD hsn hη
      try simp only at hL hD hη ⊢
      by_cases h0 : n = 0
      · subst h0
        rw [st0] at hη ⊢
        simp only at hη
        rw [zero_add, st1, if_pos rfl]
        simp only
        obtain ⟨_, _, q3, _⟩ := lemma_3_3 κ ℓ₁ D₁ (g 0) hκ hℓ₁ hD₁ (hgl 0 hk) (hsmall 0 hk) hη
        obtain ⟨q4, q5, q6⟩ := q3 (b 0) (by linarith) (fun _ => 0) (fun _ => le_rfl)
        refine ⟨by unfold bridgeEll; positivity, q4.2, le_trans ?_ q5, q6.trans ?_⟩
        · have x1 : (b 0 - 8) / (c * (a + s 0 + 8)) ≤ (b 0 - 4) / (s 0 + 2) := by
            apply div_le_div₀ (by linarith) (by linarith) (by linarith)
            nlinarith
          have x2 : etaGap κ (g 0) ℓ₁ D₁ * (1 - s 0 / κ) ≤ etaGap κ (g 0) ℓ₁ D₁ := by
            have : 0 ≤ s 0 / κ := by positivity
            nlinarith
          have x3 : 0 ≤ (b 0 - 4) / (s 0 + 2) := div_nonneg (by linarith) (by linarith)
          have x4 := mul_le_mul x1 x2 (mul_nonneg hη.le (by linarith)) x3
          have x5 : 1 / 4 * etaGap κ (g 0) ℓ₁ D₁ * ((b 0 - 4) / ((g 0).sum + 2)) =
            1 / 4 * ((b 0 - 4) / (s 0 + 2) * etaGap κ (g 0) ℓ₁ D₁) := by
            simp only [hsdef]; ring
          rw [x5]
          exact mul_le_mul_of_nonneg_left x4 (by norm_num)
        · change 2 * (s 0 + 2) / (b 0 - 4) ≤ _
          exact div_le_div₀ (by linarith) (by linarith) hb0 (by linarith)
      · rw [if_neg h0, stS n h0]
        obtain ⟨q1, _, _, q4, q5, q6⟩ := hS n (st n) hn hL hD hη
        refine ⟨q1, q4.2, ?_, q6⟩
        rw [one_mul, ← mul_assoc]
        exact q5)
    hexch hsum
  have g0 : g 0 = wl ++ gapList h (T.sort (· ≤ ·)) 1 := by
    simp only [hg, tsg, if_true, zero_add]
  have gn : ∀ n, n ≠ 0 → g n = gapList h (T.sort (· ≤ ·)) (n + 1) := by
    intro n hn
    simp only [hg, tsg, if_neg hn, List.nil_append]
  have hη0 := cη 0 hk
  simp only [st0] at hη0
  refine ⟨fun i => (st (i - 1)).1, fun i => (st (i - 1)).2,
    fun i => if i = 1 then bridgePhi κ (g 0) ℓ₁ D₁ else (S (i - 1) (st (i - 1))).1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Nat.sub_self, st0]
  · simp only [Nat.sub_self, st0]
  · intro i hi
    obtain ⟨i1, i2⟩ := Finset.mem_Icc.1 hi
    obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
    have := cη n (by omega)
    simp only [Nat.add_sub_cancel]
    have e : (if n + 1 = 1 then wl else []) ++ gapList h (T.sort (· ≤ ·)) (n + 1) = g n := by
      simp only [hg, tsg, Nat.add_eq_right]
    rw [e]; exact this
  · simp only [Nat.sub_self, st0, if_true, g0]
  · simp only [Nat.sub_self, st0, Nat.add_one_sub_one, st1, g0]
  · intro f hf
    have e2 : (2:ℕ) - 1 = 1 := rfl
    simp only [Nat.sub_self, st0, if_true, e2, st1]
    rw [← g0]
    have e3 : h (ckpt (T.sort (· ≤ ·)) 1) = b 0 := by rw [← zero_add 1, ts_ckpt]
    rw [e3]
    obtain ⟨_, _, q3, _⟩ := lemma_3_3 κ ℓ₁ D₁ (g 0) hκ hℓ₁ hD₁ (hgl 0 hk) (hsmall 0 hk) hη0
    refine ⟨(q3 (b 0) (by linarith) f hf).1, ?_⟩
    exact ts_bridge_const κ ℓ₁ D₁ (g 0) hκ hℓ₁ hD₁ (hgl 0 hk) (hsmall 0 hk) hη0 (b 0) (by linarith)
      _ f _ hf (fun _ => le_rfl)
  · intro i hi
    obtain ⟨i1, i2⟩ := Finset.mem_Icc.1 hi
    obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
    have hn0 : n ≠ 0 := by omega
    have hn1 : n + 1 ≠ 1 := by omega
    obtain ⟨m1, m2, _, _⟩ := cm n (by omega)
    obtain ⟨q1, q2, q3, q4, _, _⟩ := hS n (st n) (by omega) m1 m2 (cη n (by omega))
    simp only [Nat.add_sub_cancel, if_neg hn1]
    rw [ts_ckpt, ← gn n hn0, stS n hn0]
    exact ⟨q1, q2, q3, q4, rfl⟩
  · obtain ⟨_, _, m3, _⟩ := cm T.card le_rfl
    rw [if_neg hk.ne'] at m3
    simp only [Nat.add_sub_cancel, Nat.sub_self]
    refine le_trans ?_ m3
    have e : score a c wl.sum h T =
        ∏ j ∈ Finset.range T.card, (b j - 8) / (c * (a + s j + 8)) := by
      unfold score
      rw [← tsn_prod T (fun t => (h t - 8) / (c * (a + gapSum wl.sum h T t + 8)))]
      apply Finset.prod_congr rfl
      intro j hj
      rw [hsg j (Finset.mem_range.1 hj)]
    rw [e]
    have : 0 ≤ ∏ j ∈ Finset.range T.card, (b j - 8) / (c * (a + s j + 8)) := by
      apply Finset.prod_nonneg
      intro j hj
      have h1 := hs0 j (Finset.mem_range.1 hj)
      have h2 := (hb8 j (Finset.mem_range.1 hj)).le
      positivity
    linarith
  · obtain ⟨_, _, _, m4⟩ := cm T.card le_rfl
    simp only [Nat.add_sub_cancel]
    refine (m4 hk).trans ?_
    have hn : T.card - 1 < T.card := by omega
    have hb' := hb8 _ hn
    have hs' := hs0 _ hn
    have hl := ts_exch_last a c _ (by linarith) (by linarith) hw r h hh T hmax _
      (tsn_mem T _ hn) (by
        intro x hx
        obtain ⟨m, hm, rfl⟩ := tsn_ex T x hx
        rcases Nat.lt_or_ge m (T.card - 1) with h4 | h4
        · exact (tsn_lt T m _ h4 hn).le
        · have : m = T.card - 1 := by omega
          rw [this])
    rw [← hsg _ hn] at hl
    rw [div_le_iff₀ hb']
    change _ ≤ b (T.card - 1) - 8 at hl
    have : a + s (T.card - 1) + 8 ≤ c * (a + s (T.card - 1) + 8) := by nlinarith
    linarith
