import Mathlib
import Definitions.Def_BERicci_Gamma_Setting
import Definitions.Def_BERicci_Main_Regular

namespace Bes
open MeasureTheory Filter Topology Set BERicci.Gamma
open scoped ENNReal ContDiff

/-- weighted measure x² dx -/
noncomputable def mu : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (x^2))

lemma meas_w : Measurable (fun x : ℝ => ENNReal.ofReal (x^2)) := by fun_prop

lemma ae0 : ∀ᵐ x : ℝ, x ≠ 0 := by
  have : volume ({0} : Set ℝ) = 0 := by simp
  exact compl_mem_ae_iff.mpr this

lemma ae_iff_vol {p : ℝ → Prop} : (∀ᵐ x ∂mu, p x) ↔ ∀ᵐ x, p x := by
  rw [mu, ae_withDensity_iff meas_w]
  constructor
  · intro h
    filter_upwards [h, ae0] with x hx h0
    apply hx
    simpa using h0
  · intro h
    filter_upwards [h] with x hx _ using hx

lemma ae_eq_vol : ae mu = ae (volume : Measure ℝ) := by
  ext s; exact ae_iff_vol (p := fun x => x ∈ s)

lemma mu_ac : mu ≪ volume := withDensity_absolutelyContinuous _ _
lemma vol_ac : (volume : Measure ℝ) ≪ mu := by
  rw [← Measure.ae_le_iff_absolutelyContinuous, ae_eq_vol]

lemma aesm_iff {f : ℝ → ℝ} : AEStronglyMeasurable f mu ↔ AEStronglyMeasurable f volume :=
  ⟨fun h => h.mono_ac vol_ac, fun h => h.mono_ac mu_ac⟩

lemma int_mu (f : ℝ → ℝ) : ∫ x, f x ∂mu = ∫ x, x^2 * f x := by
  rw [mu, integral_withDensity_eq_integral_toReal_smul meas_w (by simp)]
  congr 1; ext x; rw [ENNReal.toReal_ofReal (sq_nonneg x)]; rfl

lemma integrable_mu {f : ℝ → ℝ} : Integrable f mu ↔ Integrable (fun x => x^2 * f x) := by
  rw [mu, integrable_withDensity_iff_integrable_smul' meas_w (by simp)]
  apply integrable_congr
  exact Eventually.of_forall (fun x => by
    simp only [smul_eq_mul]; rw [ENNReal.toReal_ofReal (sq_nonneg x)])

lemma lint_mu {f : ℝ → ℝ≥0∞} : ∫⁻ x, f x ∂mu = ∫⁻ x, ENNReal.ofReal (x^2) * f x := by
  rw [mu, lintegral_withDensity_eq_lintegral_mul_non_measurable _ meas_w (by simp)]
  rfl

instance : SigmaFinite mu := by
  unfold mu; exact SigmaFinite.withDensity_ofReal _ 

/-- locally absolutely continuous away from the origin -/
def LAC (F : ℝ → ℝ) : Prop := ∀ a b : ℝ, 0 < a * b → AbsolutelyContinuousOnInterval F a b

lemma nbhd {x : ℝ} (hx : x ≠ 0) : ∃ a b : ℝ, a < x ∧ x < b ∧ 0 < a * b := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact ⟨2*x, x/2, by linarith, by linarith, by nlinarith⟩
  · exact ⟨x/2, 2*x, by linarith, by linarith, by nlinarith⟩

namespace LAC
variable {F G : ℝ → ℝ}

lemma contAt (hF : LAC F) {x : ℝ} (hx : x ≠ 0) : ContinuousAt F x := by
  obtain ⟨a, b, ha, hb, hab⟩ := nbhd hx
  have := (hF a b hab).continuousOn
  rw [uIcc_of_le (by linarith)] at this
  exact this.continuousAt (Icc_mem_nhds ha hb)

lemma contOn (hF : LAC F) : ContinuousOn F {0}ᶜ := fun x hx => (hF.contAt hx).continuousWithinAt

lemma ae_diff (hF : LAC F) : ∀ᵐ x : ℝ, DifferentiableAt ℝ F x := by
  have h1 : ∀ n : ℕ, ∀ᵐ x : ℝ, x ∈ uIcc (1/((n:ℝ)+1)) ((n:ℝ)+1) → DifferentiableAt ℝ F x :=
    fun n => (hF _ _ (by positivity)).ae_differentiableAt
  have h2 : ∀ n : ℕ, ∀ᵐ x : ℝ, x ∈ uIcc (-(1/((n:ℝ)+1))) (-((n:ℝ)+1)) → DifferentiableAt ℝ F x :=
    fun n => (hF _ _ (by rw [neg_mul_neg]; positivity)).ae_differentiableAt
  filter_upwards [ae_all_iff.mpr h1, ae_all_iff.mpr h2, ae0] with x h1 h2 h0
  have hp : 0 < |x| := abs_pos.mpr h0
  obtain ⟨n, hn⟩ := exists_nat_ge (max |x| (1/|x|))
  have hn1 : |x| ≤ (n:ℝ)+1 := by linarith [le_max_left |x| (1/|x|)]
  have hn2 : 1/((n:ℝ)+1) ≤ |x| := by
    rw [div_le_iff₀ (by positivity)]
    have : 1/|x| ≤ (n:ℝ)+1 := by linarith [le_max_right |x| (1/|x|)]
    rw [div_le_iff₀ hp] at this; linarith
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩
  · apply h1 n; rw [h] at hn1 hn2; exact mem_uIcc.mpr (Or.inl ⟨hn2, hn1⟩)
  · apply h2 n; rw [h] at hn1 hn2; exact mem_uIcc.mpr (Or.inr ⟨by linarith, by linarith⟩)

lemma ftc (hF : LAC F) {a b : ℝ} (hab : 0 < a * b) : ∫ x in a..b, deriv F x = F b - F a :=
  (hF a b hab).integral_deriv_eq_sub

lemma aesm (hF : LAC F) : AEStronglyMeasurable F mu := by
  have h : AEStronglyMeasurable F (volume.restrict {0}ᶜ) :=
    hF.contOn.aestronglyMeasurable (measurableSet_singleton 0).compl
  rw [aesm_iff]
  rwa [Measure.restrict_eq_self_of_ae_mem (by simpa using ae0)] at h

lemma eq_of_ae (hF : LAC F) (hG : LAC G) (h : F =ᵐ[mu] G) {x : ℝ} (hx : x ≠ 0) : F x = G x := by
  have h' : F =ᵐ[volume] G := ae_iff_vol.mp h
  exact Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae h') isOpen_compl_singleton hF.contOn hG.contOn hx

lemma congr_off (hF : LAC F) (h : ∀ x, x ≠ 0 → F x = G x) : LAC G := by
  intro a b hab
  have key : ∀ x ∈ uIcc a b, F x = G x := by
    intro x hx
    apply h; rintro rfl
    rcases mem_uIcc.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
  have := hF a b hab
  rw [absolutelyContinuousOnInterval_iff] at this ⊢
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := this ε hε
  refine ⟨δ, hδ, fun E hE hlt => ?_⟩
  have := H E hE hlt
  convert this using 2 with i hi
  obtain ⟨n, I⟩ := E
  have h1 := hE.1 i hi
  rw [key _ h1.1, key _ h1.2]

lemma deriv_congr (h : ∀ x, x ≠ 0 → F x = G x) {x : ℝ} (hx : x ≠ 0) : deriv F x = deriv G x := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy using h y hy

lemma add (hF : LAC F) (hG : LAC G) : LAC (F + G) := fun a b h => (hF a b h).add (hG a b h)
lemma sub (hF : LAC F) (hG : LAC G) : LAC (F - G) := fun a b h => (hF a b h).sub (hG a b h)
lemma smul (c : ℝ) (hF : LAC F) : LAC (c • F) := fun a b h => (hF a b h).const_mul c
lemma mul (hF : LAC F) (hG : LAC G) : LAC (F * G) := fun a b h => (hF a b h).mul (hG a b h)

lemma of_lip {K} (h : LipschitzWith K F) : LAC F := fun a b _ => 
  (h.lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval

lemma comp_lip {η : ℝ → ℝ} (hη : LipschitzWith 1 η) (hF : LAC F) : LAC (η ∘ F) := by
  intro a b hab
  have := hF a b hab
  rw [absolutelyContinuousOnInterval_iff] at this ⊢
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := this ε hε
  refine ⟨δ, hδ, fun E hE hlt => lt_of_le_of_lt ?_ (H E hE hlt)⟩
  apply Finset.sum_le_sum
  intro i _
  simpa using hη.dist_le_mul (F (E.2 i).1) (F (E.2 i).2)

lemma deriv_zero_on (F : ℝ → ℝ) (c : ℝ) : ∀ᵐ x : ℝ, F x = c → deriv F x = 0 := by
  set Z : Set ℝ := {x | F x = c ∧ deriv F x ≠ 0} with hZ
  have hd : DiscreteTopology Z := by
    rw [discreteTopology_subtype_iff]
    intro x hx
    have hda : HasDerivAt F (deriv F x) x :=
      (differentiableAt_of_deriv_ne_zero hx.2).hasDerivAt
    have h1 : ∀ᶠ y in 𝓝[≠] x, F y ≠ c := hda.eventually_ne hx.2
    rw [← Filter.empty_mem_iff_bot, Filter.mem_inf_principal]
    filter_upwards [h1] with y hy hy2
    exact hy hy2.1
  have hc : Z.Countable := (HereditarilyLindelofSpace.isLindelof Z).countable hd
  have h0 : volume Z = 0 := hc.measure_zero _
  have : ∀ᵐ x : ℝ, x ∉ Z := compl_mem_ae_iff.mpr h0 |> fun h => h
  filter_upwards [this] with x hx h1
  by_contra h2
  exact hx ⟨h1, h2⟩

end LAC

/-- energy space, with good representatives -/
structure V (F : ℝ → ℝ) : Prop where
  lac : LAC F
  mem : MemLp F 2 mu
  dmem : MemLp (deriv F) 2 mu

open Classical in
noncomputable def En (f : ℝ → ℝ) : ℝ≥0∞ :=
  if MemLp f 2 mu then ⨅ (F : ℝ → ℝ) (_ : LAC F ∧ F =ᵐ[mu] f), ∫⁻ x, ENNReal.ofReal ((deriv F x)^2) ∂mu
  else ⊤

lemma En_congr {f g : ℝ → ℝ} (h : f =ᵐ[mu] g) : En f = En g := by
  unfold En
  have h1 : MemLp f 2 mu ↔ MemLp g 2 mu := memLp_congr_ae h
  have h2 : ∀ F : ℝ → ℝ, (LAC F ∧ F =ᵐ[mu] f) ↔ (LAC F ∧ F =ᵐ[mu] g) := fun F =>
    and_congr_right fun _ => ⟨fun k => k.trans h, fun k => k.trans h.symm⟩
  simp only [h2]
  split_ifs with a b b
  · rfl
  · exact absurd (h1.mp a) b
  · exact absurd (h1.mpr b) a
  · rfl

lemma En_lac {F : ℝ → ℝ} (hF : LAC F) (h2 : MemLp F 2 mu) :
    En F = ∫⁻ x, ENNReal.ofReal ((deriv F x)^2) ∂mu := by
  unfold En
  rw [if_pos h2]
  apply le_antisymm
  · exact iInf₂_le F ⟨hF, EventuallyEq.rfl⟩
  · refine le_iInf₂ fun G hG => le_of_eq (lintegral_congr_ae ?_)
    rw [Filter.EventuallyEq, ae_iff_vol]
    filter_upwards [ae0] with x hx
    rw [LAC.deriv_congr (fun y hy => hF.eq_of_ae hG.1 hG.2.symm hy) hx]

lemma memLp_two_iff {f : ℝ → ℝ} (hf : AEStronglyMeasurable f mu) :
    MemLp f 2 mu ↔ ∫⁻ x, ENNReal.ofReal ((f x)^2) ∂mu < ⊤ := by
  rw [memLp_two_iff_integrable_sq hf, Integrable, hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun x => sq_nonneg _)]
  exact ⟨fun h => h.2, fun h => ⟨hf.pow 2, h⟩⟩

lemma dmeas (F : ℝ → ℝ) : AEStronglyMeasurable (deriv F) mu :=
  (measurable_deriv F).aestronglyMeasurable

lemma V.en {F : ℝ → ℝ} (h : V F) : En F = ENNReal.ofReal (∫ x, (deriv F x)^2 ∂mu) := by
  rw [En_lac h.lac h.mem, ofReal_integral_eq_lintegral_ofReal h.dmem.integrable_sq
    (Eventually.of_forall fun x => sq_nonneg _)]

lemma V.en_lt {F : ℝ → ℝ} (h : V F) : En F < ⊤ := by rw [h.en]; exact ENNReal.ofReal_lt_top

lemma mem_of_En {f : ℝ → ℝ} (h : En f < ⊤) : MemLp f 2 mu := by
  by_contra h1; simp [En, h1] at h

lemma exists_rep {f : ℝ → ℝ} (h : En f < ⊤) : ∃ F, V F ∧ F =ᵐ[mu] f := by
  have h1 := mem_of_En h
  have h2 := h
  unfold En at h2
  rw [if_pos h1] at h2
  simp only [iInf_lt_iff] at h2
  obtain ⟨F, hF, h3⟩ := h2
  exact ⟨F, ⟨hF.1, (memLp_congr_ae hF.2).mpr h1, (memLp_two_iff (dmeas F)).mpr h3⟩, hF.2⟩

lemma V.ae_diff {F : ℝ → ℝ} (h : V F) : ∀ᵐ x ∂mu, DifferentiableAt ℝ F x := ae_iff_vol.mpr h.lac.ae_diff

lemma LAC.dadd {F G : ℝ → ℝ} (hF : LAC F) (hG : LAC G) : deriv (F + G) =ᵐ[mu] deriv F + deriv G := by
  rw [Filter.EventuallyEq, ae_iff_vol]
  filter_upwards [hF.ae_diff, hG.ae_diff] with x h1 h2 using deriv_add h1 h2
lemma LAC.dsub {F G : ℝ → ℝ} (hF : LAC F) (hG : LAC G) : deriv (F - G) =ᵐ[mu] deriv F - deriv G := by
  rw [Filter.EventuallyEq, ae_iff_vol]
  filter_upwards [hF.ae_diff, hG.ae_diff] with x h1 h2 using deriv_sub h1 h2
lemma LAC.dmul {F G : ℝ → ℝ} (hF : LAC F) (hG : LAC G) :
    deriv (F * G) =ᵐ[mu] fun x => deriv F x * G x + F x * deriv G x := by
  rw [Filter.EventuallyEq, ae_iff_vol]
  filter_upwards [hF.ae_diff, hG.ae_diff] with x h1 h2 using deriv_mul h1 h2
lemma dsmul (c : ℝ) (F : ℝ → ℝ) : deriv (c • F) = c • deriv F := by
  ext x; exact deriv_const_smul_field c F

lemma V.add {F G : ℝ → ℝ} (hF : V F) (hG : V G) : V (F + G) :=
  ⟨hF.lac.add hG.lac, hF.mem.add hG.mem, (memLp_congr_ae (hF.lac.dadd hG.lac)).mpr (hF.dmem.add hG.dmem)⟩
lemma V.sub {F G : ℝ → ℝ} (hF : V F) (hG : V G) : V (F - G) :=
  ⟨hF.lac.sub hG.lac, hF.mem.sub hG.mem, (memLp_congr_ae (hF.lac.dsub hG.lac)).mpr (hF.dmem.sub hG.dmem)⟩
lemma V.smul {F : ℝ → ℝ} (c : ℝ) (hF : V F) : V (c • F) :=
  ⟨hF.lac.smul c, hF.mem.const_smul c, by rw [dsmul]; exact hF.dmem.const_smul c⟩

lemma V.mul {F G : ℝ → ℝ} (hF : V F) (hG : V G) (bF : MemLp F ⊤ mu) (bG : MemLp G ⊤ mu) : V (F * G) := by
  refine ⟨hF.lac.mul hG.lac, hG.mem.mul (r := 2) bF, ?_⟩
  rw [memLp_congr_ae (hF.lac.dmul hG.lac)]
  exact (bG.mul (r := 2) hF.dmem).add (hG.dmem.mul (r := 2) bF)

lemma int_mul {f g : ℝ → ℝ} (hf : MemLp f 2 mu) (hg : MemLp g 2 mu) : Integrable (fun x => f x * g x) mu :=
  hf.integrable_mul hg

lemma bilin_V {F G : ℝ → ℝ} (hF : V F) (hG : V G) :
    bilin En F G = ∫ x, deriv F x * deriv G x ∂mu := by
  unfold bilin
  rw [(hF.add hG).en, (hF.sub hG).en,
    ENNReal.toReal_ofReal (integral_nonneg fun x => sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun x => sq_nonneg _),
    ← integral_sub (hF.add hG).dmem.integrable_sq (hF.sub hG).dmem.integrable_sq,
    ← integral_div]
  apply integral_congr_ae
  filter_upwards [hF.lac.dadd hG.lac, hF.lac.dsub hG.lac] with x h1 h2
  rw [h1, h2]; simp only [Pi.add_apply, Pi.sub_apply]; ring

lemma bilin_congr {f g F G : ℝ → ℝ} (h1 : f =ᵐ[mu] F) (h2 : g =ᵐ[mu] G) : bilin En f g = bilin En F G := by
  unfold bilin; rw [En_congr (h1.add h2), En_congr (h1.sub h2)]

/-- 1-Lipschitz contractions operate -/
lemma V.comp {F : ℝ → ℝ} (hF : V F) {η : ℝ → ℝ} (hη : LipschitzWith 1 η) (h0 : η 0 = 0) :
    V (η ∘ F) ∧ ∀ᵐ x ∂mu, |deriv (η ∘ F) x| ≤ |deriv F x| := by
  have hl := hF.lac.comp_lip hη
  have hb : ∀ᵐ x ∂mu, |deriv (η ∘ F) x| ≤ |deriv F x| := by
    rw [ae_iff_vol]
    filter_upwards [hF.lac.ae_diff, hl.ae_diff] with x h1 h2
    have t1 := h1.hasDerivAt.tendsto_slope.abs
    have t2 := h2.hasDerivAt.tendsto_slope.abs
    refine le_of_tendsto_of_tendsto' t2 t1 fun y => ?_
    simp only [slope_def_field, abs_div, Function.comp]
    refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
    simpa [Real.dist_eq] using hη.dist_le_mul (F y) (F x)
  refine ⟨⟨hl, ?_, ?_⟩, hb⟩
  · refine hF.mem.of_le hl.aesm (Eventually.of_forall fun x => ?_)
    simpa [Real.dist_eq, h0] using hη.dist_le_mul (F x) 0
  · exact hF.dmem.of_le (dmeas _) hb

end Bes

namespace Bes
open MeasureTheory Filter Topology Set BERicci.Gamma
open scoped ENNReal ContDiff InnerProductSpace

lemma ac_congr {F G : ℝ → ℝ} {a b : ℝ} (hF : AbsolutelyContinuousOnInterval F a b)
    (h : ∀ x ∈ uIcc a b, F x = G x) : AbsolutelyContinuousOnInterval G a b := by
  rw [absolutelyContinuousOnInterval_iff] at hF ⊢
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := hF ε hε
  refine ⟨δ, hδ, fun E hE hlt => ?_⟩
  have := H E hE hlt
  convert this using 2 with i hi
  have h1 := hE.1 i hi
  rw [h _ h1.1, h _ h1.2]

/-- primitive off the origin -/
noncomputable def prim (G : ℝ → ℝ) (c d x : ℝ) : ℝ :=
  if 0 < x then c + ∫ t in (1:ℝ)..x, G t else d + ∫ t in (-1:ℝ)..x, G t

def LI (G : ℝ → ℝ) : Prop := ∀ a b : ℝ, 0 < a * b → IntervalIntegrable G volume a b

lemma prim_lac {G : ℝ → ℝ} (hG : LI G) (c d : ℝ) : LAC (prim G c d) := by
  intro a b hab
  have cst : ∀ k : ℝ, AbsolutelyContinuousOnInterval (fun _ : ℝ => k) a b := fun k =>
    ((LipschitzWith.const k).lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval
  rcases lt_or_ge 0 a with ha | ha
  · have hb : 0 < b := by by_contra h; push Not at h; nlinarith
    have h1 : AbsolutelyContinuousOnInterval (fun x => ∫ t in a..x, G t) a b :=
      (hG a b hab).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
    refine ac_congr ((cst (c + ∫ t in (1:ℝ)..a, G t)).add h1) fun x hx => ?_
    have hx0 : 0 < x := lt_of_lt_of_le (lt_min ha hb) hx.1
    simp only [prim, hx0, if_true, Pi.add_apply]
    rw [add_assoc, intervalIntegral.integral_add_adjacent_intervals (hG _ _ (by simpa)) (hG _ _ (by positivity))]
  · have ha' : a < 0 := by rcases ha.lt_or_eq with h | h; exact h; simp [h] at hab
    have hb : b < 0 := by by_contra h; push Not at h; nlinarith
    have h1 : AbsolutelyContinuousOnInterval (fun x => ∫ t in a..x, G t) a b :=
      (hG a b hab).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
    refine ac_congr ((cst (d + ∫ t in (-1:ℝ)..a, G t)).add h1) fun x hx => ?_
    have hx0 : x < 0 := lt_of_le_of_lt hx.2 (max_lt ha' hb)
    simp only [prim, not_lt.mpr hx0.le, if_false, Pi.add_apply]
    rw [add_assoc, intervalIntegral.integral_add_adjacent_intervals (hG _ _ (by linarith))
      (hG _ _ (mul_pos_of_neg_of_neg ha' hx0))]

lemma prim_deriv {G : ℝ → ℝ} (hG : LI G) (c d : ℝ) : ∀ᵐ x, deriv (prim G c d) x = G x := by
  have h1 : ∀ n : ℕ, ∀ᵐ x : ℝ, x ∈ uIcc (1/((n:ℝ)+1)) ((n:ℝ)+1) → 
      ∀ c ∈ uIcc (1/((n:ℝ)+1)) ((n:ℝ)+1), HasDerivAt (fun x => ∫ t in c..x, G t) (G x) x :=
    fun n => (hG _ _ (by positivity)).ae_hasDerivAt_integral
  have h2 : ∀ n : ℕ, ∀ᵐ x : ℝ, x ∈ uIcc (-(1/((n:ℝ)+1))) (-((n:ℝ)+1)) → 
      ∀ c ∈ uIcc (-(1/((n:ℝ)+1))) (-((n:ℝ)+1)), HasDerivAt (fun x => ∫ t in c..x, G t) (G x) x :=
    fun n => (hG _ _ (by rw [neg_mul_neg]; positivity)).ae_hasDerivAt_integral
  filter_upwards [ae_all_iff.mpr h1, ae_all_iff.mpr h2, ae0] with x h1 h2 h0
  have hp : 0 < |x| := abs_pos.mpr h0
  obtain ⟨n, hn⟩ := exists_nat_ge (max |x| (1/|x|))
  have hn1 : |x| ≤ (n:ℝ)+1 := by linarith [le_max_left |x| (1/|x|)]
  have hn2 : 1/((n:ℝ)+1) ≤ |x| := by
    rw [div_le_iff₀ (by positivity)]
    have : 1/|x| ≤ (n:ℝ)+1 := by linarith [le_max_right |x| (1/|x|)]
    rw [div_le_iff₀ hp] at this; linarith
  have hn3 : (0:ℝ) ≤ n := by positivity
  have hn4 : 1/((n:ℝ)+1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  rcases abs_cases x with ⟨h, h'⟩ | ⟨h, h'⟩
  · have hx : 0 < x := lt_of_le_of_ne h' (Ne.symm h0)
    have := (h1 n (by rw [h] at hn1 hn2; exact mem_uIcc.mpr (Or.inl ⟨hn2, hn1⟩)) 1
      (mem_uIcc.mpr (Or.inl ⟨hn4, by linarith⟩))).const_add c
    rw [← this.deriv]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [lt_mem_nhds hx] with y hy
    simp [prim, hy]
  · have hx : x < 0 := h'
    have := (h2 n (by rw [h] at hn1 hn2; exact mem_uIcc.mpr (Or.inr ⟨by linarith, by linarith⟩)) (-1)
      (mem_uIcc.mpr (Or.inr ⟨by linarith, by linarith⟩))).const_add d
    rw [← this.deriv]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [prim, not_lt.mpr (le_of_lt hy)]

/-- the function 1_{(a,b]}/x² is in L²(mu) for a, b on the same side -/
lemma ind_mem {a b : ℝ} (hab : 0 < a * b) (hle : a ≤ b) :
    MemLp ((Ioc a b).indicator fun x => (x^2)⁻¹) 2 mu := by
  have hpos : ∀ x ∈ Icc a b, x ≠ 0 := by rintro x hx rfl; nlinarith [hx.1, hx.2]
  have hm : Measurable ((Ioc a b).indicator fun x : ℝ => (x^2)⁻¹) :=
    Measurable.indicator (by fun_prop) measurableSet_Ioc
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable, integrable_mu]
  have hc : ContinuousOn (fun x : ℝ => (x^2)⁻¹) (Icc a b) :=
    ContinuousOn.inv₀ (by fun_prop) fun x hx => pow_ne_zero 2 (hpos x hx)
  have h1 : IntegrableOn (fun x : ℝ => (x^2)⁻¹) (Ioc a b) :=
    hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [← integrable_indicator_iff measurableSet_Ioc] at h1
  refine h1.congr (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Ioc a b
  · have := hpos x (Ioc_subset_Icc_self hx)
    simp only [indicator_of_mem hx]; field_simp
  · simp [indicator_of_notMem hx]

lemma ind_int {a b : ℝ} (hab : 0 < a * b) (hle : a ≤ b) (G : ℝ → ℝ) :
    ∫ x, ((Ioc a b).indicator (fun x => (x^2)⁻¹) x) * G x ∂mu = ∫ x in a..b, G x := by
  have hpos : ∀ x ∈ Icc a b, x ≠ 0 := by rintro x hx rfl; nlinarith [hx.1, hx.2]
  rw [int_mu, intervalIntegral.integral_of_le hle, ← integral_indicator measurableSet_Ioc]
  congr 1; ext x
  by_cases hx : x ∈ Ioc a b
  · have := hpos x (Ioc_subset_Icc_self hx)
    simp only [indicator_of_mem hx]; field_simp
  · simp [indicator_of_notMem hx]

lemma LI_of_mem {G : ℝ → ℝ} (hG : MemLp G 2 mu) : LI G := by
  have key : ∀ a b : ℝ, 0 < a * b → a ≤ b → IntervalIntegrable G volume a b := by
    intro a b hab hle
    have hpos : ∀ x ∈ Icc a b, x ≠ 0 := by rintro x hx rfl; nlinarith [hx.1, hx.2]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle, ← integrable_indicator_iff measurableSet_Ioc]
    have := integrable_mu.mp (int_mul (ind_mem hab hle) hG)
    refine this.congr (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Ioc a b
    · have := hpos x (Ioc_subset_Icc_self hx)
      simp only [indicator_of_mem hx]; field_simp
    · simp [indicator_of_notMem hx]
  intro a b hab
  rcases le_total a b with h | h
  · exact key a b hab h
  · exact (key b a (by linarith) h).symm

/-- bounded sequences in a separable Hilbert space have weakly convergent subsequences -/
lemma weak_seq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (x : ℕ → H) (R : ℝ) (hx : ∀ n, ‖x n‖ ≤ R) :
    ∃ (G : H) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ y, Tendsto (fun n => ⟪x (φ n), y⟫_ℝ) atTop (𝓝 ⟪G, y⟫_ℝ) := by
  have hs := WeakDual.isSeqCompact_closedBall ℝ H 0 R
  let w : ℕ → WeakDual ℝ H := fun n => StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (x n))
  obtain ⟨g, _, φ, hφ, hg⟩ := hs (x := w) (fun n => by
    simp only [mem_preimage, mem_closedBall_zero_iff, w]
    change ‖InnerProductSpace.toDual ℝ H (x n)‖ ≤ R
    rw [LinearIsometryEquiv.norm_map]; exact hx n)
  refine ⟨(InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual g), φ, hφ, fun y => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  have := (WeakDual.eval_continuous (𝕜 := ℝ) (E := H) y).tendsto g |>.comp hg
  refine this.congr fun n => ?_
  simp only [w, Function.comp]
  exact InnerProductSpace.toDual_apply_apply 

instance : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
instance : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

lemma weak_fun (g : ℕ → ℝ → ℝ) (hg : ∀ n, MemLp (g n) 2 mu) (c : ℝ) (hc : ∀ n, ∫ x, (g n x)^2 ∂mu ≤ c) :
    ∃ (G : ℝ → ℝ) (φ : ℕ → ℕ), MemLp G 2 mu ∧ ∫ x, (G x)^2 ∂mu ≤ c ∧ StrictMono φ ∧
      ∀ y, MemLp y 2 mu → Tendsto (fun n => ∫ x, y x * g (φ n) x ∂mu) atTop (𝓝 (∫ x, y x * G x ∂mu)) := by
  have hc0 : 0 ≤ c := (integral_nonneg fun x => sq_nonneg _).trans (hc 0)
  have inn : ∀ (a b : ℝ → ℝ) (ha : MemLp a 2 mu) (hb : MemLp b 2 mu),
      ⟪ha.toLp a, hb.toLp b⟫_ℝ = ∫ x, b x * a x ∂mu := by
    intro a b ha hb
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x h1 h2
    rw [h1, h2]; simp
  have nsq : ∀ (a : ℝ → ℝ) (ha : MemLp a 2 mu), ‖ha.toLp a‖^2 = ∫ x, (a x)^2 ∂mu := by
    intro a ha
    rw [← real_inner_self_eq_norm_sq, inn]; congr 1; ext x; ring
  have hb : ∀ n, ‖(hg n).toLp (g n)‖ ≤ √c := by
    intro n
    apply Real.le_sqrt_of_sq_le; rw [nsq]; exact hc n
  obtain ⟨G, φ, hφ, h⟩ := weak_seq (fun n => (hg n).toLp (g n)) _ hb
  have hG : (Lp.memLp G).toLp G = G := Lp.toLp_coeFn G (Lp.memLp G)
  refine ⟨G, φ, Lp.memLp G, ?_, hφ, fun y hy => ?_⟩
  · have h1 := h G
    have h2 : ‖G‖^2 ≤ √c * ‖G‖ := by
      rw [← real_inner_self_eq_norm_sq]
      refine le_of_tendsto' h1 fun n => (real_inner_le_norm _ _).trans ?_
      gcongr; exact hb _
    have h3 : ‖G‖ ≤ √c := by
      rcases (norm_nonneg G).eq_or_lt with h | h
      · rw [← h]; positivity
      · nlinarith
    calc ∫ x, (G x)^2 ∂mu = ‖G‖^2 := by rw [← nsq _ (Lp.memLp G), hG]
      _ ≤ (√c)^2 := by gcongr
      _ = c := Real.sq_sqrt hc0
  · have := h (hy.toLp y)
    rw [← hG] at this
    simp only [inn] at this
    exact this

lemma closed_En (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (c : ℝ) (hV : ∀ n, V (F n))
    (hc : ∀ n, ∫ x, (deriv (F n) x)^2 ∂mu ≤ c) (hf : MemLp f 2 mu)
    (ht : Tendsto (fun n => eLpNorm (F n - f) 2 mu) atTop (𝓝 0)) : En f ≤ ENNReal.ofReal c := by
  obtain ⟨G, φ, hG, hGc, hφ, hw⟩ := weak_fun (fun n => deriv (F n)) (fun n => (hV n).dmem) c hc
  have hm : TendstoInMeasure mu (fun n => F (φ n)) atTop f :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (fun n => (hV _).lac.aesm) hf.1
      (ht.comp hφ.tendsto_atTop)
  obtain ⟨ψ, hψ, hae⟩ := hm.exists_seq_tendsto_ae
  rw [ae_iff_vol] at hae
  have hLI := LI_of_mem hG
  have key : ∀ a b : ℝ, 0 < a * b → Tendsto (fun n => F (φ (ψ n)) b - F (φ (ψ n)) a) atTop
      (𝓝 (∫ x in a..b, G x)) := by
    have k1 : ∀ a b : ℝ, 0 < a * b → a ≤ b → Tendsto (fun n => F (φ (ψ n)) b - F (φ (ψ n)) a) atTop
        (𝓝 (∫ x in a..b, G x)) := by
      intro a b hab hle
      have := (hw _ (ind_mem hab hle)).comp hψ.tendsto_atTop
      simp only [ind_int hab hle] at this
      refine this.congr fun n => ?_
      simp only [Function.comp, ind_int hab hle]
      exact (hV _).lac.ftc hab
    intro a b hab
    rcases le_total a b with h | h
    · exact k1 a b hab h
    · have := (k1 b a (by linarith) h).neg
      rw [← intervalIntegral.integral_symm] at this
      refine this.congr fun n => by ring
  have pick : ∀ I : Set ℝ, IsOpen I → I.Nonempty → 
      ∃ p ∈ I, Tendsto (fun n => F (φ (ψ n)) p) atTop (𝓝 (f p)) := by
    intro I hI hne
    have h1 : 0 < volume I := hI.measure_pos _ hne
    have h2 : ∃ᵐ x, x ∈ I := by
      rw [Filter.Frequently, ae_iff]; simpa using h1.ne'
    obtain ⟨p, hp, h3⟩ := (h2.and_eventually hae).exists
    exact ⟨p, hp, h3⟩
  obtain ⟨p, hp, tp⟩ := pick (Ioi 0) isOpen_Ioi ⟨1, by simp⟩
  obtain ⟨q, hq, tq⟩ := pick (Iio 0) isOpen_Iio ⟨-1, by simp⟩
  simp only [mem_Ioi, mem_Iio] at hp hq
  set K := prim G (f p - ∫ t in (1:ℝ)..p, G t) (f q - ∫ t in (-1:ℝ)..q, G t) with hK
  have hKl : LAC K := prim_lac hLI _ _
  have hKd : ∀ᵐ x, deriv K x = G x := prim_deriv hLI _ _
  have hKf : K =ᵐ[mu] f := by
    rw [Filter.EventuallyEq, ae_iff_vol]
    filter_upwards [hae, ae0] with x hx h0
    refine tendsto_nhds_unique ?_ hx
    rcases lt_or_gt_of_ne h0 with h | h
    · have h1 := (key q x (mul_pos_of_neg_of_neg hq h)).add tq
      simp only [sub_add_cancel] at h1
      convert h1 using 2
      simp only [hK, prim, not_lt.mpr h.le, if_false]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hLI (-1) q (by linarith)) (hLI q x (mul_pos_of_neg_of_neg hq h))]
      ring
    · have h1 := (key p x (mul_pos hp h)).add tp
      simp only [sub_add_cancel] at h1
      convert h1 using 2
      simp only [hK, prim, h, if_true]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hLI 1 p (by linarith)) (hLI p x (mul_pos hp h))]
      ring
  have hKV : V K := ⟨hKl, (memLp_congr_ae hKf).mpr hf, (memLp_congr_ae (ae_iff_vol.mpr hKd)).mpr hG⟩
  rw [← En_congr hKf, hKV.en]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (le_of_eq (integral_congr_ae ?_)) hGc
  rw [Filter.EventuallyEq, ae_iff_vol]
  filter_upwards [hKd] with x hx; rw [hx]

lemma En_lsc (fs : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (h : L2Tendsto mu fs f) :
    En f ≤ liminf (fun n => En (fs n)) atTop := by
  obtain ⟨h1, h2, h3⟩ := h
  apply le_of_forall_gt
  intro c hc
  by_cases hct : c = ⊤
  · subst hct
    -- need finiteness: pick a smaller finite bound
    obtain ⟨d, hd1, hd2⟩ := exists_between hc
    have hf : ∃ᶠ n in atTop, En (fs n) < d := frequently_lt_of_liminf_lt (by isBoundedDefault) hd1
    obtain ⟨φ, hφ, hlt⟩ := extraction_of_frequently_atTop hf
    choose F hF hFe using fun n => exists_rep ((hlt n).trans_le le_top)
    refine lt_of_le_of_lt (closed_En F f d.toReal hF (fun n => ?_) h2 ?_) ENNReal.ofReal_lt_top
    · have := (hlt n).le
      rw [← En_congr (hFe n), (hF n).en] at this
      exact (ENNReal.ofReal_le_iff_le_toReal hd2.ne).mp this
    · refine (h3.comp hφ.tendsto_atTop).congr fun n => ?_
      exact eLpNorm_congr_ae ((hFe n).symm.sub EventuallyEq.rfl)
  · obtain ⟨d, hd1, hd2⟩ := exists_between hc
    have hf : ∃ᶠ n in atTop, En (fs n) < d := frequently_lt_of_liminf_lt (by isBoundedDefault) hd1
    obtain ⟨φ, hφ, hlt⟩ := extraction_of_frequently_atTop hf
    choose F hF hFe using fun n => exists_rep ((hlt n).trans_le le_top)
    have hdt : d ≠ ⊤ := (hd2.trans_le le_top).ne
    refine lt_of_le_of_lt (closed_En F f d.toReal hF (fun n => ?_) h2 ?_) 
      (by rwa [ENNReal.ofReal_toReal hdt])
    · have := (hlt n).le
      rw [← En_congr (hFe n), (hF n).en] at this
      exact (ENNReal.ofReal_le_iff_le_toReal hdt).mp this
    · refine (h3.comp hφ.tendsto_atTop).congr fun n => ?_
      exact eLpNorm_congr_ae ((hFe n).symm.sub EventuallyEq.rfl)

end Bes

namespace Bes
open MeasureTheory Filter Topology Set BERicci.Gamma
open scoped ENNReal ContDiff

lemma strongLocal : IsStronglyLocal mu En := by
  intro f g hf hg a h
  obtain ⟨F, hF, hFe⟩ := exists_rep hf
  obtain ⟨G, hG, hGe⟩ := exists_rep hg
  rw [← bilin_congr hFe hGe, bilin_V hF hG]
  rw [← integral_zero ℝ ℝ (μ := mu)]
  apply integral_congr_ae
  filter_upwards [h, hFe, hGe, ae_iff_vol.mpr (LAC.deriv_zero_on F (-a)),
    ae_iff_vol.mpr (LAC.deriv_zero_on G 0)] with x h1 h2 h3 h4 h5
  rw [← h2, ← h3] at h1
  rcases mul_eq_zero.mp h1 with h | h
  · rw [h4 (by linarith), zero_mul]
  · rw [h5 h, mul_zero]

instance : IsLocallyFiniteMeasure mu := by
  unfold mu
  exact IsLocallyFiniteMeasure.withDensity_ofReal (by fun_prop)

lemma memLp_bdd {g : ℝ → ℝ} {C : ℝ} {p : ℝ≥0∞} (hm : AEStronglyMeasurable g mu) (hb : ∀ᵐ x ∂mu, |g x| ≤ C)
    (hc : HasCompactSupport g) : MemLp g p mu := by
  have h1 : (tsupport g).indicator g = g := by
    rw [indicator_eq_self]; exact subset_tsupport g
  rw [← h1, memLp_indicator_iff_restrict (isClosed_tsupport g).measurableSet]
  have : IsFiniteMeasure (mu.restrict (tsupport g)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hc.isCompact.measure_lt_top⟩
  exact MemLp.of_bound hm.restrict C (ae_restrict_of_ae hb)

lemma V_lip {F : ℝ → ℝ} {K} (hF : LipschitzWith K F) (hc : HasCompactSupport F) : V F := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hF.continuous
  refine ⟨LAC.of_lip hF, memLp_bdd hF.continuous.aestronglyMeasurable (Eventually.of_forall hC) hc, ?_⟩
  exact memLp_bdd (C := K) (dmeas F) (Eventually.of_forall fun x => norm_deriv_le_of_lipschitz hF) hc.deriv

lemma V_C1 {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) : V F := by
  obtain ⟨K, hK⟩ := hF.lipschitzWith_of_hasCompactSupport hc (by simp)
  exact V_lip hK hc

lemma bdd_top {F : ℝ → ℝ} {C : ℝ} (hm : AEStronglyMeasurable F mu) (hb : ∀ᵐ x ∂mu, |F x| ≤ C) : MemLp F ⊤ mu :=
  memLp_top_of_bound hm C hb

lemma top_bdd {F : ℝ → ℝ} (h : MemLp F ⊤ mu) : ∃ C, 0 ≤ C ∧ ∀ᵐ x ∂mu, |F x| ≤ C := by
  refine ⟨(eLpNorm F ⊤ mu).toReal, ENNReal.toReal_nonneg, ?_⟩
  have := ae_le_eLpNormEssSup (f := F) (μ := mu)
  filter_upwards [this] with x hx
  rw [← eLpNorm_exponent_top] at hx
  have h2 := ENNReal.toReal_mono h.2.ne hx
  simpa using h2

/-- `Γ[F; Φ] = ∫ F'² Φ` -/
lemma gammaForm_V {F Φ : ℝ → ℝ} (hF : V F) (hΦ : V Φ) (bF : MemLp F ⊤ mu) (bΦ : MemLp Φ ⊤ mu) :
    gammaForm En F Φ = ∫ x, (deriv F x)^2 * Φ x ∂mu := by
  unfold gammaForm
  have hFF := hF.mul hF bF bF
  have hFP := hF.mul hΦ bF bΦ
  rw [bilin_V hF hFP, bilin_V hFF hΦ, ← integral_div, ← integral_sub (int_mul hF.dmem hFP.dmem)
    ((int_mul hFF.dmem hΦ.dmem).div_const 2)]
  apply integral_congr_ae
  filter_upwards [hF.lac.dmul hF.lac, hF.lac.dmul hΦ.lac] with x h1 h2
  rw [h1, h2]; ring

lemma trunc_lip (n : ℕ) : LipschitzWith 1 (fun r : ℝ => max (-(n:ℝ)) (min r n)) :=
  (LipschitzWith.id.min_const (n:ℝ)).const_max (-(n:ℝ))

lemma trunc_V {F : ℝ → ℝ} (hF : V F) (n : ℕ) : V (trunc n F) ∧ MemLp (trunc n F) ⊤ mu ∧
    ∀ᵐ x ∂mu, |deriv (trunc n F) x| ≤ |deriv F x| := by
  have h := hF.comp (trunc_lip n) (by simp)
  refine ⟨h.1, bdd_top (C := n) h.1.lac.aesm (Eventually.of_forall fun x => ?_), h.2⟩
  simp only [trunc, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]) (min_le_right _ _)⟩

lemma trunc_deriv_ev {F : ℝ → ℝ} (hF : V F) {x : ℝ} (hx : x ≠ 0) :
    ∀ᶠ n : ℕ in atTop, deriv (trunc n F) x = deriv F x := by
  obtain ⟨N, hN⟩ := exists_nat_gt |F x|
  filter_upwards [eventually_ge_atTop N] with n hn
  have h1 : |F x| < n := hN.trans_le (by exact_mod_cast hn)
  apply Filter.EventuallyEq.deriv_eq
  have hc := (hF.lac.contAt hx).abs
  filter_upwards [hc.eventually (gt_mem_nhds h1)] with y hy
  have := abs_lt.mp hy
  simp only [trunc]
  rw [min_eq_left this.2.le, max_eq_right this.1.le]

lemma gammaForm_congr {f F φ Φ : ℝ → ℝ} (h1 : f =ᵐ[mu] F) (h2 : φ =ᵐ[mu] Φ) :
    gammaForm En f φ = gammaForm En F Φ := by
  unfold gammaForm
  rw [bilin_congr h1 (h1.mul h2), bilin_congr (h1.mul h1) h2]

lemma trunc_congr {f F : ℝ → ℝ} (h : f =ᵐ[mu] F) (n : ℕ) : trunc n f =ᵐ[mu] trunc n F := by
  filter_upwards [h] with x hx; simp [trunc, hx]

lemma carre_lim {F Φ : ℝ → ℝ} (hF : V F) (hΦ : V Φ) (bΦ : MemLp Φ ⊤ mu) :
    Tendsto (fun n => gammaForm En (trunc n F) Φ) atTop (𝓝 (∫ x, (deriv F x)^2 * Φ x ∂mu)) := by
  have : ∀ n, gammaForm En (trunc n F) Φ = ∫ x, (deriv (trunc n F) x)^2 * Φ x ∂mu := fun n =>
    gammaForm_V (trunc_V hF n).1 hΦ (trunc_V hF n).2.1 bΦ
  simp only [this]
  obtain ⟨C, hC0, hC⟩ := top_bdd bΦ
  refine tendsto_integral_of_dominated_convergence (fun x => (deriv F x)^2 * C)
    (fun n => ((dmeas _).pow 2).mul hΦ.lac.aesm) (hF.dmem.integrable_sq.mul_const C) (fun n => ?_) ?_
  · filter_upwards [(trunc_V hF n).2.2, hC] with x h1 h2
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    have : |deriv (trunc n F) x|^2 ≤ (deriv F x)^2 := by rw [← sq_abs (deriv F x)]; gcongr
    gcongr
  · filter_upwards [ae_iff_vol.mpr ae0] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [trunc_deriv_ev hF hx] with n hn; rw [hn]

lemma carre_V {f F : ℝ → ℝ} (hF : V F) (hf : F =ᵐ[mu] f) : IsCarreDuChamp mu En f (fun x => (deriv F x)^2) := by
  refine ⟨by rw [← En_congr hf]; exact hF.en_lt, hF.dmem.integrable_sq, Eventually.of_forall fun x => sq_nonneg _, ?_⟩
  rintro φ ⟨h1, h2⟩
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_rep h1
  have := carre_lim hF hΦ ((memLp_congr_ae hΦe).mpr h2)
  have e : ∫ x, (deriv F x)^2 * φ x ∂mu = ∫ x, (deriv F x)^2 * Φ x ∂mu := by
    apply integral_congr_ae; filter_upwards [hΦe] with x hx; rw [hx]
  rw [e]
  exact this.congr fun n => (gammaForm_congr (trunc_congr hf n) hΦe)

lemma carre_unique {F g : ℝ → ℝ} (hF : V F) (hg : IsCarreDuChamp mu En F g) :
    g =ᵐ[mu] fun x => (deriv F x)^2 := by
  obtain ⟨-, h2, -, h4⟩ := hg
  have hi : Integrable (fun x => g x - (deriv F x)^2) mu := h2.sub hF.dmem.integrable_sq
  have := isOpen_univ.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := mu)
    (f := fun x => g x - (deriv F x)^2) (hi.locallyIntegrable.locallyIntegrableOn _) (fun φ hφ hc _ => ?_)
  · filter_upwards [this] with x hx
    have := hx (mem_univ x); linarith
  · have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
    have hV := V_C1 hφ1 hc
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hφ.continuous
    have hb := bdd_top hV.lac.aesm (Eventually.of_forall hC)
    have e1 := tendsto_nhds_unique (h4 φ ⟨hV.en_lt, hb⟩) (carre_lim hF hV hb)
    simp only [smul_eq_mul, mul_sub]
    have i1 : Integrable (fun x => φ x * g x) mu := h2.bdd_mul hV.lac.aesm (Eventually.of_forall hC)
    have i2 : Integrable (fun x => φ x * (deriv F x)^2) mu :=
      hF.dmem.integrable_sq.bdd_mul hV.lac.aesm (Eventually.of_forall hC)
    rw [integral_sub i1 i2, sub_eq_zero]
    convert e1 using 3 <;> ring

lemma LC_of_lip {F : ℝ → ℝ} (hF : LipschitzWith 1 F) (hc : HasCompactSupport F) :
    IsLC mu En F ∧ IsL mu En F := by
  have hV := V_lip hF hc
  have h := carre_V hV EventuallyEq.rfl
  have h2 : (fun x => (deriv F x)^2) ≤ᵐ[mu] 1 := Eventually.of_forall fun x => by
    have : |deriv F x| ≤ 1 := by simpa using norm_deriv_le_of_lipschitz (x₀ := x) hF
    simpa using (sq_le_one_iff_abs_le_one _).mpr this
  exact ⟨⟨hF.continuous, _, h, h2⟩, _, h, h2⟩

lemma lip_of_LC {ψ : ℝ → ℝ} (h : IsLC mu En ψ) : LipschitzWith 1 ψ := by
  obtain ⟨hc, g, hg, hg1⟩ := h
  obtain ⟨F, hF, hFe⟩ := exists_rep hg.1
  have hψ : LAC ψ := hF.lac.congr_off fun x hx => by
    have h' : F =ᵐ[volume] ψ := ae_iff_vol.mp hFe
    exact Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae h') isOpen_compl_singleton hF.lac.contOn
      hc.continuousOn hx
  have hV : V ψ := ⟨hψ, mem_of_En hg.1, by
    refine (memLp_congr_ae ?_).mp hF.dmem
    rw [Filter.EventuallyEq, ae_iff_vol]
    filter_upwards [ae0] with x hx using LAC.deriv_congr (fun y hy => hF.lac.eq_of_ae hψ hFe hy) hx⟩
  have hd : ∀ᵐ x, ‖deriv ψ x‖ ≤ 1 := by
    rw [← ae_iff_vol]
    filter_upwards [carre_unique hV hg, hg1] with x h1 h2
    rw [h1] at h2; exact (sq_le_one_iff_abs_le_one _).mp (by simpa using h2)
  have k1 : ∀ a b : ℝ, 0 < a * b → |ψ b - ψ a| ≤ |b - a| := by
    intro a b hab
    rw [← hψ.ftc hab, ← Real.norm_eq_abs]
    have := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := a) (b := b) (f := deriv ψ) (C := 1)
      (by filter_upwards [hd] with x hx _ using hx)
    simpa using this
  -- extend to one endpoint zero
  have k2 : ∀ b : ℝ, |ψ b - ψ 0| ≤ |b| := by
    intro b
    by_cases hb : b = 0
    · simp [hb]
    have t1 : Tendsto (fun s : ℝ => |ψ b - ψ (s * b)|) (𝓝[>] 0) (𝓝 |ψ b - ψ (0 * b)|) :=
      ((continuous_const.sub (hc.comp (continuous_id.mul continuous_const))).abs.tendsto 0).mono_left nhdsWithin_le_nhds
    have t2 : Tendsto (fun s : ℝ => |b - s * b|) (𝓝[>] 0) (𝓝 |b - 0 * b|) :=
      ((continuous_const.sub (continuous_id.mul continuous_const)).abs.tendsto 0).mono_left nhdsWithin_le_nhds
    simp only [zero_mul, sub_zero] at t1 t2
    refine le_of_tendsto_of_tendsto t1 t2 ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact k1 _ _ (by rw [mul_assoc]; exact mul_pos hs (mul_self_pos.mpr hb))
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  rcases lt_or_ge 0 (y * x) with h | h
  · exact k1 _ _ h
  · have h1 := k2 x
    have h2 := k2 y
    have : |x - y| = |x| + |y| := by
      rcases mul_nonpos_iff.mp h with ⟨a, b⟩ | ⟨a, b⟩
      · rw [abs_of_nonpos b, abs_of_nonneg a, abs_of_nonpos (by linarith)]; ring
      · rw [abs_of_nonneg b, abs_of_nonpos a, abs_of_nonneg (by linarith)]; ring
    rw [this]
    calc |ψ x - ψ y| = |(ψ x - ψ 0) - (ψ y - ψ 0)| := by ring_nf
      _ ≤ _ := (abs_sub _ _).trans (by linarith)

lemma dist_eq (x y : ℝ) : intrinsicDist mu En x y = edist x y := by
  unfold intrinsicDist
  apply le_antisymm
  · refine iSup₂_le fun ψ hψ => ?_
    have := lip_of_LC hψ
    rw [← Real.dist_eq, ← edist_dist, edist_comm x y]
    simpa using this y x
  · set R := |y - x|
    set F : ℝ → ℝ := fun z => max 0 (R - |z - x|)
    have hF : LipschitzWith 1 F := by
      apply LipschitzWith.of_dist_le_mul
      intro a b
      simp only [Real.dist_eq, NNReal.coe_one, one_mul, F]
      rw [max_comm 0, max_comm 0]
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      have := abs_abs_sub_abs_le_abs_sub (b - x) (a - x)
      calc _ = |(|b - x| - |a - x|)| := by ring_nf
        _ ≤ _ := this
        _ = |a - b| := by rw [abs_sub_comm]; ring_nf
    have hc : HasCompactSupport F := by
      apply HasCompactSupport.intro (isCompact_closedBall x R)
      intro z hz
      simp only [Metric.mem_closedBall, Real.dist_eq, not_le] at hz
      simp only [F]; exact max_eq_left (by linarith)
    refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun ψ (_ : IsLC mu En ψ) => ENNReal.ofReal |ψ y - ψ x|) F (LC_of_lip hF hc).1)
    have : |F y - F x| = |x - y| := by
      simp only [F, R, sub_self, abs_zero, sub_zero, max_self]
      rw [max_eq_right (abs_nonneg _)]; simp [abs_sub_comm]
    rw [this, edist_dist, Real.dist_eq]

lemma theta {S : ℝ → ℝ} (hS : IsTruncProfile S) (k : ℝ) (hk : 0 < k) : IsL mu En (fun x => Sk S k |x|) := by
  obtain ⟨h1, h2, h3, h4⟩ := hS
  have hl : LipschitzWith 1 S := lipschitzWith_of_nnnorm_deriv_le (h1.differentiable (by simp)) 
    (fun x => by rw [← NNReal.coe_le_coe]; simpa using h4 x)
  apply (LC_of_lip ?_ ?_).2
  · apply LipschitzWith.of_dist_le_mul
    intro a b
    simp only [Real.dist_eq, NNReal.coe_one, one_mul, Sk]
    have := hl.dist_le_mul (|a|/k) (|b|/k)
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at this
    rw [← mul_sub, abs_mul, abs_of_pos hk]
    calc k * |S (|a|/k) - S (|b|/k)| ≤ k * |(|a|/k - |b|/k)| := by gcongr
      _ = |(|a| - |b|)| := by rw [← sub_div, abs_div, abs_of_pos hk]; field_simp
      _ ≤ _ := abs_abs_sub_abs_le_abs_sub a b
  · apply HasCompactSupport.intro (isCompact_closedBall (0:ℝ) (3*k))
    intro z hz
    simp only [Metric.mem_closedBall, Real.dist_eq, not_le, sub_zero] at hz
    simp only [Sk]
    rw [h3, mul_zero]
    rw [abs_div, abs_abs, abs_of_pos hk, le_div_iff₀ hk]; exact hz.le

instance : mu.IsOpenPosMeasure := vol_ac.isOpenPosMeasure

/-- a truncation profile exists -/
noncomputable def pp (x : ℝ) : ℝ := (max 0 x)^2
lemma pp_deriv (x : ℝ) : HasDerivAt pp (2 * max 0 x) x := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [max_eq_left h.le, mul_zero]
    refine (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with y hy
    simp [pp, max_eq_left (le_of_lt hy)]
  · subst h
    simp only [max_self, mul_zero]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, smul_zero, sub_zero]
    have h0 : pp 0 = 0 := by simp [pp]
    rw [h0]; simp only [sub_zero]
    have : (fun h : ℝ => pp h) =O[𝓝 0] fun h => h^2 := by
      apply Asymptotics.IsBigO.of_bound 1
      refine Eventually.of_forall fun y => ?_
      simp only [pp, Real.norm_eq_abs, abs_pow, one_mul]
      have : |max 0 y| ≤ |y| := by
        rcases le_total 0 y with h | h
        · rw [max_eq_right h]
        · rw [max_eq_left h, abs_zero]; exact abs_nonneg _
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    exact this.trans_isLittleO (Asymptotics.isLittleO_pow_id one_lt_two)
  · rw [max_eq_right h.le]
    have := hasDerivAt_pow 2 x
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at this
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h] with y hy
    simp [pp, max_eq_right (le_of_lt hy)]

noncomputable def qq (x : ℝ) : ℝ := (pp (x-1) - 2 * pp (x-2) + pp (x-3))/2
noncomputable def S0 (x : ℝ) : ℝ := 1 - qq x - qq (-x)
noncomputable def qd (x : ℝ) : ℝ := (2*max 0 (x-1) - 2 * (2*max 0 (x-2)) + 2*max 0 (x-3))/2
lemma qq_deriv (x : ℝ) : HasDerivAt qq (qd x) x := by
  have h : ∀ c : ℝ, HasDerivAt (fun x => pp (x - c)) (2 * max 0 (x-c)) x := fun c => by
    have := (pp_deriv (x-c)).comp x ((hasDerivAt_id x).sub_const c)
    rw [mul_one] at this; exact this
  exact (((h 1).sub ((h 2).const_mul 2)).add (h 3)).div_const 2
lemma S0_deriv (x : ℝ) : HasDerivAt S0 (- qd x + qd (-x)) x := by
  have := ((hasDerivAt_const x (1:ℝ)).sub (qq_deriv x)).sub ((qq_deriv (-x)).comp x (hasDerivAt_neg x))
  refine this.congr_deriv ?_
  ring
lemma qd_cont : Continuous qd := by unfold qd; fun_prop

lemma S0_prof : IsTruncProfile S0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [contDiff_one_iff_deriv]
    refine ⟨fun x => (S0_deriv x).differentiableAt, ?_⟩
    have : deriv S0 = fun x => - qd x + qd (-x) := funext fun x => (S0_deriv x).deriv
    rw [this]; exact qd_cont.neg.add (qd_cont.comp continuous_neg)
  · intro r hr
    obtain ⟨h1, h2⟩ := abs_le.mp hr
    simp only [S0, qq, pp]
    rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · intro r hr
    simp only [S0, qq, pp]
    rcases le_abs.mp hr with h | h
    · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
        max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith),
        max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]; ring
  · intro r
    rw [(S0_deriv r).deriv]
    have h1 : ∀ x, 0 ≤ qd x ∧ qd x ≤ 1 ∧ (x ≤ 0 → qd x = 0) := by
      intro x
      simp only [qd]
      refine ⟨?_, ?_, ?_⟩
      · rcases max_cases 0 (x-1) with h | h <;> rcases max_cases 0 (x-2) with h' | h' <;>
          rcases max_cases 0 (x-3) with h'' | h'' <;> linarith
      · rcases max_cases 0 (x-1) with h | h <;> rcases max_cases 0 (x-2) with h' | h' <;>
          rcases max_cases 0 (x-3) with h'' | h'' <;> linarith
      · intro hx
        rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]; ring
    obtain ⟨a1, a2, a3⟩ := h1 r
    obtain ⟨b1, b2, b3⟩ := h1 (-r)
    rw [abs_le]; constructor <;> linarith

end Bes

namespace Bes
open MeasureTheory Filter Topology Set BERicci.Gamma
open scoped ENNReal ContDiff

lemma eLp2 {ν : Measure ℝ} {u : ℝ → ℝ} (hu : MemLp u 2 ν) :
    eLpNorm u 2 ν = ENNReal.ofReal √(∫ x, (u x)^2 ∂ν) := by
  rw [hu.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  congr 1
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat, sq_abs]
  rw [Real.sqrt_eq_rpow]; norm_num

lemma sq_add_le' (a b : ℝ) : (a+b)^2 ≤ 2*a^2+2*b^2 := by nlinarith [sq_nonneg (a-b)]

lemma int_sq_add {ν : Measure ℝ} {u v : ℝ → ℝ} (hu : MemLp u 2 ν) (hv : MemLp v 2 ν) :
    ∫ x, (u x + v x)^2 ∂ν ≤ 2 * ∫ x, (u x)^2 ∂ν + 2 * ∫ x, (v x)^2 ∂ν := by
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hu.integrable_sq.const_mul 2) (hv.integrable_sq.const_mul 2)]
  exact integral_mono (hu.add hv).integrable_sq
    ((hu.integrable_sq.const_mul 2).add (hv.integrable_sq.const_mul 2)) fun x => sq_add_le' _ _

/-- closeness in the form norm -/
def Cl (F H : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∫ x, (F x - H x)^2 ∂mu < ε ∧ ∫ x, (deriv F x - deriv H x)^2 ∂mu < ε

lemma Cl.trans {F H K : ℝ → ℝ} {ε : ℝ} (hF : V F) (hH : V H) (hK : V K) (h1 : Cl F H (ε/4)) (h2 : Cl H K (ε/4)) :
    Cl F K ε := by
  constructor
  · have := int_sq_add (hF.mem.sub hH.mem) (hH.mem.sub hK.mem)
    simp only [Pi.sub_apply, sub_add_sub_cancel] at this
    linarith [h1.1, h2.1]
  · have := int_sq_add (hF.dmem.sub hH.dmem) (hH.dmem.sub hK.dmem)
    simp only [Pi.sub_apply, sub_add_sub_cancel] at this
    linarith [h1.2, h2.2]

lemma step1 {F : ℝ → ℝ} (hF : V F) {ε : ℝ} (hε : 0 < ε) : ∃ H, V H ∧ (∃ C, ∀ x, |H x| ≤ C) ∧ Cl F H ε := by
  have t1 : Tendsto (fun n : ℕ => ∫ x, (F x - trunc n F x)^2 ∂mu) atTop (𝓝 (∫ x, (0:ℝ) ∂mu)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => (F x)^2)
      (fun n => (hF.lac.aesm.sub (trunc_V hF n).1.lac.aesm).pow 2) hF.mem.integrable_sq (fun n => ?_) ?_
    · refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_pow, ← sq_abs (F x)]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      simp only [trunc]
      have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
      rcases max_cases (-(n:ℝ)) (min (F x) n) with h | h <;> rcases min_cases (F x) (n:ℝ) with h' | h' <;>
        rcases abs_cases (F x) with h'' | h'' <;> rw [abs_le] <;> constructor <;> linarith
    · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt |F x|
      filter_upwards [eventually_ge_atTop N] with n hn
      have h1 : |F x| < n := hN.trans_le (by exact_mod_cast hn)
      have := abs_lt.mp h1
      simp only [trunc]
      rw [min_eq_left this.2.le, max_eq_right this.1.le]; simp
  have t2 : Tendsto (fun n : ℕ => ∫ x, (deriv F x - deriv (trunc n F) x)^2 ∂mu) atTop (𝓝 (∫ x, (0:ℝ) ∂mu)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => 4 * (deriv F x)^2)
      (fun n => ((dmeas _).sub (dmeas _)).pow 2) (hF.dmem.integrable_sq.const_mul 4) (fun n => ?_) ?_
    · filter_upwards [(trunc_V hF n).2.2] with x hx
      rw [Real.norm_eq_abs, abs_pow]
      have : |deriv F x - deriv (trunc n F) x| ≤ 2 * |deriv F x| := (abs_sub _ _).trans (by linarith)
      calc _ ≤ (2 * |deriv F x|)^2 := by gcongr
        _ = _ := by rw [mul_pow, sq_abs]; ring
    · filter_upwards [ae_iff_vol.mpr ae0] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [trunc_deriv_ev hF hx] with n hn; rw [hn]; simp
  simp only [integral_zero] at t1 t2
  obtain ⟨n, h1, h2⟩ := ((t1.eventually (gt_mem_nhds hε)).and (t2.eventually (gt_mem_nhds hε))).exists
  refine ⟨trunc n F, (trunc_V hF n).1, ⟨n, fun x => ?_⟩, h1, h2⟩
  simp only [trunc, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]) (min_le_right _ _)⟩

noncomputable def lo (n : ℝ) (x : ℝ) : ℝ := min 1 (max 0 (n*|x| - 1))
noncomputable def hi (n : ℝ) (x : ℝ) : ℝ := min 1 (max 0 (2 - |x|/n))

lemma clamp_lip : LipschitzWith 1 (fun r : ℝ => min 1 (max 0 r)) := (LipschitzWith.id.const_max 0).const_min 1

lemma lo_lip {n : ℝ} (hn : 0 < n) : LipschitzWith ⟨n, hn.le⟩ (lo n) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  refine (clamp_lip.dist_le_mul _ _).trans ?_
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  change _ ≤ n * _
  calc _ = |n * (|a| - |b|)| := by ring_nf
    _ = n * |(|a| - |b|)| := by rw [abs_mul, abs_of_pos hn]
    _ ≤ _ := mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub a b) hn.le

lemma hi_lip {n : ℝ} (hn : 0 < n) : LipschitzWith ⟨1/n, by positivity⟩ (hi n) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  refine (clamp_lip.dist_le_mul _ _).trans ?_
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  change _ ≤ (1/n) * _
  calc _ = |(1/n) * (|b| - |a|)| := by ring_nf
    _ = (1/n) * |(|b| - |a|)| := by rw [abs_mul, abs_of_pos (by positivity : 0 < 1/n)]
    _ ≤ _ := by rw [abs_sub_comm a b]; exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub b a) (by positivity)

lemma lo_mem (n x : ℝ) : 0 ≤ lo n x ∧ lo n x ≤ 1 := ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
lemma hi_mem (n x : ℝ) : 0 ≤ hi n x ∧ hi n x ≤ 1 := ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

lemma lo_one {n x : ℝ} (hn : 0 < n) (h : 2/n ≤ |x|) : lo n x = 1 := by
  rw [div_le_iff₀ hn] at h
  exact min_eq_left (le_max_of_le_right (by linarith))
lemma lo_zero {n x : ℝ} (hn : 0 < n) (h : |x| ≤ 1/n) : lo n x = 0 := by
  rw [le_div_iff₀ hn] at h
  rw [lo, max_eq_left (by linarith)]; simp
lemma hi_one {n x : ℝ} (hn : 0 < n) (h : |x| ≤ n) : hi n x = 1 :=
  min_eq_left (le_max_of_le_right (by have : |x|/n ≤ 1 := (div_le_one hn).mpr h; linarith))
lemma hi_zero {n x : ℝ} (hn : 0 < n) (h : 2*n ≤ |x|) : hi n x = 0 := by
  rw [← le_div_iff₀ hn] at h
  rw [hi, max_eq_left (by linarith)]; simp

lemma lo_deriv {n : ℝ} (hn : 0 < n) (x : ℝ) : (deriv (lo n) x)^2 ≤ (Icc (-(2/n)) (2/n)).indicator (fun _ => n^2) x := by
  by_cases hx : x ∈ Icc (-(2/n)) (2/n)
  · rw [indicator_of_mem hx, ← sq_abs]
    have := norm_deriv_le_of_lipschitz (x₀ := x) (lo_lip hn)
    have h2 : |deriv (lo n) x| ≤ n := this
    gcongr
  · rw [indicator_of_notMem hx]
    have h1 : 2/n < |x| := by
      by_contra h; push Not at h; exact hx (abs_le.mp h)
    have : lo n =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds h1)] with y hy
      exact lo_one hn (le_of_lt hy)
    rw [this.deriv_eq]; simp

lemma mu_Icc {r : ℝ} (hr : 0 ≤ r) : (mu (Icc (-r) r)).toReal ≤ 2 * r^3 := by
  have h : mu (Icc (-r) r) ≤ ENNReal.ofReal (2*r^3) := by
    rw [mu, withDensity_apply _ measurableSet_Icc]
    calc ∫⁻ x in Icc (-r) r, ENNReal.ofReal (x^2) ≤ ∫⁻ x in Icc (-r) r, ENNReal.ofReal (r^2) := by
          apply setLIntegral_mono measurable_const
          intro x hx
          apply ENNReal.ofReal_le_ofReal; nlinarith [hx.1, hx.2]
      _ = ENNReal.ofReal (2*r^3) := by
          rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (sq_nonneg r)]; ring_nf
  calc _ ≤ (ENNReal.ofReal (2*r^3)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    _ = _ := ENNReal.toReal_ofReal (by positivity)

lemma lip_mul_V {F χ : ℝ → ℝ} {K : NNReal} (hF : V F) (hχ : LipschitzWith K χ) (hb : ∀ x, |χ x| ≤ 1) : V (χ * F) := by
  have hl := LAC.of_lip hχ
  have b1 : MemLp χ ⊤ mu := bdd_top hl.aesm (Eventually.of_forall hb)
  have b2 : MemLp (deriv χ) ⊤ mu := bdd_top (C := K) (dmeas _) (Eventually.of_forall fun x => norm_deriv_le_of_lipschitz hχ)
  refine ⟨hl.mul hF.lac, hF.mem.mul (r := 2) b1, ?_⟩
  rw [memLp_congr_ae (hl.dmul hF.lac)]
  exact (hF.mem.mul (r := 2) b2).add (hF.dmem.mul (r := 2) b1)

lemma step2 {F : ℝ → ℝ} (hF : V F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ H, V H ∧ (∃ C, ∀ x, |H x| ≤ C) ∧ (∃ r R, 0 < r ∧ r < R ∧ ∀ x, |x| ≤ r ∨ R ≤ |x| → H x = 0) ∧ Cl F H ε := by
  let N : ℕ → ℝ := fun n => (n:ℝ)+1
  have hN : ∀ n, 0 < N n := fun n => by positivity
  have hNt : Tendsto N atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  let H : ℕ → ℝ → ℝ := fun n => lo (N n) * (hi (N n) * F)
  have hb1 : ∀ n x, |lo (N n) x| ≤ 1 := fun n x => abs_le.mpr ⟨by linarith [(lo_mem (N n) x).1], (lo_mem (N n) x).2⟩
  have hb2 : ∀ n x, |hi (N n) x| ≤ 1 := fun n x => abs_le.mpr ⟨by linarith [(hi_mem (N n) x).1], (hi_mem (N n) x).2⟩
  have hV1 : ∀ n, V (hi (N n) * F) := fun n => lip_mul_V hF (hi_lip (hN n)) (hb2 n)
  have hV : ∀ n, V (H n) := fun n => lip_mul_V (hV1 n) (lo_lip (hN n)) (hb1 n)
  have ev : ∀ x : ℝ, x ≠ 0 → ∀ᶠ n in atTop, lo (N n) x = 1 ∧ hi (N n) x = 1 := by
    intro x hx
    have hx' : 0 < |x| := abs_pos.mpr hx
    filter_upwards [hNt.eventually_ge_atTop (2/|x|), hNt.eventually_ge_atTop |x|] with n h1 h2
    refine ⟨lo_one (hN n) ?_, hi_one (hN n) h2⟩
    rw [div_le_iff₀ (hN n)]; rw [div_le_iff₀ hx'] at h1; linarith
  have hprod : ∀ n x, |1 - lo (N n) x * hi (N n) x| ≤ 1 := fun n x => by
    have := lo_mem (N n) x; have := hi_mem (N n) x
    rw [abs_le]; constructor <;> nlinarith [mul_nonneg (lo_mem (N n) x).1 (hi_mem (N n) x).1, mul_le_one₀ (lo_mem (N n) x).2 (hi_mem (N n) x).1 (hi_mem (N n) x).2]
  have dom : ∀ u : ℝ → ℝ, MemLp u 2 mu → 
      Tendsto (fun n => ∫ x, ((1 - lo (N n) x * hi (N n) x) * u x)^2 ∂mu) atTop (𝓝 0) := by
    intro u hu
    have : Tendsto (fun n => ∫ x, ((1 - lo (N n) x * hi (N n) x) * u x)^2 ∂mu) atTop (𝓝 (∫ x, (0:ℝ) ∂mu)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => (u x)^2) (fun n => ?_) hu.integrable_sq (fun n => ?_) ?_
      · exact (((continuous_const.sub ((lo_lip (hN n)).continuous.mul (hi_lip (hN n)).continuous)).aestronglyMeasurable).mul hu.1).pow 2
      · refine Eventually.of_forall fun x => ?_
        rw [Real.norm_eq_abs, abs_pow, ← sq_abs (u x), abs_mul]
        gcongr
        exact mul_le_of_le_one_left (abs_nonneg _) (hprod n x)
      · filter_upwards [ae_iff_vol.mpr ae0] with x hx
        apply tendsto_const_nhds.congr'
        filter_upwards [ev x hx] with n hn
        rw [hn.1, hn.2]; simp
    simpa using this
  have t1 : Tendsto (fun n => ∫ x, (F x - H n x)^2 ∂mu) atTop (𝓝 0) := by
    refine (dom F hF.mem).congr fun n => ?_
    congr 1; ext x; simp only [H, Pi.mul_apply]; ring
  have bnd : ∀ n, ∫ x, (deriv F x - deriv (H n) x)^2 ∂mu ≤
      3 * ∫ x, ((1 - lo (N n) x * hi (N n) x) * deriv F x)^2 ∂mu + 3 * (16 * C^2 / N n) + 3 * ((1/N n)^2 * ∫ x, (F x)^2 ∂mu) := by
    intro n
    set I := Icc (-(2/N n)) (2/N n)
    have hI : mu I ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
    have i1 : Integrable (fun x => ((1 - lo (N n) x * hi (N n) x) * deriv F x)^2) mu := by
      refine Integrable.mono' hF.dmem.integrable_sq 
        ((((continuous_const.sub ((lo_lip (hN n)).continuous.mul (hi_lip (hN n)).continuous)).aestronglyMeasurable).mul hF.dmem.1).pow 2) ?_
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_pow, ← sq_abs (deriv F x), abs_mul]
      gcongr
      exact mul_le_of_le_one_left (abs_nonneg _) (hprod n x)
    have i2 : Integrable (I.indicator (fun _ => (N n)^2 * C^2)) mu :=
      (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const hI)
    have i3 : Integrable (fun x => (1/N n)^2 * (F x)^2) mu := hF.mem.integrable_sq.const_mul _
    have e2 : ∫ x, I.indicator (fun _ => (N n)^2 * C^2) x ∂mu ≤ 16 * C^2 / N n := by
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Measure.real]
      have := mu_Icc (r := 2/N n) (by have := hN n; positivity)
      calc _ ≤ (2 * (2/N n)^3) * ((N n)^2 * C^2) := by gcongr
        _ = _ := by have := (hN n).ne'; field_simp; ring
    have e3 : ∫ x, (1/N n)^2 * (F x)^2 ∂mu = (1/N n)^2 * ∫ x, (F x)^2 ∂mu := integral_const_mul _ _
    calc _ ≤ ∫ x, (3 * ((1 - lo (N n) x * hi (N n) x) * deriv F x)^2 + 3 * I.indicator (fun _ => (N n)^2 * C^2) x
          + 3 * ((1/N n)^2 * (F x)^2)) ∂mu := by
          refine integral_mono_ae (hF.dmem.sub (hV n).dmem).integrable_sq 
            (((i1.const_mul 3).add (i2.const_mul 3)).add (i3.const_mul 3)) ?_
          filter_upwards [(LAC.of_lip (lo_lip (hN n))).dmul (hV1 n).lac, (LAC.of_lip (hi_lip (hN n))).dmul hF.lac] with x h1 h2
          have h3 : deriv (H n) x = deriv (lo (N n)) x * (hi (N n) x * F x) + 
              lo (N n) x * (deriv (hi (N n)) x * F x + hi (N n) x * deriv F x) := by rw [h1, h2]; rfl
          simp only [h3]
          have d1 : (deriv (lo (N n)) x * (hi (N n) x * F x))^2 ≤ I.indicator (fun _ => (N n)^2 * C^2) x := by
            have := lo_deriv (hN n) x
            have a1 : (hi (N n) x * F x)^2 ≤ C^2 := by
              rw [← sq_abs, abs_mul]; gcongr
              exact (mul_le_of_le_one_left (abs_nonneg _) (hb2 n x)).trans (hC x)
            rw [mul_pow]
            by_cases hx : x ∈ I
            · rw [indicator_of_mem hx] at this ⊢; gcongr
            · rw [indicator_of_notMem hx] at this ⊢
              have : (deriv (lo (N n)) x)^2 = 0 := le_antisymm this (sq_nonneg _)
              rw [this]; simp
          have d2 : (lo (N n) x * (deriv (hi (N n)) x * F x))^2 ≤ (1/N n)^2 * (F x)^2 := by
            have := norm_deriv_le_of_lipschitz (x₀ := x) (hi_lip (hN n))
            have h2 : |deriv (hi (N n)) x| ≤ 1/N n := this
            rw [← mul_pow, ← sq_abs, abs_mul, abs_mul, ← sq_abs (1/N n * F x), abs_mul (1/N n), abs_of_pos (by have := hN n; positivity : 0 < 1/N n)]
            refine pow_le_pow_left₀ (by positivity) ?_ 2
            exact (mul_le_of_le_one_left (by positivity) (hb1 n x)).trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
          have : ∀ a b c : ℝ, (a - b - c)^2 ≤ 3*a^2+3*b^2+3*c^2 := fun a b c => by
            nlinarith [sq_nonneg (a+b), sq_nonneg (a+c), sq_nonneg (b-c)]
          have := this ((1 - lo (N n) x * hi (N n) x) * deriv F x) (deriv (lo (N n)) x * (hi (N n) x * F x)) (lo (N n) x * (deriv (hi (N n)) x * F x))
          calc _ = ((1 - lo (N n) x * hi (N n) x) * deriv F x - (deriv (lo (N n)) x * (hi (N n) x * F x)) - (lo (N n) x * (deriv (hi (N n)) x * F x)))^2 := by ring
            _ ≤ _ := by linarith
      _ ≤ _ := by
          have q1 := integral_add ((i1.const_mul 3).add (i2.const_mul 3)) (i3.const_mul 3)
          have q2 := integral_add (i1.const_mul 3) (i2.const_mul 3)
          simp only [Pi.add_apply] at q1 q2
          rw [q1, q2, integral_const_mul, integral_const_mul, integral_const_mul, e3]
          linarith
  have t2 : Tendsto (fun n => ∫ x, (deriv F x - deriv (H n) x)^2 ∂mu) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => integral_nonneg fun x => sq_nonneg _) bnd ?_
    have a1 := (dom _ hF.dmem).const_mul 3
    have a2 : Tendsto (fun n => 3 * (16 * C^2 / N n)) atTop (𝓝 (3*0)) := (hNt.const_div_atTop _).const_mul 3
    have a3 : Tendsto (fun n => 3 * ((1/N n)^2 * ∫ x, (F x)^2 ∂mu)) atTop (𝓝 (3*(0^2 * ∫ x, (F x)^2 ∂mu))) :=
      (((hNt.const_div_atTop 1).pow 2).mul_const _).const_mul 3
    simpa using (a1.add a2).add a3
  obtain ⟨n, h1, h2⟩ := ((t1.eventually (gt_mem_nhds hε)).and (t2.eventually (gt_mem_nhds hε))).exists
  have hn1 : 1 ≤ N n := by simp only [N]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  refine ⟨H n, hV n, ⟨C, fun x => ?_⟩, ⟨1/N n, 2*N n, by have := hN n; positivity, ?_, ?_⟩, h1, h2⟩
  · simp only [H, Pi.mul_apply, abs_mul]
    calc _ ≤ 1 * (1 * |F x|) := by gcongr; exact hb1 n x; exact hb2 n x
      _ ≤ C := by simpa using hC x
  · have : 1/N n ≤ 1 := (div_le_one (hN n)).mpr hn1
    linarith
  · rintro x (hx | hx)
    · simp only [H, Pi.mul_apply]; rw [lo_zero (hN n) hx, zero_mul]
    · simp only [H, Pi.mul_apply]; rw [hi_zero (hN n) hx]; simp

end Bes

namespace Bes
open MeasureTheory Filter Topology Set BERicci.Gamma
open scoped ENNReal ContDiff

lemma cs_ioc {u : ℝ → ℝ} (hu : MemLp u 2 volume) (a b : ℝ) :
    (∫ t in a..b, u t)^2 ≤ |b - a| * ∫ t, (u t)^2 := by
  have key : ∀ a b : ℝ, a ≤ b → (∫ t in a..b, u t)^2 ≤ (b - a) * ∫ t, (u t)^2 := by
    intro a b hab
    rcases hab.eq_or_lt with rfl | hlt
    · simp
    set L := b - a
    have hL : 0 < L := by simp only [L]; linarith
    rw [intervalIntegral.integral_of_le hab]
    set J := ∫ t in Ioc a b, u t
    have hr : MemLp u 2 (volume.restrict (Ioc a b)) := hu.restrict _
    have i1 : Integrable u (volume.restrict (Ioc a b)) := hr.integrable (by norm_num)
    have i2 : Integrable (fun t => (u t)^2) (volume.restrict (Ioc a b)) := hr.integrable_sq
    have h0 : 0 ≤ ∫ t in Ioc a b, (L * u t - J)^2 := integral_nonneg fun t => sq_nonneg _
    have e : ∫ t in Ioc a b, (L * u t - J)^2 = L^2 * (∫ t in Ioc a b, (u t)^2) - 2*L*J*J + L * J^2 := by
      have q1 := integral_sub (i2.const_mul (L^2)) (i1.const_mul (2*L*J))
      have q2 := integral_add ((i2.const_mul (L^2)).sub (i1.const_mul (2*L*J))) (integrable_const (J^2))
      simp only [Pi.sub_apply] at q1 q2
      calc _ = ∫ t in Ioc a b, (L^2 * (u t)^2 - 2*L*J*u t + J^2) := by congr 1; ext t; ring
        _ = _ := by
          rw [q2, q1, integral_const_mul, integral_const_mul, setIntegral_const, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal hL.le]; simp only [smul_eq_mul]; rfl
    have h2 : ∫ t in Ioc a b, (u t)^2 ≤ ∫ t, (u t)^2 :=
      setIntegral_le_integral hu.integrable_sq (Eventually.of_forall fun t => sq_nonneg _)
    rw [e] at h0
    have h3 : 0 ≤ L * (L * (∫ t in Ioc a b, (u t)^2) - J^2) := by nlinarith
    have h4 := nonneg_of_mul_nonneg_right h3 hL
    nlinarith
  rcases le_total a b with h | h
  · rw [abs_of_nonneg (by linarith)]; exact key a b h
  · rw [abs_sub_comm, abs_of_nonneg (by linarith), intervalIntegral.integral_symm, neg_sq]; exact key b a h

set_option maxHeartbeats 1600000 in
lemma step3 {H : ℝ → ℝ} (hH : V H) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hz : ∀ x, |x| ≤ r ∨ R ≤ |x| → H x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ K, ContDiff ℝ 1 K ∧ HasCompactSupport K ∧ Cl H K ε := by
  have hR : 0 < R := hr.trans hrR
  set G := deriv H with hG
  -- G is in L²(dx)
  have hGz : ∀ x, |x| < r → G x = 0 := by
    intro x hx
    have : H =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hx)] with y hy
      exact hz y (Or.inl (le_of_lt hy))
    rw [hG, this.deriv_eq]; simp
  have hGv : MemLp G 2 volume := by
    rw [memLp_two_iff_integrable_sq (aesm_iff.mp hH.dmem.1)]
    refine Integrable.mono' ((integrable_mu.mp hH.dmem.integrable_sq).const_mul ((r^2)⁻¹)) ((aesm_iff.mp hH.dmem.1).pow 2) ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change (G x)^2 ≤ (r^2)⁻¹ * (x^2 * (G x)^2)
    rcases lt_or_ge |x| r with h | h
    · rw [hGz x h]; simp
    · have : r^2 ≤ x^2 := by rw [← sq_abs x]; gcongr
      rw [← mul_assoc]
      have : 1 ≤ (r^2)⁻¹ * x^2 := by rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]; linarith
      nlinarith [sq_nonneg (G x)]
  -- the cutoff
  set χ : ℝ → ℝ := fun x => S0 (R⁻¹ * x) * (1 - S0 (3 * r⁻¹ * x)) with hχ
  obtain ⟨s1, s2, s3, s4⟩ := S0_prof
  have cχ : ContDiff ℝ 1 χ := (s1.comp (contDiff_const.mul contDiff_id)).mul
    (contDiff_const.sub (s1.comp (contDiff_const.mul contDiff_id)))
  have χ1 : ∀ x, r ≤ |x| → |x| ≤ R → χ x = 1 := by
    intro x h1 h2
    simp only [hχ]
    rw [s2, s3]; ring
    · rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < r⁻¹), abs_of_pos (by norm_num : (0:ℝ) < 3), mul_assoc,
        ← div_eq_inv_mul]
      have : 1 ≤ |x|/r := (one_le_div hr).mpr h1
      linarith
    · rw [abs_mul, abs_of_pos (by positivity : 0 < R⁻¹), ← div_eq_inv_mul]; exact (div_le_one hR).mpr h2
  have χ0 : ∀ x, |x| ≤ r/3 → χ x = 0 := by
    intro x h
    simp only [hχ]
    rw [s2 (3 * r⁻¹ * x), sub_self, mul_zero]
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < r⁻¹), abs_of_pos (by norm_num : (0:ℝ) < 3)]
    calc 3 * r⁻¹ * |x| ≤ 3 * r⁻¹ * (r/3) := by gcongr
      _ = 1 := by field_simp
  have χ2 : ∀ x, 3*R ≤ |x| → χ x = 0 := by
    intro x h
    simp only [hχ]
    rw [s3 (R⁻¹ * x), zero_mul]
    rw [abs_mul, abs_of_pos (by positivity : 0 < R⁻¹), ← div_eq_inv_mul, le_div_iff₀ hR]; exact h
  have hcs : HasCompactSupport χ := by
    apply HasCompactSupport.intro (isCompact_closedBall (0:ℝ) (3*R))
    intro z hz
    simp only [Metric.mem_closedBall, Real.dist_eq, not_le, sub_zero] at hz
    exact χ2 z hz.le
  obtain ⟨M0, hM0⟩ := hcs.exists_bound_of_continuous cχ.continuous
  obtain ⟨M1, hM1⟩ := hcs.deriv.exists_bound_of_continuous (cχ.continuous_deriv (by simp))
  have hM0' : 0 ≤ M0 := (norm_nonneg _).trans (hM0 0)
  have hM1' : 0 ≤ M1 := (norm_nonneg _).trans (hM1 0)
  -- constant
  set A : ℝ := (2 * (M0^2 + M1^2) * (3*R+1) + 2 * M0^2) * (2 * (3*R)^3 + (3*R)^2) with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨δ, hδ, hδA⟩ : ∃ δ : ℝ, 0 < δ ∧ A * δ < ε := by
    refine ⟨ε / (A+1), by positivity, ?_⟩
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  obtain ⟨h, hhc, hh1, hh2, hh3⟩ := hGv.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num)
    (ε := ENNReal.ofReal √(δ/2)) (by simpa using hδ)
  have hdL : MemLp (G - h) 2 volume := hGv.sub hh3
  have hdI : ∫ x, (G x - h x)^2 < δ := by
    have := hh1
    rw [eLp2 hdL, ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    have := (Real.sqrt_le_sqrt_iff (by positivity)).mp this
    simp only [Pi.sub_apply] at this; linarith
  set d := ∫ x, (G x - h x)^2 with hd
  have hd0 : 0 ≤ d := integral_nonneg fun x => sq_nonneg _
  have hhLI : LI h := fun a b _ => hh2.intervalIntegrable a b
  set W := prim h (H 1) (H (-1)) with hW
  have hWl : LAC W := prim_lac hhLI _ _
  have hdiff : ∀ x, x ≠ 0 → (H x - W x)^2 ≤ (|x|+1) * d := by
    intro x hx
    rcases lt_or_gt_of_ne hx with h' | h'
    · have e : H x - W x = ∫ t in (-1:ℝ)..x, (G - h) t := by
        have q := intervalIntegral.integral_sub (LI_of_mem hH.dmem (-1) x (by linarith)) (hhLI (-1) x (by linarith))
        simp only [Pi.sub_apply]
        rw [q, hH.lac.ftc (by linarith)]
        simp only [hW, prim, not_lt.mpr h'.le, if_false]; ring
      rw [e]
      refine (cs_ioc hdL _ _).trans ?_
      gcongr
      · exact (abs_sub x (-1)).trans (by simp)
      · exact le_of_eq rfl
    · have e : H x - W x = ∫ t in (1:ℝ)..x, (G - h) t := by
        have q := intervalIntegral.integral_sub (LI_of_mem hH.dmem 1 x (by linarith)) (hhLI 1 x (by linarith))
        simp only [Pi.sub_apply]
        rw [q, hH.lac.ftc (by linarith)]
        simp only [hW, prim, h', if_true]; ring
      rw [e]
      refine (cs_ioc hdL _ _).trans ?_
      gcongr
      · exact (abs_sub x 1).trans (by simp)
      · exact le_of_eq rfl
  have hWd : ∀ x, x ≠ 0 → HasDerivAt W (h x) x := by
    intro x hx
    have k : ∀ c, HasDerivAt (fun x => ∫ t in c..x, h t) (h x) x := fun c =>
      intervalIntegral.integral_hasDerivAt_right (hh2.intervalIntegrable _ _) (hh2.stronglyMeasurableAtFilter _ _) hh2.continuousAt
    rcases lt_or_gt_of_ne hx with h' | h'
    · refine ((k (-1)).const_add (H (-1))).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds h'] with y hy
      simp [hW, prim, not_lt.mpr (le_of_lt hy)]
    · refine ((k 1).const_add (H 1)).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds h'] with y hy
      simp [hW, prim, hy]
  -- K
  set K : ℝ → ℝ := χ * W with hK
  have dχ : ∀ x, HasDerivAt χ (deriv χ x) x := fun x => (cχ.differentiable (by simp) x).hasDerivAt
  have hKd : ∀ x, x ≠ 0 → HasDerivAt K (deriv χ x * W x + χ x * h x) x := fun x hx => (dχ x).mul (hWd x hx)
  have K0 : ∀ x, |x| < r/3 → K =ᶠ[𝓝 x] fun _ => 0 := by
    intro x hx
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    simp [hK, χ0 y (le_of_lt hy)]
  have hKC : ContDiff ℝ 1 K := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = 0
    · subst hx
      exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq (K0 0 (by simpa using hr))
    · have hU : ContDiffOn ℝ 1 W {0}ᶜ := by
        rw [show (1:WithTop ℕ∞) = 0 + 1 by simp, contDiffOn_succ_iff_deriv_of_isOpen isOpen_compl_singleton]
        refine ⟨fun y hy => (hWd y hy).differentiableAt.differentiableWithinAt, by simp, ?_⟩
        rw [contDiffOn_zero]
        exact hh2.continuousOn.congr fun y hy => (hWd y hy).deriv
      exact cχ.contDiffAt.mul (hU.contDiffAt (isOpen_compl_singleton.mem_nhds hx))
  have hHχ : ∀ x, H x = χ x * H x := by
    intro x
    by_cases h1 : r ≤ |x|
    · by_cases h2 : |x| ≤ R
      · rw [χ1 x h1 h2, one_mul]
      · rw [hz x (Or.inr (by linarith)), mul_zero]
    · rw [hz x (Or.inl (by linarith)), mul_zero]
  have hHd : ∀ᵐ x, G x = deriv χ x * H x + χ x * G x := by
    filter_upwards [hH.lac.ae_diff] with x hx
    have := (dχ x).mul hx.hasDerivAt
    have e : χ * H = H := by ext y; exact (hHχ y).symm
    rw [e] at this
    exact this.deriv
  have hKcs : HasCompactSupport K := hcs.mul_right
  have hKV := V_C1 hKC hKcs
  have χout : ∀ x, x ∉ Icc (-(3*R)) (3*R) → χ x = 0 ∧ deriv χ x = 0 := by
    intro x hx
    have h1 : 3*R < |x| := by by_contra h; push Not at h; exact hx (abs_le.mp h)
    refine ⟨χ2 x h1.le, ?_⟩
    have : χ =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds h1)] with y hy
      exact χ2 y (le_of_lt hy)
    rw [this.deriv_eq]; simp
  set I := Icc (-(3*R)) (3*R)
  have hI : mu I ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
  have hIm : (mu I).toReal ≤ 2 * (3*R)^3 := mu_Icc (by positivity)
  -- majorant
  set maj : ℝ → ℝ := fun x => I.indicator (fun _ => 2 * (M0^2+M1^2) * ((3*R+1) * d)) x with hmaj
  have imaj : Integrable maj mu := (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const hI)
  have emaj : ∫ x, maj x ∂mu ≤ 2 * (3*R)^3 * (2 * (M0^2+M1^2) * ((3*R+1) * d)) := by
    rw [hmaj, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Measure.real]
    gcongr
  set mj2 : ℝ → ℝ := fun x => I.indicator (fun x => 2 * M0^2 * (G x - h x)^2) x with hmj2
  have i2v : Integrable (fun x => 2 * M0^2 * (G x - h x)^2) volume := hdL.integrable_sq.const_mul _
  have im2' : ∀ x, ‖x^2 * mj2 x‖ ≤ (3*R)^2 * (2 * M0^2 * (G x - h x)^2) := by
    intro x
    by_cases hx : x ∈ I
    · simp only [hmj2, indicator_of_mem hx]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have : x^2 ≤ (3*R)^2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hx) 2
      gcongr
    · simp only [hmj2, indicator_of_notMem hx]; simp; positivity
  have im2 : Integrable mj2 mu := by
    rw [integrable_mu]
    refine Integrable.mono' (i2v.const_mul ((3*R)^2)) ?_ (Eventually.of_forall im2')
    exact (by fun_prop : Continuous fun x : ℝ => x^2).aestronglyMeasurable.mul (i2v.1.indicator measurableSet_Icc)
  have em2 : ∫ x, mj2 x ∂mu ≤ (3*R)^2 * (2 * M0^2 * d) := by
    rw [int_mu]
    calc _ ≤ ∫ x, (3*R)^2 * (2 * M0^2 * (G x - h x)^2) :=
          integral_mono (integrable_mu.mp im2) (i2v.const_mul _) fun x => (le_abs_self _).trans (im2' x)
      _ = _ := by rw [integral_const_mul, integral_const_mul]
  have total : ∫ x, maj x ∂mu + ∫ x, mj2 x ∂mu < ε := by
    calc _ ≤ 2 * (3*R)^3 * (2 * (M0^2+M1^2) * ((3*R+1) * d)) + (3*R)^2 * (2 * M0^2 * d) := add_le_add emaj em2
      _ ≤ A * d := by
        have e : A * d - (2 * (3*R)^3 * (2 * (M0^2+M1^2) * ((3*R+1) * d)) + (3*R)^2 * (2 * M0^2 * d))
          = 2 * (M0^2 + M1^2) * (3*R+1) * (3*R)^2 * d + 2 * M0^2 * (2 * (3*R)^3) * d := by simp only [hA]; ring
        have : 0 ≤ 2 * (M0^2 + M1^2) * (3*R+1) * (3*R)^2 * d + 2 * M0^2 * (2 * (3*R)^3) * d := by positivity
        linarith
      _ ≤ A * δ := by gcongr
      _ < ε := hδA
  have mj2n : 0 ≤ ∫ x, mj2 x ∂mu := integral_nonneg fun x => by
    apply indicator_nonneg; intro x _; positivity
  have sqb : ∀ {a M : ℝ}, |a| ≤ M → a^2 ≤ M^2 := fun {a M} h => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  refine ⟨K, hKC, hKcs, ?_, ?_⟩
  · refine lt_of_le_of_lt (integral_mono_ae (hH.mem.sub hKV.mem).integrable_sq imaj ?_) (by linarith)
    filter_upwards [ae_iff_vol.mpr ae0] with x hx
    have e : H x - K x = χ x * (H x - W x) := by rw [mul_sub, ← hHχ]; rfl
    simp only [e, mul_pow]
    by_cases hI : x ∈ I
    · simp only [hmaj, indicator_of_mem hI]
      have h1 := hdiff x hx
      have h2 : |x| ≤ 3*R := abs_le.mpr hI
      have h3 := sqb (hM0 x)
      calc _ ≤ M0^2 * ((|x|+1) * d) := by gcongr
        _ ≤ M0^2 * ((3*R+1) * d) := by gcongr
        _ ≤ _ := by gcongr; nlinarith [sq_nonneg M0, sq_nonneg M1]
    · simp only [hmaj, indicator_of_notMem hI, (χout x hI).1]; simp
  · have im := imaj.add im2
    have q := integral_add imaj im2
    refine lt_of_le_of_lt (integral_mono_ae (hH.dmem.sub hKV.dmem).integrable_sq im ?_) (by simp only [Pi.add_apply]; linarith)
    filter_upwards [ae_iff_vol.mpr ae0, ae_iff_vol.mpr hHd] with x hx hx2
    have e : deriv H x - deriv K x = deriv χ x * (H x - W x) + χ x * (G x - h x) := by
      rw [(hKd x hx).deriv]; change G x - _ = _
      linear_combination hx2
    simp only [e, Pi.add_apply]
    refine (sq_add_le' _ _).trans ?_
    by_cases hI : x ∈ I
    · simp only [hmaj, hmj2, indicator_of_mem hI, mul_pow]
      have h1 := hdiff x hx
      have h2 : |x| ≤ 3*R := abs_le.mpr hI
      have h3 := sqb (hM0 x)
      have h4 := sqb (hM1 x)
      have a1 : (deriv χ x)^2 * (H x - W x)^2 ≤ M1^2 * ((3*R+1) * d) := by
        calc _ ≤ M1^2 * ((|x|+1) * d) := by gcongr
          _ ≤ _ := by gcongr
      have a2 : (χ x)^2 * (G x - h x)^2 ≤ M0^2 * (G x - h x)^2 := by gcongr
      have a3 : 0 ≤ M0^2 * ((3*R+1) * d) := by positivity
      have e : 2*(M0^2+M1^2)*((3*R+1)*d) = 2*(M0^2*((3*R+1)*d)) + 2*(M1^2*((3*R+1)*d)) := by ring
      rw [e]; linarith
    · simp only [hmaj, hmj2, indicator_of_notMem hI, (χout x hI).1, (χout x hI).2]; simp

def CC (K : ℝ → ℝ) : Prop := ContDiff ℝ 1 K ∧ HasCompactSupport K

lemma dense_CC {F : ℝ → ℝ} (hF : V F) {ε : ℝ} (hε : 0 < ε) : ∃ K, CC K ∧ Cl F K ε := by
  obtain ⟨F1, h1, ⟨C, hC⟩, c1⟩ := step1 hF (ε := ε/4) (by positivity)
  obtain ⟨F2, h2, -, ⟨r, R, hr, hR, hz⟩, c2⟩ := step2 h1 hC (ε := ε/4/4) (by positivity)
  obtain ⟨K, k1, k2, c3⟩ := step3 h2 hr hR hz (ε := ε/4/4) (by positivity)
  exact ⟨K, ⟨k1, k2⟩, c1.trans hF h1 (V_C1 k1 k2) (c2.trans h1 h2 (V_C1 k1 k2) c3)⟩

lemma upperReg : IsUpperRegular mu En := by
  refine ⟨{K | CC K}, fun K hK => (V_C1 hK.1 hK.2).en_lt, ?_, ?_⟩
  · intro f hf ε hε
    obtain ⟨F, hF, hFe⟩ := exists_rep hf
    obtain ⟨e, he0, he⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal e < ε := by
      obtain ⟨a, ha, hb⟩ := exists_between hε
      have hat : a ≠ ⊤ := (hb.trans_le le_top).ne
      exact ⟨a.toReal, ENNReal.toReal_pos ha.ne' hat, by rwa [ENNReal.ofReal_toReal hat]⟩
    obtain ⟨K, hK, c1, c2⟩ := dense_CC hF (ε := min e (e^2)) (by positivity)
    have hKV := V_C1 hK.1 hK.2
    refine ⟨K, hK, ?_, ?_⟩
    · rw [eLpNorm_congr_ae (hFe.symm.sub (EventuallyEq.refl _ K)), eLp2 (hF.mem.sub hKV.mem)]
      refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) he
      apply Real.sqrt_le_iff.mpr ⟨he0.le, ?_⟩
      exact (c1.le.trans (min_le_right _ _))
    · rw [En_congr (hFe.symm.sub (EventuallyEq.refl _ K)), (hF.sub hKV).en]
      refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) he
      refine le_trans (le_of_eq (integral_congr_ae ?_)) (c2.le.trans (min_le_left _ _))
      filter_upwards [hF.lac.dsub hKV.lac] with x hx; rw [hx]; rfl
  · rintro K hK
    have hKV := V_C1 hK.1 hK.2
    obtain ⟨C, hC⟩ := hK.2.exists_bound_of_continuous hK.1.continuous
    obtain ⟨C', hC'⟩ := hK.2.deriv.exists_bound_of_continuous (hK.1.continuous_deriv (by simp))
    have hcar := carre_V hKV EventuallyEq.rfl
    refine ⟨fun _ => K, fun _ x => |deriv K x|, fun _ => ⟨⟨_, hcar⟩, hK.1.continuous, C, hC⟩, 
      ⟨fun _ => hKV.mem, hKV.mem, by simp⟩, fun _ => ⟨(hK.1.continuous_deriv (by simp)).abs.upperSemicontinuous, C', fun x => by
        rw [abs_abs]; exact hC' x⟩, fun _ => ⟨_, hcar, Eventually.of_forall fun x => by rw [Real.sqrt_sq_eq_abs]⟩, ?_⟩
    simp only [sq_abs, limsup_const]
    exact (En_lac hKV.lac hKV.mem).ge

lemma ems {S : ℝ → ℝ} (hS : IsTruncProfile S) (hD : IsDirichletForm mu En) : IsEnergyMeasureSpace mu En S :=
  ⟨hD, strongLocal, inferInstance, ⟨fun x => |x|, continuous_abs, fun x => abs_nonneg x, fun k hk => theta hS k hk⟩, dist_eq⟩

lemma dirichlet (hd : ∀ f : ℝ → ℝ, MemLp f 2 mu → ∀ ε : ℝ≥0∞, 0 < ε → ∃ g : ℝ → ℝ, En g < ⊤ ∧ eLpNorm (f - g) 2 mu < ε) :
    IsDirichletForm mu En where
  ae_congr f g h := En_congr h
  top_of_not_memLp f h := by simp [En, h]
  smul c f := by
    by_cases hc : c = 0
    · subst hc
      have h0 : V (0:ℝ → ℝ) := V_C1 contDiff_const HasCompactSupport.zero
      have e : (0:ℝ) • f = 0 := by simp
      rw [e, h0.en]
      have : deriv (0:ℝ→ℝ) = 0 := by ext x; exact deriv_const x (0:ℝ)
      simp [this]
    · have key : ∀ (c : ℝ) (f : ℝ → ℝ), En f < ⊤ → En (c • f) = ENNReal.ofReal (c^2) * En f := by
        intro c f hf
        obtain ⟨F, hF, hFe⟩ := exists_rep hf
        rw [← En_congr hFe, ← En_congr (hFe.const_smul c), (hF.smul c).en, hF.en, ← ENNReal.ofReal_mul (sq_nonneg c), dsmul,
          ← integral_const_mul]
        congr 2; ext x; simp only [Pi.smul_apply, smul_eq_mul]; ring
      by_cases hf : En f < ⊤
      · exact key c f hf
      · rw [not_lt, top_le_iff] at hf
        rw [hf, ENNReal.mul_top (by simpa using hc)]
        by_contra h
        have h1 := key c⁻¹ (c • f) (lt_top_iff_ne_top.mpr h)
        rw [smul_smul, inv_mul_cancel₀ hc, one_smul, hf] at h1
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h h1.symm
  parallelogram f g := by
    have key : ∀ f g : ℝ → ℝ, En f < ⊤ → En g < ⊤ → En (f+g) + En (f-g) = 2 * En f + 2 * En g ∧ En (f+g) < ⊤ ∧ En (f-g) < ⊤ := by
      intro f g hf hg
      obtain ⟨F, hF, hFe⟩ := exists_rep hf
      obtain ⟨G, hG, hGe⟩ := exists_rep hg
      have pa := hF.add hG
      have ps := hF.sub hG
      rw [← En_congr hFe, ← En_congr hGe, ← En_congr (hFe.add hGe), ← En_congr (hFe.sub hGe)]
      refine ⟨?_, pa.en_lt, ps.en_lt⟩
      have n1 : ∀ u : ℝ → ℝ, 0 ≤ ∫ x, (deriv u x)^2 ∂mu := fun u => integral_nonneg fun x => sq_nonneg _
      rw [pa.en, ps.en, hF.en, hG.en, show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (n1 _) (n1 _),
        ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (n1 _)) (mul_nonneg (by norm_num) (n1 _)), ← integral_const_mul, ← integral_const_mul,
        ← integral_add pa.dmem.integrable_sq ps.dmem.integrable_sq,
        ← integral_add (hF.dmem.integrable_sq.const_mul 2) (hG.dmem.integrable_sq.const_mul 2)]
      congr 1
      apply integral_congr_ae
      filter_upwards [hF.lac.dadd hG.lac, hF.lac.dsub hG.lac] with x h1 h2
      rw [h1, h2]; simp only [Pi.add_apply, Pi.sub_apply]; ring
    by_cases h : En f < ⊤ ∧ En g < ⊤
    · exact (key f g h.1 h.2).1
    · have r : 2 * En f + 2 * En g = ⊤ := by
        rw [not_and_or, not_lt, not_lt, top_le_iff, top_le_iff] at h
        rcases h with h | h <;> simp [h]
      rw [r]
      by_contra hne
      have h1 : En (f+g) < ⊤ ∧ En (f-g) < ⊤ := by
        rw [← ne_eq, ← lt_top_iff_ne_top, ENNReal.add_lt_top] at hne; exact hne
      obtain ⟨-, k1, k2⟩ := key _ _ h1.1 h1.2
      have sm : ∀ u : ℝ → ℝ, En (2 • u) < ⊤ → En u < ⊤ := by
        intro u hu
        obtain ⟨U, hU, hUe⟩ := exists_rep hu
        have : ((1/2:ℝ) • U) =ᵐ[mu] u := by
          filter_upwards [hUe] with x hx; simp [hx]
        rw [← En_congr this]; exact (hU.smul _).en_lt
      apply h
      constructor
      · apply sm; convert k1 using 2; ext x; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, nsmul_eq_mul]; push_cast; ring
      · apply sm; convert k2 using 2; ext x; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, nsmul_eq_mul]; push_cast; ring
  lsc fs f h := En_lsc fs f h
  markov η hη h0 f := by
    by_cases hf : En f < ⊤
    · obtain ⟨F, hF, hFe⟩ := exists_rep hf
      have hc := hF.comp hη h0
      have e : η ∘ F =ᵐ[mu] η ∘ f := by filter_upwards [hFe] with x hx; simp [hx]
      rw [← En_congr hFe, ← En_congr e, En_lac hc.1.lac hc.1.mem, En_lac hF.lac hF.mem]
      apply lintegral_mono_ae
      filter_upwards [hc.2] with x hx
      apply ENNReal.ofReal_le_ofReal
      rw [← sq_abs, ← sq_abs (deriv F x)]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    · rw [not_lt, top_le_iff] at hf; rw [hf]; exact le_top
  dense := hd

end Bes

namespace Bes
open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

/-- weighted Cauchy–Schwarz -/
lemma wcs {α : Type*} [MeasurableSpace α] {ν : Measure α} {w u : α → ℝ} (hw0 : 0 ≤ᵐ[ν] w) (hw : Integrable w ν)
    (hwu : Integrable (fun x => w x * (u x)^2) ν) (hm : AEStronglyMeasurable (fun x => w x * u x) ν) :
    Integrable (fun x => w x * u x) ν ∧ (∫ x, w x * u x ∂ν)^2 ≤ (∫ x, w x ∂ν) * ∫ x, w x * (u x)^2 ∂ν := by
  have hi : Integrable (fun x => w x * u x) ν := by
    refine Integrable.mono' (hw.add hwu) hm ?_
    filter_upwards [hw0] with x hx
    have hx' : 0 ≤ w x := hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx', Pi.add_apply]
    have : |u x| ≤ 1 + (u x)^2 := by
      rcases abs_cases (u x) with h | h <;> nlinarith [sq_nonneg (u x - 1), sq_nonneg (u x + 1)]
    nlinarith
  refine ⟨hi, ?_⟩
  set L := ∫ x, w x ∂ν
  set J := ∫ x, w x * u x ∂ν
  set Q := ∫ x, w x * (u x)^2 ∂ν
  have hL : 0 ≤ L := integral_nonneg_of_ae hw0
  have hQ : 0 ≤ Q := integral_nonneg_of_ae (by filter_upwards [hw0] with x hx; exact mul_nonneg hx (sq_nonneg _))
  have key : ∀ s : ℝ, 0 ≤ s^2 * Q - 2 * s * J + L := by
    intro s
    have h0 : 0 ≤ ∫ x, w x * (s * u x - 1)^2 ∂ν :=
      integral_nonneg_of_ae (by filter_upwards [hw0] with x hx; exact mul_nonneg hx (sq_nonneg _))
    have e : ∫ x, w x * (s * u x - 1)^2 ∂ν = s^2 * Q - 2 * s * J + L := by
      have q1 := integral_sub (hwu.const_mul (s^2)) (hi.const_mul (2*s))
      have q2 := integral_add ((hwu.const_mul (s^2)).sub (hi.const_mul (2*s))) hw
      simp only [Pi.sub_apply] at q1 q2
      rw [integral_const_mul, integral_const_mul] at q1
      rw [← q1, ← q2]; congr 1; ext x; ring
    rwa [e] at h0
  have := discrim_le_zero (a := Q) (b := -2*J) (c := L) (fun s => by have := key s; nlinarith)
  rw [discrim] at this; nlinarith

noncomputable def g (t z : ℝ) : ℝ := (√(4*Real.pi*t))⁻¹ * Real.exp (-z^2/(4*t))
noncomputable def g1 (t z : ℝ) : ℝ := -(z/(2*t)) * g t z
noncomputable def g2 (t z : ℝ) : ℝ := (z^2/(4*t^2) - 1/(2*t)) * g t z

lemma g_pos {t : ℝ} (ht : 0 < t) (z : ℝ) : 0 < g t z := by unfold g; positivity
lemma g_nonneg (t z : ℝ) : 0 ≤ g t z := by unfold g; positivity
lemma g_neg (t z : ℝ) : g t (-z) = g t z := by simp [g]
lemma g_le {t : ℝ} (ht : 0 < t) (z : ℝ) : g t z ≤ g t 0 := by
  unfold g
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [div_le_div_iff_of_pos_right (by positivity)]; nlinarith [sq_nonneg z]
lemma g1_neg (t z : ℝ) : g1 t (-z) = -g1 t z := by simp only [g1, g_neg]; ring
lemma g_cont (t : ℝ) : Continuous (g t) := by unfold g; fun_prop
lemma g1_cont (t : ℝ) : Continuous (g1 t) := by unfold g1; have := g_cont t; fun_prop
lemma g2_cont (t : ℝ) : Continuous (g2 t) := by unfold g2; have := g_cont t; fun_prop

lemma g_deriv {t : ℝ} (ht : 0 < t) (z : ℝ) : HasDerivAt (g t) (g1 t z) z := by
  have h1 : HasDerivAt (fun z : ℝ => -z^2/(4*t)) (-(z/(2*t))) z := by
    refine (((hasDerivAt_pow 2 z).neg).div_const (4*t)).congr_deriv ?_
    field_simp; norm_num; ring
  refine (h1.exp.const_mul ((√(4*Real.pi*t))⁻¹)).congr_deriv ?_
  unfold g1 g; ring

lemma g1_deriv {t : ℝ} (ht : 0 < t) (z : ℝ) : HasDerivAt (g1 t) (g2 t z) z := by
  have h1 : HasDerivAt (fun z : ℝ => -(z/(2*t))) (-(1/(2*t))) z := ((hasDerivAt_id z).div_const (2*t)).neg
  refine (h1.mul (g_deriv ht z)).congr_deriv ?_
  unfold g2 g1; field_simp; ring

lemma g_dt {t : ℝ} (ht : 0 < t) (z : ℝ) : HasDerivAt (fun t => g t z) (g2 t z) t := by
  have h1 : HasDerivAt (fun t : ℝ => √(4*Real.pi*t)) (4*Real.pi/(2*√(4*Real.pi*t))) t := by
    have := ((hasDerivAt_id t).const_mul (4*Real.pi)).sqrt (by simp only [id]; positivity)
    simpa using this
  have hs : √(4*Real.pi*t) ≠ 0 := by positivity
  have hs2 : √(4*Real.pi*t)^2 = 4*Real.pi*t := Real.sq_sqrt (by positivity)
  have h2 : HasDerivAt (fun t : ℝ => -z^2/(4*t)) (z^2/(4*t^2)) t := by
    have := ((hasDerivAt_const t (-z^2)).div ((hasDerivAt_id t).const_mul 4) (by simp only [id]; positivity))
    refine this.congr_deriv ?_
    simp only [id]; field_simp; ring
  refine ((h1.inv hs).mul h2.exp).congr_deriv ?_
  unfold g2 g
  have : (4*Real.pi/(2*√(4*Real.pi*t))) / √(4*Real.pi*t)^2 = (1/(2*t)) * (√(4*Real.pi*t))⁻¹ := by
    rw [hs2]; field_simp
  rw [neg_div, this]; simp only [Pi.inv_apply]; ring

/-- Gaussian bound -/
def GB (κ : ℝ → ℝ) : Prop := Continuous κ ∧ ∃ M b : ℝ, 0 ≤ M ∧ 0 < b ∧ ∀ z, |κ z| ≤ M * Real.exp (-b * z^2)

lemma gb {t : ℝ} (ht : 0 < t) : ∃ M b : ℝ, 0 ≤ M ∧ 0 < b ∧ ∀ τ ∈ Icc (t/2) (2*t), ∀ z,
    |g τ z| ≤ M * Real.exp (-b * z^2) ∧ |g1 τ z| ≤ M * Real.exp (-b * z^2) ∧ |g2 τ z| ≤ M * Real.exp (-b * z^2) := by
  set c := (√(4*Real.pi*(t/2)))⁻¹ with hc
  have hc0 : 0 < c := by positivity
  refine ⟨c * (1 + (1+16*t)/t + 17/t), 1/(16*t), by positivity, by positivity, fun τ hτ z => ?_⟩
  have hτ0 : 0 < τ := by linarith [hτ.1]
  set E := Real.exp (-(1/(16*t)) * z^2) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.mpr (by have : 0 ≤ (1/(16*t)) * z^2 := by positivity
                                                  linarith)
  have hzE : z^2 * E ≤ 16*t := by
    have h1 : z^2/(16*t) ≤ Real.exp (z^2/(16*t)) := by linarith [Real.add_one_le_exp (z^2/(16*t))]
    have h2 : Real.exp (z^2/(16*t)) * E = 1 := by
      rw [hE, ← Real.exp_add]; convert Real.exp_zero using 2; ring
    have h3 : z^2/(16*t) * E ≤ 1 := by rw [← h2]; gcongr
    have : z^2 * E = 16*t*(z^2/(16*t) * E) := by field_simp
    rw [this]; nlinarith
  have hzE1 : |z| * E ≤ 1 + 16*t := by
    have : |z| ≤ 1 + z^2 := by rcases abs_cases z with h | h <;> nlinarith [sq_nonneg (z-1), sq_nonneg (z+1)]
    nlinarith
  have hg : |g τ z| ≤ c * (E * E) := by
    rw [abs_of_nonneg (g_nonneg _ _)]
    unfold g
    have h1 : (√(4*Real.pi*τ))⁻¹ ≤ c := by
      rw [hc]; gcongr; exact hτ.1
    have h2 : Real.exp (-z^2/(4*τ)) ≤ E * E := by
      rw [hE, ← Real.exp_add]; apply Real.exp_le_exp.mpr
      have : z^2/(8*t) ≤ z^2/(4*τ) := div_le_div_of_nonneg_left (sq_nonneg z) (by positivity) (by linarith [hτ.2])
      have e : -(1/(16*t)) * z^2 + -(1/(16*t)) * z^2 = -(z^2/(8*t)) := by field_simp; ring
      rw [e, neg_div]; linarith
    gcongr
  have hg' : |g τ z| ≤ c * E := hg.trans (by nlinarith [mul_pos hc0 hE0])
  refine ⟨hg'.trans ?_, ?_, ?_⟩
  · have : 0 ≤ (1+16*t)/t + 17/t := by positivity
    nlinarith [mul_pos hc0 hE0, mul_nonneg this (mul_pos hc0 hE0).le]
  · unfold g1
    rw [abs_mul, abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2*τ)]
    have h1 : |z|/(2*τ) ≤ |z|/t := by gcongr; linarith [hτ.1]
    calc _ ≤ |z|/t * (c * (E*E)) := by gcongr
      _ = c * ((|z| * E)/t) * E := by ring
      _ ≤ c * ((1+16*t)/t) * E := by gcongr
      _ ≤ _ := by gcongr; have : 0 ≤ 17/t := by positivity
                  linarith
  · unfold g2
    rw [abs_mul]
    have h1 : |z^2/(4*τ^2) - 1/(2*τ)| ≤ z^2/t^2 + 1/t := by
      have a1 : z^2/(4*τ^2) ≤ z^2/t^2 := by
        have : t^2 ≤ 4*τ^2 := by nlinarith [hτ.1]
        gcongr
      have a2 : 1/(2*τ) ≤ 1/t := by gcongr; linarith [hτ.1]
      have a3 : 0 ≤ z^2/(4*τ^2) := by positivity
      have a4 : 0 ≤ 1/(2*τ) := by positivity
      rw [abs_le]; constructor <;> linarith [show 0 ≤ z^2/t^2 by positivity, show 0 ≤ 1/t by positivity]
    calc _ ≤ (z^2/t^2 + 1/t) * (c * (E*E)) := by gcongr
      _ = c * ((z^2*E)/t^2 + E/t) * E := by ring
      _ ≤ c * ((16*t)/t^2 + 1/t) * E := by gcongr
      _ = c * (17/t) * E := by congr 2; field_simp; ring
      _ ≤ _ := by gcongr; have : 0 ≤ (1+16*t)/t := by positivity
                  linarith

lemma g_GB {t : ℝ} (ht : 0 < t) : GB (g t) := by
  obtain ⟨M, b, h1, h2, h3⟩ := gb ht
  exact ⟨g_cont t, M, b, h1, h2, fun z => (h3 t ⟨by linarith, by linarith⟩ z).1⟩
lemma g1_GB {t : ℝ} (ht : 0 < t) : GB (g1 t) := by
  obtain ⟨M, b, h1, h2, h3⟩ := gb ht
  exact ⟨g1_cont t, M, b, h1, h2, fun z => (h3 t ⟨by linarith, by linarith⟩ z).2.1⟩
lemma g2_GB {t : ℝ} (ht : 0 < t) : GB (g2 t) := by
  obtain ⟨M, b, h1, h2, h3⟩ := gb ht
  exact ⟨g2_cont t, M, b, h1, h2, fun z => (h3 t ⟨by linarith, by linarith⟩ z).2.2⟩

lemma GB.int {κ : ℝ → ℝ} (h : GB κ) : Integrable κ := by
  obtain ⟨hc, M, b, hM, hb, hz⟩ := h
  exact Integrable.mono' ((integrable_exp_neg_mul_sq hb).const_mul M) hc.aestronglyMeasurable (Eventually.of_forall hz)

lemma GB.mem {κ : ℝ → ℝ} (h : GB κ) : MemLp κ 2 volume := by
  obtain ⟨hc, M, b, hM, hb, hz⟩ := h
  rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
  refine Integrable.mono' ((integrable_exp_neg_mul_sq (b := 2*b) (by positivity)).const_mul (M^2)) (hc.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  calc |κ z|^2 ≤ (M * Real.exp (-b*z^2))^2 := pow_le_pow_left₀ (abs_nonneg _) (hz z) 2
    _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring

lemma GB.sub {κ κ' : ℝ → ℝ} (h : GB κ) (h' : GB κ') : GB (fun z => κ z - κ' z) := by
  obtain ⟨hc, M, b, hM, hb, hz⟩ := h
  obtain ⟨hc', M', b', hM', hb', hz'⟩ := h'
  refine ⟨hc.sub hc', M+M', min b b', by positivity, by positivity, fun z => ?_⟩
  have e1 : Real.exp (-b*z^2) ≤ Real.exp (-(min b b')*z^2) := by
    apply Real.exp_le_exp.mpr; nlinarith [min_le_left b b', sq_nonneg z]
  have e2 : Real.exp (-b'*z^2) ≤ Real.exp (-(min b b')*z^2) := by
    apply Real.exp_le_exp.mpr; nlinarith [min_le_right b b', sq_nonneg z]
  calc _ ≤ |κ z| + |κ' z| := abs_sub _ _
    _ ≤ M * Real.exp (-b*z^2) + M' * Real.exp (-b'*z^2) := add_le_add (hz z) (hz' z)
    _ ≤ M * Real.exp (-(min b b')*z^2) + M' * Real.exp (-(min b b')*z^2) := by gcongr
    _ = _ := by ring

lemma GB.smul {κ : ℝ → ℝ} (c : ℝ) (h : GB κ) : GB (fun z => c * κ z) := by
  obtain ⟨hc, M, b, hM, hb, hz⟩ := h
  refine ⟨continuous_const.mul hc, |c| * M, b, by positivity, hb, fun z => ?_⟩
  rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hz z) (abs_nonneg _)

lemma mem_shift {κ : ℝ → ℝ} (h : MemLp κ 2 volume) (x : ℝ) : MemLp (fun y => κ (x - y)) 2 volume :=
  h.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)

/-- convolution -/
noncomputable def cv (κ u : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, κ (x - y) * u y

lemma cv_int {κ u : ℝ → ℝ} (h : MemLp κ 2 volume) (hu : MemLp u 2 volume) (x : ℝ) :
    Integrable (fun y => κ (x - y) * u y) := (mem_shift h x).integrable_mul hu

lemma cv_bdd {κ u : ℝ → ℝ} (h : MemLp κ 2 volume) (hu : MemLp u 2 volume) : ∃ C, 0 ≤ C ∧ ∀ x, |cv κ u x| ≤ C := by
  have h1 : 0 ≤ ∫ y, (κ y)^2 := integral_nonneg fun x => sq_nonneg _
  have h2 : 0 ≤ ∫ y, (u y)^2 := integral_nonneg fun x => sq_nonneg _
  refine ⟨(∫ y, (κ y)^2) + ∫ y, (u y)^2, by positivity, fun x => ?_⟩
  have e : ∫ y, (κ (x-y))^2 = ∫ y, (κ y)^2 := integral_sub_left_eq_self (fun y => (κ y)^2) volume x
  rw [← e, ← integral_add (mem_shift h x).integrable_sq hu.integrable_sq]
  refine (abs_integral_le_integral_abs).trans ?_
  refine integral_mono (cv_int h hu x).abs ((mem_shift h x).integrable_sq.add hu.integrable_sq) fun y => ?_
  simp only [abs_mul, Pi.add_apply]
  rw [← sq_abs (κ (x-y)), ← sq_abs (u y)]
  nlinarith [sq_nonneg (|κ (x-y)| - |u y|), abs_nonneg (κ (x-y)), abs_nonneg (u y)]

lemma cv_deriv {κ κ' u : ℝ → ℝ} (h : GB κ) (h' : GB κ') (hd : ∀ z, HasDerivAt κ (κ' z) z) (hu : MemLp u 2 volume) (x : ℝ) :
    HasDerivAt (cv κ u) (cv κ' u x) x := by
  obtain ⟨hc', M, b, hM, hb, hz⟩ := id h'
  have hG : MemLp (fun z => Real.exp (-(b/2) * z^2)) 2 volume := GB.mem
    ⟨by fun_prop, 1, b/2, zero_le_one, by positivity, fun z => by rw [abs_of_pos (Real.exp_pos _), one_mul]⟩
  have hbd : Integrable (fun y => M * Real.exp b * (Real.exp (-(b/2) * (x-y)^2) * |u y|)) :=
    ((mem_shift hG x).integrable_mul hu.abs).const_mul _
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun x y => κ (x-y) * u y) (F' := fun x y => κ' (x-y) * u y)
    (Metric.ball_mem_nhds x one_pos) (Eventually.of_forall fun x' => (cv_int h.mem hu x').1) (cv_int h.mem hu x) (cv_int h'.mem hu x).1
    (bound := fun y => M * Real.exp b * (Real.exp (-(b/2) * (x-y)^2) * |u y|)) ?_ hbd ?_).2
  · refine Eventually.of_forall fun y x' hx' => ?_
    rw [Metric.mem_ball, Real.dist_eq] at hx'
    rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((hz _).trans ?_) (abs_nonneg _)
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM
    have h1 : (x'-x)^2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (x'-x)]
    have h2 : (x-y)^2 ≤ 2*(x'-y)^2 + 2*(x'-x)^2 := by nlinarith [sq_nonneg ((x'-y) + (x'-x))]
    nlinarith
  · refine Eventually.of_forall fun y x' _ => ?_
    have := (hd (x'-y)).comp x' ((hasDerivAt_id x').sub_const y)
    rw [mul_one] at this
    exact this.mul_const (u y)

lemma cv_L2 {κ u : ℝ → ℝ} (h : GB κ) (hu : MemLp u 2 volume) (hm : AEStronglyMeasurable (cv κ u) volume) :
    MemLp (cv κ u) 2 volume ∧ ∫ x, (cv κ u x)^2 ≤ (∫ z, |κ z|)^2 * ∫ y, (u y)^2 := by
  have h1 := h.int.abs
  have h2 := hu.integrable_sq
  have ic := h2.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) h1 (μ := volume)
  have ec := integral_convolution (ContinuousLinearMap.mul ℝ ℝ) h2 h1 (μ := volume) (ν := volume)
  have pt : ∀ᵐ x, (cv κ u x)^2 ≤ (∫ z, |κ z|) * (MeasureTheory.convolution (fun y => (u y)^2) (fun z => |κ z|) (ContinuousLinearMap.mul ℝ ℝ) volume x) := by
    filter_upwards [h2.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) h1 (μ := volume)] with x hx
    have hx' : Integrable (fun y => |κ (x-y)| * |u y|^2) := by
      refine Integrable.congr hx (Eventually.of_forall fun y => ?_)
      simp [mul_comm]
    have q := (wcs (ν := volume) (w := fun y => |κ (x-y)|) (u := fun y => |u y|) (Eventually.of_forall fun y => abs_nonneg _)
      (h1.comp_sub_left x) hx' ((cv_int h.mem hu x).abs.1.congr (Eventually.of_forall fun y => abs_mul _ _))).2
    have e1 : ∫ y, |κ (x-y)| = ∫ z, |κ z| := integral_sub_left_eq_self (fun y => |κ y|) volume x
    rw [e1] at q
    have e2 : (MeasureTheory.convolution (fun y => (u y)^2) (fun z => |κ z|) (ContinuousLinearMap.mul ℝ ℝ) volume x)
        = ∫ y, |κ (x-y)| * |u y|^2 := by
      unfold MeasureTheory.convolution; congr 1; ext y; simp [mul_comm]
    rw [e2]
    refine le_trans ?_ q
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    refine abs_integral_le_integral_abs.trans (le_of_eq ?_)
    congr 1; ext y; exact abs_mul _ _
  have hi : Integrable (fun x => (cv κ u x)^2) := by
    refine Integrable.mono' (ic.const_mul (∫ z, |κ z|)) (hm.pow 2) ?_
    filter_upwards [pt] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hx
  refine ⟨(memLp_two_iff_integrable_sq hm).mpr hi, ?_⟩
  calc _ ≤ ∫ x, (∫ z, |κ z|) * (MeasureTheory.convolution (fun y => (u y)^2) (fun z => |κ z|) (ContinuousLinearMap.mul ℝ ℝ) volume x) :=
        integral_mono_ae hi (ic.const_mul _) pt
    _ = _ := by rw [integral_const_mul, ec]; simp only [ContinuousLinearMap.mul_apply']; ring

lemma g_int_one {t : ℝ} (ht : 0 < t) : ∫ z, g t z = 1 := by
  unfold g
  rw [integral_const_mul]
  have : (fun z : ℝ => Real.exp (-z^2/(4*t))) = fun z => Real.exp (-(1/(4*t)) * z^2) := by
    ext z; congr 1; ring
  rw [this, integral_gaussian]
  have e : Real.pi / (1/(4*t)) = 4*Real.pi*t := by field_simp
  rw [e, inv_mul_cancel₀ (by positivity)]
lemma g1_int {t : ℝ} (ht : 0 < t) : ∫ z, g1 t z = 0 :=
  integral_eq_zero_of_hasDerivAt_of_integrable (g_deriv ht) (g1_GB ht).int (g_GB ht).int
lemma g2_int {t : ℝ} (ht : 0 < t) : ∫ z, g2 t z = 0 :=
  integral_eq_zero_of_hasDerivAt_of_integrable (g1_deriv ht) (g2_GB ht).int (g1_GB ht).int

lemma g_mean {t : ℝ} (ht : 0 < t) (x : ℝ) : Integrable (fun y => g t (x-y) * y) ∧ ∫ y, g t (x-y) * y = x := by
  have e : ∀ y, g t (x-y) * y = x * g t (x-y) + (2*t) * g1 t (x-y) := by
    intro y; unfold g1; field_simp; ring
  simp only [e]
  have i1 : Integrable (fun y => x * g t (x-y)) := ((g_GB ht).int.comp_sub_left x).const_mul x
  have i2 : Integrable (fun y => (2*t) * g1 t (x-y)) := ((g1_GB ht).int.comp_sub_left x).const_mul _
  refine ⟨i1.add i2, ?_⟩
  rw [integral_add i1 i2, integral_const_mul, integral_const_mul, integral_sub_left_eq_self (fun y => g t y) volume x,
    integral_sub_left_eq_self (fun y => g1 t y) volume x, g_int_one ht, g1_int ht]; ring

lemma g_var {t : ℝ} (ht : 0 < t) : Integrable (fun z => z^2 * g t z) ∧ ∫ z, z^2 * g t z = 2*t := by
  have e : ∀ z, z^2 * g t z = (4*t^2) * g2 t z + (2*t) * g t z := by
    intro z; unfold g2; field_simp; ring
  simp only [e]
  have i1 := (g2_GB ht).int.const_mul (4*t^2)
  have i2 := (g_GB ht).int.const_mul (2*t)
  refine ⟨i1.add i2, ?_⟩
  rw [integral_add i1 i2, integral_const_mul, integral_const_mul, g_int_one ht, g2_int ht]; ring

lemma g_mul {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y z : ℝ) :
    g s (x-z) * g t (z-y) = g (s+t) (x-y) * g (s*t/(s+t)) ((t*x+s*y)/(s+t) - z) := by
  unfold g
  have hst : 0 < s+t := by positivity
  have e1 : (√(4*Real.pi*s))⁻¹ * (√(4*Real.pi*t))⁻¹ = (√(4*Real.pi*(s+t)))⁻¹ * (√(4*Real.pi*(s*t/(s+t))))⁻¹ := by
    rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 2; field_simp
  have e2 : -(x-z)^2/(4*s) + -(z-y)^2/(4*t) = -(x-y)^2/(4*(s+t)) + -((t*x+s*y)/(s+t) - z)^2/(4*(s*t/(s+t))) := by
    field_simp; ring
  calc _ = ((√(4*Real.pi*s))⁻¹ * (√(4*Real.pi*t))⁻¹) * (Real.exp (-(x-z)^2/(4*s)) * Real.exp (-(z-y)^2/(4*t))) := by ring
    _ = _ := by rw [← Real.exp_add, e1, e2, Real.exp_add]; ring

lemma g_chap {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : ℝ) :
    Integrable (fun z => g s (x-z) * g t (z-y)) ∧ ∫ z, g s (x-z) * g t (z-y) = g (s+t) (x-y) := by
  have hr : 0 < s*t/(s+t) := by positivity
  simp only [g_mul hs ht]
  refine ⟨((g_GB hr).int.comp_sub_left _).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub_left_eq_self (fun y => g _ y) volume, g_int_one hr, mul_one]

/-- time derivative in L¹ -/
lemma g_dt_L1 {t : ℝ} (ht : 0 < t) :
    Tendsto (fun s => ∫ z, |(s-t)⁻¹ * (g s z - g t z) - g2 t z|) (𝓝[≠] t) (𝓝 0) := by
  obtain ⟨M, b, hM, hb, h⟩ := gb ht
  have : Tendsto (fun s => ∫ z, |(s-t)⁻¹ * (g s z - g t z) - g2 t z|) (𝓝[≠] t) (𝓝 (∫ z : ℝ, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => 2 * (M * Real.exp (-b*z^2))) ?_ ?_
      (((integrable_exp_neg_mul_sq hb).const_mul M).const_mul 2) ?_
    · refine Eventually.of_forall fun s => ?_
      exact ((continuous_const.mul ((g_cont s).sub (g_cont t))).sub (g2_cont t)).abs.aestronglyMeasurable
    · have h1 : ∀ᶠ s in 𝓝[≠] t, s ∈ Icc (t/2) (2*t) := mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
      filter_upwards [h1, self_mem_nhdsWithin] with s hs hne
      refine Eventually.of_forall fun z => ?_
      rw [Real.norm_eq_abs, abs_abs]
      have ht' : t ∈ Icc (t/2) (2*t) := ⟨by linarith, by linarith⟩
      have hmv : |g s z - g t z| ≤ (M * Real.exp (-b*z^2)) * |s - t| := by
        have := (convex_Icc (t/2) (2*t)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => g t z) (f' := fun t => g2 t z)
          (C := M * Real.exp (-b*z^2)) (fun τ hτ => (g_dt (by linarith [hτ.1]) z).hasDerivWithinAt) (fun τ hτ => (h τ hτ z).2.2) ht' hs
        exact this
      have hne' : 0 < |s-t| := abs_pos.mpr (sub_ne_zero.mpr hne)
      calc _ ≤ |(s-t)⁻¹ * (g s z - g t z)| + |g2 t z| := abs_sub _ _
        _ ≤ M * Real.exp (-b*z^2) + M * Real.exp (-b*z^2) := by
          refine add_le_add ?_ (h t ht' z).2.2
          rw [abs_mul, abs_inv, ← div_eq_inv_mul, div_le_iff₀ hne']; exact hmv
        _ = _ := by ring
    · refine Eventually.of_forall fun z => ?_
      have h1 := hasDerivAt_iff_tendsto_slope.mp (g_dt ht z)
      have h2 := (h1.sub_const (g2 t z)).abs
      simp only [sub_self, abs_zero] at h2
      exact h2.congr fun s => by simp [slope_def_module]
  simpa using this

/-- translations are continuous in L² -/
lemma transl {u : ℝ → ℝ} (hu : MemLp u 2 volume) : Tendsto (fun z => ∫ x, (u (z + x) - u x)^2) (𝓝 0) (𝓝 0) := by
  have h1 : Continuous fun z : ℝ => (DomAddAct.mk z) +ᵥ (hu.toLp u) :=
    (DomAddAct.continuous_mk).vadd continuous_const
  have h2 : Tendsto (fun z : ℝ => ‖((DomAddAct.mk z) +ᵥ (hu.toLp u)) - hu.toLp u‖^2) (𝓝 0)
      (𝓝 (‖((DomAddAct.mk (0:ℝ)) +ᵥ (hu.toLp u)) - hu.toLp u‖^2)) :=
    ((h1.sub continuous_const).norm.pow 2).tendsto 0
  have h3 : ∀ z : ℝ, ‖((DomAddAct.mk z) +ᵥ (hu.toLp u)) - hu.toLp u‖^2 = ∫ x, (u (z + x) - u x)^2 := by
    intro z
    have hz : MemLp (fun x => u (z + x)) 2 volume := hu.comp_measurePreserving (measurePreserving_add_left volume z)
    have e : ((DomAddAct.mk z) +ᵥ (hu.toLp u)) = hz.toLp _ := DomAddAct.mk_vadd_toLp z hu
    rw [e, ← MemLp.toLp_sub, Lp.norm_toLp, eLp2 (hz.sub hu), ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)]
    rfl
  simp only [h3] at h2
  simpa using h2

lemma heat_zero_bd {u : ℝ → ℝ} (hu : MemLp u 2 volume) {t : ℝ} (ht : 0 < t) :
    Integrable (fun z => g t z * ∫ x, (u (-z + x) - u x)^2) ∧
    ∫ x, (cv (g t) u x - u x)^2 ≤ ∫ z, g t z * ∫ x, (u (-z + x) - u x)^2 := by
  have hg := g_GB ht
  set F : ℝ × ℝ → ℝ := fun p => g t p.2 * (u (p.1 - p.2) - u p.1)^2 with hF
  have m1 : AEStronglyMeasurable (fun p : ℝ × ℝ => u (p.1 - p.2)) (volume.prod volume) :=
    hu.1.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_of_right_invariant volume volume)
  have m2 : AEStronglyMeasurable (fun p : ℝ × ℝ => u p.1) (volume.prod volume) := hu.1.comp_fst
  have m3 : AEStronglyMeasurable (fun p : ℝ × ℝ => g t p.2) (volume.prod volume) :=
    ((g_cont t).comp continuous_snd).aestronglyMeasurable
  have i1 : Integrable (fun p : ℝ × ℝ => g t p.2 * (u (p.1 - p.2))^2) (volume.prod volume) :=
    hg.int.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hu.integrable_sq
  have i2 : Integrable (fun p : ℝ × ℝ => g t p.2 * (u p.1)^2) (volume.prod volume) :=
    (hu.integrable_sq.mul_prod hg.int).congr (Eventually.of_forall fun p => mul_comm _ _)
  have iF : Integrable F (volume.prod volume) := by
    refine Integrable.mono' ((i1.const_mul 2).add (i2.const_mul 2)) (m3.mul ((m1.sub m2).pow 2)) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (g_nonneg _ _) (sq_nonneg _))]
    simp only [Pi.add_apply]
    have := g_nonneg t p.2
    have h2 : (u (p.1-p.2) - u p.1)^2 ≤ 2*(u (p.1-p.2))^2 + 2*(u p.1)^2 := by nlinarith [sq_nonneg (u (p.1-p.2) + u p.1)]
    nlinarith
  have e1 : ∀ z, ∫ x, F (x, z) = g t z * ∫ x, (u (-z + x) - u x)^2 := by
    intro z
    simp only [hF]; rw [integral_const_mul]; congr 2; ext x; congr 3; ring
  have iz := iF.integral_prod_right
  simp only [e1] at iz
  refine ⟨iz, ?_⟩
  have sw := integral_integral_swap (f := fun x z => F (x, z)) iF
  simp only [e1] at sw
  rw [← sw]
  have pt : ∀ᵐ x, (cv (g t) u x - u x)^2 ≤ ∫ z, F (x, z) := by
    filter_upwards [iF.prod_right_ae] with x hx
    have ic : Integrable (fun z => g t z * u (x - z)) := by
      have := (cv_int hg.mem hu x).comp_sub_left x
      simpa using this
    have e : cv (g t) u x = ∫ z, g t z * u (x - z) := by
      have := integral_sub_left_eq_self (fun y => g t (x-y) * u y) volume x
      unfold cv; rw [← this]; simp
    have ic2 : Integrable (fun z => g t z * u x) := hg.int.mul_const _
    have e2 : cv (g t) u x - u x = ∫ z, g t z * (u (x-z) - u x) := by
      have q := integral_sub ic ic2
      rw [integral_mul_const, g_int_one ht, one_mul, ← e] at q
      rw [← q]; congr 1; ext z; ring
    have w := (wcs (ν := volume) (w := g t) (u := fun z => u (x-z) - u x) (Eventually.of_forall fun z => g_nonneg t z)
      hg.int hx ((ic.sub ic2).1.congr (Eventually.of_forall fun z => by simp only [Pi.sub_apply]; ring))).2
    rw [g_int_one ht, one_mul, ← e2] at w
    exact w
  exact integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _) iF.integral_prod_left pt

lemma heat_zero {u : ℝ → ℝ} (hu : MemLp u 2 volume) :
    Tendsto (fun t => ∫ x, (cv (g t) u x - u x)^2) (𝓝[>] 0) (𝓝 0) := by
  set Q := ∫ x, (u x)^2 with hQ
  have hQ0 : 0 ≤ Q := integral_nonneg fun x => sq_nonneg _
  set Dd : ℝ → ℝ := fun z => ∫ x, (u (z + x) - u x)^2 with hDd
  have hD : ∀ z, Dd z ≤ 4 * Q := by
    intro z
    have hz : MemLp (fun x => u (z + x)) 2 volume := hu.comp_measurePreserving (measurePreserving_add_left volume z)
    have := int_sq_add hz hu.neg
    simp only [Pi.neg_apply, neg_sq, ← sub_eq_add_neg] at this
    have e : ∫ x, (u (z+x))^2 = Q := integral_add_left_eq_self (fun x => (u x)^2) z
    rw [e] at this
    simp only [hDd]; linarith
  have hD0 : ∀ z, 0 ≤ Dd z := fun z => integral_nonneg fun x => sq_nonneg _
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht := (transl hu).eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨δ, hδ, hδ2⟩ := Metric.eventually_nhds_iff.mp ht
  have hη : 0 < ε * δ^2 / (16 * Q + 1) := by positivity
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hη)] with t ht0 ht1
  have ht0 : 0 < t := ht0
  have ht1 : t < ε * δ^2 / (16 * Q + 1) := ht1
  obtain ⟨b1, b2⟩ := heat_zero_bd hu ht0
  have hv := g_var ht0
  have pt : ∀ z, g t z * Dd (-z) ≤ (ε/2) * g t z + (4*Q/δ^2) * (z^2 * g t z) := by
    intro z
    have hgz := g_nonneg t z
    rcases lt_or_ge |z| δ with h | h
    · have h1 : Dd (-z) < ε/2 := hδ2 (by simpa using h)
      have : 0 ≤ (4*Q/δ^2) * (z^2 * g t z) := by positivity
      nlinarith
    · have h1 : 1 ≤ z^2/δ^2 := by
        rw [le_div_iff₀ (by positivity), one_mul, ← sq_abs z]; gcongr
      have h2 : Dd (-z) ≤ 4*Q*(z^2/δ^2) := (hD _).trans (by nlinarith)
      calc _ ≤ g t z * (4*Q*(z^2/δ^2)) := by gcongr
        _ = (4*Q/δ^2) * (z^2 * g t z) := by ring
        _ ≤ _ := by have : 0 ≤ (ε/2) * g t z := by positivity
                    linarith
  have i1 := (g_GB ht0).int.const_mul (ε/2)
  have i2 := hv.1.const_mul (4*Q/δ^2)
  have fin : ∫ z, g t z * Dd (-z) ≤ ε/2 + (4*Q/δ^2) * (2*t) := by
    have := integral_mono b1 (i1.add i2) pt
    have q := integral_add i1 i2
    rw [integral_const_mul, integral_const_mul, g_int_one ht0, hv.2, mul_one] at q
    exact this.trans (le_of_eq q)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x => sq_nonneg _)]
  refine lt_of_le_of_lt (b2.trans fin) ?_
  rw [lt_div_iff₀ (by positivity)] at ht1
  have : (4*Q/δ^2) * (2*t) < ε/2 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

end Bes

namespace Bes
open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

noncomputable def k (t x y : ℝ) : ℝ := if 0 < x*y then (g t (x-y) - g t (x+y))/(x*y) else 0

noncomputable def P (t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := if t ≤ 0 then f x else ∫ y, k t x y * f y ∂mu

lemma P_pos {t : ℝ} (ht : 0 < t) (f : ℝ → ℝ) (x : ℝ) : P t f x = ∫ y, k t x y * f y ∂mu := by
  simp [P, not_le.mpr ht]
lemma P_zero (f : ℝ → ℝ) : P 0 f = f := by ext x; simp [P]

lemma gpm {t : ℝ} (ht : 0 < t) (x y : ℝ) : g t (x+y) = g t (x-y) * Real.exp (-(x*y)/t) := by
  have : Real.exp (-(x+y)^2/(4*t)) = Real.exp (-(x-y)^2/(4*t)) * Real.exp (-(x*y)/t) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  unfold g; rw [this]; ring

lemma k_nonneg {t : ℝ} (ht : 0 < t) (x y : ℝ) : 0 ≤ k t x y := by
  unfold k
  split_ifs with h
  · apply div_nonneg _ h.le
    rw [gpm ht, ← mul_one_sub]
    refine mul_nonneg (g_nonneg _ _) ?_
    have : Real.exp (-(x*y)/t) ≤ 1 := Real.exp_le_one_iff.mpr (by rw [neg_div]; have : 0 < x*y/t := by positivity
                                                                  linarith)
    linarith
  · exact le_rfl

lemma k_le {t : ℝ} (ht : 0 < t) (x y : ℝ) : k t x y ≤ g t 0 / t := by
  unfold k
  split_ifs with h
  · rw [div_le_iff₀ h, gpm ht, ← mul_one_sub]
    have h1 : 1 - Real.exp (-(x*y)/t) ≤ x*y/t := by
      have := Real.add_one_le_exp (-(x*y)/t); rw [neg_div] at this ⊢; linarith
    calc _ ≤ g t (x-y) * (x*y/t) := mul_le_mul_of_nonneg_left h1 (g_nonneg _ _)
      _ ≤ g t 0 * (x*y/t) := by gcongr; exact g_le ht _
      _ = _ := by ring
  · have := g_pos ht 0; positivity

lemma k_symm (t x y : ℝ) : k t x y = k t y x := by
  unfold k; rw [mul_comm y x, add_comm y x, ← g_neg t (y-x), neg_sub]
lemma k_neg (t x y : ℝ) : k t (-x) (-y) = k t x y := by
  unfold k; rw [neg_mul_neg, ← g_neg t (-x - -y), ← g_neg t (-x + -y)]; ring_nf
lemma k_neg' (t x y : ℝ) : k t (-x) y = k t x (-y) := by rw [← k_neg t x (-y), neg_neg]

lemma k_meas (t : ℝ) : Measurable (fun p : ℝ × ℝ => k t p.1 p.2) := by
  unfold k
  refine Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) ?_ measurable_const
  have := (g_cont t).measurable
  exact ((this.comp (by fun_prop)).sub (this.comp (by fun_prop))).div (by fun_prop)
lemma k_meas1 (t x : ℝ) : Measurable (k t x) := (k_meas t).comp (measurable_const.prodMk measurable_id)

lemma mp_neg : MeasurePreserving (fun x : ℝ => -x) mu mu := by
  refine ⟨measurable_neg, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_neg hs, mu, withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs]
  have := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage hs meas_w
  rw [← this]; simp only [neg_sq]

lemma int_neg_mu (f : ℝ → ℝ) : ∫ x, f (-x) ∂mu = ∫ x, f x ∂mu :=
  mp_neg.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding f

/-- half-line density -/
noncomputable def hx (f : ℝ → ℝ) : ℝ → ℝ := (Ioi 0).indicator fun y => y * f y
/-- odd extension of `y f(y)` from the positive half-line -/
noncomputable def ox (f : ℝ → ℝ) (y : ℝ) : ℝ := hx f y - hx f (-y)
def refl (f : ℝ → ℝ) (y : ℝ) : ℝ := f (-y)

lemma ox_pos (f : ℝ → ℝ) {y : ℝ} (hy : 0 < y) : ox f y = y * f y := by
  simp [ox, hx, indicator, hy, not_lt.mpr hy.le]
lemma ox_odd (f : ℝ → ℝ) (y : ℝ) : ox f (-y) = - ox f y := by simp [ox]

lemma k_fold {t : ℝ} (ht : 0 < t) {x : ℝ} (hx0 : 0 < x) (f : ℝ → ℝ)
    (h1 : Integrable (fun y => g t (x-y) * hx f y)) (h2 : Integrable (fun y => g t (x+y) * hx f y)) :
    Integrable (fun y => k t x y * f y) mu ∧ ∫ y, k t x y * f y ∂mu = x⁻¹ * cv (g t) (ox f) x := by
  have e : ∀ y, y^2 * (k t x y * f y) = x⁻¹ * (g t (x-y) * hx f y - g t (x+y) * hx f y) := by
    intro y
    unfold k hx
    by_cases hy : 0 < y
    · have : 0 < x*y := by positivity
      rw [if_pos this, indicator_of_mem (by exact hy)]; field_simp
    · have : ¬ 0 < x*y := by rw [mul_pos_iff_of_pos_left hx0]; exact hy
      rw [if_neg this, indicator_of_notMem (by exact hy)]; simp
  constructor
  · rw [integrable_mu]; simp only [e]; exact (h1.sub h2).const_mul _
  · rw [int_mu]; simp only [e]
    rw [integral_const_mul, integral_sub h1 h2]
    congr 1
    have h2' : Integrable (fun y => g t (x-y) * hx f (-y)) := by
      have := h2.comp_neg; simpa [sub_eq_add_neg] using this
    have e3 : ∫ y, g t (x+y) * hx f y = ∫ y, g t (x-y) * hx f (-y) := by
      rw [← integral_neg_eq_self (fun y => g t (x+y) * hx f y)]; simp [sub_eq_add_neg]
    rw [e3, ← integral_sub h1 h2']
    unfold cv ox; congr 1; ext y; ring

lemma hx_mem {f : ℝ → ℝ} (hf : MemLp f 2 mu) : MemLp (hx f) 2 volume := by
  have h1 : MemLp (fun y => y * f y) 2 volume := by
    have hm : AEStronglyMeasurable (fun y => y * f y) volume := continuous_id.aestronglyMeasurable.mul (aesm_iff.mp hf.1)
    rw [memLp_two_iff_integrable_sq hm]
    simpa [mul_pow] using integrable_mu.mp hf.integrable_sq
  exact h1.indicator measurableSet_Ioi

lemma mem_neg {f : ℝ → ℝ} (hf : MemLp f 2 volume) : MemLp (fun y => f (-y)) 2 volume :=
  hf.comp_measurePreserving (Measure.measurePreserving_neg volume)

lemma ox_mem {f : ℝ → ℝ} (hf : MemLp f 2 mu) : MemLp (ox f) 2 volume := (hx_mem hf).sub (mem_neg (hx_mem hf))
lemma refl_mem {f : ℝ → ℝ} {p : ℝ≥0∞} (hf : MemLp f p mu) : MemLp (refl f) p mu := hf.comp_measurePreserving mp_neg

lemma fold2 {t : ℝ} (ht : 0 < t) {x : ℝ} (hx0 : 0 < x) {f : ℝ → ℝ} (hf : MemLp f 2 mu) :
    P t f x = x⁻¹ * cv (g t) (ox f) x := by
  have hG := (g_GB ht).mem
  rw [P_pos ht]
  refine (k_fold ht hx0 f (cv_int hG (hx_mem hf) x) ?_).2
  have := cv_int hG (hx_mem hf) (-x)
  refine this.congr (Eventually.of_forall fun y => ?_)
  simp only; rw [← g_neg t (-x-y)]; ring_nf

lemma P_refl {t : ℝ} (ht : 0 < t) (f : ℝ → ℝ) (x : ℝ) : P t f (-x) = P t (refl f) x := by
  rw [P_pos ht, P_pos ht, ← int_neg_mu]
  congr 1; ext y; rw [k_neg]; rfl

lemma kmass_pos {t : ℝ} (ht : 0 < t) {x : ℝ} (hx0 : 0 < x) :
    Integrable (k t x) mu ∧ ∫ y, k t x y ∂mu = 1 := by
  have h : ∀ x, Integrable (fun y => g t (x-y) * hx (fun _ => 1) y) := by
    intro x
    have := (g_mean ht x).1.indicator (measurableSet_Ioi (a := (0:ℝ)))
    refine this.congr (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ Ioi (0:ℝ) <;> simp [hx, hy]
  have := k_fold ht hx0 (fun _ => 1) (h x) (by
    refine (h (-x)).congr (Eventually.of_forall fun y => ?_)
    simp only; rw [← g_neg t (-x-y)]; ring_nf)
  simp only [mul_one] at this
  refine ⟨this.1, ?_⟩
  rw [this.2]
  have e : ox (fun _ => 1) = fun y => y := by
    ext y
    rcases lt_trichotomy y 0 with h | h | h
    · rw [← neg_neg y, ox_odd, ox_pos _ (by linarith)]; ring
    · subst h; simp [ox]
    · rw [ox_pos _ h, mul_one]
  rw [e]; unfold cv; rw [(g_mean ht x).2, inv_mul_cancel₀ hx0.ne']

lemma kmass {t : ℝ} (ht : 0 < t) {x : ℝ} (hx0 : x ≠ 0) :
    Integrable (k t x) mu ∧ ∫ y, k t x y ∂mu = 1 := by
  rcases lt_or_gt_of_ne hx0 with h | h
  · have := kmass_pos ht (x := -x) (by linarith)
    have e : ∀ y, k t (-x) (-y) = k t x y := k_neg t x
    refine ⟨?_, ?_⟩
    · have q := mp_neg.integrable_comp_of_integrable this.1
      exact q.congr (Eventually.of_forall fun y => e y)
    · rw [← this.2, ← int_neg_mu (k t (-x))]; simp only [e]
  · exact kmass_pos ht h

lemma chap_pos {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {x : ℝ} (hx0 : 0 < x) (y : ℝ) :
    ∫ z, k s x z * k t z y ∂mu = k (s+t) x y := by
  by_cases hy : 0 < y
  · have ho : ∀ z, 0 < z → z * k t z y = (g t (z-y) - g t (z+y))/y := by
      intro z hz; unfold k; rw [if_pos (by positivity)]; field_simp
    have ox' : ∀ z, ox (fun z => k t z y) z = (g t (z-y) - g t (z+y))/y := by
      intro z
      rcases lt_trichotomy z 0 with h | h | h
      · rw [← neg_neg z, ox_odd, ox_pos _ (by linarith), ho _ (by linarith), ← neg_div, neg_sub, neg_neg,
          ← g_neg t (-z+y), ← g_neg t (-z-y)]; ring_nf
      · subst h; simp [ox, g_neg]
      · rw [ox_pos _ h, ho _ h]
    have hi : ∀ x, Integrable (fun z => g s (x-z) * hx (fun z => k t z y) z) := by
      intro x
      have h1 := ((g_chap hs ht x y).1.sub (g_chap hs ht x (-y)).1).div_const y
      refine (h1.indicator (measurableSet_Ioi (a := (0:ℝ)))).congr (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ Ioi (0:ℝ)
      · simp only [hx, indicator_of_mem hz, Pi.sub_apply, sub_neg_eq_add]; rw [ho z hz]; ring
      · simp [hx, indicator_of_notMem hz]
    have := (k_fold hs hx0 (fun z => k t z y) (hi x) (by
      refine (hi (-x)).congr (Eventually.of_forall fun y => ?_)
      simp only; rw [← g_neg s (-x-y)]; ring_nf)).2
    rw [this]
    have e : cv (g s) (ox fun z => k t z y) x = (g (s+t) (x-y) - g (s+t) (x+y))/y := by
      unfold cv
      have q := integral_sub (g_chap hs ht x y).1 (g_chap hs ht x (-y)).1
      rw [(g_chap hs ht x y).2, (g_chap hs ht x (-y)).2, sub_neg_eq_add] at q
      rw [← q, ← integral_div]; congr 1; ext z; rw [ox']; simp only [sub_neg_eq_add]; ring
    rw [e]; unfold k; rw [if_pos (by positivity)]; field_simp
  · have : ∀ z, k s x z * k t z y = 0 := by
      intro z
      by_cases hz : 0 < z
      · have : ¬ 0 < z*y := by rw [mul_pos_iff_of_pos_left hz]; exact hy
        simp [k, this]
      · have : ¬ 0 < x*z := by rw [mul_pos_iff_of_pos_left hx0]; exact hz
        simp [k, this]
    simp only [this, integral_zero]
    have : ¬ 0 < x*y := by rw [mul_pos_iff_of_pos_left hx0]; exact hy
    simp [k, this]

lemma chap {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {x : ℝ} (hx0 : x ≠ 0) (y : ℝ) :
    ∫ z, k s x z * k t z y ∂mu = k (s+t) x y := by
  rcases lt_or_gt_of_ne hx0 with h | h
  · have := chap_pos hs ht (x := -x) (by linarith) (-y)
    rw [k_neg] at this
    rw [← this, ← int_neg_mu (fun z => k s (-x) z * k t z (-y))]; congr 1; ext z
    rw [k_neg, k_neg]
  · exact chap_pos hs ht h y

section Pfacts
variable {t : ℝ}

noncomputable def cc (t : ℝ) : ℝ := g t 0 / t
lemma cc_pos (ht : 0 < t) : 0 < cc t := div_pos (g_pos ht 0) ht
lemma k_abs (ht : 0 < t) (x y : ℝ) : |k t x y| ≤ cc t := by rw [abs_of_nonneg (k_nonneg ht x y)]; exact k_le ht x y

lemma aex : ∀ᵐ x ∂mu, x ≠ 0 := ae_iff_vol.mpr ae0

lemma k0 (t y : ℝ) : k t 0 y = 0 := by simp [k]

lemma aesm_prod {f : ℝ → ℝ} (hf : AEStronglyMeasurable f mu) :
    AEStronglyMeasurable (fun p : ℝ × ℝ => k t p.1 p.2 * f p.2) (mu.prod mu) :=
  (k_meas t).aestronglyMeasurable.mul hf.comp_snd

lemma P_aesm {f : ℝ → ℝ} (hf : AEStronglyMeasurable f mu) : AEStronglyMeasurable (P t f) mu := by
  by_cases ht : t ≤ 0
  · have : P t f = f := by ext x; simp [P, ht]
    rwa [this]
  · have : P t f = fun x => ∫ y, k t x y * f y ∂mu := by ext x; simp [P, ht]
    rw [this]; exact (aesm_prod hf).integral_prod_right'

lemma k_int1 (ht : 0 < t) {f : ℝ → ℝ} (hf : Integrable f mu) (x : ℝ) : Integrable (fun y => k t x y * f y) mu :=
  hf.bdd_mul (k_meas1 t x).aestronglyMeasurable (Eventually.of_forall fun y => k_abs ht x y)

lemma k_int2 (ht : 0 < t) {f : ℝ → ℝ} (hf : MemLp f 2 mu) (x : ℝ) : Integrable (fun y => k t x y * f y) mu := by
  by_cases hx : x = 0
  · subst hx; simp [k0]
  · have h1 : MemLp (k t x) 2 mu := by
      rw [memLp_two_iff_integrable_sq (k_meas1 t x).aestronglyMeasurable]
      have := (kmass ht hx).1.bdd_mul (k_meas1 t x).aestronglyMeasurable (Eventually.of_forall fun y => k_abs ht x y)
      refine this.congr (Eventually.of_forall fun y => by simp only; ring)
    exact h1.integrable_mul hf

lemma prod_int (ht : 0 < t) {f : ℝ → ℝ} (hf : Integrable f mu) :
    Integrable (fun p : ℝ × ℝ => k t p.1 p.2 * f p.2) (mu.prod mu) := by
  rw [integrable_prod_iff' (aesm_prod hf.1)]
  have e : ∀ y, y ≠ 0 → ∫ x, ‖k t x y * f y‖ ∂mu = |f y| := by
    intro y hy
    have : ∀ x, ‖k t x y * f y‖ = k t y x * |f y| := fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (k_nonneg ht x y), k_symm]
    simp only [this]; rw [integral_mul_const, (kmass ht hy).2, one_mul]
  constructor
  · filter_upwards [aex] with y hy
    have := (kmass ht hy).1.mul_const (f y)
    refine this.congr (Eventually.of_forall fun x => by simp only; rw [k_symm])
  · refine hf.abs.congr ?_
    filter_upwards [aex] with y hy
    exact (e y hy).symm

lemma P_L1 (ht : 0 < t) {f : ℝ → ℝ} (hf : Integrable f mu) : Integrable (P t f) mu ∧ ∫ x, P t f x ∂mu = ∫ x, f x ∂mu := by
  have h := prod_int ht hf
  have e : P t f = fun x => ∫ y, k t x y * f y ∂mu := funext fun x => P_pos ht f x
  rw [e]
  refine ⟨h.integral_prod_left, ?_⟩
  rw [integral_integral_swap h]
  apply integral_congr_ae
  filter_upwards [aex] with y hy
  have : ∀ x, k t x y * f y = k t y x * f y := fun x => by rw [k_symm]
  simp only [this]; rw [integral_mul_const, (kmass ht hy).2, one_mul]

lemma P_nonneg (ht : 0 < t) {f : ℝ → ℝ} (hf : 0 ≤ᵐ[mu] f) (x : ℝ) : 0 ≤ P t f x := by
  rw [P_pos ht]
  exact integral_nonneg_of_ae (by filter_upwards [hf] with y hy; exact mul_nonneg (k_nonneg ht _ _) hy)

lemma P_abs_le (ht : 0 < t) (f : ℝ → ℝ) (x : ℝ) : |P t f x| ≤ P t (fun y => |f y|) x := by
  rw [P_pos ht, P_pos ht]
  refine abs_integral_le_integral_abs.trans (le_of_eq ?_)
  congr 1; ext y; rw [abs_mul, abs_of_nonneg (k_nonneg ht _ _)]

lemma P_le1 (ht : 0 < t) {f : ℝ → ℝ} (hf : Integrable f mu) (x : ℝ) : |P t f x| ≤ cc t * ∫ y, |f y| ∂mu := by
  refine (P_abs_le ht f x).trans ?_
  rw [P_pos ht, ← integral_const_mul]
  refine integral_mono (k_int1 ht hf.abs x) (hf.abs.const_mul _) fun y => ?_
  exact mul_le_mul_of_nonneg_right (k_le ht x y) (abs_nonneg _)

lemma P_sq (ht : 0 < t) {f : ℝ → ℝ} (hf : MemLp f 2 mu) (x : ℝ) : (P t f x)^2 ≤ P t (fun y => (f y)^2) x := by
  rw [P_pos ht, P_pos ht]
  by_cases hx : x = 0
  · subst hx; simp [k0]
  · have := (wcs (ν := mu) (w := k t x) (u := f) (Eventually.of_forall fun y => k_nonneg ht x y) (kmass ht hx).1
      (k_int1 ht hf.integrable_sq x) (k_int2 ht hf x).1).2
    rwa [(kmass ht hx).2, one_mul] at this

lemma P_L2 (ht : 0 < t) {f : ℝ → ℝ} (hf : MemLp f 2 mu) : MemLp (P t f) 2 mu := by
  rw [memLp_two_iff_integrable_sq (P_aesm hf.1)]
  refine Integrable.mono' (P_L1 ht hf.integrable_sq).1 ((P_aesm hf.1).pow 2) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact P_sq ht hf x

lemma P_bdd2 (ht : 0 < t) {f : ℝ → ℝ} (hf : MemLp f 2 mu) (x : ℝ) : (P t f x)^2 ≤ cc t * ∫ y, (f y)^2 ∂mu := by
  refine (P_sq ht hf x).trans ((le_abs_self _).trans ((P_le1 ht hf.integrable_sq x).trans (le_of_eq ?_)))
  congr 2; ext y; exact abs_of_nonneg (sq_nonneg _)

lemma P_bddtop (ht : 0 < t) {f : ℝ → ℝ} {C : ℝ} (hm : AEStronglyMeasurable f mu) (hC : ∀ᵐ y ∂mu, |f y| ≤ C) (x : ℝ) : |P t f x| ≤ C := by
  have hC0 : 0 ≤ C := by
    haveI : NeZero mu := ⟨fun h => by
      have := vol_ac; rw [h] at this
      exact absurd (Measure.absolutelyContinuous_zero_iff.mp this) (NeZero.ne _)⟩
    obtain ⟨y, hy⟩ := hC.exists; exact (abs_nonneg _).trans hy
  refine (P_abs_le ht f x).trans ?_
  rw [P_pos ht]
  by_cases hx : x = 0
  · subst hx; simpa [k0] using hC0
  · have h1 := (kmass ht hx).1.mul_const C
    calc _ ≤ ∫ y, k t x y * C ∂mu := by
          refine integral_mono_ae ?_ h1 ?_
          · refine Integrable.mono' h1 ((k_meas1 t x).aestronglyMeasurable.mul (continuous_abs.comp_aestronglyMeasurable hm)) ?_
            filter_upwards [hC] with y hy
            rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (k_nonneg ht x y)]
            exact mul_le_mul_of_nonneg_left hy (k_nonneg ht x y)
          · filter_upwards [hC] with y hy using mul_le_mul_of_nonneg_left hy (k_nonneg ht x y)
      _ = C := by rw [integral_mul_const, (kmass ht hx).2, one_mul]

lemma P_pair (ht : 0 < t) {a b : ℝ → ℝ} {C : ℝ} (ha : Integrable a mu) (hb : AEStronglyMeasurable b mu) (hC : ∀ᵐ y ∂mu, |b y| ≤ C) :
    ∫ x, P t a x * b x ∂mu = ∫ x, a x * P t b x ∂mu := by
  have h1 : Integrable (fun p : ℝ × ℝ => (k t p.1 p.2 * a p.2) * b p.1) (mu.prod mu) := by
    refine (prod_int ht ha).mul_bdd (c := C) hb.comp_fst ?_
    exact Measure.quasiMeasurePreserving_fst.ae hC
  have e1 : ∀ x, P t a x * b x = ∫ y, (k t x y * a y) * b x ∂mu := fun x => by rw [P_pos ht, integral_mul_const]
  have e2 : ∀ y, a y * P t b y = ∫ x, (k t x y * a y) * b x ∂mu := fun y => by
    rw [P_pos ht, ← integral_const_mul]; congr 1; ext x; rw [k_symm]; ring
  simp only [e1, e2]
  exact integral_integral_swap h1

set_option maxHeartbeats 1000000 in
lemma P_semi {s : ℝ} (hs : 0 < s) (ht : 0 < t) {f : ℝ → ℝ} (hm : AEStronglyMeasurable f mu)
    (hi : ∀ z, Integrable (fun y => k t z y * f y) mu) (hC : ∃ C, ∀ z, P t (fun y => |f y|) z ≤ C) (x : ℝ) :
    P (s+t) f x = P s (P t f) x := by
  by_cases hx : x = 0
  · subst hx; rw [P_pos (by positivity), P_pos hs]; simp [k0]
  obtain ⟨C, hC⟩ := hC
  have h1 : Integrable (fun p : ℝ × ℝ => k s x p.1 * (k t p.1 p.2 * f p.2)) (mu.prod mu) := by
    have ma : AEStronglyMeasurable (fun p : ℝ × ℝ => k s x p.1 * (k t p.1 p.2 * f p.2)) (mu.prod mu) :=
      ((k_meas1 s x).comp measurable_fst).aestronglyMeasurable.mul (aesm_prod hm)
    rw [integrable_prod_iff ma]
    refine ⟨Eventually.of_forall fun z => ?_, ?_⟩
    · exact (hi z).const_mul (k s x z)
    have e : ∀ z, ∫ y, ‖k s x z * (k t z y * f y)‖ ∂mu = k s x z * P t (fun y => |f y|) z := by
      intro z
      rw [P_pos ht, ← integral_const_mul]; congr 1; ext y
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (k_nonneg hs x z), abs_of_nonneg (k_nonneg ht z y)]
    simp only [e]
    refine (kmass hs hx).1.mul_bdd (c := C) (P_aesm (continuous_abs.comp_aestronglyMeasurable hm)) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (P_nonneg ht (Eventually.of_forall fun y => abs_nonneg _) z)]; exact hC z
  have e1 : P s (P t f) x = ∫ z, ∫ y, k s x z * (k t z y * f y) ∂mu ∂mu := by
    rw [P_pos hs]; congr 1; ext z; rw [P_pos ht, integral_const_mul]
  rw [e1, integral_integral_swap h1, P_pos (by positivity)]
  congr 1; ext y
  rw [← chap hs ht hx y, ← integral_mul_const]; congr 1; ext z; ring

lemma P_semi1 {s : ℝ} (hs : 0 < s) (ht : 0 < t) {f : ℝ → ℝ} (hf : Integrable f mu) (x : ℝ) :
    P (s+t) f x = P s (P t f) x :=
  P_semi hs ht hf.1 (k_int1 ht hf) ⟨_, fun z => (le_abs_self _).trans (P_le1 ht hf.abs z)⟩ x

lemma P_semi2 {s : ℝ} (hs : 0 < s) (ht : 0 < t) {f : ℝ → ℝ} (hf : MemLp f 2 mu) (x : ℝ) :
    P (s+t) f x = P s (P t f) x :=
  P_semi hs ht hf.1 (k_int2 ht hf) ⟨√(cc t * ∫ y, |f y|^2 ∂mu), fun z => Real.le_sqrt_of_sq_le (P_bdd2 ht hf.abs z)⟩ x

lemma P_congr {f h : ℝ → ℝ} (t : ℝ) (e : f =ᵐ[mu] h) : P t f =ᵐ[mu] P t h := by
  by_cases ht : t ≤ 0
  · filter_upwards [e] with x hx; simp [P, ht, hx]
  · refine Eventually.of_forall fun x => ?_
    rw [P_pos (not_le.mp ht), P_pos (not_le.mp ht)]
    apply integral_congr_ae; filter_upwards [e] with y hy; rw [hy]

end Pfacts

end Bes

namespace Bes
open MeasureTheory Filter Topology Set BERicci.Gamma
open scoped ENNReal ContDiff

lemma cv_aesm {κ u : ℝ → ℝ} (h : Continuous κ) (hu : AEStronglyMeasurable u volume) : AEStronglyMeasurable (cv κ u) volume := by
  have : AEStronglyMeasurable (fun p : ℝ × ℝ => κ (p.1 - p.2) * u p.2) (volume.prod volume) :=
    (h.comp (by fun_prop)).aestronglyMeasurable.mul hu.comp_snd
  exact this.integral_prod_right'

noncomputable def glue (A B : ℝ → ℝ) (x : ℝ) : ℝ := if 0 < x then x⁻¹ * A x else (-x)⁻¹ * B (-x)

lemma glue_L2 {A B : ℝ → ℝ} (hA : MemLp A 2 volume) (hB : MemLp B 2 volume) :
    MemLp (glue A B) 2 mu ∧ ∫ x, (glue A B x)^2 ∂mu ≤ (∫ x, (A x)^2) + ∫ x, (B x)^2 := by
  have hm : AEStronglyMeasurable (glue A B) volume := by
    have e : glue A B = fun x => (Ioi (0:ℝ)).indicator (fun x => x⁻¹ * A x) x + (Iic (0:ℝ)).indicator (fun x => (-x)⁻¹ * B (-x)) x := by
      ext x
      by_cases hx : 0 < x
      · simp [glue, hx, indicator]
      · simp [glue, hx, indicator, not_lt.mp hx]
    rw [e]
    exact ((measurable_inv.aestronglyMeasurable.mul hA.1).indicator measurableSet_Ioi).add
      (((measurable_neg.inv).aestronglyMeasurable.mul (mem_neg hB).1).indicator measurableSet_Iic)
  have hi := hA.integrable_sq.add (mem_neg hB).integrable_sq
  have pt : ∀ x : ℝ, x^2 * (glue A B x)^2 ≤ (A x)^2 + (B (-x))^2 := by
    intro x
    unfold glue
    split_ifs with h
    · have : x^2 * (x⁻¹ * A x)^2 = (A x)^2 := by field_simp
      rw [this]; nlinarith [sq_nonneg (B (-x))]
    · by_cases hx : x = 0
      · subst hx; simp; positivity
      · have : x^2 * ((-x)⁻¹ * B (-x))^2 = (B (-x))^2 := by field_simp
        rw [this]; nlinarith [sq_nonneg (A x)]
  have hi2 : Integrable (fun x => x^2 * (glue A B x)^2) := by
    refine Integrable.mono' hi ((continuous_pow 2).aestronglyMeasurable.mul (hm.pow 2)) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact pt x
  refine ⟨(memLp_two_iff_integrable_sq (aesm_iff.mpr hm)).mpr (integrable_mu.mpr hi2), ?_⟩
  rw [int_mu]
  refine (integral_mono hi2 hi pt).trans (le_of_eq ?_)
  have q := integral_add hA.integrable_sq (mem_neg hB).integrable_sq
  rw [integral_neg_eq_self (fun x => (B x)^2)] at q
  exact q

lemma P_glue {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : MemLp f 2 mu) (x : ℝ) :
    P t f x = glue (cv (g t) (ox f)) (cv (g t) (ox (refl f))) x := by
  unfold glue
  split_ifs with h
  · exact fold2 ht h hf
  · by_cases hx : x = 0
    · subst hx; rw [P_pos ht]; simp [k0]
    · have h' : 0 < -x := by rcases lt_or_gt_of_ne hx with h1 | h1; linarith; exact absurd h1 h
      rw [← fold2 ht h' (refl_mem hf), P_refl ht]
      congr 1; ext y; simp [refl]

lemma self_glue (f : ℝ → ℝ) {x : ℝ} (hx : x ≠ 0) : f x = glue (ox f) (ox (refl f)) x := by
  unfold glue
  split_ifs with h
  · rw [ox_pos _ h]; field_simp
  · have h' : 0 < -x := by rcases lt_or_gt_of_ne hx with h1 | h1; linarith; exact absurd h1 h
    rw [ox_pos _ h']; simp only [refl, neg_neg]; field_simp

lemma heat_tendsto_zero {f : ℝ → ℝ} (hf : MemLp f 2 mu) :
    Tendsto (fun t => eLpNorm (P t f - f) 2 mu) (𝓝[>] 0) (𝓝 0) := by
  have a1 := (heat_zero (ox_mem hf)).add (heat_zero (ox_mem (refl_mem hf)))
  have a2 := ENNReal.tendsto_ofReal (a1.sqrt)
  simp only [add_zero, Real.sqrt_zero, ENNReal.ofReal_zero] at a2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds a2 (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : 0 < t := ht
  rw [eLp2 ((P_L2 ht hf).sub hf)]
  refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
  have m1 : ∀ {u}, MemLp u 2 volume → MemLp (fun x => cv (g t) u x - u x) 2 volume := fun hu =>
    (cv_L2 (g_GB ht) hu (cv_aesm (g_cont t) hu.1)).1.sub hu
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (glue_L2 (m1 (ox_mem hf)) (m1 (ox_mem (refl_mem hf)))).2
  filter_upwards [aex] with x hx
  simp only [Pi.sub_apply]
  rw [P_glue ht hf]; rw [self_glue f hx]
  unfold glue; split_ifs <;> ring

/-- the generator applied to `P_t f` -/
noncomputable def hgen (t : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := glue (cv (g2 t) (ox f)) (cv (g2 t) (ox (refl f)))

lemma hgen_mem {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : MemLp f 2 mu) : MemLp (hgen t f) 2 mu :=
  (glue_L2 (cv_L2 (g2_GB ht) (ox_mem hf) (cv_aesm (g2_cont t) (ox_mem hf).1)).1
    (cv_L2 (g2_GB ht) (ox_mem (refl_mem hf)) (cv_aesm (g2_cont t) (ox_mem (refl_mem hf)).1)).1).1

lemma cv_diffq {t s : ℝ} (ht : 0 < t) (hs : 0 < s) {u : ℝ → ℝ} (hu : MemLp u 2 volume) (x : ℝ) :
    cv (fun z => (s-t)⁻¹ * (g s z - g t z) - g2 t z) u x = (s-t)⁻¹ * (cv (g s) u x - cv (g t) u x) - cv (g2 t) u x := by
  have i1 := cv_int (g_GB hs).mem hu x
  have i2 := cv_int (g_GB ht).mem hu x
  have i3 := cv_int (g2_GB ht).mem hu x
  have q1 := integral_sub i1 i2
  have q2 := integral_sub ((i1.sub i2).const_mul (s-t)⁻¹) i3
  simp only [Pi.sub_apply] at q2
  unfold cv
  rw [← q1, ← integral_const_mul, ← q2]
  congr 1; ext y; ring

lemma heat_deriv {f : ℝ → ℝ} (hf : MemLp f 2 mu) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun s => eLpNorm ((s - t)⁻¹ • (P s f - P t f) - hgen t f) 2 mu) (𝓝[≠] t) (𝓝 0) := by
  set u := ox f
  set v := ox (refl f)
  have hu : MemLp u 2 volume := ox_mem hf
  have hv : MemLp v 2 volume := ox_mem (refl_mem hf)
  have a1 := ((g_dt_L1 ht).pow 2).mul_const ((∫ y, (u y)^2) + ∫ y, (v y)^2)
  have a2 := ENNReal.tendsto_ofReal (a1.sqrt)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, Real.sqrt_zero, ENNReal.ofReal_zero] at a2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds a2 (Eventually.of_forall fun _ => zero_le) ?_
  have h1 : ∀ᶠ s in 𝓝[≠] t, 0 < s := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)
  filter_upwards [h1] with s hs
  set κ : ℝ → ℝ := fun z => (s-t)⁻¹ * (g s z - g t z) - g2 t z
  have hκ : GB κ := (((g_GB hs).sub (g_GB ht)).smul (s-t)⁻¹).sub (g2_GB ht)
  have c1 := cv_L2 hκ hu (cv_aesm hκ.1 hu.1)
  have c2 := cv_L2 hκ hv (cv_aesm hκ.1 hv.1)
  have e : (s - t)⁻¹ • (P s f - P t f) - hgen t f = glue (cv κ u) (cv κ v) := by
    ext x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [P_glue hs hf, P_glue ht hf]
    unfold hgen glue
    split_ifs
    · rw [cv_diffq ht hs hu]; ring
    · rw [cv_diffq ht hs hv]; ring
  have gl := glue_L2 c1.1 c2.1
  rw [e, eLp2 gl.1]
  refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
  refine gl.2.trans ?_
  rw [mul_add]; exact add_le_add c1.2 c2.2

lemma lac_of_deriv {w w' : ℝ → ℝ} (h : ∀ x, x ≠ 0 → HasDerivAt w (w' x) x) (hc : ContinuousOn w' {0}ᶜ) : LAC w := by
  have hU : ContDiffOn ℝ 1 w {0}ᶜ := by
    rw [show (1:WithTop ℕ∞) = 0 + 1 by simp, contDiffOn_succ_iff_deriv_of_isOpen isOpen_compl_singleton]
    refine ⟨fun y hy => (h y hy).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hc.congr fun y hy => (h y hy).deriv
  intro a b hab
  refine (hU.mono ?_).absolutelyContinuousOnInterval
  rintro x hx rfl
  rcases mem_uIcc.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith

lemma cv_odd {t : ℝ} {u : ℝ → ℝ} (ho : ∀ y, u (-y) = - u y) (x : ℝ) : cv (g t) u (-x) = - cv (g t) u x := by
  unfold cv
  rw [← integral_neg_eq_self, ← integral_neg]
  congr 1; ext y; rw [ho, ← g_neg t (-x - -y)]; ring_nf

lemma cv_zero {t : ℝ} {u : ℝ → ℝ} (ho : ∀ y, u (-y) = - u y) : cv (g t) u 0 = 0 := by
  have := cv_odd (t := t) ho 0; simp at this; linarith

lemma cv_cont {t : ℝ} (ht : 0 < t) {u : ℝ → ℝ} (hu : MemLp u 2 volume) : Continuous (cv (g t) u) ∧ Continuous (cv (g1 t) u) :=
  ⟨continuous_iff_continuousAt.mpr fun x => (cv_deriv (g_GB ht) (g1_GB ht) (g_deriv ht) hu x).continuousAt,
   continuous_iff_continuousAt.mpr fun x => (cv_deriv (g1_GB ht) (g2_GB ht) (g1_deriv ht) hu x).continuousAt⟩

/-- `d/dy (U/y) * y` -/
noncomputable def dU (t : ℝ) (u : ℝ → ℝ) (y : ℝ) : ℝ := cv (g1 t) u y - y⁻¹ * cv (g t) u y

lemma dU_deriv {t : ℝ} (ht : 0 < t) {u : ℝ → ℝ} (hu : MemLp u 2 volume) {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun y => y⁻¹ * cv (g t) u y) (y⁻¹ * dU t u y) y := by
  refine ((hasDerivAt_inv hy).mul (cv_deriv (g_GB ht) (g1_GB ht) (g_deriv ht) hu y)).congr_deriv ?_
  unfold dU; field_simp; ring

lemma dU_mem {t : ℝ} (ht : 0 < t) {u : ℝ → ℝ} (hu : MemLp u 2 volume) (ho : ∀ y, u (-y) = - u y) : MemLp (dU t u) 2 volume := by
  have m1 := (cv_L2 (g1_GB ht) hu (cv_aesm (g1_cont t) hu.1)).1
  have m0 := (cv_L2 (g_GB ht) hu (cv_aesm (g_cont t) hu.1)).1
  refine m1.sub ?_
  obtain ⟨B, hB0, hB⟩ := cv_bdd (g1_GB ht).mem hu
  have hU : ∀ y, |cv (g t) u y| ≤ B * |y| := by
    intro y
    have := (convex_univ).norm_image_sub_le_of_norm_hasDerivWithin_le (f := cv (g t) u) (f' := cv (g1 t) u) (C := B)
      (fun x _ => (cv_deriv (g_GB ht) (g1_GB ht) (g_deriv ht) hu x).hasDerivWithinAt) (fun x _ => hB x) (mem_univ 0) (mem_univ y)
    simpa [cv_zero ho] using this
  have hm : AEStronglyMeasurable (fun y => y⁻¹ * cv (g t) u y) volume := measurable_inv.aestronglyMeasurable.mul m0.1
  rw [memLp_two_iff_integrable_sq hm]
  have hI : Integrable ((Icc (-1:ℝ) 1).indicator fun _ => B^2) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  refine Integrable.mono' (m0.integrable_sq.add hI) (hm.pow 2) (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply, mul_pow]
  by_cases hy : y ∈ Icc (-1:ℝ) 1
  · rw [indicator_of_mem hy]
    have h1 : (cv (g t) u y)^2 ≤ B^2 * y^2 := by
      rw [← sq_abs, ← sq_abs y, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hU y) 2
    by_cases h0 : y = 0
    · subst h0; simp; positivity
    · have : (y⁻¹)^2 * (cv (g t) u y)^2 ≤ B^2 := by
        calc _ ≤ (y⁻¹)^2 * (B^2 * y^2) := by gcongr
          _ = B^2 := by field_simp
      nlinarith [sq_nonneg (cv (g t) u y)]
  · rw [indicator_of_notMem hy, add_zero]
    have h1 : 1 < |y| := by by_contra h; push Not at h; exact hy (abs_le.mp h)
    have : (y⁻¹)^2 ≤ 1 := by
      rw [← sq_abs, abs_inv]
      exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h1.le)
    exact mul_le_of_le_one_left (sq_nonneg _) this

/-- derivative of the heat flow -/
noncomputable def dP (t : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := glue (dU t (ox f)) (fun y => - dU t (ox (refl f)) y)

lemma dP_deriv {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : MemLp f 2 mu) {x : ℝ} (hx : x ≠ 0) : HasDerivAt (P t f) (dP t f x) x := by
  have e : P t f = glue (cv (g t) (ox f)) (cv (g t) (ox (refl f))) := funext (P_glue ht hf)
  rw [e]
  rcases lt_or_gt_of_ne hx with h | h
  · have h1 := (dU_deriv ht (ox_mem (refl_mem hf)) (y := -x) (neg_ne_zero.mpr hx)).comp x (hasDerivAt_neg x)
    have e2 : dP t f x = (-x)⁻¹ * dU t (ox (refl f)) (-x) * -1 := by
      unfold dP glue; rw [if_neg (not_lt.mpr h.le)]; ring
    rw [e2]
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with y hy
    unfold glue; rw [if_neg (not_lt.mpr (le_of_lt hy))]; rfl
  · have h1 := dU_deriv ht (ox_mem hf) hx
    have e2 : dP t f x = x⁻¹ * dU t (ox f) x := by unfold dP glue; rw [if_pos h]
    rw [e2]
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h] with y hy
    unfold glue; rw [if_pos hy]

lemma dU_cont {t : ℝ} (ht : 0 < t) {u : ℝ → ℝ} (hu : MemLp u 2 volume) : ContinuousOn (dU t u) {0}ᶜ := by
  obtain ⟨c0, c1⟩ := cv_cont ht hu
  exact c1.continuousOn.sub ((continuousOn_inv₀).mul c0.continuousOn)

lemma glue_cont {A B : ℝ → ℝ} (hA : ContinuousOn A {0}ᶜ) (hB : ContinuousOn B {0}ᶜ) : ContinuousOn (glue A B) {0}ᶜ := by
  intro x hx
  have hx : x ≠ 0 := hx
  apply ContinuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne hx with h | h
  · have b : ContinuousAt B (-x) := hB.continuousAt (isOpen_compl_singleton.mem_nhds (neg_ne_zero.mpr hx))
    have : ContinuousAt (fun x => (-x)⁻¹ * B (-x)) x :=
      (continuousAt_neg.inv₀ (neg_ne_zero.mpr hx)).mul (b.comp (f := fun x : ℝ => -x) continuousAt_neg)
    refine this.congr ?_
    filter_upwards [gt_mem_nhds h] with y hy
    unfold glue; rw [if_neg (not_lt.mpr (le_of_lt hy))]
  · have b : ContinuousAt A x := hA.continuousAt (isOpen_compl_singleton.mem_nhds hx)
    have : ContinuousAt (fun x => x⁻¹ * A x) x := (continuousAt_inv₀ hx).mul b
    refine this.congr ?_
    filter_upwards [lt_mem_nhds h] with y hy
    unfold glue; rw [if_pos hy]

lemma P_V {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : MemLp f 2 mu) : V (P t f) := by
  have hrf := refl_mem hf
  refine ⟨lac_of_deriv (fun x hx => dP_deriv ht hf hx) (glue_cont (dU_cont ht (ox_mem hf)) (dU_cont ht (ox_mem hrf)).neg), P_L2 ht hf, ?_⟩
  refine (memLp_congr_ae ?_).mpr (glue_L2 (dU_mem ht (ox_mem hf) (ox_odd f)) (dU_mem ht (ox_mem hrf) (ox_odd _)).neg).1
  filter_upwards [aex] with x hx
  exact (dP_deriv ht hf hx).deriv

lemma half {t : ℝ} (ht : 0 < t) {u K : ℝ → ℝ} (hu : MemLp u 2 volume) (ho : ∀ y, u (-y) = - u y) (hK : CC K) :
    ∫ y in Ioi (0:ℝ), (y * cv (g1 t) u y - cv (g t) u y) * deriv K y = - ∫ y in Ioi (0:ℝ), (y * cv (g2 t) u y) * K y := by
  obtain ⟨c0, c1⟩ := cv_cont ht hu
  set Z : ℝ → ℝ := fun y => y * cv (g1 t) u y - cv (g t) u y with hZ
  have cZ : Continuous Z := (continuous_id.mul c1).sub c0
  have dZ : ∀ y, HasDerivAt Z (y * cv (g2 t) u y) y := by
    intro y
    refine (((hasDerivAt_id y).mul (cv_deriv (g1_GB ht) (g2_GB ht) (g1_deriv ht) hu y)).sub
      (cv_deriv (g_GB ht) (g1_GB ht) (g_deriv ht) hu y)).congr_deriv ?_
    simp only [id]; ring
  have dK : ∀ y, HasDerivAt K (deriv K y) y := fun y => (hK.1.differentiable (by simp) y).hasDerivAt
  have cK' : Continuous (deriv K) := hK.1.continuous_deriv (by simp)
  have i1 : Integrable (Z * deriv K) := (cZ.mul cK').integrable_of_hasCompactSupport hK.2.deriv.mul_left
  have m2 := (cv_L2 (g2_GB ht) hu (cv_aesm (g2_cont t) hu.1)).1
  have mK : MemLp (fun y => y * K y) 2 volume :=
    (continuous_id.mul hK.1.continuous).memLp_of_hasCompactSupport hK.2.mul_left
  have i2 : Integrable ((fun y => y * cv (g2 t) u y) * K) :=
    (m2.integrable_mul mK).congr (Eventually.of_forall fun y => by simp only [Pi.mul_apply]; ring)
  have := integral_Ioi_mul_deriv_eq_deriv_mul (a := 0) (a' := 0) (b' := 0) (u := Z) (v := K) (u' := fun y => y * cv (g2 t) u y) (v' := deriv K)
    (fun y _ => dZ y) (fun y _ => dK y) i1.integrableOn i2.integrableOn ?_ ?_
  · rw [this]; simp
  · have h0 : (Z * K) 0 = 0 := by simp [hZ, cv_zero ho]
    have q : Tendsto (Z * K) (𝓝[>] 0) (𝓝 ((Z * K) 0)) := ((cZ.mul hK.1.continuous).tendsto 0).mono_left nhdsWithin_le_nhds
    rwa [h0] at q
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨R, hR⟩ := hK.2.isCompact.isBounded.subset_closedBall (0:ℝ)
    filter_upwards [eventually_gt_atTop (max R 0)] with y hy
    have h1 : y ∉ tsupport K := fun h => by
      have := hR h
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
      linarith [le_abs_self y, le_max_left R 0]
    simp [image_eq_zero_of_notMem_tsupport h1]

lemma split0 {F : ℝ → ℝ} (h : Integrable F) : ∫ x, F x = (∫ x in Ioi (0:ℝ), F x) + ∫ x in Ioi (0:ℝ), F (-x) := by
  rw [integral_comp_neg_Ioi, neg_zero, add_comm]
  exact (intervalIntegral.integral_Iic_add_Ioi h.integrableOn h.integrableOn).symm

lemma gen_CC {t : ℝ} (ht : 0 < t) {f K : ℝ → ℝ} (hf : MemLp f 2 mu) (hK : CC K) :
    ∫ x, deriv (P t f) x * deriv K x ∂mu = - ∫ x, K x * hgen t f x ∂mu := by
  have hKV := V_C1 hK.1 hK.2
  have hw := P_V ht hf
  have hrf := refl_mem hf
  have i1 := integrable_mu.mp (int_mul hw.dmem hKV.dmem)
  have i2 := integrable_mu.mp (int_mul hKV.mem (hgen_mem ht hf))
  have hK' : CC (fun y => K (-y)) := ⟨hK.1.comp contDiff_neg, hK.2.comp_homeomorph (Homeomorph.neg ℝ)⟩
  have h1 := half ht (ox_mem hf) (ox_odd f) hK
  have h2 := half ht (ox_mem hrf) (ox_odd _) hK'
  rw [int_mu, int_mu, split0 i1, split0 i2, neg_add]
  congr 1
  · convert h1 using 1
    · refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx : 0 < x := hx
      rw [(dP_deriv ht hf hx.ne').deriv]
      unfold dP glue dU; rw [if_pos hx]; field_simp
    · congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx : 0 < x := hx
      unfold hgen glue; rw [if_pos hx]; field_simp
  · convert h2 using 1
    · refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx : 0 < x := hx
      rw [(dP_deriv ht hf (neg_ne_zero.mpr hx.ne')).deriv, deriv_comp_neg]
      unfold dP glue dU; rw [if_neg (by linarith), neg_neg]; field_simp
    · congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx : 0 < x := hx
      unfold hgen glue; rw [if_neg (by linarith), neg_neg]; field_simp

lemma abs_int_le {a b : ℝ → ℝ} (ha : MemLp a 2 mu) (hb : MemLp b 2 mu) {ε : ℝ} (hε : 0 < ε) (h : ∫ x, (b x)^2 ∂mu ≤ ε^2) :
    |∫ x, a x * b x ∂mu| ≤ ε * ((∫ x, (a x)^2 ∂mu) + 1) / 2 := by
  have i1 := ha.integrable_sq.const_mul (ε/2)
  have i2 := hb.integrable_sq.const_mul (1/(2*ε))
  have h1 : |∫ x, a x * b x ∂mu| ≤ ∫ x, ((ε/2) * (a x)^2 + (1/(2*ε)) * (b x)^2) ∂mu := by
    refine abs_integral_le_integral_abs.trans (integral_mono (int_mul ha hb).abs (i1.add i2) fun x => ?_)
    simp only
    have e : (ε/2) * (a x)^2 + (1/(2*ε)) * (b x)^2 - |a x * b x| = (1/(2*ε)) * (ε * |a x| - |b x|)^2 := by
      rw [abs_mul, ← sq_abs (a x), ← sq_abs (b x)]; field_simp; ring
    have : 0 ≤ (1/(2*ε)) * (ε * |a x| - |b x|)^2 := by positivity
    linarith
  rw [integral_add i1 i2, integral_const_mul, integral_const_mul] at h1
  have : (1/(2*ε)) * ∫ x, (b x)^2 ∂mu ≤ ε/2 := by
    calc _ ≤ (1/(2*ε)) * ε^2 := by gcongr
      _ = ε/2 := by field_simp
  linarith

lemma gen_V {w h : ℝ → ℝ} (hw : V w) (hh : MemLp h 2 mu)
    (H : ∀ K, CC K → ∫ x, deriv w x * deriv K x ∂mu = - ∫ x, K x * h x ∂mu) {G : ℝ → ℝ} (hG : V G) :
    ∫ x, deriv w x * deriv G x ∂mu = - ∫ x, G x * h x ∂mu := by
  set T := (∫ x, deriv w x * deriv G x ∂mu) + ∫ x, G x * h x ∂mu with hT
  set M := ((∫ x, (deriv w x)^2 ∂mu) + 1) / 2 + ((∫ x, (h x)^2 ∂mu) + 1) / 2 with hM
  have hM0 : 0 < M := by
    have h1 : 0 ≤ ∫ x, (deriv w x)^2 ∂mu := integral_nonneg fun x => sq_nonneg _
    have h2 : 0 ≤ ∫ x, (h x)^2 ∂mu := integral_nonneg fun x => sq_nonneg _
    positivity
  have key : ∀ ε : ℝ, 0 < ε → |T| ≤ ε * M := by
    intro ε hε
    obtain ⟨K, hK, c1, c2⟩ := dense_CC hG (ε := ε^2) (by positivity)
    have hKV := V_C1 hK.1 hK.2
    have b1 := abs_int_le hw.dmem (hG.dmem.sub hKV.dmem) hε c2.le
    have b2 := abs_int_le hh (hG.mem.sub hKV.mem) hε c1.le
    have e1 : ∫ x, deriv w x * (deriv G - deriv K) x ∂mu = (∫ x, deriv w x * deriv G x ∂mu) - ∫ x, deriv w x * deriv K x ∂mu := by
      rw [← integral_sub (int_mul hw.dmem hG.dmem) (int_mul hw.dmem hKV.dmem)]; congr 1; ext x; simp only [Pi.sub_apply]; ring
    have e2 : ∫ x, h x * (G - K) x ∂mu = (∫ x, G x * h x ∂mu) - ∫ x, K x * h x ∂mu := by
      rw [← integral_sub (int_mul hG.mem hh) (int_mul hKV.mem hh)]; congr 1; ext x; simp only [Pi.sub_apply]; ring
    have e3 : T = ∫ x, deriv w x * (deriv G - deriv K) x ∂mu + ∫ x, h x * (G - K) x ∂mu := by
      rw [e1, e2, H K hK, hT]; ring
    rw [e3, hM]
    refine (abs_add_le _ _).trans ?_
    linarith
  have : |T| = 0 := by
    by_contra hne
    have hp : 0 < |T| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
    have := key (|T|/(2*M)) (by positivity)
    have e : |T|/(2*M) * M = |T|/2 := by field_simp
    rw [e] at this; linarith
  have := abs_eq_zero.mp this
  linarith

lemma P_gen {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : MemLp f 2 mu) : IsGenerator mu En (P t f) (hgen t f) := by
  have hw := P_V ht hf
  refine ⟨hw.en_lt, hgen_mem ht hf, fun G hG => ?_⟩
  obtain ⟨G', hG', he⟩ := exists_rep hG
  rw [← bilin_congr EventuallyEq.rfl he, bilin_V hw hG', gen_V hw (hgen_mem ht hf) (fun K hK => gen_CC ht hf hK) hG']
  congr 1; apply integral_congr_ae; filter_upwards [he] with x hx; rw [hx]

lemma heat : IsHeatSemigroup mu En P where
  ae_congr t f h e := P_congr t e
  memLp t ht f hf := by
    rcases ht.eq_or_lt with h | h
    · rw [← h, P_zero]; exact hf
    · exact P_L2 h hf
  zero f := by rw [P_zero]
  tendsto_zero f hf := heat_tendsto_zero hf
  hasDeriv f hf t ht := ⟨hgen t f, P_gen ht hf, heat_deriv hf ht⟩

lemma dirichletForm : IsDirichletForm mu En := by
  apply dirichlet
  intro f hf ε hε
  have h1 := (heat_tendsto_zero hf).eventually (gt_mem_nhds hε)
  obtain ⟨t, h2, ht⟩ := (h1.and self_mem_nhdsWithin).exists
  have ht : 0 < t := ht
  refine ⟨P t f, (P_V ht hf).en_lt, ?_⟩
  rw [← neg_sub, eLpNorm_neg]; exact h2

end Bes

namespace Bes
open MeasureTheory Filter Topology Set BERicci.Gamma
open scoped ENNReal ContDiff

lemma GB.tend {κ : ℝ → ℝ} (h : GB κ) : Tendsto κ atTop (𝓝 0) := by
  obtain ⟨hc, M, b, hM, hb, hz⟩ := h
  have h1 : Tendsto (fun z : ℝ => b * z^2) atTop atTop := (tendsto_pow_atTop (by norm_num)).const_mul_atTop hb
  have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul M
  rw [mul_zero] at h2
  refine squeeze_zero_norm (fun z => ?_) h2
  refine (hz z).trans (le_of_eq ?_)
  simp only [Function.comp, neg_mul]

noncomputable def qk (h x y : ℝ) : ℝ := (y/x) * (g h (x-y) + g h (x+y)) - (2*h/x^2) * (g h (x-y) - g h (x+y))

lemma qk_deriv {h : ℝ} (hh : 0 < h) {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    HasDerivAt (qk h x) (-(y * (x * (g1 h (x-y) - g1 h (x+y)) - (g h (x-y) - g h (x+y))) / x^2)) y := by
  have d1 : HasDerivAt (fun y => g h (x-y)) (- g1 h (x-y)) y := by
    have := (g_deriv hh (x-y)).comp y ((hasDerivAt_id y).const_sub x)
    exact this.congr_deriv (by ring)
  have d2 : HasDerivAt (fun y => g h (x+y)) (g1 h (x+y)) y := by
    have := (g_deriv hh (x+y)).comp y ((hasDerivAt_id y).const_add x)
    exact this.congr_deriv (by ring)
  have d3 : HasDerivAt (fun y : ℝ => y/x) (1/x) y := (hasDerivAt_id y).div_const x
  refine ((d3.mul (d1.add d2)).sub ((d1.sub d2).const_mul (2*h/x^2))).congr_deriv ?_
  simp only [Pi.add_apply]
  unfold g1; field_simp; ring

lemma qk_abs {h : ℝ} (hh : 0 < h) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : |qk h x y| ≤ y^2 * k h x y := by
  have hxy : 0 < x*y := by positivity
  have e : y^2 * k h x y = (y/x) * (g h (x-y) - g h (x+y)) := by
    unfold k; rw [if_pos hxy]; field_simp
  rw [e]
  unfold qk
  set a := x*y/h with ha
  have ha0 : 0 < a := by positivity
  set G := g h (x-y) with hG
  have hG0 : 0 < G := g_pos hh _
  have hp : g h (x+y) = G * Real.exp (-a) := by rw [gpm hh, neg_div]
  rw [hp]
  set E := Real.exp (-a) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have h1 : 1 - E ≤ a := by linarith [Real.add_one_le_exp (-a)]
  have h2 : (1+a) * E ≤ 1 := by
    have : 1 + a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
    calc _ ≤ Real.exp a * E := by gcongr
      _ = 1 := by rw [hE, ← Real.exp_add]; simp
  have hyx : 2*h/x^2 * a = 2*(y/x) := by rw [ha]; field_simp
  have hc : 0 < 2*h/x^2 := by positivity
  rw [abs_le]
  constructor
  · -- (2h/x²)(G - GE) ≤ (2y/x) G
    have : 2*h/x^2 * (G - G*E) ≤ 2*(y/x) * G := by
      rw [← hyx]
      calc _ = 2*h/x^2 * (G * (1-E)) := by ring
        _ ≤ 2*h/x^2 * (G * a) := by gcongr
        _ = _ := by ring
    linarith
  · have : 2*(y/x) * (G*E) ≤ 2*h/x^2 * (G - G*E) := by
      rw [← hyx]
      calc _ = 2*h/x^2 * (G * (a*E)) := by ring
        _ ≤ 2*h/x^2 * (G * (1-E)) := by gcongr; linarith
        _ = _ := by ring
    linarith

lemma dU_eq {h : ℝ} (hh : 0 < h) {x : ℝ} (hx0 : 0 < x) {w : ℝ → ℝ} (hw : MemLp w 2 mu) :
    Integrable (fun y => (x * (g1 h (x-y) - g1 h (x+y)) - (g h (x-y) - g h (x+y))) * hx w y) ∧
    x⁻¹ * dU h (ox w) x = (x^2)⁻¹ * ∫ y, (x * (g1 h (x-y) - g1 h (x+y)) - (g h (x-y) - g h (x+y))) * hx w y := by
  have ha := hx_mem hw
  have gen : ∀ κ κ' : ℝ → ℝ, MemLp κ 2 volume → (∀ y, κ' y = κ (x - -y)) → 
      Integrable (fun y => (κ (x-y) - κ' y) * hx w y) ∧ cv κ (ox w) x = ∫ y, (κ (x-y) - κ' y) * hx w y := by
    intro κ κ' hκ e
    have i1 := cv_int hκ ha x
    have i2 := cv_int hκ (mem_neg ha) x
    have i3 : Integrable (fun y => κ' y * hx w y) := by
      refine i2.comp_neg.congr (Eventually.of_forall fun y => ?_)
      simp only [neg_neg, e]
    have e3 : ∫ y, κ' y * hx w y = ∫ y, κ (x-y) * hx w (-y) := by
      rw [← integral_neg_eq_self (fun y => κ (x-y) * hx w (-y))]
      congr 1; ext y; simp only [neg_neg, e]
    have ii : Integrable (fun y => (κ (x-y) - κ' y) * hx w y) := (i1.sub i3).congr (Eventually.of_forall fun y => by simp only [Pi.sub_apply]; ring)
    refine ⟨ii, ?_⟩
    have q := integral_sub i1 i3
    have q2 := integral_sub i1 i2
    rw [e3, ← q2] at q
    unfold cv ox
    calc _ = ∫ y, (κ (x-y) * hx w y - κ (x-y) * hx w (-y)) := by congr 1; ext y; ring
      _ = ∫ y, (κ (x-y) * hx w y - κ' y * hx w y) := q.symm
      _ = _ := by congr 1; ext y; ring
  obtain ⟨a1, a2⟩ := gen (g1 h) (fun y => g1 h (x+y)) (g1_GB hh).mem (fun y => by rw [sub_neg_eq_add])
  obtain ⟨b1, b2⟩ := gen (g h) (fun y => g h (x+y)) (g_GB hh).mem (fun y => by rw [sub_neg_eq_add])
  have ii := (a1.const_mul x).sub b1
  refine ⟨ii.congr (Eventually.of_forall fun y => by simp only [Pi.sub_apply]; ring), ?_⟩
  have q := integral_sub (a1.const_mul x) b1
  unfold dU
  rw [a2, b2]
  have e : ∫ y, (x * (g1 h (x-y) - g1 h (x+y)) - (g h (x-y) - g h (x+y))) * hx w y =
     x * (∫ y, (g1 h (x-y) - g1 h (x+y)) * hx w y) - ∫ y, (g h (x-y) - g h (x+y)) * hx w y := by
    rw [← integral_const_mul, ← q]; congr 1; ext y; ring
  rw [e]; field_simp

lemma grad_pos {h : ℝ} (hh : 0 < h) {x : ℝ} (hx0 : 0 < x) {w : ℝ → ℝ} (hw : MemLp w 2 mu) (hdw : MemLp (deriv w) 2 mu)
    {B : ℝ} (hB : ∀ y, |w y| ≤ B) (hd : ∀ y, y ≠ 0 → DifferentiableAt ℝ w y) :
    (x⁻¹ * dU h (ox w) x)^2 ≤ P h (fun y => (deriv w y)^2) x := by
  obtain ⟨i1, e1⟩ := dU_eq hh hx0 hw
  set c : ℝ → ℝ := fun y => -(y * (x * (g1 h (x-y) - g1 h (x+y)) - (g h (x-y) - g h (x+y))) / x^2) with hc
  have e2 : x⁻¹ * dU h (ox w) x = - ∫ y in Ioi (0:ℝ), w y * c y := by
    rw [e1, ← integral_const_mul, ← integral_neg, ← integral_indicator measurableSet_Ioi]
    congr 1; ext y
    by_cases hy : y ∈ Ioi (0:ℝ)
    · simp only [hx, indicator_of_mem hy, hc]; field_simp
    · simp [hx, indicator_of_notMem hy]
  have j1 : IntegrableOn (w * c) (Ioi 0) := by
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine (i1.const_mul (-(x^2)⁻¹)).congr (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ Ioi (0:ℝ)
    · simp only [hx, indicator_of_mem hy, hc, Pi.mul_apply]; field_simp
    · simp [hx, indicator_of_notMem hy]
  -- |w'| k is integrable
  have ik := k_int2 hh hdw.abs x
  have ik' := integrable_mu.mp ik
  have qc : Continuous (qk h x) := continuous_iff_continuousAt.mpr fun y => (qk_deriv hh hx0.ne' y).continuousAt
  have bd : ∀ y ∈ Ioi (0:ℝ), ‖(deriv w * qk h x) y‖ ≤ y^2 * (k h x y * |deriv w y|) := by
    intro y hy
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, mul_comm]
    calc _ ≤ (y^2 * k h x y) * |deriv w y| := mul_le_mul_of_nonneg_right (qk_abs hh hx0 hy) (abs_nonneg _)
      _ = _ := by ring
  have j2 : IntegrableOn (deriv w * qk h x) (Ioi 0) :=
    Integrable.mono' ik'.integrableOn (((measurable_deriv w).mul qc.measurable).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall bd))
  have t0 : Tendsto (qk h x) (𝓝[>] 0) (𝓝 0) := by
    have : qk h x 0 = 0 := by simp [qk]
    have q : Tendsto (qk h x) (𝓝[>] 0) (𝓝 (qk h x 0)) := (qc.tendsto 0).mono_left nhdsWithin_le_nhds
    rwa [this] at q
  have t1 : Tendsto (qk h x) atTop (𝓝 0) := by
    have s1 : Tendsto (fun y : ℝ => y - x) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
    have s2 : Tendsto (fun y : ℝ => x + y) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
    have a0 := (g_GB hh).tend.comp s1
    have a1 := (g1_GB hh).tend.comp s1
    have b0 := (g_GB hh).tend.comp s2
    have b1 := (g1_GB hh).tend.comp s2
    have := (((a0.const_mul x).sub (a1.const_mul (2*h))).add (((b0.const_mul (-x)).sub (b1.const_mul (2*h))))).const_mul (1/x) |>.sub
      ((a0.sub b0).const_mul (2*h/x^2))
    simp only [mul_zero, sub_zero, add_zero] at this
    refine this.congr fun y => ?_
    simp only [Function.comp]
    unfold qk g1
    rw [← g_neg h (x-y), neg_sub]
    field_simp; ring
  have bb : ∀ {l : Filter ℝ}, Tendsto (qk h x) l (𝓝 0) → Tendsto (w * qk h x) l (𝓝 0) := by
    intro l hl
    have := hl.abs.const_mul B
    rw [abs_zero, mul_zero] at this
    refine squeeze_zero_norm (fun y => ?_) this
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hB y) (abs_nonneg _)
  have ibp := integral_Ioi_mul_deriv_eq_deriv_mul (a := 0) (a' := 0) (b' := 0) (u := w) (v := qk h x) (u' := deriv w) (v' := c)
    (fun y hy => (hd y (ne_of_gt hy)).hasDerivAt) (fun y _ => qk_deriv hh hx0.ne' y) j1 j2 (bb t0) (bb t1)
  rw [e2, ibp]
  have ab : |∫ y in Ioi (0:ℝ), deriv w y * qk h x y| ≤ P h (fun y => |deriv w y|) x := by
    rw [P_pos hh, int_mu]
    calc _ ≤ ∫ y in Ioi (0:ℝ), y^2 * (k h x y * |deriv w y|) := by
          refine norm_integral_le_of_norm_le ik'.integrableOn ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall bd))
      _ ≤ _ := setIntegral_le_integral ik' (Eventually.of_forall fun y => mul_nonneg (sq_nonneg _) (mul_nonneg (k_nonneg hh x y) (abs_nonneg _)))
  calc _ = |∫ y in Ioi (0:ℝ), deriv w y * qk h x y|^2 := by rw [sq_abs]; ring
    _ ≤ (P h (fun y => |deriv w y|) x)^2 := pow_le_pow_left₀ (abs_nonneg _) ab 2
    _ ≤ _ := by
      have := P_sq hh hdw.abs x
      have e : (fun y => (|deriv w| y)^2) = fun y => (deriv w y)^2 := funext fun y => sq_abs (deriv w y)
      rw [e] at this; exact this

lemma grad {h : ℝ} (hh : 0 < h) {x : ℝ} (hx0 : x ≠ 0) {w : ℝ → ℝ} (hw : MemLp w 2 mu) (hdw : MemLp (deriv w) 2 mu)
    {B : ℝ} (hB : ∀ y, |w y| ≤ B) (hd : ∀ y, y ≠ 0 → DifferentiableAt ℝ w y) :
    (deriv (P h w) x)^2 ≤ P h (fun y => (deriv w y)^2) x := by
  rw [(dP_deriv hh hw hx0).deriv]
  rcases lt_or_gt_of_ne hx0 with hl | hl
  · have dr : deriv (refl w) = fun y => - deriv w (-y) := by ext y; exact deriv_comp_neg w y
    have h1 := grad_pos hh (x := -x) (by linarith) (refl_mem hw) (by rw [dr]; exact (refl_mem hdw).neg) (fun y => hB (-y))
      (fun y hy => (hd (-y) (neg_ne_zero.mpr hy)).comp y differentiableAt_id.neg)
    have e : P h (fun y => (deriv w y)^2) x = P h (fun y => (deriv (refl w) y)^2) (-x) := by
      rw [P_refl hh]; congr 1; ext y; rw [dr]; simp [refl]
    rw [e]
    refine le_trans (le_of_eq ?_) h1
    unfold dP glue; rw [if_neg (by linarith)]; ring
  · have h1 := grad_pos hh hl hw hdw hB hd
    unfold dP glue; rw [if_pos hl]; exact h1

/-! L² convergence calculus -/
lemma cs2 {a b : ℝ → ℝ} (ha : MemLp a 2 mu) (hb : MemLp b 2 mu) :
    |∫ x, a x * b x ∂mu| ≤ √(∫ x, (a x)^2 ∂mu) * √(∫ x, (b x)^2 ∂mu) := by
  have hA : 0 ≤ ∫ x, (a x)^2 ∂mu := integral_nonneg fun x => sq_nonneg _
  rw [← Real.sqrt_mul hA]
  apply Real.abs_le_sqrt
  have key : ∀ s : ℝ, 0 ≤ (∫ x, (a x)^2 ∂mu) * (s*s) + (2 * ∫ x, a x * b x ∂mu) * s + ∫ x, (b x)^2 ∂mu := by
    intro s
    have h0 : 0 ≤ ∫ x, (s * a x + b x)^2 ∂mu := integral_nonneg fun x => sq_nonneg _
    have q1 := integral_add ((ha.integrable_sq.const_mul (s^2)).add ((int_mul ha hb).const_mul (2*s))) hb.integrable_sq
    have q2 := integral_add (ha.integrable_sq.const_mul (s^2)) ((int_mul ha hb).const_mul (2*s))
    simp only [Pi.add_apply] at q1 q2
    rw [q2, integral_const_mul, integral_const_mul] at q1
    have e : ∫ x, (s * a x + b x)^2 ∂mu = ∫ x, (s^2 * (a x)^2 + 2*s*(a x * b x) + (b x)^2) ∂mu := by congr 1; ext x; ring
    rw [e, q1] at h0
    linarith
  have := discrim_le_zero key
  rw [discrim] at this; nlinarith

def T2 {ι : Type*} (l : Filter ι) (F : ι → ℝ → ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ᶠ i in l, MemLp (F i) 2 mu) ∧ MemLp f 2 mu ∧ Tendsto (fun i => ∫ x, (F i x - f x)^2 ∂mu) l (𝓝 0)

lemma T2.inner {ι : Type*} {l : Filter ι} {F G : ι → ℝ → ℝ} {f g : ℝ → ℝ} (hF : T2 l F f) (hG : T2 l G g) :
    Tendsto (fun i => ∫ x, F i x * G i x ∂mu) l (𝓝 (∫ x, f x * g x ∂mu)) := by
  obtain ⟨f1, f2, f3⟩ := hF
  obtain ⟨g1, g2, g3⟩ := hG
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have s1 := f3.sqrt
  have s2 := g3.sqrt
  have lim := ((s1.mul s2).add (s2.const_mul √(∫ x, (f x)^2 ∂mu))).add (s1.mul_const √(∫ x, (g x)^2 ∂mu))
  simp only [Real.sqrt_zero, mul_zero, zero_mul, add_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [f1, g1] with i hf hg
  have a1 := cs2 (hf.sub f2) (hg.sub g2)
  have a2 := cs2 f2 (hg.sub g2)
  have a3 := cs2 (hf.sub f2) g2
  have q1 := integral_add ((int_mul (hf.sub f2) (hg.sub g2)).add (int_mul f2 (hg.sub g2))) (int_mul (hf.sub f2) g2)
  have q2 := integral_add (int_mul (hf.sub f2) (hg.sub g2)) (int_mul f2 (hg.sub g2))
  have q3 := integral_sub (int_mul hf hg) (int_mul f2 g2)
  simp only [Pi.add_apply, Pi.sub_apply] at q1 q2 a1 a2 a3
  have e : ∫ x, F i x * G i x ∂mu - ∫ x, f x * g x ∂mu = 
      ∫ x, (F i x - f x) * (G i x - g x) ∂mu + ∫ x, f x * (G i x - g x) ∂mu + ∫ x, (F i x - f x) * g x ∂mu := by
    rw [← q2, ← q1, ← q3]; congr 1; ext x; ring
  rw [Real.norm_eq_abs, e]
  exact (abs_add_three _ _ _).trans (add_le_add (add_le_add a1 a2) a3)

lemma T2.add {ι : Type*} {l : Filter ι} {F G : ι → ℝ → ℝ} {f g : ℝ → ℝ} (hF : T2 l F f) (hG : T2 l G g) :
    T2 l (fun i x => F i x + G i x) (fun x => f x + g x) := by
  obtain ⟨f1, f2, f3⟩ := hF
  obtain ⟨g1, g2, g3⟩ := hG
  refine ⟨by filter_upwards [f1, g1] with i a b using a.add b, f2.add g2, ?_⟩
  have lim := (f3.const_mul 2).add (g3.const_mul 2)
  simp only [mul_zero, add_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim (Eventually.of_forall fun _ => integral_nonneg fun x => sq_nonneg _) ?_
  filter_upwards [f1, g1] with i a b
  have := int_sq_add (a.sub f2) (b.sub g2)
  simp only [Pi.sub_apply] at this
  refine le_trans (le_of_eq ?_) this
  congr 1; ext x; ring

/-- product with uniformly bounded factors -/
lemma T2.mul {ι : Type*} {l : Filter ι} {F G : ι → ℝ → ℝ} {f g : ℝ → ℝ} (hF : T2 l F f) (hG : T2 l G g) {C : ℝ}
    (bG : ∀ᶠ i in l, ∀ x, |G i x| ≤ C) (bf : ∀ x, |f x| ≤ C) : T2 l (fun i x => F i x * G i x) (fun x => f x * g x) := by
  obtain ⟨f1, f2, f3⟩ := hF
  obtain ⟨g1, g2, g3⟩ := hG
  have sqb : ∀ {a : ℝ}, |a| ≤ C → a^2 ≤ C^2 := fun {a} h => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have m0 : MemLp (fun x => f x * g x) 2 mu := g2.mul (r := 2) (bdd_top f2.1 (Eventually.of_forall bf))
  have m1 : ∀ᶠ i in l, MemLp (fun x => F i x * G i x) 2 mu := by
    filter_upwards [f1, g1, bG] with i a b c
    exact (bdd_top b.1 (Eventually.of_forall c)).mul (r := 2) a
  refine ⟨m1, m0, ?_⟩
  have lim := (f3.const_mul (2*C^2)).add (g3.const_mul (2*C^2))
  simp only [mul_zero, add_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim (Eventually.of_forall fun _ => integral_nonneg fun x => sq_nonneg _) ?_
  filter_upwards [f1, g1, m1, bG] with i a b m c
  have j1 := (a.sub f2).integrable_sq.const_mul (2*C^2)
  have j2 := (b.sub g2).integrable_sq.const_mul (2*C^2)
  have q := integral_add j1 j2
  rw [integral_const_mul, integral_const_mul] at q
  refine le_trans (integral_mono (m.sub m0).integrable_sq (j1.add j2) fun x => ?_) (le_of_eq q)
  simp only [Pi.sub_apply, Pi.add_apply]
  have h1 := sqb (c x)
  have h2 := sqb (bf x)
  have e : F i x * G i x - f x * g x = (F i x - f x) * G i x + f x * (G i x - g x) := by ring
  rw [e]
  refine (sq_add_le' _ _).trans ?_
  rw [mul_pow, mul_pow]
  have h3 : (F i x - f x)^2 * (G i x)^2 ≤ (F i x - f x)^2 * C^2 := by gcongr
  have h4 : (f x)^2 * (G i x - g x)^2 ≤ C^2 * (G i x - g x)^2 := by gcongr
  linarith

lemma sq_of_eLp {ι : Type*} {l : Filter ι} {F : ι → ℝ → ℝ} (hm : ∀ᶠ i in l, MemLp (F i) 2 mu)
    (h : Tendsto (fun i => eLpNorm (F i) 2 mu) l (𝓝 0)) : Tendsto (fun i => ∫ x, (F i x)^2 ∂mu) l (𝓝 0) := by
  have h1 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).pow 2
  simp only [ENNReal.toReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h1
  refine h1.congr' ?_
  filter_upwards [hm] with i hi
  simp only [Function.comp]
  rw [eLp2 hi, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)]

lemma flow_T2 {f : ℝ → ℝ} (hf : MemLp f 2 mu) {t : ℝ} (ht : 0 < t) :
    T2 (𝓝[≠] t) (fun s x => (s-t)⁻¹ * (P s f x - P t f x)) (hgen t f) ∧ T2 (𝓝[≠] t) (fun s => P s f) (P t f) := by
  have h1 : ∀ᶠ s in 𝓝[≠] t, 0 < s := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)
  have mq : ∀ᶠ s in 𝓝[≠] t, MemLp (fun x => (s-t)⁻¹ * (P s f x - P t f x)) 2 mu := by
    filter_upwards [h1] with s hs using ((P_L2 hs hf).sub (P_L2 ht hf)).const_mul _
  have a : T2 (𝓝[≠] t) (fun s x => (s-t)⁻¹ * (P s f x - P t f x)) (hgen t f) := by
    refine ⟨mq, hgen_mem ht hf, ?_⟩
    have := sq_of_eLp (F := fun s => (s - t)⁻¹ • (P s f - P t f) - hgen t f) 
      (by filter_upwards [mq] with s hs using hs.sub (hgen_mem ht hf)) (heat_deriv hf ht)
    exact this
  refine ⟨a, by filter_upwards [h1] with s hs using P_L2 hs hf, P_L2 ht hf, ?_⟩
  obtain ⟨a1, a2, a3⟩ := a
  have b3 : Tendsto (fun s : ℝ => (s-t)^2) (𝓝[≠] t) (𝓝 0) := by
    have : Tendsto (fun s : ℝ => (s-t)^2) (𝓝 t) (𝓝 ((t-t)^2)) := ((continuous_id.sub continuous_const).pow 2).tendsto t
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
    exact this.mono_left nhdsWithin_le_nhds
  have lim := b3.mul ((a3.const_mul 2).add_const (2 * ∫ x, (hgen t f x)^2 ∂mu))
  rw [zero_mul] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim (Eventually.of_forall fun _ => integral_nonneg fun x => sq_nonneg _) ?_
  filter_upwards [a1, self_mem_nhdsWithin] with s hs hne
  have hne : s - t ≠ 0 := sub_ne_zero.mpr hne
  have q := int_sq_add (hs.sub a2) a2
  simp only [Pi.sub_apply, sub_add_cancel] at q
  have e : ∫ x, (P s f x - P t f x)^2 ∂mu = (s-t)^2 * ∫ x, ((s-t)⁻¹ * (P s f x - P t f x))^2 ∂mu := by
    rw [← integral_const_mul]; congr 1; ext x; field_simp
  rw [e]; gcongr

/-- energy density along the interpolation -/
noncomputable def DD (f φ : ℝ → ℝ) (t s : ℝ) : ℝ := ∫ x, (deriv (P (t-s) f) x)^2 * P s φ x ∂mu

lemma T2.comp {ι κ : Type*} {l : Filter ι} {l' : Filter κ} {F : ι → ℝ → ℝ} {f : ℝ → ℝ} (h : T2 l F f) {φ : κ → ι} (hφ : Tendsto φ l' l) :
    T2 l' (fun i => F (φ i)) f := ⟨hφ.eventually h.1, h.2.1, h.2.2.comp hφ⟩

lemma T2.const {ι : Type*} {l : Filter ι} {f : ℝ → ℝ} (h : MemLp f 2 mu) : T2 l (fun _ => f) f :=
  ⟨Eventually.of_forall fun _ => h, h, by simpa using tendsto_const_nhds⟩

lemma P_unif {f : ℝ → ℝ} (hf : MemLp f 2 mu) {r : ℝ} (hr : 0 < r) : ∃ C, ∀ s, r ≤ s → ∀ x, |P s f x| ≤ C := by
  refine ⟨√(cc r * ∫ y, (f y)^2 ∂mu), fun s hs x => ?_⟩
  have hs0 : 0 < s := hr.trans_le hs
  apply Real.abs_le_sqrt
  refine (P_bdd2 hs0 hf x).trans ?_
  have : cc s ≤ cc r := by
    unfold cc g
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div, Real.exp_zero, mul_one]
    gcongr
  exact mul_le_mul_of_nonneg_right this (integral_nonneg fun x => sq_nonneg _)

lemma A_deriv {f φ : ℝ → ℝ} (hf : MemLp f 2 mu) (hφ : MemLp φ 2 mu) {t s : ℝ} (hs : 0 < s) (hst : s < t) :
    HasDerivAt (fun s => At mu P f φ t s) (DD f φ t s) s := by
  have hts : 0 < t - s := by linarith
  set u := P (t-s) f with hu
  set v := P s φ with hv
  have Vu := P_V hts hf
  have Vv := P_V hs hφ
  obtain ⟨C1, hC1⟩ := P_unif hf (r := (t-s)/2) (by linarith)
  obtain ⟨C2, hC2⟩ := P_unif hφ (r := s/2) (by linarith)
  set C := max C1 C2 with hC
  have tu : Tendsto (fun s' => t - s') (𝓝[≠] s) (𝓝[≠] (t-s)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact ((continuous_const.sub continuous_id).tendsto s).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s' hs'
      intro h; apply hs'; simp only [mem_singleton_iff] at h ⊢; linarith
  obtain ⟨u1, u2⟩ := flow_T2 hf hts
  obtain ⟨v1, v2⟩ := flow_T2 hφ hs
  have u1 := u1.comp tu
  have u2 := u2.comp tu
  have ev1 : ∀ᶠ s' in 𝓝[≠] s, ∀ x, |P (t-s') f x| ≤ C := by
    have : ∀ᶠ s' in 𝓝[≠] s, s' < (t+s)/2 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by linarith))
    filter_upwards [this] with s' h x using (hC1 _ (by linarith) x).trans (le_max_left _ _)
  have ev2 : ∀ᶠ s' in 𝓝[≠] s, ∀ x, |P s' φ x| ≤ C := by
    have : ∀ᶠ s' in 𝓝[≠] s, s/2 < s' := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by linarith))
    filter_upwards [this] with s' h x using (hC2 _ h.le x).trans (le_max_right _ _)
  have bu : ∀ x, |u x| ≤ C := fun x => (hC1 _ (by linarith) x).trans (le_max_left _ _)
  have bv : ∀ x, |v x| ≤ C := fun x => (hC2 _ (by linarith) x).trans (le_max_right _ _)
  have m1 := u2.mul v2 ev2 bu
  have m2 := (T2.const (l := 𝓝[≠] s) Vu.mem).mul v2 ev2 bu
  have L1 := u1.inner (m1.add m2)
  have muu : MemLp (fun x => u x * u x) 2 mu := Vu.mem.mul (r := 2) (bdd_top Vu.mem.1 (Eventually.of_forall bu))
  have L2 := (T2.const (l := 𝓝[≠] s) muu).inner v1
  have L := ((L1.neg.add L2).const_mul (1/2))
  rw [hasDerivAt_iff_tendsto_slope]
  -- identify the limit
  have but : MemLp u ⊤ mu := bdd_top Vu.mem.1 (Eventually.of_forall bu)
  have bvt : MemLp v ⊤ mu := bdd_top Vv.mem.1 (Eventually.of_forall bv)
  have Vuv := Vu.mul Vv but bvt
  have Vuu := Vu.mul Vu but but
  have g1 := (P_gen hts hf).2.2 (u*v) Vuv.en_lt
  have g2 := (P_gen hs hφ).2.2 (u*u) Vuu.en_lt
  have gf := gammaForm_V Vu Vv but bvt
  unfold gammaForm at gf
  have sy : bilin En (u*u) v = bilin En v (u*u) := by
    rw [bilin_V Vuu Vv, bilin_V Vv Vuu]; congr 1; ext x; ring
  rw [sy, g1, g2] at gf
  have lim : 1/2 * (-(∫ x, hgen (t-s) f x * (u x * v x + u x * v x) ∂mu) + ∫ x, u x * u x * hgen s φ x ∂mu) = DD f φ t s := by
    unfold DD
    rw [← hu, ← hv, ← gf]
    have e1 : ∫ x, hgen (t-s) f x * (u x * v x + u x * v x) ∂mu = 2 * ∫ x, (u*v) x * hgen (t-s) f x ∂mu := by
      rw [← integral_const_mul]; congr 1; ext x; simp only [Pi.mul_apply]; ring
    rw [e1]; simp only [Pi.mul_apply]; ring
  rw [lim] at L
  refine L.congr' ?_
  have e1 : ∀ᶠ s' in 𝓝[≠] s, 0 < s' := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hs)
  have e2 : ∀ᶠ s' in 𝓝[≠] s, s' < t := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hst)
  filter_upwards [e1, e2, self_mem_nhdsWithin, ev1, ev2, u1.1, u2.1, v1.1, v2.1, m1.1] with s' h1 h2 hne b1 b2 k1 k2 k3 k4 k5
  have hne : s' - s ≠ 0 := sub_ne_zero.mpr hne
  have hne2 : t - s' - (t - s) ≠ 0 := by intro h; apply hne; linarith
  set u' := P (t-s') f with hu'
  set v' := P s' φ with hv'
  have mm : MemLp (fun x => u x * v' x) 2 mu := k4.mul (r := 2) but
  have i1 := int_mul k1 (k5.add mm)
  have i2 := int_mul muu k3
  have q := integral_add i1.neg i2
  simp only [Pi.neg_apply, Pi.add_apply] at q
  rw [integral_neg] at q
  have ju : Integrable (fun x => (u' x)^2 * v' x) mu := by
    refine (int_mul k2 k5).congr (Eventually.of_forall fun x => ?_); simp only; ring
  have jv : Integrable (fun x => (u x)^2 * v x) mu := by
    refine (int_mul muu Vv.mem).congr (Eventually.of_forall fun x => ?_); simp only; ring
  have q2 := integral_sub ju jv
  rw [slope_def_field]
  unfold At
  rw [← hu, ← hv, ← hu', ← hv', ← mul_sub, ← q2, ← q, mul_div_assoc, ← integral_div]
  congr 1
  congr 1; ext x
  have : t - s' - (t - s) = -(s' - s) := by ring
  rw [this]; field_simp; ring

lemma D_mono {f φ : ℝ → ℝ} (hf : MemLp f 2 mu) (hφ : MemLp φ 2 mu) (hφ0 : 0 ≤ᵐ[mu] φ) {t : ℝ} :
    MonotoneOn (DD f φ t) (Ioo 0 t) := by
  intro s1 h1 s2 h2 h12
  rcases h12.eq_or_lt with h | hlt
  · rw [h]
  have hh : 0 < s2 - s1 := by linarith
  set h := s2 - s1
  have p1 : 0 < t - s1 := by linarith [h1.2]
  have p2 : 0 < t - s2 := by linarith [h2.2]
  set w := P (t-s2) f with hw
  have Vw := P_V p2 hf
  obtain ⟨B, hB⟩ := P_unif hf p2
  obtain ⟨C, hC⟩ := P_unif hφ h1.1
  have e1 : P (t-s1) f = P h w := by
    ext x; rw [show t - s1 = h + (t-s2) by simp only [h]; ring]; exact P_semi2 hh p2 hf x
  have e2 : P s2 φ = P h (P s1 φ) := by
    ext x; rw [show s2 = h + s1 by simp only [h]; ring]; exact P_semi2 hh h1.1 hφ x
  have V1 := P_V p1 hf
  have Vv := P_V h1.1 hφ
  have hv0 : ∀ x, 0 ≤ P s1 φ x := P_nonneg h1.1 hφ0
  have bC : ∀ᵐ x ∂mu, |P s1 φ x| ≤ C := Eventually.of_forall (hC s1 le_rfl)
  have sqi := Vw.dmem.integrable_sq
  unfold DD
  rw [e2, ← P_pair hh sqi Vv.mem.1 bC]
  refine integral_mono_ae (V1.dmem.integrable_sq.mul_bdd (c := C) Vv.mem.1 bC) ((P_L1 hh sqi).1.mul_bdd (c := C) Vv.mem.1 bC) ?_
  filter_upwards [aex] with x hx
  refine mul_le_mul_of_nonneg_right ?_ (hv0 x)
  rw [e1]
  exact grad hh hx Vw.mem Vw.dmem (hB _ le_rfl) (fun y hy => (dP_deriv p2 hf hy).differentiableAt)

lemma mono_test {D ζ : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hD : MonotoneOn D (Icc a b)) (hζ : ContDiff ℝ 1 ζ)
    (hc : HasCompactSupport ζ) (hs : tsupport ζ ⊆ Ioo a b) (h0 : ∀ x, 0 ≤ ζ x) : ∫ s in a..b, D s * deriv ζ s ≤ 0 := by
  set E : ℝ → ℝ := (Icc a b).indicator D with hE
  obtain ⟨M, hM⟩ : ∃ M, ∀ x, |E x| ≤ M := by
    refine ⟨max |D a| |D b|, fun x => ?_⟩
    by_cases hx : x ∈ Icc a b
    · simp only [hE, indicator_of_mem hx]
      exact abs_le_max_abs_abs (hD (left_mem_Icc.mpr hab.le) hx hx.1) (hD hx (right_mem_Icc.mpr hab.le) hx.2)
    · simp only [hE, indicator_of_notMem hx]; simp
  have mE : AEStronglyMeasurable E volume := by
    rw [hE, aestronglyMeasurable_indicator_iff measurableSet_Icc]
    exact (aemeasurable_restrict_of_monotoneOn measurableSet_Icc hD).aestronglyMeasurable
  have e1 : ∫ s in a..b, D s * deriv ζ s = ∫ s, E s * deriv ζ s := by
    rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
    congr 1; ext s
    by_cases hx : s ∈ Icc a b
    · simp only [hE, indicator_of_mem hx]
    · simp only [hE, indicator_of_notMem hx]; simp
  rw [e1]
  obtain ⟨K, hK⟩ := hζ.lipschitzWith_of_hasCompactSupport hc (by simp)
  -- small shifts
  obtain ⟨δ0, hδ0, hsh⟩ : ∃ δ0 > 0, ∀ s ∈ tsupport ζ, ∀ δ, 0 < δ → δ < δ0 → s - δ ∈ Icc a b := by
    by_cases hne : (tsupport ζ).Nonempty
    · have hm := hc.isCompact.sInf_mem hne
      refine ⟨sInf (tsupport ζ) - a, by linarith [(hs hm).1], fun s hs' δ h1 h2 => ?_⟩
      have := csInf_le hc.isCompact.bddBelow hs'
      exact ⟨by linarith, by linarith [(hs hs').2]⟩
    · exact ⟨1, one_pos, fun s hs' => absurd ⟨s, hs'⟩ hne⟩
  have iE : ∀ ψ : ℝ → ℝ, Continuous ψ → HasCompactSupport ψ → Integrable (fun s => E s * ψ s) := fun ψ h1 h2 =>
    (h1.integrable_of_hasCompactSupport h2).bdd_mul mE (Eventually.of_forall hM)
  have lim : Tendsto (fun δ : ℝ => ∫ s, E s * (δ⁻¹ * (ζ (s+δ) - ζ s))) (𝓝[>] 0) (𝓝 (∫ s, E s * deriv ζ s)) := by
    obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0:ℝ)
    have z0 : ∀ s, R < |s| → ζ s = 0 := fun s h => image_eq_zero_of_notMem_tsupport fun h' => by
      have := hR h'; rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this; linarith
    refine tendsto_integral_filter_of_dominated_convergence ((Icc (-(R+1)) (R+1)).indicator fun _ => M * K) ?_ ?_
      ((integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const isCompact_Icc.measure_lt_top.ne)) ?_
    · refine Eventually.of_forall fun δ => mE.mul ?_
      exact (continuous_const.mul ((hζ.continuous.comp (continuous_id.add continuous_const)).sub hζ.continuous)).aestronglyMeasurable
    · have : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)
      filter_upwards [this, self_mem_nhdsWithin] with δ h1 h2
      have h2 : 0 < δ := h2
      refine Eventually.of_forall fun s => ?_
      by_cases hs' : s ∈ Icc (-(R+1)) (R+1)
      · rw [indicator_of_mem hs', Real.norm_eq_abs, abs_mul]
        have : |δ⁻¹ * (ζ (s+δ) - ζ s)| ≤ K := by
          rw [abs_mul, abs_inv, abs_of_pos h2, ← div_eq_inv_mul, div_le_iff₀ h2]
          have := hK.dist_le_mul (s+δ) s
          simpa [Real.dist_eq, abs_of_pos h2] using this
        have h5 := hM s
        have : 0 ≤ M := (abs_nonneg _).trans h5
        gcongr
      · have h3 : R + 1 < |s| := by by_contra h; push Not at h; exact hs' (abs_le.mp h)
        have h4 : R < |s+δ| := by
          have := abs_sub_abs_le_abs_sub s (-δ); rw [abs_neg, abs_of_pos h2, sub_neg_eq_add] at this; linarith
        rw [indicator_of_notMem hs', z0 _ h4, z0 s (by linarith)]; simp
    · refine Eventually.of_forall fun s => ?_
      have := (hζ.differentiable (by simp) s).hasDerivAt.tendsto_slope_zero_right
      simpa using this.const_mul (E s)
  refine le_of_tendsto lim ?_
  have : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < δ0 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ0)
  filter_upwards [this, self_mem_nhdsWithin] with δ h1 h2
  have h2 : 0 < δ := h2
  have j0 := iE ζ hζ.continuous hc
  have j1 : Integrable (fun s => E s * ζ (s+δ)) := 
    iE _ (hζ.continuous.comp (continuous_id.add continuous_const)) (hc.comp_homeomorph (Homeomorph.addRight δ))
  have j2 : Integrable (fun s => E (s-δ) * ζ s) := by
    have := j1.comp_sub_right δ; simpa using this
  have e2 : ∫ s, E s * ζ (s+δ) = ∫ s, E (s-δ) * ζ s := by
    rw [← integral_sub_right_eq_self (fun s => E s * ζ (s+δ)) δ]; simp
  have e3 : ∫ s, E s * (δ⁻¹ * (ζ (s+δ) - ζ s)) = δ⁻¹ * ∫ s, (E (s-δ) - E s) * ζ s := by
    have q1 := integral_sub j1 j0
    have q2 := integral_sub j2 j0
    rw [e2, ← q2] at q1
    calc _ = δ⁻¹ * ∫ s, (E s * ζ (s+δ) - E s * ζ s) := by rw [← integral_const_mul]; congr 1; ext s; ring
      _ = _ := by rw [q1]; congr 2; ext s; ring
  rw [e3]
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (integral_nonpos fun s => ?_)
  by_cases hs' : s ∈ tsupport ζ
  · have k1 := hsh s hs' δ h2 h1
    have k2 := Ioo_subset_Icc_self (hs hs')
    simp only [hE, indicator_of_mem k1, indicator_of_mem k2]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hD k1 k2 (by linarith)]) (h0 s)
  · simp [image_eq_zero_of_notMem_tsupport hs']

lemma be : BE mu En P 0 0 := by
  refine ⟨le_rfl, ?_⟩
  intro f φ hf hφ hφt hφ0 t ht lap _ ζ hζ hc hs h0
  simp only [mul_zero, zero_mul, add_zero]
  -- shrink the interval
  obtain ⟨a, b, ha, hab, hb, hsab⟩ : ∃ a b, 0 < a ∧ a < b ∧ b < t ∧ tsupport ζ ⊆ Ioo a b := by
    by_cases hne : (tsupport ζ).Nonempty
    · have hm := hs (hc.isCompact.sInf_mem hne)
      have hM := hs (hc.isCompact.sSup_mem hne)
      have hle := csInf_le_csSup hne hc.isCompact.bddBelow hc.isCompact.bddAbove
      refine ⟨sInf (tsupport ζ) / 2, (sSup (tsupport ζ) + t)/2, by linarith [hm.1], by linarith [hm.1, hM.2], by linarith [hM.2], fun s hs' => ?_⟩
      have h1 := csInf_le hc.isCompact.bddBelow hs'
      have h2 := le_csSup hc.isCompact.bddAbove hs'
      exact ⟨by linarith [hm.1], by linarith [hM.2]⟩
    · refine ⟨t/3, t/2, by linarith, by linarith, by linarith, ?_⟩
      rw [not_nonempty_iff_eq_empty.mp hne]; exact empty_subset _
  have hζ1 : ContDiff ℝ 1 ζ := hζ.of_le (by exact_mod_cast le_top)
  have hζ2 : ContDiff ℝ 1 (deriv ζ) := (contDiff_infty_iff_deriv.mp hζ).2.of_le (by exact_mod_cast le_top)
  have s1 : tsupport (deriv ζ) ⊆ tsupport ζ := closure_minimal (support_deriv_subset) (isClosed_tsupport ζ)
  have s2 : tsupport (deriv (deriv ζ)) ⊆ tsupport ζ := (closure_minimal (support_deriv_subset) (isClosed_tsupport _)).trans s1
  have sub : Icc a b ⊆ Ioo 0 t := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have red : ∫ s in (0:ℝ)..t, At mu P f φ t s * deriv (deriv ζ) s = ∫ s in a..b, At mu P f φ t s * deriv (deriv ζ) s := by
    have ss : Function.support (fun s => At mu P f φ t s * deriv (deriv ζ) s) ⊆ Ioo a b := by
      intro s hs'
      exact hsab (s2 (subset_tsupport _ (right_ne_zero_of_mul hs')))
    rw [intervalIntegral.integral_eq_integral_of_support_subset (ss.trans Ioo_subset_Ioc_self),
      intervalIntegral.integral_eq_integral_of_support_subset (ss.trans fun s h => ⟨by linarith [h.1], by linarith [h.2]⟩)]
  have hmono := (D_mono hf hφ hφ0 (t := t)).mono sub
  have hI : IntervalIntegrable (DD f φ t) volume a b := by
    apply MonotoneOn.intervalIntegrable; rwa [uIcc_of_le hab.le]
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b) (u := fun s => At mu P f φ t s) (v := deriv ζ)
    (u' := DD f φ t) (v' := deriv (deriv ζ))
    (fun s hs' => by rw [uIcc_of_le hab.le] at hs'; exact A_deriv hf hφ (sub hs').1 (sub hs').2)
    (fun s _ => (hζ2.differentiable (by simp) s).hasDerivAt) hI ((hζ2.continuous_deriv (by simp)).intervalIntegrable _ _)
  have za : deriv ζ a = 0 := image_eq_zero_of_notMem_tsupport fun h => absurd (hsab (s1 h)).1 (lt_irrefl _)
  have zb : deriv ζ b = 0 := image_eq_zero_of_notMem_tsupport fun h => absurd (hsab (s1 h)).2 (lt_irrefl _)
  rw [red, ibp, za, zb]
  have := mono_test hab hmono hζ1 hc hsab h0
  linarith

end Bes

namespace Bes
open MeasureTheory Filter Topology Set BERicci.Gamma
open scoped ENNReal ContDiff

lemma l1ext : BERicci.Main.IsL1Extension mu P P := by
  have cs : ∀ t ≥ (0:ℝ), t = 0 ∨ 0 < t := fun t ht => (eq_or_lt_of_le ht).imp Eq.symm id
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht f hf
    rcases cs t ht with rfl | h
    · rwa [P_zero]
    · exact (P_L1 h hf).1
  · intro t _ f _ _; exact EventuallyEq.rfl
  · intro t ht f _ h0
    rcases cs t ht with rfl | h
    · rwa [P_zero]
    · exact Eventually.of_forall fun x => P_nonneg h h0 x
  · intro t ht f hf
    rcases cs t ht with rfl | h
    · rw [P_zero]
    · exact (P_L1 h hf).2
  · intro t ht f hf
    rcases cs t ht with rfl | h
    · rw [P_zero]
    · have h1 := (P_L1 h hf).1
      have ha := P_L1 h hf.abs
      rw [eLpNorm_one_eq_lintegral_enorm, eLpNorm_one_eq_lintegral_enorm,
        ← ofReal_integral_norm_eq_lintegral_enorm h1, ← ofReal_integral_norm_eq_lintegral_enorm hf]
      apply ENNReal.ofReal_le_ofReal
      simp only [Real.norm_eq_abs]
      rw [← ha.2]
      exact integral_mono h1.abs ha.1 fun x => P_abs_le h f x
  · intro t _ f h _ _ e; exact P_congr t e
  · intro t ht f h hf hh
    rcases cs t ht with rfl | h0
    · simp only [P_zero]; exact EventuallyEq.rfl
    · refine Eventually.of_forall fun x => ?_
      rw [Pi.add_apply, P_pos h0, P_pos h0, P_pos h0, ← integral_add (k_int1 h0 hf x) (k_int1 h0 hh x)]
      congr 1; ext y; simp only [Pi.add_apply]; ring
  · intro t ht c f hf
    rcases cs t ht with rfl | h0
    · simp only [P_zero]; exact EventuallyEq.rfl
    · refine Eventually.of_forall fun x => ?_
      rw [Pi.smul_apply, P_pos h0, P_pos h0, smul_eq_mul, ← integral_const_mul]
      congr 1; ext y; simp only [Pi.smul_apply, smul_eq_mul]; ring
  · intro f _; rw [P_zero]
  · intro s t hs ht f hf
    rcases cs s hs with rfl | h0
    · rw [zero_add, P_zero]
    · rcases cs t ht with rfl | h1
      · rw [add_zero, P_zero]
      · exact Eventually.of_forall fun x => P_semi1 h0 h1 hf x

lemma mdexp : MDexp mu := by
  refine ⟨0, 2, 2, by norm_num, by norm_num, fun r hr => ?_⟩
  have h1 : Metric.ball (0:ℝ) r ⊆ Icc (-r) r := by
    intro x hx; rw [mem_ball_zero_iff, Real.norm_eq_abs] at hx; exact abs_le.mp hx.le
  have hf : mu (Icc (-r) r) ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
  calc _ ≤ mu (Icc (-r) r) := measure_mono h1
    _ = ENNReal.ofReal (mu (Icc (-r) r)).toReal := (ENNReal.ofReal_toReal hf).symm
    _ ≤ _ := by
      refine ENNReal.ofReal_le_ofReal ((mu_Icc hr).trans ?_)
      have e : Real.exp (2*r^2) = Real.exp (r^2) * Real.exp (r^2) := by rw [← Real.exp_add]; congr 1; ring
      have a : 1 + r^2 ≤ Real.exp (r^2) := by linarith [Real.add_one_le_exp (r^2)]
      have b : r^3 ≤ (1+r^2) * (1+r^2) := by nlinarith [sq_nonneg (r-1), sq_nonneg (r^2-r), sq_nonneg r]
      rw [e]
      have : (1+r^2)*(1+r^2) ≤ Real.exp (r^2) * Real.exp (r^2) := by gcongr
      linarith

set_option maxHeartbeats 2000000 in
/-- the contraction estimate fails -/
lemma no_contraction : ¬ (∀ t : ℝ, 0 ≤ t → ∀ f g : ℝ → ℝ,
        Integrable f mu → Integrable g mu →
        0 ≤ᵐ[mu] f → 0 ≤ᵐ[mu] g →
        (∫ x, f x ∂mu) = 1 → (∫ x, g x ∂mu) = 1 →
        W2sq (mu.withDensity (fun x => ENNReal.ofReal (P t f x)))
            (mu.withDensity (fun x => ENNReal.ofReal (P t g x))) ≤
          ENNReal.ofReal (Real.exp (-2 * 0 * t)) *
            W2sq (mu.withDensity (fun x => ENNReal.ofReal (f x)))
              (mu.withDensity (fun x => ENNReal.ofReal (g x)))) := by
  intro H
  have hc0 := cc_pos one_pos
  set c := cc 1
  obtain ⟨δ, hδ, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ c * (2*δ^3) ≤ 1/2 := by
    refine ⟨min 1 (1/(4*c)), by positivity, ?_⟩
    set δ := min 1 (1/(4*c))
    have h0 : 0 < δ := by positivity
    have h1 : δ ≤ 1 := min_le_left _ _
    have h2 : δ ≤ 1/(4*c) := min_le_right _ _
    have h3 : δ^3 ≤ δ := by nlinarith [mul_pos h0 h0]
    calc _ ≤ c * (2*(1/(4*c))) := by gcongr; exact h3.trans h2
      _ = 1/2 := by field_simp; norm_num
  set ε := δ/4 with hε
  have hε0 : 0 < ε := by positivity
  set I := Ioo (0:ℝ) ε with hI
  have hIf : mu I ≠ ⊤ := (measure_mono Ioo_subset_Icc_self).trans_lt (isCompact_Icc.measure_lt_top) |>.ne
  have hI0 : 0 < mu I := isOpen_Ioo.measure_pos mu ⟨ε/2, by constructor <;> linarith⟩
  set p := (mu I).toReal with hp
  have hp0 : 0 < p := ENNReal.toReal_pos hI0.ne' hIf
  set f : ℝ → ℝ := I.indicator (fun _ => p⁻¹) with hf
  set g : ℝ → ℝ := fun x => f (-x) with hg
  have if1 : Integrable f mu := (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const hIf)
  have ig : Integrable g mu := mp_neg.integrable_comp_of_integrable if1
  have f0 : ∀ x, 0 ≤ f x := fun x => indicator_nonneg (fun _ _ => by positivity) x
  have ef : ∫ x, f x ∂mu = 1 := by
    rw [hf, integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, Measure.real]
    exact mul_inv_cancel₀ hp0.ne'
  have eg : ∫ x, g x ∂mu = 1 := by rw [← ef]; exact int_neg_mu f
  have fz : ∀ x, x ∉ I → f x = 0 := fun x hx => indicator_of_notMem hx _
  have main := H 1 zero_le_one f g if1 ig (Eventually.of_forall f0) (Eventually.of_forall fun x => f0 _) ef eg
  have prob : ∀ q : ℝ → ℝ, Integrable q mu → (∀ x, 0 ≤ q x) → ∫ x, q x ∂mu = 1 → 
      IsProbabilityMeasure (mu.withDensity fun x => ENNReal.ofReal (q x)) := by
    intro q iq q0 q1
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal iq (Eventually.of_forall q0), q1]
    simp
  -- null sets of densities
  have nul : ∀ (q : ℝ → ℝ) (s : Set ℝ), MeasurableSet s → (∀ x ∈ s, q x = 0) → (mu.withDensity fun x => ENNReal.ofReal (q x)) s = 0 := by
    intro q s hs h
    rw [withDensity_apply _ hs]
    rw [setLIntegral_congr_fun hs (g := fun _ => 0) (fun x hx => by simp [h x hx])]; simp
  -- upper bound at time 0
  have up : W2sq (mu.withDensity (fun x => ENNReal.ofReal (f x))) (mu.withDensity (fun x => ENNReal.ofReal (g x))) ≤ ENNReal.ofReal ((2*ε)^2) := by
    haveI p1 := prob f if1 f0 ef
    haveI p2 := prob g ig (fun x => f0 _) eg
    set μ1 := mu.withDensity (fun x => ENNReal.ofReal (f x))
    set μ2 := mu.withDensity (fun x => ENNReal.ofReal (g x))
    have cop : IsCoupling μ1 μ2 (μ1.prod μ2) := by
      constructor
      · rw [Measure.map_fst_prod]; simp
      · rw [Measure.map_snd_prod]; simp
    refine (iInf₂_le (μ1.prod μ2) cop).trans ?_
    have a1 : ∀ᵐ x ∂μ1, x ∈ I := by
      rw [ae_iff]; exact nul f Iᶜ measurableSet_Ioo.compl (fun x hx => fz x hx)
    have a2 : ∀ᵐ x ∂μ2, -x ∈ I := by
      rw [ae_iff]; exact nul g {x | -x ∉ I} (measurable_neg measurableSet_Ioo).compl (fun x hx => fz _ hx)
    have b1 : ∀ᵐ p ∂(μ1.prod μ2), p.1 ∈ I := Measure.quasiMeasurePreserving_fst.ae a1
    have b2 : ∀ᵐ p ∂(μ1.prod μ2), -p.2 ∈ I := Measure.quasiMeasurePreserving_snd.ae a2
    calc _ ≤ ∫⁻ p, ENNReal.ofReal ((2*ε)^2) ∂(μ1.prod μ2) := by
          apply lintegral_mono_ae
          filter_upwards [b1, b2] with p h1 h2
          rw [edist_dist, ← ENNReal.ofReal_pow dist_nonneg]
          apply ENNReal.ofReal_le_ofReal
          refine pow_le_pow_left₀ dist_nonneg ?_ 2
          rw [Real.dist_eq, abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      _ = _ := by simp
  -- lower bound at time 1
  have low : ENNReal.ofReal (δ^2/2) ≤ W2sq (mu.withDensity (fun x => ENNReal.ofReal (P 1 f x))) (mu.withDensity (fun x => ENNReal.ofReal (P 1 g x))) := by
    have Pf0 : ∀ x, 0 ≤ P 1 f x := P_nonneg one_pos (Eventually.of_forall f0)
    have iPf := P_L1 one_pos if1
    haveI p1 := prob (P 1 f) iPf.1 Pf0 (by rw [iPf.2, ef])
    set μ1 := mu.withDensity (fun x => ENNReal.ofReal (P 1 f x))
    set μ2 := mu.withDensity (fun x => ENNReal.ofReal (P 1 g x))
    have z1 : ∀ x, x ≤ 0 → P 1 f x = 0 := by
      intro x hx
      rw [P_pos one_pos, ← integral_zero ℝ ℝ (μ := mu)]; congr 1; ext y
      by_cases hy : y ∈ I
      · have : ¬ 0 < x*y := by have := hy.1; nlinarith
        simp [k, this]
      · rw [fz y hy, mul_zero]
    have z2 : ∀ x, 0 ≤ x → P 1 g x = 0 := by
      intro x hx
      rw [P_pos one_pos, ← integral_zero ℝ ℝ (μ := mu)]; congr 1; ext y
      by_cases hy : -y ∈ I
      · have : ¬ 0 < x*y := by have := hy.1; nlinarith
        simp [k, this]
      · simp only [hg]; rw [fz _ hy, mul_zero]
    have mass : ENNReal.ofReal (1/2) ≤ μ1 (Ici δ) := by
      have h1 : μ1 (Iio δ) ≤ ENNReal.ofReal (1/2) := by
        have : μ1 (Iio δ) ≤ μ1 (Iic 0) + μ1 (Ioo 0 δ) := by
          refine (measure_mono fun x hx => ?_).trans (measure_union_le _ _)
          rcases le_or_gt x 0 with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h, hx⟩
        rw [nul (P 1 f) (Iic 0) measurableSet_Iic (fun x hx => z1 x hx), zero_add] at this
        refine this.trans ?_
        rw [withDensity_apply _ measurableSet_Ioo]
        have hfin : mu (Icc (-δ) δ) ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
        calc _ ≤ ∫⁻ x in Ioo 0 δ, ENNReal.ofReal c ∂mu := by
              refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
              have := P_le1 one_pos if1 x
              have e : ∫ y, |f y| ∂mu = 1 := by rw [← ef]; congr 1; ext y; exact abs_of_nonneg (f0 y)
              rw [e, mul_one] at this; exact (le_abs_self _).trans this
          _ = ENNReal.ofReal c * mu (Ioo 0 δ) := by rw [setLIntegral_const]
          _ ≤ ENNReal.ofReal c * mu (Icc (-δ) δ) := by
              gcongr; intro x hx; exact ⟨by linarith [hx.1], hx.2.le⟩
          _ = ENNReal.ofReal c * ENNReal.ofReal (mu (Icc (-δ) δ)).toReal := by rw [ENNReal.ofReal_toReal hfin]
          _ ≤ ENNReal.ofReal c * ENNReal.ofReal (2*δ^3) := by gcongr; exact mu_Icc hδ.le
          _ = ENNReal.ofReal (c * (2*δ^3)) := (ENNReal.ofReal_mul hc0.le).symm
          _ ≤ _ := ENNReal.ofReal_le_ofReal hδ2
      have h2 : μ1 (Ici δ) = 1 - μ1 (Iio δ) := by
        rw [← prob_compl_eq_one_sub measurableSet_Iio, compl_Iio]
      rw [h2]
      calc ENNReal.ofReal (1/2) = 1 - ENNReal.ofReal (1/2) := by
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
        _ ≤ _ := tsub_le_tsub_left h1 1
    refine le_iInf₂ fun γ hγ => ?_
    have a2 : ∀ᵐ p ∂γ, p.2 ≤ 0 := by
      have : ∀ᵐ x ∂μ2, x ≤ 0 := by
        rw [ae_iff]; exact nul (P 1 g) {x | ¬ x ≤ 0} (measurableSet_Iic.compl) (fun x hx => z2 x (le_of_lt (not_le.mp hx)))
      rw [← hγ.2] at this
      exact ae_of_ae_map measurable_snd.aemeasurable this
    calc ENNReal.ofReal (δ^2/2) = ENNReal.ofReal (δ^2) * ENNReal.ofReal (1/2) := by
          rw [← ENNReal.ofReal_mul (sq_nonneg δ)]; congr 1; ring
      _ ≤ ENNReal.ofReal (δ^2) * μ1 (Ici δ) := by gcongr
      _ = ∫⁻ p in Prod.fst ⁻¹' (Ici δ), ENNReal.ofReal (δ^2) ∂γ := by
          rw [setLIntegral_const, ← hγ.1, Measure.map_apply measurable_fst measurableSet_Ici]
      _ ≤ ∫⁻ p in Prod.fst ⁻¹' (Ici δ), edist p.1 p.2 ^ 2 ∂γ := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_of_ae a2, ae_restrict_mem (measurable_fst measurableSet_Ici)] with p h1 h2
          have h2 : δ ≤ p.1 := h2
          rw [edist_dist, ← ENNReal.ofReal_pow dist_nonneg]
          apply ENNReal.ofReal_le_ofReal
          refine pow_le_pow_left₀ hδ.le ?_ 2
          rw [Real.dist_eq]; exact le_trans (by linarith) (le_abs_self _)
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have := low.trans (main.trans (mul_le_mul_right up _))
  rw [show Real.exp (-2*0*1) = 1 by simp, ENNReal.ofReal_one, one_mul, ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  rw [hε] at this
  nlinarith [mul_pos hδ hδ]

end Bes

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff

theorem solution : ¬ (∀ {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompleteSpace X] [SecondCountableTopology X]
    (m : Measure X) [SigmaFinite m]
    (E : (X → ℝ) → ℝ≥0∞) (S : ℝ → ℝ) (hS : BERicci.Gamma.IsTruncProfile S)
    (hEMS : BERicci.Gamma.IsEnergyMeasureSpace m E S) (hUpper : BERicci.Gamma.IsUpperRegular m E)
    (hexp : BERicci.Gamma.MDexp m)
    (P : ℝ → (X → ℝ) → X → ℝ) (hP : BERicci.Gamma.IsHeatSemigroup m E P)
    (P1 : ℝ → (X → ℝ) → X → ℝ) (hP1 : BERicci.Main.IsL1Extension m P P1)
    (K : ℝ),
    BERicci.Gamma.BE m E P K 0 ↔
      ∀ t : ℝ, 0 ≤ t → ∀ f g : X → ℝ,
        Integrable f m → Integrable g m →
        0 ≤ᵐ[m] f → 0 ≤ᵐ[m] g →
        (∫ x, f x ∂m) = 1 → (∫ x, g x ∂m) = 1 →
        BERicci.Gamma.W2sq (m.withDensity (fun x => ENNReal.ofReal (P1 t f x)))
            (m.withDensity (fun x => ENNReal.ofReal (P1 t g x))) ≤
          ENNReal.ofReal (Real.exp (-2 * K * t)) *
            BERicci.Gamma.W2sq (m.withDensity (fun x => ENNReal.ofReal (f x)))
              (m.withDensity (fun x => ENNReal.ofReal (g x)))) := by
  intro H
  exact Bes.no_contraction ((H Bes.mu Bes.En Bes.S0 Bes.S0_prof (Bes.ems Bes.S0_prof Bes.dirichletForm) Bes.upperReg
    Bes.mdexp Bes.P Bes.heat Bes.P Bes.l1ext 0).mp Bes.be)
