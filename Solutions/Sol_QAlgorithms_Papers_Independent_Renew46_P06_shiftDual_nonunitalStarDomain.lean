import Definitions.Def_QAlgorithms_Papers_Independent_Renew46_P06


noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ENNReal

namespace Gc3Aux

open QAlgorithms.Papers.Independent.Dependency50.P13
  (TraceClass NuclearRepresentation operatorTrace IsTraceClass)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma parseval {I : Type*} (b : HilbertBasis I ℂ H) (x : H) :
    HasSum (fun i => ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) (b.repr x)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, b.repr_apply_apply] at h
  simpa [LinearIsometryEquiv.norm_map] using h

lemma parseval_enn {I : Type*} (b : HilbertBasis I ℂ H) (x : H) :
    ∑' i, ENNReal.ofReal (‖⟪b i, x⟫_ℂ‖ ^ 2) = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (parseval b x).summable,
    (parseval b x).tsum_eq]

lemma cs_enn {I : Type*} (b : HilbertBasis I ℂ H) (u v : H) :
    ∑' i, ENNReal.ofReal (‖⟪b i, v⟫_ℂ‖ * ‖⟪b i, u⟫_ℂ‖) ≤ ENNReal.ofReal (‖u‖ * ‖v‖) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hu' : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set c : ℝ := ‖u‖ / ‖v‖ with hc
  have hc0 : 0 < c := div_pos hu' hv'
  have key : ∀ i, ENNReal.ofReal (‖⟪b i, v⟫_ℂ‖ * ‖⟪b i, u⟫_ℂ‖) ≤
      ENNReal.ofReal (c / 2) * ENNReal.ofReal (‖⟪b i, v⟫_ℂ‖ ^ 2) +
        ENNReal.ofReal (1 / (2 * c)) * ENNReal.ofReal (‖⟪b i, u⟫_ℂ‖ ^ 2) := by
    intro i
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    set a := ‖⟪b i, v⟫_ℂ‖
    set d := ‖⟪b i, u⟫_ℂ‖
    have : 0 ≤ (c * a - d) ^ 2 := sq_nonneg _
    have h2 : c / 2 * a ^ 2 + 1 / (2 * c) * d ^ 2 - a * d = (c * a - d) ^ 2 / (2 * c) := by
      field_simp; ring
    have : 0 ≤ (c * a - d) ^ 2 / (2 * c) := by positivity
    linarith
  calc _ ≤ ∑' i, (ENNReal.ofReal (c / 2) * ENNReal.ofReal (‖⟪b i, v⟫_ℂ‖ ^ 2) +
        ENNReal.ofReal (1 / (2 * c)) * ENNReal.ofReal (‖⟪b i, u⟫_ℂ‖ ^ 2)) :=
          ENNReal.tsum_le_tsum key
    _ = ENNReal.ofReal (c / 2) * ENNReal.ofReal (‖v‖ ^ 2) +
        ENNReal.ofReal (1 / (2 * c)) * ENNReal.ofReal (‖u‖ ^ 2) := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
            parseval_enn, parseval_enn]
    _ = ENNReal.ofReal (‖u‖ * ‖v‖) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          rw [hc]; field_simp; ring

lemma summable_of_ofReal {J : Type*} {f : J → ℝ} (hf : ∀ i, 0 ≤ f i)
    (h : ∑' i, ENNReal.ofReal (f i) ≠ ⊤) : Summable f := by
  have := ENNReal.summable_toReal h
  simpa [ENNReal.toReal_ofReal (hf _)] using this

lemma nuclear_summable {σ : H →L[ℂ] H} {u v : ℕ → H}
    (hn : NuclearRepresentation σ u v) (x : H) :
    Summable (fun r => ⟪v r, x⟫_ℂ • u r) := by
  refine Summable.of_norm_bounded (g := fun r => ‖x‖ * (‖u r‖ * ‖v r‖))
    (hn.1.mul_left _) (fun r => ?_)
  rw [norm_smul]
  calc ‖⟪v r, x⟫_ℂ‖ * ‖u r‖ ≤ (‖v r‖ * ‖x‖) * ‖u r‖ := by
        gcongr; exact norm_inner_le_norm _ _
    _ = _ := by ring

/-- the nuclear functional terms are summable -/
lemma nterm_summable {u v : ℕ → H} (hs : Summable (fun r => ‖u r‖ * ‖v r‖))
    (Z : H →L[ℂ] H) : Summable (fun r => ⟪v r, Z (u r)⟫_ℂ) := by
  refine Summable.of_norm_bounded (g := fun r => ‖Z‖ * (‖u r‖ * ‖v r‖))
    (hs.mul_left _) (fun r => ?_)
  calc ‖⟪v r, Z (u r)⟫_ℂ‖ ≤ ‖v r‖ * ‖Z (u r)‖ := norm_inner_le_norm _ _
    _ ≤ ‖v r‖ * (‖Z‖ * ‖u r‖) := by gcongr; exact Z.le_opNorm _
    _ = _ := by ring

lemma nterm_norm_le {u v : ℕ → H} (hs : Summable (fun r => ‖u r‖ * ‖v r‖))
    (Z : H →L[ℂ] H) : ‖∑' r, ⟪v r, Z (u r)⟫_ℂ‖ ≤ ‖Z‖ * ∑' r, ‖u r‖ * ‖v r‖ := by
  have hb : ∀ r, ‖⟪v r, Z (u r)⟫_ℂ‖ ≤ ‖Z‖ * (‖u r‖ * ‖v r‖) := by
    intro r
    calc ‖⟪v r, Z (u r)⟫_ℂ‖ ≤ ‖v r‖ * ‖Z (u r)‖ := norm_inner_le_norm _ _
      _ ≤ ‖v r‖ * (‖Z‖ * ‖u r‖) := by gcongr; exact Z.le_opNorm _
      _ = _ := by ring
  have hns : Summable (fun r => ‖⟪v r, Z (u r)⟫_ℂ‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb (hs.mul_left _)
  calc ‖∑' r, ⟪v r, Z (u r)⟫_ℂ‖ ≤ ∑' r, ‖⟪v r, Z (u r)⟫_ℂ‖ := norm_tsum_le_tsum_norm hns
    _ ≤ ∑' r, ‖Z‖ * (‖u r‖ * ‖v r‖) := hns.tsum_le_tsum hb (hs.mul_left _)
    _ = _ := tsum_mul_left

/-- The trace of `ρ ∘ Z` for a nuclear `ρ = ∑ |u_r⟩⟨v_r|`. -/
lemma trace_comp {I : Type*} (b : HilbertBasis I ℂ H) {ρ : H →L[ℂ] H} {u v : ℕ → H}
    (hn : NuclearRepresentation ρ u v) (Z : H →L[ℂ] H) :
    operatorTrace b (ρ.comp Z) = ∑' r, ⟪v r, Z (u r)⟫_ℂ := by
  set f : I → ℕ → ℂ := fun i r =>
    ⟪(ContinuousLinearMap.adjoint Z) (v r), b i⟫_ℂ * ⟪b i, u r⟫_ℂ with hf
  have h1 : ∀ i, ⟪b i, (ρ.comp Z) (b i)⟫_ℂ = ∑' r, f i r := by
    intro i
    rw [ContinuousLinearMap.comp_apply, hn.2 (Z (b i))]
    have := (innerSL ℂ (b i)).map_tsum (nuclear_summable hn (Z (b i)))
    rw [show (innerSL ℂ (b i)) (∑' r, ⟪v r, Z (b i)⟫_ℂ • u r) =
      ⟪b i, ∑' r, ⟪v r, Z (b i)⟫_ℂ • u r⟫_ℂ from rfl] at this
    rw [this]
    congr 1; funext r
    simp [f, inner_smul_right, ContinuousLinearMap.adjoint_inner_left]
  have hsum : Summable (Function.uncurry f) := by
    apply Summable.of_norm
    refine summable_of_ofReal (fun _ => norm_nonneg _) ?_
    have e : ∑' p : I × ℕ, ENNReal.ofReal ‖Function.uncurry f p‖ =
        ∑' i, ∑' r, ENNReal.ofReal ‖f i r‖ :=
      ENNReal.tsum_prod (f := fun i r => ENNReal.ofReal ‖f i r‖)
    rw [e, ENNReal.tsum_comm]
    have hb : ∀ r, ∑' i, ENNReal.ofReal ‖f i r‖ ≤
        ENNReal.ofReal (‖ContinuousLinearMap.adjoint Z‖ * (‖u r‖ * ‖v r‖)) := by
      intro r
      calc ∑' i, ENNReal.ofReal ‖f i r‖
          = ∑' i, ENNReal.ofReal (‖⟪b i, (ContinuousLinearMap.adjoint Z) (v r)⟫_ℂ‖ *
              ‖⟪b i, u r⟫_ℂ‖) := by
            congr 1; funext i; simp only [f, norm_mul]; rw [norm_inner_symm]
        _ ≤ ENNReal.ofReal (‖u r‖ * ‖(ContinuousLinearMap.adjoint Z) (v r)‖) := cs_enn b _ _
        _ ≤ _ := by
            apply ENNReal.ofReal_le_ofReal
            calc ‖u r‖ * ‖(ContinuousLinearMap.adjoint Z) (v r)‖
                ≤ ‖u r‖ * (‖ContinuousLinearMap.adjoint Z‖ * ‖v r‖) := by
                  gcongr; exact ContinuousLinearMap.le_opNorm _ _
              _ = _ := by ring
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hb)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hn.1.mul_left _)]
    exact ENNReal.ofReal_ne_top
  show ∑' i, ⟪b i, (ρ.comp Z) (b i)⟫_ℂ = _
  calc ∑' i, ⟪b i, (ρ.comp Z) (b i)⟫_ℂ = ∑' i, ∑' r, f i r := tsum_congr h1
    _ = ∑' r, ∑' i, f i r := hsum.tsum_comm.symm
    _ = ∑' r, ⟪v r, Z (u r)⟫_ℂ := by
        congr 1; funext r
        simp only [f]
        rw [b.tsum_inner_mul_inner, ContinuousLinearMap.adjoint_inner_left]

/-- rank-one nuclear representation -/
lemma rankOne_nuclear (a c : H) :
    NuclearRepresentation (InnerProductSpace.rankOne ℂ a c : H →L[ℂ] H)
      (fun r => if r = 0 then a else 0) (fun r => if r = 0 then c else 0) := by
  constructor
  · apply summable_of_ne_finset_zero (s := {0})
    intro r hr
    simp at hr
    simp [hr]
  · intro x
    rw [tsum_eq_single 0]
    · simp [InnerProductSpace.rankOne_apply]
    · intro r hr; simp [hr]

lemma trace_rankOne {I : Type*} (b : HilbertBasis I ℂ H) (a c : H) (Z : H →L[ℂ] H) :
    operatorTrace b ((InnerProductSpace.rankOne ℂ a c : H →L[ℂ] H).comp Z) = ⟪c, Z a⟫_ℂ := by
  rw [trace_comp b (rankOne_nuclear a c) Z, tsum_eq_single 0]
  · simp
  · intro r hr; simp [hr]

lemma rankOne_traceClass (a c : H) :
    IsTraceClass (InnerProductSpace.rankOne ℂ a c : H →L[ℂ] H) :=
  ⟨_, _, rankOne_nuclear a c⟩

/-- left composition -/
lemma comp_left_nuclear {ρ : H →L[ℂ] H} {u v : ℕ → H} (hn : NuclearRepresentation ρ u v)
    (Y : H →L[ℂ] H) : NuclearRepresentation (Y.comp ρ) (fun r => Y (u r)) v := by
  constructor
  · refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun r => ?_)
      (hn.1.mul_left ‖Y‖)
    calc ‖Y (u r)‖ * ‖v r‖ ≤ (‖Y‖ * ‖u r‖) * ‖v r‖ := by
          gcongr; exact Y.le_opNorm _
      _ = _ := by ring
  · intro x
    rw [ContinuousLinearMap.comp_apply, hn.2 x, Y.map_tsum (nuclear_summable hn x)]
    simp

/-- right composition -/
lemma comp_right_nuclear {ρ : H →L[ℂ] H} {u v : ℕ → H} (hn : NuclearRepresentation ρ u v)
    (X : H →L[ℂ] H) : NuclearRepresentation (ρ.comp X) u
      (fun r => (ContinuousLinearMap.adjoint X) (v r)) := by
  constructor
  · refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun r => ?_)
      (hn.1.mul_left ‖ContinuousLinearMap.adjoint X‖)
    calc ‖u r‖ * ‖(ContinuousLinearMap.adjoint X) (v r)‖
        ≤ ‖u r‖ * (‖ContinuousLinearMap.adjoint X‖ * ‖v r‖) := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ = _ := by ring
  · intro x
    rw [ContinuousLinearMap.comp_apply, hn.2 (X x)]
    congr 1; funext r
    rw [ContinuousLinearMap.adjoint_inner_left]

/-- adjoint -/
lemma adjoint_nuclear {ρ : H →L[ℂ] H} {u v : ℕ → H} (hn : NuclearRepresentation ρ u v) :
    NuclearRepresentation (ContinuousLinearMap.adjoint ρ) v u := by
  constructor
  · simpa [mul_comm] using hn.1
  · intro x
    have hsv : Summable (fun r => ⟪u r, x⟫_ℂ • v r) := by
      refine Summable.of_norm_bounded (g := fun r => ‖x‖ * (‖u r‖ * ‖v r‖))
        (hn.1.mul_left _) (fun r => ?_)
      rw [norm_smul]
      calc ‖⟪u r, x⟫_ℂ‖ * ‖v r‖ ≤ (‖u r‖ * ‖x‖) * ‖v r‖ := by
            gcongr; exact norm_inner_le_norm _ _
        _ = _ := by ring
    apply ext_inner_left ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right, hn.2 y]
    have h1 := (innerSL ℂ y).map_tsum hsv
    rw [show (innerSL ℂ y) (∑' r, ⟪u r, x⟫_ℂ • v r) = ⟪y, ∑' r, ⟪u r, x⟫_ℂ • v r⟫_ℂ from rfl]
      at h1
    rw [h1]
    have h2 : ⟪∑' r, ⟪v r, y⟫_ℂ • u r, x⟫_ℂ =
        (starRingEnd ℂ) ⟪x, ∑' r, ⟪v r, y⟫_ℂ • u r⟫_ℂ := (inner_conj_symm _ _).symm
    rw [h2]
    have h3 := (innerSL ℂ x).map_tsum (nuclear_summable hn y)
    rw [show (innerSL ℂ x) (∑' r, ⟪v r, y⟫_ℂ • u r) = ⟪x, ∑' r, ⟪v r, y⟫_ℂ • u r⟫_ℂ from rfl]
      at h3
    rw [h3, Complex.conj_tsum]
    congr 1; funext r
    simp only [innerSL_apply_apply, inner_smul_right, map_mul, inner_conj_symm]
    ring

end Gc3Aux


noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace ENNReal

namespace Gc3Aux

open QAlgorithms.Papers.Independent.Renew46.P06
open QAlgorithms.Papers.Independent.Dependency50.P13
  (TraceClass NuclearRepresentation operatorTrace IsTraceClass)
open QAlgorithms.Papers.Independent.Claimed50.P50
  (ContractionSemigroup DynamicalSemigroup IsRelaxingEvolution)

/-- translating an a.e. equality on the half-line to the right -/
lemma shift_ae {F G : ℝ → ℂ} (h : F =ᵐ[halfLineMeasure] G) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ x ∂halfLineMeasure, F (x + t) = G (x + t) := by
  unfold halfLineMeasure at h ⊢
  rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Ioi] at h
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ioi]
  have h0 : volume ((fun x => x + t) ⁻¹' ({x | ¬F x = G x} ∩ Ioi 0)) = 0 := by
    rw [measure_preimage_add_right]; exact h
  refine measure_mono_null ?_ h0
  intro x hx
  simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_preimage] at hx ⊢
  exact ⟨hx.1, by linarith [hx.2]⟩

lemma shift_preimage (W : ContractionSemigroup HalfLine) (hW : IsLeftShift W) (t : NNReal)
    (c : ℂ) {s : Set ℝ} (hs : MeasurableSet s) (hμs : halfLineMeasure s ≠ ∞) :
    ∃ f : HalfLine, W.maps t f = indicatorConstLp 2 hs hμs c ∧
      ‖f‖ ≤ ‖(indicatorConstLp 2 hs hμs c : HalfLine)‖ := by
  have ht : (0 : ℝ) ≤ (t : ℝ) := t.2
  have hs' : MeasurableSet ((fun x : ℝ => x + (-(t : ℝ))) ⁻¹' (s ∩ Ioi 0)) :=
    (hs.inter measurableSet_Ioi).preimage (measurable_add_const _)
  have hsub : (fun x : ℝ => x + (-(t : ℝ))) ⁻¹' (s ∩ Ioi 0) ⊆ Ioi 0 := by
    intro x hx
    simp only [mem_preimage, mem_inter_iff, mem_Ioi] at hx
    simp only [mem_Ioi]; linarith [hx.2]
  have hmeas : halfLineMeasure ((fun x : ℝ => x + (-(t : ℝ))) ⁻¹' (s ∩ Ioi 0)) =
      halfLineMeasure s := by
    unfold halfLineMeasure
    rw [Measure.restrict_apply hs', Measure.restrict_apply hs, inter_eq_left.mpr hsub]
    exact measure_preimage_add_right volume _ _
  have hμs' : halfLineMeasure ((fun x : ℝ => x + (-(t : ℝ))) ⁻¹' (s ∩ Ioi 0)) ≠ ∞ := by
    rw [hmeas]; exact hμs
  refine ⟨indicatorConstLp 2 hs' hμs' c, ?_, ?_⟩
  · apply Lp.ext
    have h1 := hW t (indicatorConstLp 2 hs' hμs' c)
    have h2 := shift_ae (indicatorConstLp_coeFn (p := 2) (hs := hs') (hμs := hμs') (c := c)) ht
    have h3 : ∀ᵐ x ∂halfLineMeasure, x ∈ Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
    have h4 := indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs) (c := c)
    filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
    rw [hx1, hx2, hx4]
    have hx0 : (0 : ℝ) < x := hx3
    have e : x + (t : ℝ) + -(t : ℝ) = x := by ring
    by_cases hxs : x ∈ s
    · rw [Set.indicator_of_mem hxs, Set.indicator_of_mem]
      simp only [mem_preimage, mem_inter_iff, mem_Ioi, e]
      exact ⟨hxs, hx0⟩
    · rw [Set.indicator_of_notMem hxs, Set.indicator_of_notMem]
      simp only [mem_preimage, mem_inter_iff, mem_Ioi, e]
      exact fun h => hxs h.1
  · rw [norm_indicatorConstLp (by norm_num) (by norm_num),
      norm_indicatorConstLp (by norm_num) (by norm_num), measureReal_def, measureReal_def,
      hmeas]

lemma coisometry_of_preimage {A : HalfLine →L[ℂ] HalfLine} (hA : ∀ x, ‖A x‖ ≤ ‖x‖)
    (g : HalfLine) (h : ∃ f, A f = g ∧ ‖f‖ ≤ ‖g‖) :
    A (ContinuousLinearMap.adjoint A g) = g := by
  obtain ⟨f, hf, hfn⟩ := h
  have hAn : ‖A‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simpa using hA x)
  have hAs : ‖ContinuousLinearMap.adjoint A‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]; exact hAn
  have hA' : ∀ x, ‖ContinuousLinearMap.adjoint A x‖ ≤ ‖x‖ := fun x =>
    (ContinuousLinearMap.le_opNorm _ x).trans (by nlinarith [norm_nonneg x])
  have key : ‖g‖ ≤ ‖ContinuousLinearMap.adjoint A g‖ := by
    rcases eq_or_ne g 0 with hg | hg
    · rw [hg]; simp
    have hgp : 0 < ‖g‖ := norm_pos_iff.mpr hg
    have h1 : ‖g‖ ^ 2 = RCLike.re ⟪ContinuousLinearMap.adjoint A g, f⟫_ℂ := by
      rw [ContinuousLinearMap.adjoint_inner_left, hf, inner_self_eq_norm_sq]
    have h2 : RCLike.re ⟪ContinuousLinearMap.adjoint A g, f⟫_ℂ ≤
        ‖ContinuousLinearMap.adjoint A g‖ * ‖g‖ :=
      (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by gcongr))
    have h3 : ‖g‖ * ‖g‖ ≤ ‖ContinuousLinearMap.adjoint A g‖ * ‖g‖ := by
      rw [← sq]; linarith
    exact le_of_mul_le_mul_right h3 hgp
  have heq : ‖ContinuousLinearMap.adjoint A g‖ = ‖g‖ := le_antisymm (hA' g) key
  have hsq : ‖g - A (ContinuousLinearMap.adjoint A g)‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq (𝕜 := ℂ)]
    have e1 : RCLike.re ⟪g, A (ContinuousLinearMap.adjoint A g)⟫_ℂ = ‖g‖ ^ 2 := by
      rw [← ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq, heq]
    have e2 : ‖A (ContinuousLinearMap.adjoint A g)‖ ≤ ‖g‖ := (hA _).trans (hA' g)
    rw [e1]
    nlinarith [norm_nonneg (A (ContinuousLinearMap.adjoint A g)), norm_nonneg g]
  have : ‖g - A (ContinuousLinearMap.adjoint A g)‖ = 0 := by
    nlinarith [norm_nonneg (g - A (ContinuousLinearMap.adjoint A g))]
  rw [norm_eq_zero, sub_eq_zero] at this
  exact this.symm

/-- the left shift is a coisometry -/
lemma shift_coisometry (W : ContractionSemigroup HalfLine) (hW : IsLeftShift W) (t : NNReal) :
    (W.maps t).comp (ContinuousLinearMap.adjoint (W.maps t)) =
      ContinuousLinearMap.id ℂ HalfLine := by
  ext1 g
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  refine Lp.induction (p := 2) (by norm_num)
    (motive := fun g => W.maps t (ContinuousLinearMap.adjoint (W.maps t) g) = g) ?_ ?_ ?_ g
  · intro c s hs hμs
    rw [Lp.simpleFunc.coe_indicatorConst]
    exact coisometry_of_preimage (W.contraction t) _ (shift_preimage W hW t c hs hμs.ne)
  · intro f g hf hg _ h1 h2
    rw [map_add, map_add, h1, h2]
  · exact isClosed_eq ((W.maps t).continuous.comp
      (ContinuousLinearMap.adjoint (W.maps t)).continuous) continuous_id

end Gc3Aux


noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace ENNReal

namespace Gc3Aux

open QAlgorithms.Papers.Independent.Renew46.P06
open QAlgorithms.Papers.Independent.Dependency50.P13
  (TraceClass NuclearRepresentation operatorTrace IsTraceClass)
open QAlgorithms.Papers.Independent.Claimed50.P50
  (ContractionSemigroup DynamicalSemigroup IsRelaxingEvolution)

variable (b : HilbertBasis ℕ ℂ HalfLine)

lemma tr_add {ρ : HalfLine →L[ℂ] HalfLine} (hρ : IsTraceClass ρ) (A B : HalfLine →L[ℂ] HalfLine) :
    operatorTrace b (ρ.comp (A + B)) = operatorTrace b (ρ.comp A) + operatorTrace b (ρ.comp B) := by
  obtain ⟨u, v, hn⟩ := hρ
  rw [trace_comp b hn, trace_comp b hn, trace_comp b hn,
    ← (nterm_summable hn.1 A).tsum_add (nterm_summable hn.1 B)]
  congr 1; funext r
  simp [inner_add_right]

lemma tr_sub {ρ : HalfLine →L[ℂ] HalfLine} (hρ : IsTraceClass ρ) (A B : HalfLine →L[ℂ] HalfLine) :
    operatorTrace b (ρ.comp (A - B)) = operatorTrace b (ρ.comp A) - operatorTrace b (ρ.comp B) := by
  obtain ⟨u, v, hn⟩ := hρ
  rw [trace_comp b hn, trace_comp b hn, trace_comp b hn,
    ← (nterm_summable hn.1 A).tsum_sub (nterm_summable hn.1 B)]
  congr 1; funext r
  simp [inner_sub_right]

lemma tr_smul (ρ : HalfLine →L[ℂ] HalfLine) (c : ℂ) (A : HalfLine →L[ℂ] HalfLine) :
    operatorTrace b (ρ.comp (c • A)) = c * operatorTrace b (ρ.comp A) := by
  unfold operatorTrace
  rw [← tsum_mul_left]
  congr 1; funext i
  simp [inner_smul_right]

lemma tr_bound {ρ : HalfLine →L[ℂ] HalfLine} {u v : ℕ → HalfLine}
    (hn : NuclearRepresentation ρ u v) (Z : HalfLine →L[ℂ] HalfLine) :
    ‖operatorTrace b (ρ.comp Z)‖ ≤ ‖Z‖ * ∑' r, ‖u r‖ * ‖v r‖ := by
  rw [trace_comp b hn]; exact nterm_norm_le hn.1 Z

lemma tr_adjoint {ρ : HalfLine →L[ℂ] HalfLine} {u v : ℕ → HalfLine}
    (hn : NuclearRepresentation ρ u v) (Z : HalfLine →L[ℂ] HalfLine) :
    operatorTrace b (ρ.comp (ContinuousLinearMap.adjoint Z)) =
      (starRingEnd ℂ) (operatorTrace b ((ContinuousLinearMap.adjoint ρ).comp Z)) := by
  rw [trace_comp b hn, trace_comp b (adjoint_nuclear hn), Complex.conj_tsum]
  congr 1; funext r
  rw [ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]

lemma tr_cyc {ρ : HalfLine →L[ℂ] HalfLine} {u v : ℕ → HalfLine}
    (hn : NuclearRepresentation ρ u v) (Y Z : HalfLine →L[ℂ] HalfLine) :
    operatorTrace b (ρ.comp (Z.comp Y)) = operatorTrace b ((Y.comp ρ).comp Z) := by
  rw [trace_comp b hn, trace_comp b (comp_left_nuclear hn Y)]
  rfl

/-- Lipschitz bound for elements of the dual generator graph of a relaxing evolution -/
lemma lipschitz_gen (W : ContractionSemigroup HalfLine)
    (T : Evolution) (hR : IsRelaxingEvolution W T) {X L : HalfLine →L[ℂ] HalfLine}
    (hX : InDualGeneratorGraph b T X L) {t : ℝ} (ht : 0 ≤ t) :
    ‖T.maps t.toNNReal X - X‖ ≤ ‖L‖ * t := by
  have key : ∀ a c : HalfLine,
      ‖⟪c, (T.maps t.toNNReal X - X) a⟫_ℂ‖ ≤ ‖L‖ * (‖a‖ * ‖c‖) * t := by
    intro a c
    have hcont : Continuous (fun s : ℝ => ⟪c, T.maps s.toNNReal X a⟫_ℂ) :=
      (T.orbitContinuous X c a).comp continuous_real_toNNReal
    have hderiv : ∀ s ∈ Ico (0:ℝ) t, HasDerivWithinAt
        (fun s : ℝ => ⟪c, T.maps s.toNNReal X a⟫_ℂ)
        (⟪W.maps s.toNNReal c, L (W.maps s.toNNReal a)⟫_ℂ) (Ici s) s := by
      intro s hs
      rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' (by simp : s ∉ Ioi s)]
      have hlim := hX ⟨InnerProductSpace.rankOne ℂ (W.maps s.toNNReal a) (W.maps s.toNNReal c),
        rankOne_traceClass _ _⟩
      dsimp only at hlim
      simp only [trace_rankOne] at hlim
      have hmap : Tendsto (fun y : ℝ => y - s) (𝓝[>] s) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        constructor
        · exact ((continuous_id.sub continuous_const).tendsto' s 0 (by simp)).mono_left
            nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with y hy
          exact mem_Ioi.mpr (sub_pos.mpr (mem_Ioi.mp hy))
      refine (hlim.comp hmap).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy2 : s < y := hy
      have hy' : y.toNNReal = s.toNNReal + (y - s).toNNReal := by
        rw [← Real.toNNReal_add hs.1 (by linarith)]; congr 1; ring
      simp only [Function.comp_apply, slope, vsub_eq_sub, Complex.real_smul,
        Complex.ofReal_inv]
      rw [hy', T.semigroup, ContinuousLinearMap.comp_apply,
        hR s.toNNReal (T.maps (y - s).toNNReal X), hR s.toNNReal X]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        Complex.ofReal_sub]
    have hbound : ∀ s ∈ Ico (0:ℝ) t,
        ‖⟪W.maps s.toNNReal c, L (W.maps s.toNNReal a)⟫_ℂ‖ ≤ ‖L‖ * (‖a‖ * ‖c‖) := by
      intro s _
      calc ‖⟪W.maps s.toNNReal c, L (W.maps s.toNNReal a)⟫_ℂ‖
          ≤ ‖W.maps s.toNNReal c‖ * ‖L (W.maps s.toNNReal a)‖ := norm_inner_le_norm _ _
        _ ≤ ‖c‖ * (‖L‖ * ‖W.maps s.toNNReal a‖) := by
            gcongr
            · exact W.contraction _ _
            · exact L.le_opNorm _
        _ ≤ ‖c‖ * (‖L‖ * ‖a‖) := by gcongr; exact W.contraction _ _
        _ = _ := by ring
    have h := norm_image_sub_le_of_norm_deriv_right_le_segment hcont.continuousOn hderiv
      hbound t ⟨ht, le_rfl⟩
    have e : ⟪c, T.maps t.toNNReal X a⟫_ℂ - ⟪c, T.maps (0:ℝ).toNNReal X a⟫_ℂ =
        ⟪c, (T.maps t.toNNReal X - X) a⟫_ℂ := by
      simp [T.initial, inner_sub_right]
    rw [← e]
    simpa using h
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro a
  have h := key a ((T.maps t.toNNReal X - X) a)
  have hh : ‖⟪(T.maps t.toNNReal X - X) a, (T.maps t.toNNReal X - X) a⟫_ℂ‖ =
      ‖(T.maps t.toNNReal X - X) a‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  rw [hh] at h
  rcases eq_or_lt_of_le (norm_nonneg ((T.maps t.toNNReal X - X) a)) with h0 | h0
  · rw [← h0]; positivity
  · have : ‖(T.maps t.toNNReal X - X) a‖ * ‖(T.maps t.toNNReal X - X) a‖ ≤
        (‖L‖ * t * ‖a‖) * ‖(T.maps t.toNNReal X - X) a‖ := by
      calc ‖(T.maps t.toNNReal X - X) a‖ * ‖(T.maps t.toNNReal X - X) a‖
          = ‖(T.maps t.toNNReal X - X) a‖ ^ 2 := by ring
        _ ≤ ‖L‖ * (‖a‖ * ‖(T.maps t.toNNReal X - X) a‖) * t := h
        _ = _ := by ring
    exact le_of_mul_le_mul_right this h0

lemma graph_zero (T : Evolution) : InDualGeneratorGraph b T 0 0 := by
  intro ρ
  simp only [map_zero, sub_self, mul_zero, ContinuousLinearMap.comp_zero]
  have : operatorTrace b (0 : HalfLine →L[ℂ] HalfLine) = 0 := by simp [operatorTrace]
  rw [this]; exact tendsto_const_nhds

lemma graph_add {T : Evolution} {X Y LX LY : HalfLine →L[ℂ] HalfLine}
    (hX : InDualGeneratorGraph b T X LX) (hY : InDualGeneratorGraph b T Y LY) :
    InDualGeneratorGraph b T (X + Y) (LX + LY) := by
  intro ρ
  have hρ := ρ.2
  have e : ∀ t : ℝ,
      (t:ℂ)⁻¹ * (operatorTrace b (ρ.val.comp (T.maps t.toNNReal X)) -
        operatorTrace b (ρ.val.comp X)) +
      (t:ℂ)⁻¹ * (operatorTrace b (ρ.val.comp (T.maps t.toNNReal Y)) -
        operatorTrace b (ρ.val.comp Y)) =
      (t:ℂ)⁻¹ * (operatorTrace b (ρ.val.comp (T.maps t.toNNReal (X + Y))) -
        operatorTrace b (ρ.val.comp (X + Y))) := by
    intro t; rw [map_add, tr_add b hρ, tr_add b hρ]; ring
  have := ((hX ρ).add (hY ρ)).congr e
  rwa [← tr_add b hρ] at this

lemma graph_smul {T : Evolution} {X LX : HalfLine →L[ℂ] HalfLine} (c : ℂ)
    (hX : InDualGeneratorGraph b T X LX) :
    InDualGeneratorGraph b T (c • X) (c • LX) := by
  intro ρ
  have e : ∀ t : ℝ,
      c * ((t:ℂ)⁻¹ * (operatorTrace b (ρ.val.comp (T.maps t.toNNReal X)) -
        operatorTrace b (ρ.val.comp X))) =
      (t:ℂ)⁻¹ * (operatorTrace b (ρ.val.comp (T.maps t.toNNReal (c • X))) -
        operatorTrace b (ρ.val.comp (c • X))) := by
    intro t; rw [map_smul, tr_smul, tr_smul]; ring
  have := ((hX ρ).const_mul c).congr e
  rwa [← tr_smul] at this

lemma graph_adjoint {T : Evolution}
    (hadj : ∀ t X, T.maps t (ContinuousLinearMap.adjoint X) =
      ContinuousLinearMap.adjoint (T.maps t X))
    {X LX : HalfLine →L[ℂ] HalfLine} (hX : InDualGeneratorGraph b T X LX) :
    InDualGeneratorGraph b T (ContinuousLinearMap.adjoint X)
      (ContinuousLinearMap.adjoint LX) := by
  intro ρ
  obtain ⟨u, v, hn⟩ := ρ.2
  have h := (Complex.continuous_conj.tendsto _).comp
    (hX ⟨ContinuousLinearMap.adjoint ρ.val, ⟨v, u, adjoint_nuclear hn⟩⟩)
  dsimp only at h
  have e : ∀ t : ℝ,
      ((starRingEnd ℂ) ∘ (fun t : ℝ => (t:ℂ)⁻¹ *
        (operatorTrace b ((ContinuousLinearMap.adjoint ρ.val).comp (T.maps t.toNNReal X)) -
          operatorTrace b ((ContinuousLinearMap.adjoint ρ.val).comp X)))) t =
      (t:ℂ)⁻¹ * (operatorTrace b (ρ.val.comp
          (T.maps t.toNNReal (ContinuousLinearMap.adjoint X))) -
        operatorTrace b (ρ.val.comp (ContinuousLinearMap.adjoint X))) := by
    intro t
    rw [hadj, tr_adjoint b hn, tr_adjoint b hn]
    simp only [Function.comp_apply, map_mul, map_sub, map_inv₀, Complex.conj_ofReal]
  have := h.congr e
  rwa [← tr_adjoint b hn] at this

lemma graph_comp {T : Evolution}
    (hmul : ∀ t X Y, T.maps t (X.comp Y) = (T.maps t X).comp (T.maps t Y))
    {X Y LX LY : HalfLine →L[ℂ] HalfLine}
    (hlX : ∀ t : ℝ, 0 ≤ t → ‖T.maps t.toNNReal X - X‖ ≤ ‖LX‖ * t)
    (hlY : ∀ t : ℝ, 0 ≤ t → ‖T.maps t.toNNReal Y - Y‖ ≤ ‖LY‖ * t)
    (hX : InDualGeneratorGraph b T X LX) (hY : InDualGeneratorGraph b T Y LY) :
    InDualGeneratorGraph b T (X.comp Y) (LX.comp Y + X.comp LY) := by
  intro ρ
  obtain ⟨u, v, hn⟩ := ρ.2
  have hρ : IsTraceClass ρ.val := ⟨u, v, hn⟩
  have hρA : IsTraceClass (Y.comp ρ.val) := ⟨_, _, comp_left_nuclear hn Y⟩
  have hρB : IsTraceClass (ρ.val.comp X) := ⟨_, _, comp_right_nuclear hn X⟩
  have hM : 0 ≤ ∑' r, ‖u r‖ * ‖v r‖ := tsum_nonneg (fun r => by positivity)
  have hA := hX ⟨Y.comp ρ.val, hρA⟩
  have hB := hY ⟨ρ.val.comp X, hρB⟩
  dsimp only at hA hB
  have hE0 : Tendsto (fun t : ℝ => (t:ℂ)⁻¹ * operatorTrace b (ρ.val.comp
      ((T.maps t.toNNReal X - X).comp (T.maps t.toNNReal Y - Y)))) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun t => ‖LX‖ * ‖LY‖ * (∑' r, ‖u r‖ * ‖v r‖) * t)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : (0:ℝ) < t := ht
      have hn' : ‖((t:ℂ))⁻¹‖ = t⁻¹ := by
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      rw [norm_mul, hn']
      have h1 := tr_bound b hn ((T.maps t.toNNReal X - X).comp (T.maps t.toNNReal Y - Y))
      have h2 : ‖(T.maps t.toNNReal X - X).comp (T.maps t.toNNReal Y - Y)‖ ≤
          (‖LX‖ * t) * (‖LY‖ * t) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hlX t ht0.le) (hlY t ht0.le) (norm_nonneg _) (by positivity))
      calc t⁻¹ * ‖operatorTrace b (ρ.val.comp
            ((T.maps t.toNNReal X - X).comp (T.maps t.toNNReal Y - Y)))‖
          ≤ t⁻¹ * ((‖LX‖ * t) * (‖LY‖ * t) * ∑' r, ‖u r‖ * ‖v r‖) := by
            gcongr; exact h1.trans (by gcongr)
        _ = ‖LX‖ * ‖LY‖ * (∑' r, ‖u r‖ * ‖v r‖) * t := by field_simp
    · have h0 : Tendsto (fun t : ℝ => ‖LX‖ * ‖LY‖ * (∑' r, ‖u r‖ * ‖v r‖) * t)
          (𝓝 0) (𝓝 0) := by
        have := (tendsto_const_nhds (x := ‖LX‖ * ‖LY‖ * (∑' r, ‖u r‖ * ‖v r‖))).mul
          (tendsto_id (x := (𝓝 (0:ℝ))))
        simpa using this
      exact tendsto_nhdsWithin_of_tendsto_nhds h0
  have e : ∀ t : ℝ,
      (t:ℂ)⁻¹ * (operatorTrace b ((Y.comp ρ.val).comp (T.maps t.toNNReal X)) -
        operatorTrace b ((Y.comp ρ.val).comp X)) +
      (t:ℂ)⁻¹ * (operatorTrace b ((ρ.val.comp X).comp (T.maps t.toNNReal Y)) -
        operatorTrace b ((ρ.val.comp X).comp Y)) +
      (t:ℂ)⁻¹ * operatorTrace b (ρ.val.comp
        ((T.maps t.toNNReal X - X).comp (T.maps t.toNNReal Y - Y))) =
      (t:ℂ)⁻¹ * (operatorTrace b (ρ.val.comp (T.maps t.toNNReal (X.comp Y))) -
        operatorTrace b (ρ.val.comp (X.comp Y))) := by
    intro t
    have hid : (T.maps t.toNNReal X).comp (T.maps t.toNNReal Y) - X.comp Y =
        (T.maps t.toNNReal X - X).comp Y + X.comp (T.maps t.toNNReal Y - Y) +
          (T.maps t.toNNReal X - X).comp (T.maps t.toNNReal Y - Y) := by
      simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]; abel
    rw [hmul, ← tr_sub b hρ, hid, tr_add b hρ, tr_add b hρ, tr_cyc b hn Y,
      ← ContinuousLinearMap.comp_assoc ρ.val X, tr_sub b hρA, tr_sub b hρB]
    ring
  have := ((hA.add hB).add hE0).congr e
  have key : operatorTrace b (ρ.val.comp (LX.comp Y + X.comp LY)) =
      operatorTrace b ((Y.comp ρ.val).comp LX) + operatorTrace b ((ρ.val.comp X).comp LY) + 0 := by
    rw [add_zero, tr_add b hρ, tr_cyc b hn Y LX, ← ContinuousLinearMap.comp_assoc ρ.val X]
  rw [key]; exact this

lemma identity_not_graph (W : ContractionSemigroup HalfLine) (hW : IsLeftShift W)
    (T : Evolution) (hR : IsRelaxingEvolution W T) (L : HalfLine →L[ℂ] HalfLine)
    (hL : InDualGeneratorGraph b T identityObservable L) : False := by
  have ht : (0:ℝ) < 1 / (2 * (‖L‖ + 1)) := by positivity
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = 1 / (2 * (‖L‖ + 1)) := ⟨_, rfl⟩
  rw [← htdef] at ht
  have hlip := lipschitz_gen b W T hR hL ht.le
  have hμeq : halfLineMeasure (Ioc 0 t) = ENNReal.ofReal t := by
    unfold halfLineMeasure
    rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr Ioc_subset_Ioi_self,
      Real.volume_Ioc, sub_zero]
  have hμ : halfLineMeasure (Ioc 0 t) ≠ ∞ := by rw [hμeq]; exact ENNReal.ofReal_ne_top
  obtain ⟨f0, hf0⟩ : ∃ f0 : HalfLine, f0 = indicatorConstLp 2 measurableSet_Ioc hμ (1:ℂ) :=
    ⟨_, rfl⟩
  have hc : (f0 : ℝ → ℂ) =ᵐ[halfLineMeasure] (Ioc 0 t).indicator (fun _ => (1:ℂ)) := by
    rw [hf0]; exact indicatorConstLp_coeFn
  have hWf : W.maps t.toNNReal f0 = 0 := by
    apply Lp.ext
    have h1 := hW t.toNNReal f0
    have h2 := shift_ae hc ht.le
    have h3 : ∀ᵐ x ∂halfLineMeasure, x ∈ Ioi (0:ℝ) := ae_restrict_mem measurableSet_Ioi
    filter_upwards [h1, h2, h3, Lp.coeFn_zero ℂ 2 halfLineMeasure] with x hx1 hx2 hx3 hx4
    rw [hx1, Real.coe_toNNReal t ht.le, hx2, hx4]
    have hx0 : (0:ℝ) < x := hx3
    rw [Set.indicator_of_notMem]
    · rfl
    · intro h; exact absurd h.2 (by linarith)
  have hnorm : 0 < ‖f0‖ := by
    rw [hf0, norm_indicatorConstLp (by norm_num) (by norm_num), measureReal_def, hμeq,
      ENNReal.toReal_ofReal ht.le]
    simp only [norm_one, one_mul]
    exact Real.rpow_pos_of_pos ht _
  have e : (T.maps t.toNNReal identityObservable - identityObservable) f0 = - f0 := by
    rw [ContinuousLinearMap.sub_apply, hR]
    simp [identityObservable, hWf]
  have h1 : ‖f0‖ ≤ ‖L‖ * t * ‖f0‖ := by
    calc ‖f0‖ = ‖(T.maps t.toNNReal identityObservable - identityObservable) f0‖ := by
          rw [e, norm_neg]
      _ ≤ ‖T.maps t.toNNReal identityObservable - identityObservable‖ * ‖f0‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖L‖ * t * ‖f0‖ := by gcongr
  have h2 : ‖L‖ * t < 1 := by
    rw [htdef, mul_one_div, div_lt_one (by positivity)]; linarith [norm_nonneg L]
  nlinarith

end Gc3Aux

open QAlgorithms.Papers.Independent.Renew46.P06
open QAlgorithms.Papers.Independent.Claimed50.P50
  (ContractionSemigroup DynamicalSemigroup IsRelaxingEvolution)

theorem solution (b : HilbertBasis ℕ ℂ HalfLine)
    (W : ContractionSemigroup HalfLine) (hShift : IsLeftShift W)
    (Szero : TraceEvolution b) (Tzero : Evolution) (hPair : IsShiftPair b W Szero Tzero) :
    IsNonunitalStarDomain (dualGeneratorDomain b Tzero) := by
  have hR : IsRelaxingEvolution W Tzero := hPair.2.1
  have hmul : ∀ t X Y, Tzero.maps t (X.comp Y) = (Tzero.maps t X).comp (Tzero.maps t Y) := by
    intro t X Y
    rw [hR, hR, hR]
    ext x
    simp only [ContinuousLinearMap.comp_apply]
    have := congrArg (fun F => F (Y (W.maps t x))) (Gc3Aux.shift_coisometry W hShift t)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
    rw [this]
  have hadj : ∀ t X, Tzero.maps t (ContinuousLinearMap.adjoint X) =
      ContinuousLinearMap.adjoint (Tzero.maps t X) := by
    intro t X
    rw [hR, hR]
    simp [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]
  refine ⟨⟨0, Gc3Aux.graph_zero b Tzero⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro X ⟨LX, hX⟩ Y ⟨LY, hY⟩; exact ⟨_, Gc3Aux.graph_add b hX hY⟩
  · rintro c X ⟨LX, hX⟩; exact ⟨_, Gc3Aux.graph_smul b c hX⟩
  · rintro X ⟨LX, hX⟩; exact ⟨_, Gc3Aux.graph_adjoint b hadj hX⟩
  · rintro X ⟨LX, hX⟩ Y ⟨LY, hY⟩
    exact ⟨_, Gc3Aux.graph_comp b hmul
      (fun t ht => Gc3Aux.lipschitz_gen b W Tzero hR hX ht)
      (fun t ht => Gc3Aux.lipschitz_gen b W Tzero hR hY ht) hX hY⟩
  · rintro ⟨L, hL⟩
    exact Gc3Aux.identity_not_graph b W hShift Tzero hR L hL
