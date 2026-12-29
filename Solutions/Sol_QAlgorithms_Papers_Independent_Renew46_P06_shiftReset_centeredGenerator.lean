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

open QAlgorithms.Papers.Independent.Dependency50.P13
  (TraceClass NuclearRepresentation operatorTrace IsTraceClass traceNormValue)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- interleaving two sequences -/
def il (u u' : ℕ → H) (n : ℕ) : H := if n % 2 = 0 then u (n / 2) else u' (n / 2)

omit [CompleteSpace H] in
lemma il_even (u u' : ℕ → H) (k : ℕ) : il u u' (2 * k) = u k := by
  unfold il; rw [if_pos (by omega)]; congr 1; omega

omit [CompleteSpace H] in
lemma il_odd (u u' : ℕ → H) (k : ℕ) : il u u' (2 * k + 1) = u' k := by
  unfold il; rw [if_neg (by omega)]; congr 1; omega

lemma tc_add {B C : H →L[ℂ] H} (hB : IsTraceClass B) (hC : IsTraceClass C) :
    IsTraceClass (B + C) := by
  obtain ⟨u, v, hn⟩ := hB
  obtain ⟨u', v', hn'⟩ := hC
  refine ⟨il u u', il v v', ?_, ?_⟩
  · apply Summable.even_add_odd
    · simpa [il_even] using hn.1
    · simpa [il_odd] using hn'.1
  · intro x
    rw [ContinuousLinearMap.add_apply, hn.2 x, hn'.2 x]
    symm
    rw [← tsum_even_add_odd (f := fun n => ⟪il v v' n, x⟫_ℂ • il u u' n)]
    · simp only [il_even, il_odd]
    · simpa [il_even] using nuclear_summable hn x
    · simpa [il_odd] using nuclear_summable hn' x

lemma tc_smul {B : H →L[ℂ] H} (hB : IsTraceClass B) (c : ℂ) : IsTraceClass (c • B) := by
  obtain ⟨u, v, hn⟩ := hB
  refine ⟨fun r => c • u r, v, ?_, ?_⟩
  · simpa [norm_smul, mul_assoc] using hn.1.mul_left ‖c‖
  · intro x
    rw [ContinuousLinearMap.smul_apply, hn.2 x, ← (nuclear_summable hn x).tsum_const_smul c]
    congr 1; funext r; rw [smul_comm]

lemma tc_sub {B C : H →L[ℂ] H} (hB : IsTraceClass B) (hC : IsTraceClass C) :
    IsTraceClass (B - C) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ C]
  exact tc_add hB (tc_smul hC _)

lemma tc_comp_right {B : H →L[ℂ] H} (hB : IsTraceClass B) (A : H →L[ℂ] H) :
    IsTraceClass (B.comp A) := by
  obtain ⟨u, v, hn⟩ := hB
  exact ⟨_, _, comp_right_nuclear hn A⟩

lemma diag_enn_lt_top {I : Type*} (b : HilbertBasis I ℂ H) {σ : H →L[ℂ] H}
    (hσ : IsTraceClass σ) :
    ∑' i, ENNReal.ofReal ‖⟪b i, σ (b i)⟫_ℂ‖ ≠ ⊤ := by
  obtain ⟨u, v, hn⟩ := hσ
  have h1 : ∀ i, ⟪b i, σ (b i)⟫_ℂ = ∑' r, ⟪v r, b i⟫_ℂ * ⟪b i, u r⟫_ℂ := by
    intro i
    rw [hn.2 (b i)]
    have := (innerSL ℂ (b i)).map_tsum (nuclear_summable hn (b i))
    simpa [inner_smul_right] using this
  have hrow : ∀ i, Summable (fun r => ‖⟪v r, b i⟫_ℂ * ⟪b i, u r⟫_ℂ‖) := by
    intro i
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_)
      (hn.1)
    rw [norm_mul]
    calc ‖⟪v r, b i⟫_ℂ‖ * ‖⟪b i, u r⟫_ℂ‖ ≤ (‖v r‖ * ‖b i‖) * (‖b i‖ * ‖u r‖) := by
          gcongr <;> exact norm_inner_le_norm _ _
      _ = ‖u r‖ * ‖v r‖ := by simp [b.orthonormal.1 i]; ring
  have h2 : ∀ i, ENNReal.ofReal ‖⟪b i, σ (b i)⟫_ℂ‖ ≤
      ∑' r, ENNReal.ofReal (‖⟪b i, v r⟫_ℂ‖ * ‖⟪b i, u r⟫_ℂ‖) := by
    intro i
    rw [h1 i]
    calc ENNReal.ofReal ‖∑' r, ⟪v r, b i⟫_ℂ * ⟪b i, u r⟫_ℂ‖
        ≤ ENNReal.ofReal (∑' r, ‖⟪v r, b i⟫_ℂ * ⟪b i, u r⟫_ℂ‖) :=
          ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm (hrow i))
      _ = ∑' r, ENNReal.ofReal (‖⟪v r, b i⟫_ℂ * ⟪b i, u r⟫_ℂ‖) :=
          ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) (hrow i)
      _ = _ := by
          congr 1; funext r; rw [norm_mul, norm_inner_symm]
  have h3 : ∑' r, ENNReal.ofReal (‖u r‖ * ‖v r‖) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hn.1]
    exact ENNReal.ofReal_ne_top
  refine ne_top_of_le_ne_top h3 ?_
  calc _ ≤ ∑' i, ∑' r, ENNReal.ofReal (‖⟪b i, v r⟫_ℂ‖ * ‖⟪b i, u r⟫_ℂ‖) :=
        ENNReal.tsum_le_tsum h2
    _ = ∑' r, ∑' i, ENNReal.ofReal (‖⟪b i, v r⟫_ℂ‖ * ‖⟪b i, u r⟫_ℂ‖) := ENNReal.tsum_comm
    _ ≤ _ := ENNReal.tsum_le_tsum (fun r => cs_enn b (u r) (v r))

lemma diag_summable {I : Type*} (b : HilbertBasis I ℂ H) {σ : H →L[ℂ] H}
    (hσ : IsTraceClass σ) : Summable (fun i => ⟪b i, σ (b i)⟫_ℂ) :=
  Summable.of_norm (summable_of_ofReal (fun _ => norm_nonneg _) (diag_enn_lt_top b hσ))

lemma trl_add {I : Type*} (b : HilbertBasis I ℂ H) {B C : H →L[ℂ] H}
    (hB : IsTraceClass B) (hC : IsTraceClass C) (A : H →L[ℂ] H) :
    operatorTrace b ((B + C).comp A) = operatorTrace b (B.comp A) + operatorTrace b (C.comp A) := by
  unfold operatorTrace
  rw [ContinuousLinearMap.add_comp]
  simp only [ContinuousLinearMap.add_apply, inner_add_right]
  exact (diag_summable b (tc_comp_right hB A)).tsum_add (diag_summable b (tc_comp_right hC A))

lemma trl_smul {I : Type*} (b : HilbertBasis I ℂ H) (c : ℂ) (B A : H →L[ℂ] H) :
    operatorTrace b ((c • B).comp A) = c * operatorTrace b (B.comp A) := by
  unfold operatorTrace
  rw [ContinuousLinearMap.smul_comp, ← tsum_mul_left]
  congr 1; funext i
  simp [inner_smul_right]

lemma trl_sub {I : Type*} (b : HilbertBasis I ℂ H) {B C : H →L[ℂ] H}
    (hB : IsTraceClass B) (hC : IsTraceClass C) (A : H →L[ℂ] H) :
    operatorTrace b ((B - C).comp A) = operatorTrace b (B.comp A) - operatorTrace b (C.comp A) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ C, trl_add b hB (tc_smul hC _), trl_smul]
  ring

/-- trace pairing is bounded by the nuclear (trace) norm -/
lemma tn_bound {I : Type*} (b : HilbertBasis I ℂ H) {τ : H →L[ℂ] H} (hτ : IsTraceClass τ)
    (A : H →L[ℂ] H) : ‖operatorTrace b (τ.comp A)‖ ≤ ‖A‖ * traceNormValue τ := by
  obtain ⟨u0, v0, hn0⟩ := hτ
  have hfin : ∀ {u v : ℕ → H}, NuclearRepresentation τ u v →
      ∑' r, ENNReal.ofReal (‖u r‖ * ‖v r‖) = ENNReal.ofReal (∑' r, ‖u r‖ * ‖v r‖) :=
    fun hn => (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hn.1).symm
  have hbound : ∀ {u v : ℕ → H}, NuclearRepresentation τ u v →
      ‖operatorTrace b (τ.comp A)‖ ≤ ‖A‖ * ∑' r, ‖u r‖ * ‖v r‖ := fun hn => by
    rw [trace_comp b hn]; exact nterm_norm_le hn.1 A
  unfold traceNormValue
  by_contra hcon
  push_neg at hcon
  have hsum0 : 0 ≤ ∑' r, ‖u0 r‖ * ‖v0 r‖ := tsum_nonneg (fun r => by positivity)
  have hA : 0 < ‖A‖ := by
    rcases (norm_nonneg A).eq_or_lt with h | h
    · exfalso
      have h1 := hbound hn0
      rw [← h, zero_mul] at h1
      rw [← h, zero_mul] at hcon
      linarith
    · exact h
  have hm_ne : sInf {c : ℝ≥0∞ | ∃ u v : ℕ → H, NuclearRepresentation τ u v ∧
      c = ∑' r, ENNReal.ofReal (‖u r‖ * ‖v r‖)} ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∑' r, ENNReal.ofReal (‖u0 r‖ * ‖v0 r‖)) ?_
      (sInf_le ⟨u0, v0, hn0, rfl⟩)
    rw [hfin hn0]; exact ENNReal.ofReal_ne_top
  have hm0 : 0 ≤ (sInf {c : ℝ≥0∞ | ∃ u v : ℕ → H, NuclearRepresentation τ u v ∧
      c = ∑' r, ENNReal.ofReal (‖u r‖ * ‖v r‖)}).toReal := ENNReal.toReal_nonneg
  have hx : 0 < ‖operatorTrace b (τ.comp A)‖ / ‖A‖ := by
    apply div_pos _ hA
    nlinarith
  have hlt : sInf {c : ℝ≥0∞ | ∃ u v : ℕ → H, NuclearRepresentation τ u v ∧
      c = ∑' r, ENNReal.ofReal (‖u r‖ * ‖v r‖)} <
      ENNReal.ofReal (‖operatorTrace b (τ.comp A)‖ / ‖A‖) := by
    rw [← ENNReal.ofReal_toReal hm_ne]
    refine (ENNReal.ofReal_lt_ofReal_iff hx).mpr ?_
    rw [lt_div_iff₀ hA]; linarith
  obtain ⟨c, ⟨u, v, hn, rfl⟩, hc⟩ := sInf_lt_iff.mp hlt
  rw [hfin hn, ENNReal.ofReal_lt_ofReal_iff hx, lt_div_iff₀ hA] at hc
  have := hbound hn
  linarith

lemma weak_of_tn {I : Type*} (b : HilbertBasis I ℂ H) {α : Type*} {l : Filter α}
    {σ : α → H →L[ℂ] H} {σ0 : H →L[ℂ] H} (hσ : ∀ a, IsTraceClass (σ a))
    (hσ0 : IsTraceClass σ0) (h : Tendsto (fun a => traceNormValue (σ a - σ0)) l (𝓝 0))
    (A : H →L[ℂ] H) :
    Tendsto (fun a => operatorTrace b ((σ a).comp A)) l (𝓝 (operatorTrace b (σ0.comp A))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun a => ?_) (by simpa using h.const_mul ‖A‖)
  rw [← trl_sub b (hσ a) hσ0]
  exact tn_bound b (tc_sub (hσ a) hσ0) A

end Gc3Aux


noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace ENNReal

namespace Gc3Aux

open QAlgorithms.Papers.Independent.Renew46.P06
open QAlgorithms.Papers.Independent.Dependency50.P13
  (TraceClass NuclearRepresentation operatorTrace IsTraceClass traceNormValue)
open QAlgorithms.Papers.Independent.Next46.P09
  (TraceDynamicalSemigroup InTraceGeneratorGraph TraceGeneratorDomain
    DomainPerturbation IsMinimalPerturbation IsLaplaceResolvent IsTraceLinear)

/-- translation of a set integral over the half line -/
lemma setIntegral_Ioi_comp_add (K : ℝ → ℂ) (t : ℝ) :
    ∫ s in Ioi (0:ℝ), K (s + t) = ∫ u in Ioi t, K u := by
  have h1 : ∫ s in Ioi (0:ℝ), K (s + t) = ∫ s, (Ioi t).indicator K (s + t) := by
    rw [← integral_indicator measurableSet_Ioi]
    congr 1; funext s
    by_cases hs : 0 < s
    · rw [indicator_of_mem (show s ∈ Ioi (0:ℝ) from hs),
        indicator_of_mem (show s + t ∈ Ioi t by simp [hs])]
    · rw [indicator_of_notMem (show s ∉ Ioi (0:ℝ) from hs),
        indicator_of_notMem (show s + t ∉ Ioi t by simpa using hs)]
  rw [h1, integral_add_right_eq_self (μ := (volume : Measure ℝ)) ((Ioi t).indicator K) t,
    integral_indicator measurableSet_Ioi]

/-- right derivative at zero of a translated Laplace integral -/
lemma lap_deriv {h : ℝ → ℂ} (hc : ContinuousOn h (Ici 0))
    (hi : IntegrableOn (fun s => (Real.exp (-1 * s) : ℂ) * h s) (Ioi 0)) :
    Tendsto (fun t : ℝ => (t:ℂ)⁻¹ *
      ((∫ s in Ioi (0:ℝ), (Real.exp (-1 * s) : ℂ) * h (s + t)) -
        ∫ s in Ioi (0:ℝ), (Real.exp (-1 * s) : ℂ) * h s)) (𝓝[>] 0)
      (𝓝 ((∫ s in Ioi (0:ℝ), (Real.exp (-1 * s) : ℂ) * h s) - h 0)) := by
  have hKc : ContinuousOn (fun s => (Real.exp (-1 * s) : ℂ) * h s) (Ici 0) := by
    apply ContinuousOn.mul _ hc
    exact (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  have hJ : Tendsto (fun t : ℝ => (t:ℂ)⁻¹ *
      ∫ x in (0:ℝ)..t, (Real.exp (-1 * x) : ℂ) * h x) (𝓝[>] 0) (𝓝 (h 0)) := by
    have hd : HasDerivWithinAt (fun u => ∫ x in (0:ℝ)..u, (Real.exp (-1 * x) : ℂ) * h x)
        ((Real.exp (-1 * 0) : ℂ) * h 0) (Ici 0) 0 :=
      intervalIntegral.integral_hasDerivWithinAt_right (by simp)
        ((hKc.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
          measurableSet_Ioi 0)
        ((hKc 0 (by simp)).mono Ioi_subset_Ici_self)
    rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hd
    simp only [mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul] at hd
    refine hd.congr' ?_
    filter_upwards with t
    simp [slope, Complex.real_smul]
  have hE : Tendsto (fun t : ℝ => (t:ℂ)⁻¹ * ((Real.exp t : ℂ) - 1)) (𝓝[>] 0) (𝓝 1) := by
    have h1 := (Real.hasDerivAt_exp 0).tendsto_slope_zero_right
    have h2 := (Complex.continuous_ofReal.tendsto _).comp h1
    simp only [Function.comp_def, zero_add, Real.exp_zero, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one] at h2
    exact h2
  have hexp : Tendsto (fun t : ℝ => (Real.exp t : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    have := ((Complex.continuous_ofReal.comp Real.continuous_exp).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    have h0 : (Complex.ofReal ∘ Real.exp) 0 = 1 := by simp
    rw [h0] at this
    exact this
  have hlim := (hE.mul_const (∫ s in Ioi (0:ℝ), (Real.exp (-1 * s) : ℂ) * h s)).sub
    (hexp.mul hJ)
  rw [one_mul, one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : (0:ℝ) < t := ht
  have e1 : ∫ s in Ioi (0:ℝ), (Real.exp (-1 * s) : ℂ) * h (s + t) =
      (Real.exp t : ℂ) * ∫ u in Ioi t, (Real.exp (-1 * u) : ℂ) * h u := by
    rw [← setIntegral_Ioi_comp_add (fun u => (Real.exp (-1 * u) : ℂ) * h u) t,
      ← integral_const_mul]
    congr 1; funext s
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3; ring
  have e2 : ∫ u in Ioi t, (Real.exp (-1 * u) : ℂ) * h u =
      (∫ s in Ioi (0:ℝ), (Real.exp (-1 * s) : ℂ) * h s) -
        ∫ x in (0:ℝ)..t, (Real.exp (-1 * x) : ℂ) * h x := by
    rw [intervalIntegral.integral_of_le ht0.le]
    have hu : Ioi (0:ℝ) = Ioc 0 t ∪ Ioi t := (Ioc_union_Ioi_eq_Ioi ht0.le).symm
    rw [hu, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hi.mono_set (by rw [hu]; exact subset_union_left))
      (hi.mono_set (by rw [hu]; exact subset_union_right))]
    ring
  rw [e1, e2]
  ring

/-- an integrable function on the half line is small along a sequence tending to infinity -/
lemma exists_seq_small {k : ℝ → ℂ} (hk : IntegrableOn k (Ioi 0)) :
    ∃ N : ℕ → ℝ, Tendsto N atTop atTop ∧ Tendsto (fun n => k (N n)) atTop (𝓝 0) := by
  have key : ∀ n : ℕ, ∃ x : ℝ, (n:ℝ) ≤ x ∧ ‖k x‖ < 1 / ((n:ℝ) + 1) := by
    intro n
    by_contra hcon
    push_neg at hcon
    have hint : IntegrableOn (fun _ : ℝ => (1 / ((n:ℝ) + 1) : ℝ)) (Ioi (n:ℝ)) := by
      refine Integrable.mono' (g := fun x => ‖k x‖)
        (hk.mono_set (Ioi_subset_Ioi (Nat.cast_nonneg n))).norm aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx' : (n:ℝ) ≤ x := le_of_lt hx
      rw [Real.norm_of_nonneg (by positivity)]
      exact hcon x hx'
    rw [integrableOn_const_iff] at hint
    rcases hint with h | h
    · simp at h
      have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
      linarith [h]
    · rw [Real.volume_Ioi] at h; exact absurd h (lt_irrefl _)
  choose N hN1 hN2 using key
  refine ⟨N, tendsto_atTop_mono hN1 tendsto_natCast_atTop_atTop, ?_⟩
  exact squeeze_zero_norm (fun n => (hN2 n).le) tendsto_one_div_add_atTop_nhds_zero_nat

variable (b : HilbertBasis ℕ ℂ HalfLine)

lemma trr_sub {ρ : HalfLine →L[ℂ] HalfLine} (hρ : IsTraceClass ρ)
    (A B : HalfLine →L[ℂ] HalfLine) :
    operatorTrace b (ρ.comp (A - B)) = operatorTrace b (ρ.comp A) - operatorTrace b (ρ.comp B) := by
  unfold operatorTrace
  rw [ContinuousLinearMap.comp_sub]
  simp only [ContinuousLinearMap.sub_apply, inner_sub_right]
  exact (diag_summable b (tc_comp_right hρ A)).tsum_sub (diag_summable b (tc_comp_right hρ B))

lemma orbit_cont {S : TraceEvolution b} {T : Evolution} (hP : IsPredual b S T)
    (ρ : TraceClass HalfLine) (A : HalfLine →L[ℂ] HalfLine) :
    Continuous (fun u : ℝ => operatorTrace b ((S.maps u.toNNReal ρ).val.comp A)) := by
  have : Continuous (fun u : NNReal => operatorTrace b ((S.maps u ρ).val.comp A)) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact weak_of_tn b (fun a => (S.maps a ρ).2) (S.maps t ρ).2 (hP.2 t ρ) A
  exact this.comp continuous_real_toNNReal

/-- the dual resolvent identity for an element of the dual generator graph -/
lemma dual_resolvent {S : TraceEvolution b} {T : Evolution} (hP : IsPredual b S T)
    {R : TraceClass HalfLine → TraceClass HalfLine} (hRlap : IsLaplaceResolvent S 1 R)
    {X Y : HalfLine →L[ℂ] HalfLine} (hG : InDualGeneratorGraph b T X Y)
    (ρ : TraceClass HalfLine) :
    operatorTrace b (ρ.val.comp X) = operatorTrace b ((R ρ).val.comp (X - Y)) := by
  have hf := orbit_cont b hP ρ X
  have hg := orbit_cont b hP ρ Y
  have hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt
      (fun u : ℝ => operatorTrace b ((S.maps u.toNNReal ρ).val.comp X))
      (operatorTrace b ((S.maps t.toNNReal ρ).val.comp Y)) (Ioi t) t := by
    intro t ht
    rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
    have hlim := hG (S.maps t.toNNReal ρ)
    have hmap : Tendsto (fun y : ℝ => y - t) (𝓝[>] t) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · exact ((continuous_id.sub continuous_const).tendsto' t 0 (by simp)).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact mem_Ioi.mpr (sub_pos.mpr (mem_Ioi.mp hy))
    refine (hlim.comp hmap).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy2 : t < y := hy
    have hy' : y.toNNReal = (y - t).toNNReal + t.toNNReal := by
      rw [← Real.toNNReal_add (by linarith) ht]; congr 1; ring
    simp only [Function.comp_apply, slope, vsub_eq_sub, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_sub]
    rw [← hP.1 (y - t).toNNReal (S.maps t.toNNReal ρ) X, ← S.semigroup, ← hy']
  -- the function F(t) = -exp(-t) f(t)
  have hFd : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt
      (fun u : ℝ => -(Real.exp (-1 * u) : ℂ) *
        operatorTrace b ((S.maps u.toNNReal ρ).val.comp X))
      ((Real.exp (-1 * t) : ℂ) * operatorTrace b ((S.maps t.toNNReal ρ).val.comp X) -
        (Real.exp (-1 * t) : ℂ) * operatorTrace b ((S.maps t.toNNReal ρ).val.comp Y))
      (Ioi t) t := by
    intro t ht
    have he : HasDerivAt (fun u : ℝ => -(Real.exp (-1 * u) : ℂ))
        (-((Real.exp (-1 * t) * (-1 * 1) : ℝ) : ℂ)) t :=
      (((hasDerivAt_id t).const_mul (-1)).exp.ofReal_comp).neg
    have := he.hasDerivWithinAt.mul (hderiv t ht)
    refine HasDerivWithinAt.congr_deriv this ?_
    push_cast
    ring
  have hint : IntegrableOn (fun t : ℝ =>
      (Real.exp (-1 * t) : ℂ) * operatorTrace b ((S.maps t.toNNReal ρ).val.comp X) -
        (Real.exp (-1 * t) : ℂ) * operatorTrace b ((S.maps t.toNNReal ρ).val.comp Y))
      (Ioi 0) := ((hRlap ρ X).1).sub ((hRlap ρ Y).1)
  have hval : ∫ t in Ioi (0:ℝ),
      ((Real.exp (-1 * t) : ℂ) * operatorTrace b ((S.maps t.toNNReal ρ).val.comp X) -
        (Real.exp (-1 * t) : ℂ) * operatorTrace b ((S.maps t.toNNReal ρ).val.comp Y)) =
      operatorTrace b ((R ρ).val.comp (X - Y)) := by
    rw [integral_sub ((hRlap ρ X).1) ((hRlap ρ Y).1), ← (hRlap ρ X).2, ← (hRlap ρ Y).2,
      trr_sub b (R ρ).2]
  have hFTC : ∀ N : ℝ, 0 ≤ N → ∫ t in (0:ℝ)..N,
      ((Real.exp (-1 * t) : ℂ) * operatorTrace b ((S.maps t.toNNReal ρ).val.comp X) -
        (Real.exp (-1 * t) : ℂ) * operatorTrace b ((S.maps t.toNNReal ρ).val.comp Y)) =
      (-(Real.exp (-1 * N) : ℂ) * operatorTrace b ((S.maps N.toNNReal ρ).val.comp X)) -
        (-(Real.exp (-1 * 0) : ℂ) *
          operatorTrace b ((S.maps (0:ℝ).toNNReal ρ).val.comp X)) := by
    intro N hN
    have hcexp : Continuous (fun u : ℝ => (Real.exp (-1 * u) : ℂ)) :=
      Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hN
    · exact (hcexp.neg.mul hf).continuousOn
    · intro x hx; exact hFd x hx.1.le
    · exact ((hcexp.mul hf).sub (hcexp.mul hg)).intervalIntegrable _ _
  obtain ⟨N, hN, hN0⟩ := exists_seq_small (hRlap ρ X).1
  have h1 := intervalIntegral_tendsto_integral_Ioi (0:ℝ) hint hN
  have h2 : Tendsto (fun n => ∫ t in (0:ℝ)..N n,
      ((Real.exp (-1 * t) : ℂ) * operatorTrace b ((S.maps t.toNNReal ρ).val.comp X) -
        (Real.exp (-1 * t) : ℂ) * operatorTrace b ((S.maps t.toNNReal ρ).val.comp Y))) atTop
      (𝓝 (operatorTrace b (ρ.val.comp X))) := by
    have h3 : Tendsto (fun n => (-(Real.exp (-1 * N n) : ℂ) *
        operatorTrace b ((S.maps (N n).toNNReal ρ).val.comp X)) -
        (-(Real.exp (-1 * 0) : ℂ) *
          operatorTrace b ((S.maps (0:ℝ).toNNReal ρ).val.comp X))) atTop
        (𝓝 (0 - (-(Real.exp (-1 * 0) : ℂ) *
          operatorTrace b ((S.maps (0:ℝ).toNNReal ρ).val.comp X)))) := by
      refine Tendsto.sub ?_ tendsto_const_nhds
      have := hN0.neg
      simp only [neg_zero] at this
      refine this.congr (fun n => ?_)
      ring
    have e0 : (0 - (-(Real.exp (-1 * 0) : ℂ) *
          operatorTrace b ((S.maps (0:ℝ).toNNReal ρ).val.comp X))) =
        operatorTrace b (ρ.val.comp X) := by
      simp [S.initial]
    rw [e0] at h3
    refine h3.congr' ?_
    filter_upwards [hN.eventually (eventually_ge_atTop 0)] with n hn
    rw [hFTC (N n) hn]
  have := tendsto_nhds_unique h2 h1
  rw [this, hval]

end Gc3Aux


noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace ENNReal

namespace Gc3Aux

open QAlgorithms.Papers.Independent.Renew46.P06
open QAlgorithms.Papers.Independent.Dependency50.P13
  (TraceClass State NuclearRepresentation operatorTrace IsTraceClass traceNormValue)
open QAlgorithms.Papers.Independent.Claimed50.P50
  (ContractionSemigroup DynamicalSemigroup IsRelaxingEvolution)
open QAlgorithms.Papers.Independent.Next46.P09
  (TraceDynamicalSemigroup InTraceGeneratorGraph TraceGeneratorDomain
    DomainPerturbation IsMinimalPerturbation IsLaplaceResolvent IsTraceLinear)

variable (b : HilbertBasis ℕ ℂ HalfLine)

lemma trr_smul (ρ : HalfLine →L[ℂ] HalfLine) (c : ℂ) (A : HalfLine →L[ℂ] HalfLine) :
    operatorTrace b (ρ.comp (c • A)) = c * operatorTrace b (ρ.comp A) := by
  unfold operatorTrace
  rw [ContinuousLinearMap.comp_smul, ← tsum_mul_left]
  congr 1; funext i
  simp [inner_smul_right]

/-- trace-norm generator values are weak generator values -/
lemma gen_weak (S : TraceEvolution b) {ρ η : TraceClass HalfLine}
    (h : InTraceGeneratorGraph S ρ η) (A : HalfLine →L[ℂ] HalfLine) :
    Tendsto (fun t : ℝ => (t:ℂ)⁻¹ * (operatorTrace b ((S.maps t.toNNReal ρ).val.comp A) -
      operatorTrace b (ρ.val.comp A))) (𝓝[>] 0) (𝓝 (operatorTrace b (η.val.comp A))) := by
  have htc : ∀ t : ℝ, IsTraceClass
      (((t:ℂ)⁻¹) • ((S.maps t.toNNReal ρ).val - ρ.val) - η.val) := fun t =>
    tc_sub (tc_smul (tc_sub (S.maps t.toNNReal ρ).2 ρ.2) _) η.2
  have e : ∀ t : ℝ, operatorTrace b
      ((((t:ℂ)⁻¹) • ((S.maps t.toNNReal ρ).val - ρ.val) - η.val).comp A) =
      (t:ℂ)⁻¹ * (operatorTrace b ((S.maps t.toNNReal ρ).val.comp A) -
        operatorTrace b (ρ.val.comp A)) - operatorTrace b (η.val.comp A) := by
    intro t
    rw [trl_sub b (tc_smul (tc_sub (S.maps t.toNNReal ρ).2 ρ.2) _) η.2, trl_smul,
      trl_sub b (S.maps t.toNNReal ρ).2 ρ.2]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) (by simpa using h.const_mul ‖A‖)
  rw [← e]
  exact tn_bound b (htc t) A

lemma lap_shift {S0 : TraceEvolution b} {T0 : Evolution} (hP0 : IsPredual b S0 T0)
    {R0 : TraceClass HalfLine → TraceClass HalfLine} (hR0lap : IsLaplaceResolvent S0 1 R0)
    (ρ : TraceClass HalfLine) (A : HalfLine →L[ℂ] HalfLine) {t : ℝ} (ht : 0 ≤ t) :
    operatorTrace b ((S0.maps t.toNNReal (R0 ρ)).val.comp A) =
      ∫ s in Ioi (0:ℝ), (Real.exp (-1 * s) : ℂ) *
        operatorTrace b ((S0.maps (s + t).toNNReal ρ).val.comp A) := by
  rw [hP0.1 t.toNNReal (R0 ρ) A, (hR0lap ρ (T0.maps t.toNNReal A)).2]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have hs0 : (0:ℝ) < s := hs
  simp only
  rw [← hP0.1 t.toNNReal (S0.maps s.toNNReal ρ) A, ← S0.semigroup,
    Real.toNNReal_add hs0.le ht, add_comm]

lemma lap_shift' {S0 : TraceEvolution b}
    {R0 : TraceClass HalfLine → TraceClass HalfLine} (hR0lap : IsLaplaceResolvent S0 1 R0)
    (ρ : TraceClass HalfLine) (A : HalfLine →L[ℂ] HalfLine) {t : ℝ} (ht : 0 ≤ t) :
    operatorTrace b ((R0 (S0.maps t.toNNReal ρ)).val.comp A) =
      ∫ s in Ioi (0:ℝ), (Real.exp (-1 * s) : ℂ) *
        operatorTrace b ((S0.maps (s + t).toNNReal ρ).val.comp A) := by
  rw [(hR0lap _ A).2]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have hs0 : (0:ℝ) < s := hs
  simp only
  rw [← S0.semigroup, Real.toNNReal_add hs0.le ht]

end Gc3Aux

open QAlgorithms.Papers.Independent.Renew46.P06
open QAlgorithms.Papers.Independent.Dependency50.P13
  (TraceClass State NuclearRepresentation operatorTrace IsTraceClass traceNormValue)
open QAlgorithms.Papers.Independent.Claimed50.P50
  (ContractionSemigroup DynamicalSemigroup IsCPOnBoundedOperators
    IsUnitalQDS IsRelaxingEvolution)
open QAlgorithms.Papers.Independent.Next46.P09
  (TraceDynamicalSemigroup InTraceGeneratorGraph TraceGeneratorDomain
    DomainPerturbation IsMinimalPerturbation)

theorem solution (b : HilbertBasis ℕ ℂ HalfLine)
    (Omega : State b) (W : ContractionSemigroup HalfLine) (hShift : IsLeftShift W)
    (Szero : TraceEvolution b) (Tzero : Evolution) (hPair : IsShiftPair b W Szero Tzero)
    (P : DomainPerturbation Szero) (S : TraceEvolution b) (T : Evolution)
    (hReset : IsResetConstruction b Szero Omega P S T)
    (X Y : (HalfLine →L[ℂ] HalfLine)) (hGenerator : InDualGeneratorGraph b T X Y) :
    let Xzero := X - operatorTrace b (Omega.val.val.comp X) • identityObservable
    Xzero ∈ dualGeneratorDomain b Tzero ∧ InDualGeneratorGraph b Tzero Xzero Y := by
  intro Xzero
  have hX0 : Xzero = X - operatorTrace b (Omega.val.val.comp X) • identityObservable := rfl
  clear_value Xzero
  obtain ⟨hLoss, hMin, hPST⟩ := hReset
  have hP0 : IsPredual b Szero Tzero := hPair.1
  obtain ⟨R0, R, -, -, hR0lap, hRlin, -, hRlap, hR0dom, -, -, -, hfix, -⟩ := hMin 1 one_pos
  have hid : ∀ σ : HalfLine →L[ℂ] HalfLine, σ.comp identityObservable = σ := fun σ => by
    unfold identityObservable; exact ContinuousLinearMap.comp_id σ
  -- Step A: identification of generator values on the resolvent range
  have stepA : ∀ (ρ η : TraceClass HalfLine), InTraceGeneratorGraph Szero (R0 ρ) η →
      ∀ A : HalfLine →L[ℂ] HalfLine, operatorTrace b (η.val.comp A) =
        operatorTrace b ((R0 ρ).val.comp A) - operatorTrace b (ρ.val.comp A) := by
    intro ρ η hη A
    have h1 := Gc3Aux.gen_weak b Szero hη A
    have h2 := Gc3Aux.lap_deriv (h := fun u : ℝ => operatorTrace b
      ((Szero.maps u.toNNReal ρ).val.comp A)) (Gc3Aux.orbit_cont b hP0 ρ A).continuousOn
      (hR0lap ρ A).1
    have e0 : (∫ s in Ioi (0:ℝ), (Real.exp (-1 * s) : ℂ) *
        operatorTrace b ((Szero.maps s.toNNReal ρ).val.comp A)) =
        operatorTrace b ((R0 ρ).val.comp A) := ((hR0lap ρ A).2).symm
    rw [e0] at h2
    simp only [Real.toNNReal_zero, Szero.initial] at h2
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (0:ℝ) < t := ht
    rw [Gc3Aux.lap_shift b hP0 hR0lap ρ A ht0.le]
  -- Step B: dual resolvent identity for T
  have stepB := Gc3Aux.dual_resolvent b hPST hRlap hGenerator
  -- Step C
  have stepC : ∀ ρ : TraceClass HalfLine, operatorTrace b (ρ.val.comp Xzero) =
      operatorTrace b ((R0 ρ).val.comp (Xzero - Y)) := by
    intro ρ
    obtain ⟨η, hη⟩ := hR0dom ρ
    have hPη := hLoss (R0 ρ) η hη
    have hRP := hRlin.2 (-(operatorTrace b η.val)) Omega.val (P.maps (R0 ρ)) hPη
    have htrη := stepA ρ η hη identityObservable
    rw [hid, hid, hid] at htrη
    have hB := stepB ρ
    have hBΩ := stepB Omega.val
    rw [show (R ρ).val = (R0 ρ).val + (R (P.maps (R0 ρ))).val from hfix ρ,
      Gc3Aux.trl_add b (R0 ρ).2 (R (P.maps (R0 ρ))).2, hRP, Gc3Aux.trl_smul, ← hBΩ] at hB
    rw [hX0, Gc3Aux.trr_sub b ρ.2 X
        (operatorTrace b (Omega.val.val.comp X) • identityObservable), Gc3Aux.trr_smul, hid, hB,
      show X - operatorTrace b (Omega.val.val.comp X) • identityObservable - Y =
        (X - Y) - operatorTrace b (Omega.val.val.comp X) • identityObservable by abel,
      Gc3Aux.trr_sub b (R0 ρ).2 (X - Y)
        (operatorTrace b (Omega.val.val.comp X) • identityObservable),
      Gc3Aux.trr_smul, hid, htrη]
    ring
  -- Step D
  have stepD : InDualGeneratorGraph b Tzero Xzero Y := by
    intro ρ
    have h2 := Gc3Aux.lap_deriv (h := fun u : ℝ => operatorTrace b
      ((Szero.maps u.toNNReal ρ).val.comp (Xzero - Y)))
      (Gc3Aux.orbit_cont b hP0 ρ (Xzero - Y)).continuousOn (hR0lap ρ (Xzero - Y)).1
    have e0 : (∫ s in Ioi (0:ℝ), (Real.exp (-1 * s) : ℂ) *
        operatorTrace b ((Szero.maps s.toNNReal ρ).val.comp (Xzero - Y))) =
        operatorTrace b (ρ.val.comp Xzero) := by
      rw [stepC ρ, (hR0lap ρ (Xzero - Y)).2]
    rw [e0] at h2
    simp only [Real.toNNReal_zero, Szero.initial] at h2
    rw [Gc3Aux.trr_sub b ρ.2 Xzero Y, sub_sub_cancel] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (0:ℝ) < t := ht
    rw [← hP0.1 t.toNNReal ρ Xzero, stepC (Szero.maps t.toNNReal ρ),
      Gc3Aux.lap_shift' b hR0lap ρ (Xzero - Y) ht0.le]
  exact ⟨⟨Y, stepD⟩, stepD⟩
