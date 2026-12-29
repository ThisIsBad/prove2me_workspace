import Definitions.Def_QAlgorithms_Papers_Independent_Support50_P44

noncomputable section

open QAlgorithms.Papers.Independent.Support50.P44

open QAlgorithms.Papers.Independent.Dependency50.P13 (IsTraceClass compression)

open QAlgorithms.Papers.Independent.Dependency50.P21 (marginalAB)

open QAlgorithms.Papers.Independent.Renew46.P37 (classicalKL)

open Filter

open scoped ENNReal ComplexOrder Matrix InnerProductSpace

attribute [local instance] Classical.propDecidable

attribute [local instance] Classical.decEq

namespace Fa15Aux

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {I : Type*} (b : HilbertBasis I ℂ H)

omit [CompleteSpace H] in
lemma parseval (x : H) : HasSum (fun i => ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) (b.repr x)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, b.repr_apply_apply] at h
  simpa [LinearIsometryEquiv.norm_map] using h

lemma parseval_enn (x : H) :
    ∑' i, ENNReal.ofReal (‖⟪b i, x⟫_ℂ‖ ^ 2) = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (parseval b x).summable,
    (parseval b x).tsum_eq]

/-- Cauchy–Schwarz for basis coefficients. -/
lemma cs_enn (u v : H) :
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

omit [CompleteSpace H] in
lemma summable_of_ofReal {J : Type*} {f : J → ℝ} (hf : ∀ i, 0 ≤ f i)
    (h : ∑' i, ENNReal.ofReal (f i) ≠ ⊤) : Summable f := by
  have := ENNReal.summable_toReal h
  simpa [ENNReal.toReal_ofReal (hf _)] using this

lemma nuclear_summable {σ : H →L[ℂ] H} {u v : ℕ → H}
    (hn : QAlgorithms.Papers.Independent.Dependency50.P13.NuclearRepresentation σ u v) (x : H) :
    Summable (fun r => ⟪v r, x⟫_ℂ • u r) := by
  refine Summable.of_norm_bounded (g := fun r => ‖x‖ * (‖u r‖ * ‖v r‖))
    (hn.1.mul_left _) (fun r => ?_)
  rw [norm_smul]
  calc ‖⟪v r, x⟫_ℂ‖ * ‖u r‖ ≤ (‖v r‖ * ‖x‖) * ‖u r‖ := by
        gcongr; exact norm_inner_le_norm _ _
    _ = _ := by ring

lemma diag_enn_lt_top {σ : H →L[ℂ] H} (hσ : IsTraceClass σ) :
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

lemma diag_summable {σ : H →L[ℂ] H} (hσ : IsTraceClass σ) :
    Summable (fun i => ‖⟪b i, σ (b i)⟫_ℂ‖) :=
  summable_of_ofReal (fun _ => norm_nonneg _) (diag_enn_lt_top b hσ)

lemma hs_prod (C : H →L[ℂ] H) (hC : Summable fun j => ‖C (b j)‖ ^ 2) :
    Summable (fun p : I × I => ‖⟪b p.1, C (b p.2)⟫_ℂ‖ ^ 2) := by
  refine summable_of_ofReal (fun _ => by positivity) ?_
  rw [ENNReal.tsum_prod (f := fun i j => ENNReal.ofReal (‖⟪b i, C (b j)⟫_ℂ‖ ^ 2)),
    ENNReal.tsum_comm]
  simp_rw [parseval_enn]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hC]
  exact ENNReal.ofReal_ne_top

lemma hs_adjoint (A : H →L[ℂ] H) (hA : Summable fun j => ‖A (b j)‖ ^ 2) :
    Summable fun i => ‖(ContinuousLinearMap.adjoint A) (b i)‖ ^ 2 := by
  refine summable_of_ofReal (fun _ => by positivity) ?_
  have e : ∀ i, ENNReal.ofReal (‖(ContinuousLinearMap.adjoint A) (b i)‖ ^ 2) =
      ∑' j, ENNReal.ofReal (‖⟪b i, A (b j)⟫_ℂ‖ ^ 2) := by
    intro i
    rw [← parseval_enn b ((ContinuousLinearMap.adjoint A) (b i))]
    refine tsum_congr (fun j => ?_)
    rw [ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]
  simp_rw [e]
  rw [ENNReal.tsum_comm]
  simp_rw [parseval_enn]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hA]
  exact ENNReal.ofReal_ne_top

lemma hs_swap (A B : H →L[ℂ] H) (hA : Summable fun j => ‖A (b j)‖ ^ 2)
    (hB : Summable fun j => ‖B (b j)‖ ^ 2) :
    ∑' i, ⟪A (b i), B (b i)⟫_ℂ =
      ∑' j, ⟪(ContinuousLinearMap.adjoint B) (b j), (ContinuousLinearMap.adjoint A) (b j)⟫_ℂ := by
  set A' := ContinuousLinearMap.adjoint A
  set B' := ContinuousLinearMap.adjoint B
  let F : I → I → ℂ := fun i j => ⟪B' (b j), b i⟫_ℂ * ⟪b i, A' (b j)⟫_ℂ
  have h1 : ∀ i, ⟪A (b i), B (b i)⟫_ℂ = ∑' j, F i j := by
    intro i
    rw [← b.tsum_inner_mul_inner]
    congr 1; funext j
    simp only [F, A', B', ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_left]
    ring
  have h2 : ∀ j, ∑' i, F i j = ⟪B' (b j), A' (b j)⟫_ℂ := fun j => b.tsum_inner_mul_inner _ _
  have hsum : Summable (Function.uncurry F) := by
    have sA := hs_prod b A' (hs_adjoint b A hA)
    have sB := hs_prod b B' (hs_adjoint b B hB)
    refine Summable.of_norm_bounded ((sA.add sB).div_const 2) (fun p => ?_)
    simp only [Function.uncurry, F, norm_mul]
    rw [norm_inner_symm (B' (b p.2))]
    have := two_mul_le_add_sq ‖⟪b p.1, B' (b p.2)⟫_ℂ‖ ‖⟪b p.1, A' (b p.2)⟫_ℂ‖
    linarith
  simp_rw [h1, ← h2]
  exact (hsum.tsum_comm).symm

end Fa15Aux

namespace Fa15Aux

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {I : Type*} (b : HilbertBasis I ℂ H)

/-- Hilbert–Schmidt summability. -/
def HS (A : H →L[ℂ] H) : Prop := Summable fun i => ‖A (b i)‖ ^ 2

/-- Squared Hilbert–Schmidt norm. -/
def hs2 (A : H →L[ℂ] H) : ℝ := ∑' i, ‖A (b i)‖ ^ 2

/-- Hilbert–Schmidt pairing `Tr (A† B)`. -/
def pair (A B : H →L[ℂ] H) : ℂ := ∑' i, ⟪A (b i), B (b i)⟫_ℂ

lemma hs2_nonneg (A : H →L[ℂ] H) : 0 ≤ hs2 b A := tsum_nonneg fun _ => by positivity

lemma hs_adj_enn (A : H →L[ℂ] H) :
    ∑' i, ENNReal.ofReal (‖(ContinuousLinearMap.adjoint A) (b i)‖ ^ 2) =
      ∑' i, ENNReal.ofReal (‖A (b i)‖ ^ 2) := by
  have e : ∀ i, ENNReal.ofReal (‖(ContinuousLinearMap.adjoint A) (b i)‖ ^ 2) =
      ∑' j, ENNReal.ofReal (‖⟪b i, A (b j)⟫_ℂ‖ ^ 2) := by
    intro i
    rw [← parseval_enn b ((ContinuousLinearMap.adjoint A) (b i))]
    refine tsum_congr (fun j => ?_)
    rw [ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]
  simp_rw [e]
  rw [ENNReal.tsum_comm]
  simp_rw [parseval_enn]

lemma hs_adj (A : H →L[ℂ] H) (hA : HS b A) :
    HS b (ContinuousLinearMap.adjoint A) ∧ hs2 b (ContinuousLinearMap.adjoint A) = hs2 b A := by
  have h := hs_adj_enn b A
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hA] at h
  have hs : HS b (ContinuousLinearMap.adjoint A) :=
    summable_of_ofReal (fun _ => by positivity) (by rw [h]; exact ENNReal.ofReal_ne_top)
  refine ⟨hs, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (hs2_nonneg b _) (hs2_nonneg b _)).1 h

lemma hs_comp_left (K A : H →L[ℂ] H) (hA : HS b A) :
    HS b (K.comp A) ∧ hs2 b (K.comp A) ≤ ‖K‖ ^ 2 * hs2 b A := by
  have hle : ∀ i, ‖(K.comp A) (b i)‖ ^ 2 ≤ ‖K‖ ^ 2 * ‖A (b i)‖ ^ 2 := by
    intro i
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (K.le_opNorm _) 2
  have hs : HS b (K.comp A) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hle (hA.mul_left _)
  refine ⟨hs, ?_⟩
  unfold hs2
  rw [← tsum_mul_left]
  exact Summable.tsum_le_tsum hle hs (hA.mul_left _)

lemma hs_comp_left' (K A : H →L[ℂ] H) (hK : ‖K‖ ≤ 1) (hA : HS b A) :
    HS b (K.comp A) ∧ hs2 b (K.comp A) ≤ hs2 b A := by
  obtain ⟨h1, h2⟩ := hs_comp_left b K A hA
  refine ⟨h1, h2.trans ?_⟩
  have : ‖K‖ ^ 2 ≤ 1 := by
    have := norm_nonneg K
    nlinarith
  have := hs2_nonneg b A
  nlinarith

lemma hs_comp_right (A K : H →L[ℂ] H) (hA : HS b A) :
    HS b (A.comp K) ∧ hs2 b (A.comp K) ≤ ‖K‖ ^ 2 * hs2 b A := by
  obtain ⟨h1, h2⟩ := hs_adj b A hA
  obtain ⟨h3, h4⟩ := hs_comp_left b (ContinuousLinearMap.adjoint K) _ h1
  have e : (ContinuousLinearMap.adjoint K).comp (ContinuousLinearMap.adjoint A) =
      ContinuousLinearMap.adjoint (A.comp K) := (ContinuousLinearMap.adjoint_comp A K).symm
  rw [e] at h3 h4
  obtain ⟨h5, h6⟩ := hs_adj b _ h3
  rw [ContinuousLinearMap.adjoint_adjoint] at h5 h6
  rw [LinearIsometryEquiv.norm_map] at h4
  refine ⟨h5, ?_⟩
  rw [h6, ← h2]
  exact h4

lemma hs_comp_right' (A K : H →L[ℂ] H) (hK : ‖K‖ ≤ 1) (hA : HS b A) :
    HS b (A.comp K) ∧ hs2 b (A.comp K) ≤ hs2 b A := by
  obtain ⟨h1, h2⟩ := hs_comp_right b A K hA
  refine ⟨h1, h2.trans ?_⟩
  have : ‖K‖ ^ 2 ≤ 1 := by
    have := norm_nonneg K
    nlinarith
  have := hs2_nonneg b A
  nlinarith

lemma hs_add (A B : H →L[ℂ] H) (hA : HS b A) (hB : HS b B) : HS b (A + B) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun i => ?_)
    ((hA.add hB).mul_left 2)
  simp only [ContinuousLinearMap.add_apply]
  have h1 := norm_add_le (A (b i)) (B (b i))
  have h2 : ‖A (b i) + B (b i)‖ ^ 2 ≤ (‖A (b i)‖ + ‖B (b i)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖A (b i)‖ - ‖B (b i)‖)]

lemma hs_sub (A B : H →L[ℂ] H) (hA : HS b A) (hB : HS b B) : HS b (A - B) := by
  have hB' : HS b (-B) := by simpa [HS] using hB
  simpa [sub_eq_add_neg] using hs_add b A (-B) hA hB'

lemma pair_summable (A B : H →L[ℂ] H) (hA : HS b A) (hB : HS b B) :
    Summable fun i => ⟪A (b i), B (b i)⟫_ℂ := by
  refine Summable.of_norm_bounded ((hA.add hB).div_const 2) (fun i => ?_)
  have h1 := norm_inner_le_norm (𝕜 := ℂ) (A (b i)) (B (b i))
  have h2 := two_mul_le_add_sq ‖A (b i)‖ ‖B (b i)‖
  linarith

lemma pair_re_summable (A B : H →L[ℂ] H) (hA : HS b A) (hB : HS b B) :
    Summable fun i => (⟪A (b i), B (b i)⟫_ℂ).re :=
  (Complex.hasSum_re (pair_summable b A B hA hB).hasSum).summable

lemma pair_re (A B : H →L[ℂ] H) (hA : HS b A) (hB : HS b B) :
    (pair b A B).re = ∑' i, (⟪A (b i), B (b i)⟫_ℂ).re :=
  Complex.re_tsum (pair_summable b A B hA hB)

/-- Cauchy–Schwarz for the Hilbert–Schmidt pairing. -/
lemma pair_cs (A B : H →L[ℂ] H) (hA : HS b A) (hB : HS b B) :
    ‖pair b A B‖ ≤ Real.sqrt (hs2 b A) * Real.sqrt (hs2 b B) := by
  have hf : ∀ i, 0 ≤ ‖A (b i)‖ := fun _ => norm_nonneg _
  have hg : ∀ i, 0 ≤ ‖B (b i)‖ := fun _ => norm_nonneg _
  have hA' : Summable fun i => ‖A (b i)‖ ^ (2 : ℝ) := by
    simpa [HS, Real.rpow_two] using hA
  have hB' : Summable fun i => ‖B (b i)‖ ^ (2 : ℝ) := by
    simpa [HS, Real.rpow_two] using hB
  have hol := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two
    hf hg hA' hB'
  have hsum := pair_summable b A B hA hB
  calc ‖pair b A B‖ ≤ ∑' i, ‖⟪A (b i), B (b i)⟫_ℂ‖ := norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' i, ‖A (b i)‖ * ‖B (b i)‖ :=
        Summable.tsum_le_tsum (fun i => norm_inner_le_norm _ _) hsum.norm hol.1
    _ ≤ _ := by
        refine hol.2.trans (le_of_eq ?_)
        simp only [Real.rpow_two, hs2, Real.sqrt_eq_rpow]

lemma hs2_add (A B : H →L[ℂ] H) (hA : HS b A) (hB : HS b B) :
    hs2 b (A + B) = hs2 b A + hs2 b B + 2 * (pair b A B).re := by
  rw [pair_re b A B hA hB]
  unfold hs2
  have e : ∀ i, ‖(A + B) (b i)‖ ^ 2 =
      ‖A (b i)‖ ^ 2 + ‖B (b i)‖ ^ 2 + 2 * (⟪A (b i), B (b i)⟫_ℂ).re := by
    intro i
    simp only [ContinuousLinearMap.add_apply]
    rw [@norm_add_sq ℂ]
    simp only [RCLike.re_to_complex]
    ring
  simp_rw [e]
  rw [(hA.add hB).tsum_add ((pair_re_summable b A B hA hB).mul_left 2), hA.tsum_add hB,
    tsum_mul_left]

lemma hs2_sub (A B : H →L[ℂ] H) (hA : HS b A) (hB : HS b B) :
    hs2 b (A - B) = hs2 b A + hs2 b B - 2 * (pair b A B).re := by
  rw [pair_re b A B hA hB]
  unfold hs2
  have e : ∀ i, ‖(A - B) (b i)‖ ^ 2 =
      ‖A (b i)‖ ^ 2 + ‖B (b i)‖ ^ 2 - 2 * (⟪A (b i), B (b i)⟫_ℂ).re := by
    intro i
    simp only [ContinuousLinearMap.sub_apply]
    rw [@norm_sub_sq ℂ]
    simp only [RCLike.re_to_complex]
    ring
  simp_rw [e]
  rw [(hA.add hB).tsum_sub ((pair_re_summable b A B hA hB).mul_left 2), hA.tsum_add hB,
    tsum_mul_left]

end Fa15Aux

namespace Fa15Aux

/-! Real functions used in the functional calculus. -/

def fS (ε x : ℝ) : ℝ := x / (|x| + ε)

def gR (ε t : ℝ) : ℝ := (Real.sqrt t + ε)⁻¹

lemma continuous_fS {ε : ℝ} (hε : 0 < ε) : Continuous (fS ε) := by
  unfold fS
  exact continuous_id.div (continuous_abs.add continuous_const) (fun x => by positivity)

lemma continuous_gR {ε : ℝ} (hε : 0 < ε) : Continuous (gR ε) := by
  unfold gR
  have h : Continuous fun t : ℝ => Real.sqrt t + ε := by fun_prop
  exact h.inv₀ (fun t => by positivity)

lemma fS_abs_le {ε : ℝ} (hε : 0 < ε) (x : ℝ) : |fS ε x| ≤ 1 := by
  unfold fS
  have hp : 0 < |x| + ε := by positivity
  rw [abs_div, abs_of_pos hp, div_le_one hp]
  linarith

lemma fS_mul_eq {ε : ℝ} (hε : 0 < ε) (x : ℝ) : fS ε x * x = |x| * |x| / (|x| + ε) := by
  unfold fS
  rw [abs_mul_abs_self, div_mul_eq_mul_div]

lemma fS_mul_nonneg {ε : ℝ} (hε : 0 < ε) (x : ℝ) : 0 ≤ fS ε x * x := by
  rw [fS_mul_eq hε]
  positivity

lemma fS_gap {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    0 ≤ |x| - fS ε x * x ∧ |x| - fS ε x * x ≤ ε := by
  have hp : 0 < |x| + ε := by positivity
  have ha := abs_nonneg x
  have e : |x| - fS ε x * x = ε * |x| / (|x| + ε) := by
    rw [fS_mul_eq hε]
    field_simp
    ring
  rw [e]
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hp]
  nlinarith

lemma gR_mul_nonneg {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ gR ε t * t := by
  unfold gR
  have : 0 < Real.sqrt t + ε := by positivity
  positivity

lemma gR_gap {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ Real.sqrt t - gR ε t * t ∧ Real.sqrt t - gR ε t * t ≤ ε := by
  unfold gR
  set r := Real.sqrt t with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg t
  have hrr : r * r = t := Real.mul_self_sqrt ht
  have hp : 0 < r + ε := by positivity
  have e : r - (r + ε)⁻¹ * t = ε * r / (r + ε) := by
    rw [← hrr]
    field_simp
    ring
  rw [e]
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hp]
  nlinarith

lemma gR_sq_le {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ gR ε t * t * gR ε t ∧ gR ε t * t * gR ε t ≤ 1 := by
  unfold gR
  set r := Real.sqrt t with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg t
  have hrr : r * r = t := Real.mul_self_sqrt ht
  have hp : 0 < r + ε := by positivity
  refine ⟨by positivity, ?_⟩
  have e : (r + ε)⁻¹ * t * (r + ε)⁻¹ = t / ((r + ε) * (r + ε)) := by
    field_simp
  rw [e, div_le_one (by positivity), ← hrr]
  nlinarith

/-! Finite partial sums. -/

lemma finset_lower {I : Type*} (a : I → ℝ) (ha : Summable a) (η : ℝ) (hη : 0 < η) :
    ∃ s : Finset I, ∑' i, a i - η < ∑ i ∈ s, a i := by
  by_contra h
  push_neg at h
  have := ha.tsum_le_of_sum_le h
  linarith

lemma tsum_lower {I : Type*} (a c : I → ℝ) (s : Finset I) (ε : ℝ) (hc : Summable c)
    (hc0 : ∀ i, 0 ≤ c i) (hac : ∀ i, a i - ε ≤ c i) :
    ∑ i ∈ s, a i - s.card * ε ≤ ∑' i, c i := by
  calc ∑ i ∈ s, a i - s.card * ε = ∑ i ∈ s, (a i - ε) := by
        rw [Finset.sum_sub_distrib]; simp
    _ ≤ ∑ i ∈ s, c i := Finset.sum_le_sum (fun i _ => hac i)
    _ ≤ ∑' i, c i := hc.sum_le_tsum s (fun i _ => hc0 i)

lemma card_eps {n : ℕ} {η : ℝ} (hη : 0 < η) : (n : ℝ) * (η / (2 * (n + 1))) ≤ η / 2 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {I : Type*} (b : HilbertBasis I ℂ H)

lemma sqrt_sa (ρ : H →L[ℂ] H) : IsSelfAdjoint (cfc Real.sqrt ρ) := cfc_predicate _ _

lemma sqrt_adj (ρ : H →L[ℂ] H) :
    ContinuousLinearMap.adjoint (cfc Real.sqrt ρ) = cfc Real.sqrt ρ := (sqrt_sa ρ).adjoint_eq

lemma sa_symm {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (x y : H) :
    ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, hA.adjoint_eq]

lemma sqrt_mul_sqrt (ρ : H →L[ℂ] H) (hρ : ρ.IsPositive) :
    cfc Real.sqrt ρ * cfc Real.sqrt ρ = ρ := by
  have h0 : 0 ≤ ρ := (ContinuousLinearMap.nonneg_iff_isPositive ρ).mpr hρ
  have hsa : IsSelfAdjoint ρ := hρ.isSelfAdjoint
  rw [← cfc_mul Real.sqrt Real.sqrt ρ]
  conv_rhs => rw [← cfc_id' ℝ ρ]
  exact cfc_congr (fun x hx => Real.mul_self_sqrt (spectrum_nonneg_of_nonneg h0 hx))

lemma sqrt_sq_apply (ρ : H →L[ℂ] H) (hρ : ρ.IsPositive) (x : H) :
    cfc Real.sqrt ρ (cfc Real.sqrt ρ x) = ρ x := by
  rw [← ContinuousLinearMap.mul_apply, sqrt_mul_sqrt ρ hρ]

lemma sqrt_hs (ρ : H →L[ℂ] H) (hρ : IsTraceClass ρ) (hp : ρ.IsPositive) :
    HS b (cfc Real.sqrt ρ) ∧ hs2 b (cfc Real.sqrt ρ) = (hilbertTrace b ρ).re := by
  have e : ∀ i, ‖cfc Real.sqrt ρ (b i)‖ ^ 2 = (⟪b i, ρ (b i)⟫_ℂ).re := by
    intro i
    have h1 : (⟪cfc Real.sqrt ρ (b i), cfc Real.sqrt ρ (b i)⟫_ℂ).re =
        ‖cfc Real.sqrt ρ (b i)‖ ^ 2 := by
      simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (cfc Real.sqrt ρ (b i))
    rw [← h1, sa_symm (sqrt_sa ρ), sqrt_sq_apply ρ hp]
  have hsum : Summable fun i => (⟪b i, ρ (b i)⟫_ℂ).re :=
    Summable.of_norm_bounded (diag_summable b hρ) (fun i => by
      rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm _)
  refine ⟨?_, ?_⟩
  · unfold HS; simp_rw [e]; exact hsum
  · unfold hs2 hilbertTrace; simp_rw [e]
    rw [Complex.re_tsum (Summable.of_norm (diag_summable b hρ))]

lemma trace_pair (S ρ : H →L[ℂ] H) (hρ : IsTraceClass ρ) (hp : ρ.IsPositive) :
    Summable (fun i => ⟪b i, S (ρ (b i))⟫_ℂ) ∧
    ∑' i, ⟪b i, S (ρ (b i))⟫_ℂ =
      pair b (cfc Real.sqrt ρ) (S.comp (cfc Real.sqrt ρ)) := by
  obtain ⟨hX, -⟩ := sqrt_hs b ρ hρ hp
  have hXS : HS b ((cfc Real.sqrt ρ).comp (ContinuousLinearMap.adjoint S)) :=
    (hs_comp_right b _ _ hX).1
  have term : ∀ i, ⟪b i, S (ρ (b i))⟫_ℂ =
      ⟪((cfc Real.sqrt ρ).comp (ContinuousLinearMap.adjoint S)) (b i),
        cfc Real.sqrt ρ (b i)⟫_ℂ := by
    intro i
    rw [← sqrt_sq_apply ρ hp (b i),
      ← ContinuousLinearMap.adjoint_inner_left S (cfc Real.sqrt ρ (cfc Real.sqrt ρ (b i))) (b i),
      ContinuousLinearMap.comp_apply]
    exact (sa_symm (sqrt_sa ρ) _ _).symm
  refine ⟨(summable_congr term).mpr (pair_summable b _ _ hXS hX), ?_⟩
  rw [tsum_congr term, hs_swap b _ _ hXS hX]
  unfold pair
  refine tsum_congr (fun j => ?_)
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, sqrt_adj]

lemma abs_eq (D : H →L[ℂ] H) (hD : IsSelfAdjoint D) :
    cfc Real.sqrt ((ContinuousLinearMap.adjoint D).comp D) = cfc (fun x : ℝ => |x|) D := by
  have e2 : (ContinuousLinearMap.adjoint D).comp D = cfc (fun x : ℝ => x * x) D := by
    rw [cfc_mul (fun x : ℝ => x) (fun x : ℝ => x) D, cfc_id' ℝ D, hD.adjoint_eq]
    rfl
  rw [e2, ← cfc_comp' Real.sqrt (fun x : ℝ => x * x) D]
  exact cfc_congr (fun x _ => Real.sqrt_mul_self_eq_abs x)

lemma re_inner_le_norm (T : H →L[ℂ] H) (x : H) (hx : ‖x‖ = 1) : (⟪x, T x⟫_ℂ).re ≤ ‖T‖ := by
  calc (⟪x, T x⟫_ℂ).re ≤ ‖⟪x, T x⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖x‖ * ‖T x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖T‖ * ‖x‖) := by gcongr; exact T.le_opNorm x
    _ = ‖T‖ := by rw [hx]; ring

lemma re_inner_nonneg (T : H →L[ℂ] H) (hT : 0 ≤ T) (x : H) : 0 ≤ (⟪x, T x⟫_ℂ).re := by
  have := ((ContinuousLinearMap.nonneg_iff_isPositive T).mp hT).re_inner_nonneg_right x
  simpa using this

end Fa15Aux

namespace Fa15Aux

lemma real_key (P Q q G : ℝ) (hq0 : 0 ≤ q) (hqQ : q ≤ Q) (hQP : Q ≤ P) (hG : 0 ≤ G)
    (hGq : G ^ 2 ≤ q * P) :
    Real.sqrt (P + q + 2 * G) * Real.sqrt (P + q - 2 * G) + (Q - q) ≤
      2 * Real.sqrt (P ^ 2 - G ^ 2) := by
  have hP : 0 ≤ P := by linarith
  have h1 : 0 ≤ P + q - 2 * G := by
    by_contra h
    push_neg at h
    nlinarith [sq_nonneg (P - q), mul_pos (by linarith : (0:ℝ) < 2 * G - (P + q))
      (by linarith : (0:ℝ) < 2 * G + (P + q))]
  have h2 : 0 ≤ P + q + 2 * G := by linarith
  have hv : 0 ≤ P ^ 2 - G ^ 2 := by nlinarith
  set u := Real.sqrt (P + q + 2 * G) * Real.sqrt (P + q - 2 * G) with hu
  have hu0 : 0 ≤ u := by positivity
  have hu2 : u ^ 2 = (P + q + 2 * G) * (P + q - 2 * G) := by
    rw [hu, mul_pow, Real.sq_sqrt h2, Real.sq_sqrt h1]
  have hupq : u ≤ P + q := by nlinarith
  set v := Real.sqrt (P ^ 2 - G ^ 2) with hvdef
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hv2 : v ^ 2 = P ^ 2 - G ^ 2 := Real.sq_sqrt hv
  have key : (u + P - q) ^ 2 ≤ (2 * v) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hupq (by linarith : (0:ℝ) ≤ P - q)]
  have hle : u + P - q ≤ 2 * v :=
    (pow_le_pow_iff_left₀ (by linarith) (by positivity) (by norm_num : (2:ℕ) ≠ 0)).mp key
  linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {I : Type*} (b : HilbertBasis I ℂ H)

lemma re_inner_comm (x y : H) : (⟪x, y⟫_ℂ).re = (⟪y, x⟫_ℂ).re := by
  rw [← inner_conj_symm]
  exact Complex.conj_re _

lemma kz_term (K Z X : H →L[ℂ] H) (hZsa : IsSelfAdjoint Z) (x : H) :
    ⟪x, K (Z (X x))⟫_ℂ = ⟪(Z.comp (ContinuousLinearMap.adjoint K)) x, X x⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left K (Z (X x)) x, ContinuousLinearMap.comp_apply,
    sa_symm hZsa]

lemma fid_core (X Z T : H →L[ℂ] H) (hXsa : IsSelfAdjoint X) (hZsa : IsSelfAdjoint Z)
    (hT : T = X * (Z * Z) * X) (hT0 : 0 ≤ T) (hX : HS b X) (hZ : HS b Z)
    (hsum : Summable fun i => ⟪b i, cfc Real.sqrt T (b i)⟫_ℂ) (η : ℝ) (hη : 0 < η) :
    ∃ K : H →L[ℂ] H, ‖K‖ ≤ 1 ∧
      (∑' i, ⟪b i, cfc Real.sqrt T (b i)⟫_ℂ).re - η ≤
        (∑' i, ⟪b i, K (Z (X (b i)))⟫_ℂ).re ∧
      0 ≤ (∑' i, ⟪b i, K (Z (X (b i)))⟫_ℂ).re := by
  have ha : Summable fun i => (⟪b i, cfc Real.sqrt T (b i)⟫_ℂ).re :=
    (Complex.hasSum_re hsum.hasSum).summable
  obtain ⟨s, hs⟩ := finset_lower _ ha (η / 2) (by linarith)
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = η / (2 * (s.card + 1)) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; positivity
  have hce : (s.card : ℝ) * ε ≤ η / 2 := by rw [hεdef]; exact card_eps hη
  have hspec : ∀ t ∈ spectrum ℝ T, 0 ≤ t := fun t ht => spectrum_nonneg_of_nonneg hT0 ht
  have hTsa : IsSelfAdjoint T := IsSelfAdjoint.of_nonneg hT0
  have hcg : ContinuousOn (gR ε) (spectrum ℝ T) := (continuous_gR hε).continuousOn
  have hcgt : ContinuousOn (fun t => gR ε t * t) (spectrum ℝ T) :=
    ((continuous_gR hε).mul continuous_id).continuousOn
  have hRsa : IsSelfAdjoint (cfc (gR ε) T) := cfc_predicate _ _
  have hKC : cfc (gR ε) T * (X * Z) * (Z * X) = cfc (fun t => gR ε t * t) T := by
    rw [cfc_mul (gR ε) (fun t => t) T hcg continuousOn_id, cfc_id' ℝ T hTsa]
    calc cfc (gR ε) T * (X * Z) * (Z * X) = cfc (gR ε) T * (X * (Z * Z) * X) := by
          simp only [mul_assoc]
      _ = cfc (gR ε) T * T := by rw [← hT]
  have hKK : cfc (gR ε) T * (X * Z) * star (cfc (gR ε) T * (X * Z)) =
      cfc (fun t => gR ε t * t * gR ε t) T := by
    rw [star_mul, star_mul, hXsa.star_eq, hZsa.star_eq, hRsa.star_eq,
      cfc_mul (fun t => gR ε t * t) (gR ε) T hcgt hcg, ← hKC]
    simp only [mul_assoc]
  have hKn : ‖cfc (gR ε) T * (X * Z)‖ ≤ 1 := by
    have h := CStarRing.norm_self_mul_star (x := cfc (gR ε) T * (X * Z))
    rw [hKK] at h
    have hn : ‖cfc (fun t => gR ε t * t * gR ε t) T‖ ≤ 1 := by
      refine norm_cfc_le zero_le_one (fun t ht => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (gR_sq_le hε (hspec t ht)).1]
      exact (gR_sq_le hε (hspec t ht)).2
    nlinarith [norm_nonneg (cfc (gR ε) T * (X * Z))]
  refine ⟨cfc (gR ε) T * (X * Z), hKn, ?_⟩
  set K := cfc (gR ε) T * (X * Z) with hKdef
  have hKadj : ‖ContinuousLinearMap.adjoint K‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]; exact hKn
  have hW : HS b (Z.comp (ContinuousLinearMap.adjoint K)) := (hs_comp_right' b _ _ hKadj hZ).1
  have hterm : ∀ i, ⟪b i, K (Z (X (b i)))⟫_ℂ = ⟪b i, cfc (fun t => gR ε t * t) T (b i)⟫_ℂ := by
    intro i
    rw [← hKC]
    rfl
  have hsumK : Summable fun i => ⟪b i, K (Z (X (b i)))⟫_ℂ := by
    have := pair_summable b _ _ hW hX
    exact (summable_congr (fun i => kz_term K Z X hZsa (b i))).mpr this
  have hpos : 0 ≤ cfc (fun t => gR ε t * t) T :=
    cfc_nonneg (fun t ht => gR_mul_nonneg hε (hspec t ht))
  have hgap : ‖cfc Real.sqrt T - cfc (fun t => gR ε t * t) T‖ ≤ ε := by
    rw [← cfc_sub Real.sqrt (fun t => gR ε t * t) T Real.continuous_sqrt.continuousOn hcgt]
    refine norm_cfc_le hε.le (fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (gR_gap hε (hspec t ht)).1]
    exact (gR_gap hε (hspec t ht)).2
  have hc0 : ∀ i, 0 ≤ (⟪b i, K (Z (X (b i)))⟫_ℂ).re := by
    intro i; rw [hterm]; exact re_inner_nonneg _ hpos _
  have hac : ∀ i, (⟪b i, cfc Real.sqrt T (b i)⟫_ℂ).re - ε ≤ (⟪b i, K (Z (X (b i)))⟫_ℂ).re := by
    intro i
    have := re_inner_le_norm (cfc Real.sqrt T - cfc (fun t => gR ε t * t) T) (b i)
      (b.orthonormal.1 i)
    rw [ContinuousLinearMap.sub_apply, inner_sub_right, Complex.sub_re] at this
    rw [hterm]
    linarith
  have hcs : Summable fun i => (⟪b i, K (Z (X (b i)))⟫_ℂ).re :=
    (Complex.hasSum_re hsumK.hasSum).summable
  have hlow := tsum_lower _ _ s ε hcs hc0 hac
  rw [Complex.re_tsum hsumK, Complex.re_tsum hsum]
  refine ⟨by linarith, tsum_nonneg hc0⟩

lemma fid_approx (ρ σ : H →L[ℂ] H) (hρ : IsTraceClass ρ) (hσ : IsTraceClass σ)
    (hpρ : ρ.IsPositive) (hpσ : σ.IsPositive) (η : ℝ) (hη : 0 < η) :
    0 ≤ hilbertFidelity b ρ σ ∧
    ∃ K : H →L[ℂ] H, ‖K‖ ≤ 1 ∧
      hilbertFidelity b ρ σ - η ≤
        (∑' i, ⟪b i, K (cfc Real.sqrt σ (cfc Real.sqrt ρ (b i)))⟫_ℂ).re ∧
      0 ≤ (∑' i, ⟪b i, K (cfc Real.sqrt σ (cfc Real.sqrt ρ (b i)))⟫_ℂ).re := by
  have hTpos : ((cfc Real.sqrt ρ).comp (σ.comp (cfc Real.sqrt ρ))).IsPositive := by
    have := hpσ.conj_adjoint (cfc Real.sqrt ρ)
    rwa [sqrt_adj] at this
  have hT0 : 0 ≤ (cfc Real.sqrt ρ).comp (σ.comp (cfc Real.sqrt ρ)) :=
    (ContinuousLinearMap.nonneg_iff_isPositive _).mpr hTpos
  have hAF0 : 0 ≤ cfc Real.sqrt ((cfc Real.sqrt ρ).comp (σ.comp (cfc Real.sqrt ρ))) :=
    cfc_nonneg (fun x _ => Real.sqrt_nonneg x)
  have hF : hilbertFidelity b ρ σ = (∑' i, ⟪b i, cfc Real.sqrt
      ((cfc Real.sqrt ρ).comp (σ.comp (cfc Real.sqrt ρ))) (b i)⟫_ℂ).re := rfl
  have hFnn : 0 ≤ hilbertFidelity b ρ σ := by
    rw [hF]
    by_cases hs : Summable fun i => ⟪b i, cfc Real.sqrt
        ((cfc Real.sqrt ρ).comp (σ.comp (cfc Real.sqrt ρ))) (b i)⟫_ℂ
    · rw [Complex.re_tsum hs]; exact tsum_nonneg (fun i => re_inner_nonneg _ hAF0 _)
    · rw [tsum_eq_zero_of_not_summable hs]; simp
  refine ⟨hFnn, ?_⟩
  by_cases hsum : Summable fun i => ⟪b i, cfc Real.sqrt
      ((cfc Real.sqrt ρ).comp (σ.comp (cfc Real.sqrt ρ))) (b i)⟫_ℂ
  swap
  · refine ⟨0, by simp, ?_, by simp⟩
    rw [hF, tsum_eq_zero_of_not_summable hsum]
    simp only [ContinuousLinearMap.zero_apply, inner_zero_right, tsum_zero, Complex.zero_re]
    linarith
  have hT : (cfc Real.sqrt ρ).comp (σ.comp (cfc Real.sqrt ρ)) =
      cfc Real.sqrt ρ * (cfc Real.sqrt σ * cfc Real.sqrt σ) * cfc Real.sqrt ρ := by
    rw [sqrt_mul_sqrt σ hpσ, mul_assoc]
    rfl
  rw [hF]
  exact fid_core b _ _ _ (sqrt_sa ρ) (sqrt_sa σ) hT hT0 (sqrt_hs b ρ hρ hpρ).1
    (sqrt_hs b σ hσ hpσ).1 hsum η hη

lemma traceNorm_approx (ρ σ : H →L[ℂ] H) (hρ : IsTraceClass ρ) (hσ : IsTraceClass σ)
    (hpρ : ρ.IsPositive) (hpσ : σ.IsPositive) (η : ℝ) (hη : 0 < η) :
    ∃ S : H →L[ℂ] H, IsSelfAdjoint S ∧ ‖S‖ ≤ 1 ∧
      hilbertTraceNorm b (ρ - σ) - η ≤
        (∑' i, ⟪b i, S (ρ (b i))⟫_ℂ).re - (∑' i, ⟪b i, S (σ (b i))⟫_ℂ).re := by
  have hD : IsSelfAdjoint (ρ - σ) := hpρ.isSelfAdjoint.sub hpσ.isSelfAdjoint
  have hTN : hilbertTraceNorm b (ρ - σ) =
      (∑' i, ⟪b i, cfc (fun x : ℝ => |x|) (ρ - σ) (b i)⟫_ℂ).re := by
    unfold hilbertTraceNorm hilbertTrace
    rw [abs_eq (ρ - σ) hD]
  by_cases hsum : Summable fun i => ⟪b i, cfc (fun x : ℝ => |x|) (ρ - σ) (b i)⟫_ℂ
  swap
  · refine ⟨0, IsSelfAdjoint.zero _, by simp, ?_⟩
    rw [hTN, tsum_eq_zero_of_not_summable hsum]
    simp only [ContinuousLinearMap.zero_apply, inner_zero_right, tsum_zero, Complex.zero_re]
    linarith
  have ha : Summable fun i => (⟪b i, cfc (fun x : ℝ => |x|) (ρ - σ) (b i)⟫_ℂ).re :=
    (Complex.hasSum_re hsum.hasSum).summable
  have hTN' : hilbertTraceNorm b (ρ - σ) =
      ∑' i, (⟪b i, cfc (fun x : ℝ => |x|) (ρ - σ) (b i)⟫_ℂ).re := by
    rw [hTN, Complex.re_tsum hsum]
  obtain ⟨s, hs⟩ := finset_lower _ ha (η / 2) (by linarith)
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = η / (2 * (s.card + 1)) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; positivity
  have hce : (s.card : ℝ) * ε ≤ η / 2 := by rw [hεdef]; exact card_eps hη
  have hcf : ContinuousOn (fS ε) (spectrum ℝ (ρ - σ)) := (continuous_fS hε).continuousOn
  have hcfx : ContinuousOn (fun x => fS ε x * x) (spectrum ℝ (ρ - σ)) :=
    ((continuous_fS hε).mul continuous_id).continuousOn
  refine ⟨cfc (fS ε) (ρ - σ), cfc_predicate _ _, ?_, ?_⟩
  · refine norm_cfc_le (by norm_num) (fun x _ => ?_)
    rw [Real.norm_eq_abs]; exact fS_abs_le hε x
  have hSD : cfc (fS ε) (ρ - σ) * (ρ - σ) = cfc (fun x => fS ε x * x) (ρ - σ) := by
    rw [cfc_mul (fS ε) (fun x => x) (ρ - σ) hcf continuousOn_id, cfc_id' ℝ (ρ - σ) hD]
  have hgap : cfc (fun x : ℝ => |x|) (ρ - σ) - cfc (fS ε) (ρ - σ) * (ρ - σ) =
      cfc (fun x => |x| - fS ε x * x) (ρ - σ) := by
    rw [hSD, cfc_sub (fun x : ℝ => |x|) (fun x => fS ε x * x) (ρ - σ)
      continuous_abs.continuousOn hcfx]
  have hpos : 0 ≤ cfc (fS ε) (ρ - σ) * (ρ - σ) := by
    rw [hSD]; exact cfc_nonneg (fun x _ => fS_mul_nonneg hε x)
  have hnorm : ‖cfc (fun x : ℝ => |x|) (ρ - σ) - cfc (fS ε) (ρ - σ) * (ρ - σ)‖ ≤ ε := by
    rw [hgap]
    refine norm_cfc_le hε.le (fun x _ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (fS_gap hε x).1]
    exact (fS_gap hε x).2
  obtain ⟨h1s, -⟩ := trace_pair b (cfc (fS ε) (ρ - σ)) ρ hρ hpρ
  obtain ⟨h2s, -⟩ := trace_pair b (cfc (fS ε) (ρ - σ)) σ hσ hpσ
  have h1r := (Complex.hasSum_re h1s.hasSum).summable
  have h2r := (Complex.hasSum_re h2s.hasSum).summable
  have hcterm : ∀ i, (⟪b i, cfc (fS ε) (ρ - σ) (ρ (b i))⟫_ℂ).re -
      (⟪b i, cfc (fS ε) (ρ - σ) (σ (b i))⟫_ℂ).re =
      (⟪b i, (cfc (fS ε) (ρ - σ) * (ρ - σ)) (b i)⟫_ℂ).re := by
    intro i
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply, map_sub, inner_sub_right,
      Complex.sub_re]
  rw [Complex.re_tsum h1s, Complex.re_tsum h2s, ← h1r.tsum_sub h2r]
  simp_rw [hcterm]
  have hc0 : ∀ i, 0 ≤ (⟪b i, (cfc (fS ε) (ρ - σ) * (ρ - σ)) (b i)⟫_ℂ).re :=
    fun i => re_inner_nonneg _ hpos _
  have hac : ∀ i, (⟪b i, cfc (fun x : ℝ => |x|) (ρ - σ) (b i)⟫_ℂ).re - ε ≤
      (⟪b i, (cfc (fS ε) (ρ - σ) * (ρ - σ)) (b i)⟫_ℂ).re := by
    intro i
    have := re_inner_le_norm
      (cfc (fun x : ℝ => |x|) (ρ - σ) - cfc (fS ε) (ρ - σ) * (ρ - σ)) (b i) (b.orthonormal.1 i)
    rw [ContinuousLinearMap.sub_apply, inner_sub_right, Complex.sub_re] at this
    linarith
  have hcs : Summable fun i => (⟪b i, (cfc (fS ε) (ρ - σ) * (ρ - σ)) (b i)⟫_ℂ).re :=
    (summable_congr hcterm).mp (h1r.sub h2r)
  have hlow := tsum_lower _ _ s ε hcs hc0 hac
  rw [hTN']
  linarith

end Fa15Aux

namespace Fa15Aux

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {I : Type*} (b : HilbertBasis I ℂ H)

lemma one_add_pos (S : H →L[ℂ] H) (hS : IsSelfAdjoint S) (hS1 : ‖S‖ ≤ 1) :
    (1 + S).IsPositive := by
  rw [ContinuousLinearMap.isPositive_def']
  refine ⟨(IsSelfAdjoint.one _).add hS, fun x => ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply, inner_add_left,
    RCLike.re_to_complex, Complex.add_re]
  have hx1 : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by simpa using inner_self_eq_norm_sq (𝕜 := ℂ) x
  have a1 : |(⟪S x, x⟫_ℂ).re| ≤ ‖⟪S x, x⟫_ℂ‖ := Complex.abs_re_le_norm _
  have a2 : ‖⟪S x, x⟫_ℂ‖ ≤ ‖S x‖ * ‖x‖ := norm_inner_le_norm _ _
  have a3 : ‖S x‖ ≤ ‖x‖ :=
    (S.le_opNorm x).trans (by nlinarith [norm_nonneg x])
  have a4 := neg_abs_le ((⟪S x, x⟫_ℂ).re)
  nlinarith [norm_nonneg x, norm_nonneg (S x)]

lemma main_core (S K X Z : H →L[ℂ] H) (hS : IsSelfAdjoint S) (hS1 : ‖S‖ ≤ 1) (hK : ‖K‖ ≤ 1)
    (hXsa : IsSelfAdjoint X) (hZsa : IsSelfAdjoint Z) (hX : HS b X) (hZ : HS b Z)
    (hQP : hs2 b Z ≤ hs2 b X) (hG : 0 ≤ (∑' i, ⟪b i, K (Z (X (b i)))⟫_ℂ).re) :
    (pair b X (S.comp X)).re - (pair b Z (S.comp Z)).re ≤
      2 * Real.sqrt (hs2 b X ^ 2 - ((∑' i, ⟪b i, K (Z (X (b i)))⟫_ℂ).re) ^ 2) := by
  have hKadj : ‖ContinuousLinearMap.adjoint K‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]; exact hK
  obtain ⟨W, hWdef⟩ : ∃ W, W = Z.comp (ContinuousLinearMap.adjoint K) := ⟨_, rfl⟩
  obtain ⟨hW, hWZ⟩ := hs_comp_right' b Z _ hKadj hZ
  rw [← hWdef] at hW hWZ
  have hGeq : (∑' i, ⟪b i, K (Z (X (b i)))⟫_ℂ) = pair b W X := by
    unfold pair
    refine tsum_congr (fun i => ?_)
    rw [hWdef]
    exact kz_term K Z X hZsa (b i)
  obtain ⟨G, hGdef⟩ : ∃ G, G = (∑' i, ⟪b i, K (Z (X (b i)))⟫_ℂ).re := ⟨_, rfl⟩
  rw [← hGdef] at hG ⊢
  have hGW : G = (pair b W X).re := by rw [hGdef, hGeq]
  have hGX : (pair b X W).re = G := by
    rw [hGW, pair_re b X W hX hW, pair_re b W X hW hX]
    exact tsum_congr (fun i => re_inner_comm _ _)
  have hGle : G ≤ Real.sqrt (hs2 b W) * Real.sqrt (hs2 b X) := by
    rw [hGW]; exact (Complex.re_le_norm _).trans (pair_cs b W X hW hX)
  have hW0 := hs2_nonneg b W
  have hX0 := hs2_nonneg b X
  have hG2 : G ^ 2 ≤ hs2 b W * hs2 b X := by
    calc G ^ 2 ≤ (Real.sqrt (hs2 b W) * Real.sqrt (hs2 b X)) ^ 2 := pow_le_pow_left₀ hG hGle 2
      _ = hs2 b W * hs2 b X := by rw [mul_pow, Real.sq_sqrt hW0, Real.sq_sqrt hX0]
  -- step 1: polarization
  have hSX : HS b (S.comp X) := (hs_comp_left b S X hX).1
  have hSW : HS b (S.comp W) := (hs_comp_left b S W hW).1
  have hSZ : HS b (S.comp Z) := (hs_comp_left b S Z hZ).1
  have hXpW : HS b (X + W) := hs_add b X W hX hW
  have hXmW : HS b (X - W) := hs_sub b X W hX hW
  have hSXmW : HS b (S.comp (X - W)) := (hs_comp_left b S _ hXmW).1
  have hT1 : (pair b X (S.comp X)).re - (pair b W (S.comp W)).re =
      (pair b (X + W) (S.comp (X - W))).re := by
    rw [pair_re b _ _ hX hSX, pair_re b _ _ hW hSW, pair_re b _ _ hXpW hSXmW,
      ← (pair_re_summable b _ _ hX hSX).tsum_sub (pair_re_summable b _ _ hW hSW)]
    refine tsum_congr (fun i => ?_)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply]
    rw [map_sub, inner_add_left, inner_sub_right, inner_sub_right]
    simp only [Complex.add_re, Complex.sub_re]
    rw [← sa_symm hS (W (b i)) (X (b i)), re_inner_comm (S (W (b i))) (X (b i))]
    ring
  -- step 2: Cauchy-Schwarz
  have hT2 : (pair b (X + W) (S.comp (X - W))).re ≤
      Real.sqrt (hs2 b (X + W)) * Real.sqrt (hs2 b (X - W)) :=
    (Complex.re_le_norm _).trans ((pair_cs b _ _ hXpW hSXmW).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hs_comp_left' b S _ hS1 hXmW).2)
        (Real.sqrt_nonneg _)))
  have hsq1 : hs2 b (X + W) = hs2 b X + hs2 b W + 2 * G := by
    rw [hs2_add b X W hX hW, hGX]
  have hsq2 : hs2 b (X - W) = hs2 b X + hs2 b W - 2 * G := by
    rw [hs2_sub b X W hX hW, hGX]
  rw [hsq1, hsq2] at hT2
  -- step 3: comparison on the sigma side
  have hpos1 := one_add_pos S hS hS1
  have hq : ∀ y : H, ‖cfc Real.sqrt (1 + S) y‖ ^ 2 = ‖y‖ ^ 2 + (⟪y, S y⟫_ℂ).re := by
    intro y
    have h1 : (⟪cfc Real.sqrt (1 + S) y, cfc Real.sqrt (1 + S) y⟫_ℂ).re =
        ‖cfc Real.sqrt (1 + S) y‖ ^ 2 := by
      simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (cfc Real.sqrt (1 + S) y)
    rw [← h1, sa_symm (sqrt_sa (1 + S)), sqrt_sq_apply _ hpos1]
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply, inner_add_right,
      Complex.add_re]
    congr 1
    simpa using inner_self_eq_norm_sq (𝕜 := ℂ) y
  have hsplit : ∀ Y : H →L[ℂ] H, HS b Y →
      hs2 b ((cfc Real.sqrt (1 + S)).comp Y) = hs2 b Y + (pair b Y (S.comp Y)).re := by
    intro Y hY
    have hSY := (hs_comp_left b S Y hY).1
    rw [pair_re b Y _ hY hSY]
    unfold hs2
    rw [← Summable.tsum_add hY (pair_re_summable b Y _ hY hSY)]
    refine tsum_congr (fun i => ?_)
    rw [ContinuousLinearMap.comp_apply, hq, ContinuousLinearMap.comp_apply]
  have hTZ : HS b ((cfc Real.sqrt (1 + S)).comp Z) := (hs_comp_left b _ Z hZ).1
  have hcomp := (hs_comp_right' b ((cfc Real.sqrt (1 + S)).comp Z) _ hKadj hTZ).2
  rw [ContinuousLinearMap.comp_assoc, ← hWdef, hsplit W hW, hsplit Z hZ] at hcomp
  -- step 4: combine
  have hR := real_key (hs2 b X) (hs2 b Z) (hs2 b W) G hW0 hWZ hQP hG hG2
  linarith

end Fa15Aux

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {I : Type*} [Countable I] (b : HilbertBasis I ℂ H)
    (rho sigma : H →L[ℂ] H) (hrho : IsTraceClass rho) (hsigma : IsTraceClass sigma)
    (hposrho : rho.IsPositive) (hpossigma : sigma.IsPositive)
    (htrace : (hilbertTrace b sigma).re ≤ (hilbertTrace b rho).re) :
    hilbertTraceNorm b (rho - sigma) ≤
      2 * Real.sqrt ((hilbertTrace b rho).re ^ 2 - hilbertFidelity b rho sigma ^ 2) := by
  obtain ⟨hX, hXP⟩ := Fa15Aux.sqrt_hs b rho hrho hposrho
  obtain ⟨hZ, hZQ⟩ := Fa15Aux.sqrt_hs b sigma hsigma hpossigma
  have hQP : Fa15Aux.hs2 b (cfc Real.sqrt sigma) ≤ Fa15Aux.hs2 b (cfc Real.sqrt rho) := by
    rw [hXP, hZQ]; exact htrace
  have hbound : ∀ K : H →L[ℂ] H, ‖K‖ ≤ 1 →
      0 ≤ (∑' i, ⟪b i, K (cfc Real.sqrt sigma (cfc Real.sqrt rho (b i)))⟫_ℂ).re →
      hilbertTraceNorm b (rho - sigma) ≤ 2 * Real.sqrt ((hilbertTrace b rho).re ^ 2 -
        ((∑' i, ⟪b i, K (cfc Real.sqrt sigma (cfc Real.sqrt rho (b i)))⟫_ℂ).re) ^ 2) := by
    intro K hK hG
    refine le_of_forall_pos_le_add (fun η hη => ?_)
    obtain ⟨S, hS, hS1, hTS⟩ :=
      Fa15Aux.traceNorm_approx b rho sigma hrho hsigma hposrho hpossigma η hη
    rw [(Fa15Aux.trace_pair b S rho hrho hposrho).2,
      (Fa15Aux.trace_pair b S sigma hsigma hpossigma).2] at hTS
    have := Fa15Aux.main_core b S K _ _ hS hS1 hK (Fa15Aux.sqrt_sa rho) (Fa15Aux.sqrt_sa sigma)
      hX hZ hQP hG
    rw [hXP] at this
    linarith
  obtain ⟨hFnn, -⟩ := Fa15Aux.fid_approx b rho sigma hrho hsigma hposrho hpossigma 1 one_pos
  obtain ⟨TD, hTD⟩ : ∃ TD, TD = hilbertTraceNorm b (rho - sigma) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = (hilbertTrace b rho).re := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = hilbertFidelity b rho sigma := ⟨_, rfl⟩
  rw [← hTD, ← hP, ← hF]
  rw [← hTD, ← hP] at hbound
  rw [← hF] at hFnn
  rcases le_or_gt TD 0 with h | h
  · exact h.trans (by positivity)
  have keyA : ∀ g : ℝ, TD ≤ 2 * Real.sqrt (P ^ 2 - g ^ 2) → TD ^ 2 ≤ 4 * (P ^ 2 - g ^ 2) := by
    intro g hb
    have hs : 0 < Real.sqrt (P ^ 2 - g ^ 2) := by linarith
    have hpos : 0 < P ^ 2 - g ^ 2 := Real.sqrt_pos.mp hs
    have hsq := Real.sq_sqrt hpos.le
    have hmul := mul_le_mul hb hb h.le (by positivity : (0:ℝ) ≤ 2 * Real.sqrt (P ^ 2 - g ^ 2))
    nlinarith
  have h0 := hbound 0 (by simp) (by simp)
  simp only [ContinuousLinearMap.zero_apply, inner_zero_right, tsum_zero, Complex.zero_re] at h0
  have hm : 0 ≤ P ^ 2 - TD ^ 2 / 4 := by
    have := keyA 0 h0
    nlinarith
  have hFle : F ≤ Real.sqrt (P ^ 2 - TD ^ 2 / 4) := by
    refine le_of_forall_pos_le_add (fun η hη => ?_)
    obtain ⟨-, K, hK, hFK, hG⟩ :=
      Fa15Aux.fid_approx b rho sigma hrho hsigma hposrho hpossigma η hη
    rw [← hF] at hFK
    have h2 := keyA _ (hbound K hK hG)
    have h3 : (∑' i, ⟪b i, K (cfc Real.sqrt sigma (cfc Real.sqrt rho (b i)))⟫_ℂ).re ≤
        Real.sqrt (P ^ 2 - TD ^ 2 / 4) := Real.le_sqrt_of_sq_le (by linarith)
    linarith
  have hF2 : F ^ 2 ≤ P ^ 2 - TD ^ 2 / 4 := by
    have := pow_le_pow_left₀ hFnn hFle 2
    rwa [Real.sq_sqrt hm] at this
  have : TD / 2 ≤ Real.sqrt (P ^ 2 - F ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  linarith
