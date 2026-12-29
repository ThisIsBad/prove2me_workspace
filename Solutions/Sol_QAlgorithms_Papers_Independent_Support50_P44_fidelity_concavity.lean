import Definitions.Def_QAlgorithms_Papers_Independent_Support50_P44

noncomputable section

open QAlgorithms.Papers.Independent.Support50.P44

open QAlgorithms.Papers.Independent.Dependency50.P13 (IsTraceClass compression)

open QAlgorithms.Papers.Independent.Dependency50.P21 (marginalAB)

open QAlgorithms.Papers.Independent.Renew46.P37 (classicalKL)

open Filter Topology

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

lemma eps_le_of_forall {a c : ℝ} (h : ∀ δ : ℝ, 0 < δ → a ≤ c + δ) : a ≤ c := by
  by_contra hc
  push_neg at hc
  have := h ((a - c) / 2) (by linarith)
  linarith

lemma mix_cs {p q x1 x2 y1 y2 : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2)
    (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) :
    p * x1 * y1 + q * x2 * y2 ≤
      Real.sqrt (p * x1 ^ 2 + q * x2 ^ 2) * Real.sqrt (p * y1 ^ 2 + q * y2 ^ 2) := by
  have hL : 0 ≤ p * x1 * y1 + q * x2 * y2 := by positivity
  rw [← Real.sqrt_mul (by positivity)]
  calc p * x1 * y1 + q * x2 * y2 = Real.sqrt ((p * x1 * y1 + q * x2 * y2) ^ 2) :=
        (Real.sqrt_sq hL).symm
    _ ≤ _ := Real.sqrt_le_sqrt (by
        nlinarith [mul_nonneg (mul_nonneg hp hq) (sq_nonneg (x1 * y2 - x2 * y1))])

lemma card_inv_le (n : ℕ) {δ : ℝ} (hδ : 0 < δ) : (n : ℝ) * (δ / (n + 1)) ≤ δ := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {I : Type*} (b : HilbertBasis I ℂ H)

lemma re_sum_le_hs (A B : H →L[ℂ] H) (hA : HS b A) (hB : HS b B) (s : Finset I) :
    ∑ i ∈ s, (⟪A (b i), B (b i)⟫_ℂ).re ≤ (hs2 b A + hs2 b B) / 2 := by
  have h1 : ∀ i, (⟪A (b i), B (b i)⟫_ℂ).re ≤ (‖A (b i)‖ ^ 2 + ‖B (b i)‖ ^ 2) / 2 := by
    intro i
    have := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (A (b i)) (B (b i)))
    nlinarith [sq_nonneg (‖A (b i)‖ - ‖B (b i)‖)]
  calc ∑ i ∈ s, (⟪A (b i), B (b i)⟫_ℂ).re
      ≤ ∑ i ∈ s, (‖A (b i)‖ ^ 2 + ‖B (b i)‖ ^ 2) / 2 := Finset.sum_le_sum (fun i _ => h1 i)
    _ = (∑ i ∈ s, ‖A (b i)‖ ^ 2 + ∑ i ∈ s, ‖B (b i)‖ ^ 2) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ ≤ (hs2 b A + hs2 b B) / 2 := by
        have e1 : ∑ i ∈ s, ‖A (b i)‖ ^ 2 ≤ hs2 b A :=
          Summable.sum_le_tsum s (fun i _ => by positivity) hA
        have e2 : ∑ i ∈ s, ‖B (b i)‖ ^ 2 ≤ hs2 b B :=
          Summable.sum_le_tsum s (fun i _ => by positivity) hB
        linarith

/-- The approximate polar factor of `Z * X`. -/
lemma polar_K (X Z T : H →L[ℂ] H) (hXsa : IsSelfAdjoint X) (hZsa : IsSelfAdjoint Z)
    (hT : T = X * (Z * Z) * X) (hT0 : 0 ≤ T) {ε : ℝ} (hε : 0 < ε) :
    ‖cfc (gR ε) T * (X * Z)‖ ≤ 1 ∧
    cfc (gR ε) T * (X * Z) * (Z * X) = cfc (fun t => gR ε t * t) T ∧
    ‖cfc Real.sqrt T - cfc (fun t => gR ε t * t) T‖ ≤ ε ∧
    Z * X = star (cfc (gR ε) T * (X * Z)) * cfc Real.sqrt T +
      ε • star (cfc (gR ε) T * (X * Z)) := by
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
  have hgap : ‖cfc Real.sqrt T - cfc (fun t => gR ε t * t) T‖ ≤ ε := by
    rw [← cfc_sub Real.sqrt (fun t => gR ε t * t) T Real.continuous_sqrt.continuousOn hcgt]
    refine norm_cfc_le hε.le (fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (gR_gap hε (hspec t ht)).1]
    exact (gR_gap hε (hspec t ht)).2
  have hstar : star (cfc (gR ε) T * (X * Z)) = Z * X * cfc (gR ε) T := by
    rw [star_mul, star_mul, hXsa.star_eq, hZsa.star_eq, hRsa.star_eq]
  have hone : cfc (gR ε) T * cfc Real.sqrt T + ε • cfc (gR ε) T = 1 := by
    rw [← cfc_mul (gR ε) Real.sqrt T hcg Real.continuous_sqrt.continuousOn,
      ← cfc_smul ε (gR ε) T hcg,
      ← cfc_add (a := T) (fun t => gR ε t * Real.sqrt t) (fun t => ε • gR ε t)
        (hcg.mul Real.continuous_sqrt.continuousOn) (hcg.const_smul ε)]
    rw [← cfc_const_one ℝ T]
    refine cfc_congr (fun t ht => ?_)
    have hp : 0 < Real.sqrt t + ε := by positivity
    simp only [gR, smul_eq_mul]
    field_simp
  refine ⟨hKn, hKC, hgap, ?_⟩
  rw [hstar]
  calc Z * X = Z * X * 1 := (mul_one _).symm
    _ = _ := by rw [← hone]; simp only [mul_add, mul_smul_comm, mul_assoc]

lemma sq_norm_sqrt (P : H →L[ℂ] H) (hP : P.IsPositive) (x : H) :
    ‖cfc Real.sqrt P x‖ ^ 2 = (⟪x, P x⟫_ℂ).re := by
  have h1 : (⟪cfc Real.sqrt P x, cfc Real.sqrt P x⟫_ℂ).re = ‖cfc Real.sqrt P x‖ ^ 2 := by
    simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (cfc Real.sqrt P x)
  rw [← h1, sa_symm (sqrt_sa P), sqrt_sq_apply P hP]

lemma inner_sqrt_cast (P : H →L[ℂ] H) (hP : P.IsPositive) (x : H) :
    ⟪x, P x⟫_ℂ = ((‖cfc Real.sqrt P x‖ ^ 2 : ℝ) : ℂ) := by
  rw [← sqrt_sq_apply P hP x, ← sa_symm (sqrt_sa P), inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- The square root of `T = X Z Z X` is trace class (its square root is Hilbert–Schmidt). -/
lemma sqrtT_hs (X Z T : H →L[ℂ] H) (hXsa : IsSelfAdjoint X) (hZsa : IsSelfAdjoint Z)
    (hT : T = X * (Z * Z) * X) (hT0 : 0 ≤ T) (hX : HS b X) (hZ : HS b Z) :
    HS b (cfc Real.sqrt (cfc Real.sqrt T)) ∧
    Summable (fun i => ⟪b i, cfc Real.sqrt T (b i)⟫_ℂ) ∧
    hs2 b (cfc Real.sqrt (cfc Real.sqrt T)) = (∑' i, ⟪b i, cfc Real.sqrt T (b i)⟫_ℂ).re := by
  set Q := cfc Real.sqrt T with hQdef
  have hQ0 : 0 ≤ Q := cfc_nonneg (fun x _ => Real.sqrt_nonneg x)
  have hQpos : Q.IsPositive := (ContinuousLinearMap.nonneg_iff_isPositive Q).mp hQ0
  set R := cfc Real.sqrt Q with hRdef
  have e : ∀ i, ‖R (b i)‖ ^ 2 = (⟪b i, Q (b i)⟫_ℂ).re := fun i => sq_norm_sqrt Q hQpos (b i)
  have hR : HS b R := by
    refine summable_of_sum_le (c := (hs2 b Z + hs2 b X) / 2 + 1)
      (fun i => by positivity) (fun s => ?_)
    obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = 1 / (s.card + 1) := ⟨_, rfl⟩
    have hε : 0 < ε := by rw [hεdef]; positivity
    obtain ⟨hKn, hKC, hgap, -⟩ := polar_K X Z T hXsa hZsa hT hT0 hε
    set K := cfc (gR ε) T * (X * Z) with hKdef
    have hKadj : ‖ContinuousLinearMap.adjoint K‖ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map]; exact hKn
    have hW := hs_comp_right' b Z (ContinuousLinearMap.adjoint K) hKadj hZ
    have hterm : ∀ i, (⟪b i, Q (b i)⟫_ℂ).re ≤
        (⟪(Z.comp (ContinuousLinearMap.adjoint K)) (b i), X (b i)⟫_ℂ).re + ε := by
      intro i
      have h1 := re_inner_le_norm (Q - cfc (fun t => gR ε t * t) T) (b i) (b.orthonormal.1 i)
      rw [ContinuousLinearMap.sub_apply, inner_sub_right, Complex.sub_re] at h1
      have h2 : ⟪b i, cfc (fun t => gR ε t * t) T (b i)⟫_ℂ = ⟪b i, K (Z (X (b i)))⟫_ℂ := by
        rw [← hKC]; rfl
      rw [h2, kz_term K Z X hZsa] at h1
      linarith
    have hce : (s.card : ℝ) * ε ≤ 1 := by
      rw [hεdef]; simpa using card_inv_le s.card (δ := 1) one_pos
    calc ∑ i ∈ s, ‖R (b i)‖ ^ 2 = ∑ i ∈ s, (⟪b i, Q (b i)⟫_ℂ).re := by simp_rw [e]
      _ ≤ ∑ i ∈ s, ((⟪(Z.comp (ContinuousLinearMap.adjoint K)) (b i), X (b i)⟫_ℂ).re + ε) :=
          Finset.sum_le_sum (fun i _ => hterm i)
      _ = ∑ i ∈ s, (⟪(Z.comp (ContinuousLinearMap.adjoint K)) (b i), X (b i)⟫_ℂ).re +
            s.card * ε := by rw [Finset.sum_add_distrib]; simp
      _ ≤ (hs2 b (Z.comp (ContinuousLinearMap.adjoint K)) + hs2 b X) / 2 + 1 := by
          have := re_sum_le_hs b _ _ hW.1 hX s
          linarith
      _ ≤ (hs2 b Z + hs2 b X) / 2 + 1 := by linarith [hW.2]
  have hre : Summable fun i => (⟪b i, Q (b i)⟫_ℂ).re := by
    unfold HS at hR; simp_rw [e] at hR; exact hR
  have hsum : Summable fun i => ⟪b i, Q (b i)⟫_ℂ := by
    have : Summable fun i => ((‖R (b i)‖ ^ 2 : ℝ) : ℂ) := Complex.summable_ofReal.mpr hR
    exact (summable_congr (fun i => inner_sqrt_cast Q hQpos (b i))).mpr this
  refine ⟨hR, hsum, ?_⟩
  unfold hs2
  simp_rw [e]
  rw [Complex.re_tsum hsum]

/-- Hölder-type upper bound: `Re Tr (L Z X) ≤ Tr |Z X|` for a contraction `L`. -/
lemma holder_bound (X Z T : H →L[ℂ] H) (hXsa : IsSelfAdjoint X) (hZsa : IsSelfAdjoint Z)
    (hT : T = X * (Z * Z) * X) (hT0 : 0 ≤ T) (hX : HS b X) (hZ : HS b Z)
    (L : H →L[ℂ] H) (hL : ‖L‖ ≤ 1) :
    (∑' i, ⟪b i, L (Z (X (b i)))⟫_ℂ).re ≤ (∑' i, ⟪b i, cfc Real.sqrt T (b i)⟫_ℂ).re := by
  obtain ⟨hR, -, hR2⟩ := sqrtT_hs b X Z T hXsa hZsa hT hT0 hX hZ
  rw [← hR2]
  set Q := cfc Real.sqrt T with hQdef
  have hQ0 : 0 ≤ Q := cfc_nonneg (fun x _ => Real.sqrt_nonneg x)
  have hQpos : Q.IsPositive := (ContinuousLinearMap.nonneg_iff_isPositive Q).mp hQ0
  set R := cfc Real.sqrt Q with hRdef
  have hLadj : ‖ContinuousLinearMap.adjoint L‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]; exact hL
  have hWL := hs_comp_right' b Z (ContinuousLinearMap.adjoint L) hLadj hZ
  have hsL : Summable fun i => ⟪b i, L (Z (X (b i)))⟫_ℂ :=
    (summable_congr (fun i => kz_term L Z X hZsa (b i))).mpr (pair_summable b _ _ hWL.1 hX)
  rw [Complex.re_tsum hsL]
  refine (Complex.hasSum_re hsL.hasSum).summable.tsum_le_of_sum_le (fun s => ?_)
  refine eps_le_of_forall (fun δ hδ => ?_)
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = δ / (s.card + 1) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; positivity
  have hce : (s.card : ℝ) * ε ≤ δ := by rw [hεdef]; exact card_inv_le s.card hδ
  obtain ⟨hKn, -, -, hdec⟩ := polar_K X Z T hXsa hZsa hT hT0 hε
  set V := star (cfc (gR ε) T * (X * Z)) with hVdef
  have hVn : ‖V‖ ≤ 1 := by rw [hVdef, norm_star]; exact hKn
  have hLV : ‖L * V‖ ≤ 1 := (norm_mul_le _ _).trans (by nlinarith [norm_nonneg L, norm_nonneg V])
  have hLeV : ‖L * (ε • V)‖ ≤ ε := by
    calc ‖L * (ε • V)‖ ≤ ‖L‖ * ‖ε • V‖ := norm_mul_le _ _
      _ = ‖L‖ * (ε * ‖V‖) := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      _ ≤ 1 * (ε * 1) := by gcongr
      _ = ε := by ring
  have hQR : Q = R * R := (sqrt_mul_sqrt Q hQpos).symm
  set W := L * V * R with hWdef
  have hWhs := hs_comp_left' b (L * V) R hLV hR
  have hWadj := hs_adj b W hWhs.1
  have hterm : ∀ i, (⟪b i, L (Z (X (b i)))⟫_ℂ).re ≤
      (⟪(ContinuousLinearMap.adjoint W) (b i), R (b i)⟫_ℂ).re + ε := by
    intro i
    have h1 : ⟪b i, L (Z (X (b i)))⟫_ℂ =
        ⟪b i, (L * V * Q) (b i)⟫_ℂ + ⟪b i, (L * (ε • V)) (b i)⟫_ℂ := by
      have : L * (Z * X) = L * V * Q + L * (ε • V) := by
        conv_lhs => rw [hdec]
        rw [mul_add, mul_assoc]
      rw [← inner_add_right, ← ContinuousLinearMap.add_apply, ← this]
      rfl
    have h2 : ⟪b i, (L * V * Q) (b i)⟫_ℂ = ⟪(ContinuousLinearMap.adjoint W) (b i), R (b i)⟫_ℂ := by
      rw [ContinuousLinearMap.adjoint_inner_left, hWdef, hQR]
      rfl
    have h3 := re_inner_le_norm (L * (ε • V)) (b i) (b.orthonormal.1 i)
    rw [h1, Complex.add_re, h2]
    linarith
  calc ∑ i ∈ s, (⟪b i, L (Z (X (b i)))⟫_ℂ).re
      ≤ ∑ i ∈ s, ((⟪(ContinuousLinearMap.adjoint W) (b i), R (b i)⟫_ℂ).re + ε) :=
        Finset.sum_le_sum (fun i _ => hterm i)
    _ = ∑ i ∈ s, (⟪(ContinuousLinearMap.adjoint W) (b i), R (b i)⟫_ℂ).re + s.card * ε := by
        rw [Finset.sum_add_distrib]; simp
    _ ≤ (hs2 b (ContinuousLinearMap.adjoint W) + hs2 b R) / 2 + δ := by
        have := re_sum_le_hs b _ _ hWadj.1 hR s
        linarith
    _ ≤ hs2 b R + δ := by
        have : hs2 b W ≤ hs2 b R := hWhs.2
        rw [hWadj.2]; linarith

/-- Cyclicity `Tr (A L B) = Tr (L B A)` for self-adjoint Hilbert–Schmidt `A`, `B`. -/
lemma trace_swap (A B L : H →L[ℂ] H) (hA : HS b A) (hB : HS b B) (hAsa : IsSelfAdjoint A)
    (hBsa : IsSelfAdjoint B) :
    ∑' i, ⟪b i, A (L (B (b i)))⟫_ℂ = ∑' i, ⟪b i, L (B (A (b i)))⟫_ℂ := by
  have hLB := (hs_comp_left b L B hB).1
  have e1 : ∀ i, ⟪b i, A (L (B (b i)))⟫_ℂ = ⟪A (b i), (L.comp B) (b i)⟫_ℂ := by
    intro i; rw [sa_symm hAsa]; rfl
  rw [tsum_congr e1, hs_swap b A (L.comp B) hA hLB, hAsa.adjoint_eq]
  refine tsum_congr (fun j => ?_)
  rw [ContinuousLinearMap.adjoint_inner_left]
  rfl

lemma trace_ALB_summable (A B L : H →L[ℂ] H) (hA : HS b A) (hB : HS b B)
    (hAsa : IsSelfAdjoint A) :
    Summable fun i => ⟪b i, A (L (B (b i)))⟫_ℂ := by
  have hLB := (hs_comp_left b L B hB).1
  have e1 : ∀ i, ⟪b i, A (L (B (b i)))⟫_ℂ = ⟪A (b i), (L.comp B) (b i)⟫_ℂ := by
    intro i; rw [sa_symm hAsa]; rfl
  exact (summable_congr e1).mpr (pair_summable b _ _ hA hLB)

/-- Regularised square-root factors. -/
lemma reg_facts (ρ : H →L[ℂ] H) (hpρ : ρ.IsPositive) {ε : ℝ} (hε : 0 < ε) :
    IsSelfAdjoint (cfc (gR ε) ρ) ∧
    IsSelfAdjoint (cfc Real.sqrt ρ * cfc (gR ε) ρ) ∧
    cfc (gR ε) ρ * cfc Real.sqrt ρ = cfc Real.sqrt ρ * cfc (gR ε) ρ ∧
    ‖cfc Real.sqrt ρ * cfc (gR ε) ρ‖ ≤ 1 ∧
    ‖cfc Real.sqrt ρ - cfc Real.sqrt ρ * (cfc Real.sqrt ρ * cfc (gR ε) ρ)‖ ≤ ε := by
  have h0 : 0 ≤ ρ := (ContinuousLinearMap.nonneg_iff_isPositive ρ).mpr hpρ
  have hsa : IsSelfAdjoint ρ := hpρ.isSelfAdjoint
  have hspec : ∀ t ∈ spectrum ℝ ρ, 0 ≤ t := fun t ht => spectrum_nonneg_of_nonneg h0 ht
  have hcg : ContinuousOn (gR ε) (spectrum ℝ ρ) := (continuous_gR hε).continuousOn
  have hcs : ContinuousOn Real.sqrt (spectrum ℝ ρ) := Real.continuous_sqrt.continuousOn
  have ha : cfc Real.sqrt ρ * cfc (gR ε) ρ = cfc (fun t => Real.sqrt t * gR ε t) ρ :=
    (cfc_mul Real.sqrt (gR ε) ρ hcs hcg).symm
  refine ⟨cfc_predicate _ _, by rw [ha]; exact cfc_predicate _ _,
    (cfc_commute_cfc (gR ε) Real.sqrt ρ).eq, ?_, ?_⟩
  · rw [ha]
    refine norm_cfc_le zero_le_one (fun t ht => ?_)
    have ht0 := hspec t ht
    have hp : 0 < Real.sqrt t + ε := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold gR; positivity)]
    unfold gR
    rw [← div_eq_mul_inv, div_le_one hp]
    linarith
  · have e2 : cfc Real.sqrt ρ * (cfc Real.sqrt ρ * cfc (gR ε) ρ) =
        cfc (fun t => gR ε t * t) ρ := by
      rw [← mul_assoc, sqrt_mul_sqrt ρ hpρ, cfc_mul (gR ε) (fun t => t) ρ hcg continuousOn_id,
        cfc_id' ℝ ρ hsa]
      have hc := (cfc_commute_cfc (fun t : ℝ => t) (gR ε) ρ).eq
      rw [cfc_id' ℝ ρ hsa] at hc
      exact hc
    rw [e2, ← cfc_sub Real.sqrt (fun t => gR ε t * t) ρ hcs (hcg.mul continuousOn_id)]
    refine norm_cfc_le hε.le (fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (gR_gap hε (hspec t ht)).1]
    exact (gR_gap hε (hspec t ht)).2

lemma reg_apply_le (ρ : H →L[ℂ] H) (hpρ : ρ.IsPositive) {ε : ℝ} (hε : 0 < ε) (x : H) :
    ‖cfc Real.sqrt ρ ((cfc Real.sqrt ρ * cfc (gR ε) ρ) x)‖ ≤ ‖cfc Real.sqrt ρ x‖ := by
  obtain ⟨-, -, hcomm, han, -⟩ := reg_facts ρ hpρ hε
  have e : cfc Real.sqrt ρ ((cfc Real.sqrt ρ * cfc (gR ε) ρ) x) =
      (cfc Real.sqrt ρ * cfc (gR ε) ρ) (cfc Real.sqrt ρ x) := by
    show cfc Real.sqrt ρ (cfc Real.sqrt ρ (cfc (gR ε) ρ x)) =
      cfc Real.sqrt ρ (cfc (gR ε) ρ (cfc Real.sqrt ρ x))
    rw [← ContinuousLinearMap.mul_apply (cfc (gR ε) ρ) (cfc Real.sqrt ρ), hcomm]
    rfl
  rw [e]
  have h := (cfc Real.sqrt ρ * cfc (gR ε) ρ).le_opNorm (cfc Real.sqrt ρ x)
  nlinarith [norm_nonneg (cfc Real.sqrt ρ x)]

lemma reg_gap_apply (ρ : H →L[ℂ] H) (hpρ : ρ.IsPositive) {ε : ℝ} (hε : 0 < ε) (x : H)
    (hx : ‖x‖ = 1) :
    ‖cfc Real.sqrt ρ (x - (cfc Real.sqrt ρ * cfc (gR ε) ρ) x)‖ ≤ ε := by
  obtain ⟨-, -, -, -, hgap⟩ := reg_facts ρ hpρ hε
  have h := (cfc Real.sqrt ρ - cfc Real.sqrt ρ * (cfc Real.sqrt ρ * cfc (gR ε) ρ)).le_opNorm x
  rw [hx, mul_one] at h
  have e : cfc Real.sqrt ρ (x - (cfc Real.sqrt ρ * cfc (gR ε) ρ) x) =
      (cfc Real.sqrt ρ - cfc Real.sqrt ρ * (cfc Real.sqrt ρ * cfc (gR ε) ρ)) x := by
    rw [map_sub, ContinuousLinearMap.sub_apply]
    rfl
  rw [e]; exact h.trans hgap

lemma norm_le_of_inner (L : H →L[ℂ] H) (h : ∀ v, ‖L v‖ ^ 2 ≤ ‖L v‖ * ‖v‖) : ‖L‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound L zero_le_one (fun v => ?_)
  have := h v
  nlinarith [norm_nonneg (L v), norm_nonneg v]

lemma reg_contraction (ρ σ Y : H →L[ℂ] H) (hpρ : ρ.IsPositive) (hpσ : σ.IsPositive)
    (hfeas : ∀ u v, ‖⟪u, Y v⟫_ℂ‖ ≤ ‖cfc Real.sqrt ρ u‖ * ‖cfc Real.sqrt σ v‖)
    {ε : ℝ} (hε : 0 < ε) :
    ‖cfc (gR ε) ρ * Y * cfc (gR ε) σ‖ ≤ 1 := by
  obtain ⟨hcsa, -, -, han, -⟩ := reg_facts ρ hpρ hε
  obtain ⟨-, -, -, han', -⟩ := reg_facts σ hpσ hε
  refine norm_le_of_inner _ (fun v => ?_)
  set L := cfc (gR ε) ρ * Y * cfc (gR ε) σ with hLdef
  have h1 : ‖L v‖ ^ 2 = ‖⟪cfc (gR ε) ρ (L v), Y (cfc (gR ε) σ v)⟫_ℂ‖ := by
    rw [sa_symm hcsa]
    have e : (cfc (gR ε) ρ) (Y ((cfc (gR ε) σ) v)) = L v := rfl
    rw [e, inner_self_eq_norm_sq_to_K]
    simp
  have h2 : ‖cfc Real.sqrt ρ (cfc (gR ε) ρ (L v))‖ ≤ ‖L v‖ := by
    have := (cfc Real.sqrt ρ * cfc (gR ε) ρ).le_opNorm (L v)
    have : ‖(cfc Real.sqrt ρ * cfc (gR ε) ρ) (L v)‖ ≤ ‖L v‖ := by nlinarith [norm_nonneg (L v)]
    exact this
  have h3 : ‖cfc Real.sqrt σ (cfc (gR ε) σ v)‖ ≤ ‖v‖ := by
    have := (cfc Real.sqrt σ * cfc (gR ε) σ).le_opNorm v
    have : ‖(cfc Real.sqrt σ * cfc (gR ε) σ) v‖ ≤ ‖v‖ := by nlinarith [norm_nonneg v]
    exact this
  rw [h1]
  calc ‖⟪cfc (gR ε) ρ (L v), Y (cfc (gR ε) σ v)⟫_ℂ‖
      ≤ ‖cfc Real.sqrt ρ (cfc (gR ε) ρ (L v))‖ * ‖cfc Real.sqrt σ (cfc (gR ε) σ v)‖ := hfeas _ _
    _ ≤ ‖L v‖ * ‖v‖ := by gcongr

/-- A sesquilinearly dominated operator has real trace at most the fidelity. -/
lemma feasible_bound (ρ σ Y : H →L[ℂ] H) (hpρ : ρ.IsPositive) (hpσ : σ.IsPositive)
    (hA : HS b (cfc Real.sqrt ρ)) (hB : HS b (cfc Real.sqrt σ))
    (hfeas : ∀ u v, ‖⟪u, Y v⟫_ℂ‖ ≤ ‖cfc Real.sqrt ρ u‖ * ‖cfc Real.sqrt σ v‖)
    (hY : Summable fun i => ⟪b i, Y (b i)⟫_ℂ) :
    (∑' i, ⟪b i, Y (b i)⟫_ℂ).re ≤ hilbertFidelity b ρ σ := by
  have hAsa : IsSelfAdjoint (cfc Real.sqrt ρ) := sqrt_sa ρ
  have hBsa : IsSelfAdjoint (cfc Real.sqrt σ) := sqrt_sa σ
  have hTpos : ((cfc Real.sqrt ρ).comp (σ.comp (cfc Real.sqrt ρ))).IsPositive := by
    have := hpσ.conj_adjoint (cfc Real.sqrt ρ)
    rwa [sqrt_adj] at this
  have hT0 : 0 ≤ (cfc Real.sqrt ρ).comp (σ.comp (cfc Real.sqrt ρ)) :=
    (ContinuousLinearMap.nonneg_iff_isPositive _).mpr hTpos
  have hT : (cfc Real.sqrt ρ).comp (σ.comp (cfc Real.sqrt ρ)) =
      cfc Real.sqrt ρ * (cfc Real.sqrt σ * cfc Real.sqrt σ) * cfc Real.sqrt ρ := by
    rw [sqrt_mul_sqrt σ hpσ, mul_assoc]
    rfl
  have hF : hilbertFidelity b ρ σ = (∑' i, ⟪b i, cfc Real.sqrt
      ((cfc Real.sqrt ρ).comp (σ.comp (cfc Real.sqrt ρ))) (b i)⟫_ℂ).re := rfl
  rw [hF]
  have hεpos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have key : ∀ n : ℕ, ∑' i, (⟪b i, (cfc Real.sqrt ρ * cfc (gR (1 / ((n : ℝ) + 1))) ρ * Y *
      (cfc Real.sqrt σ * cfc (gR (1 / ((n : ℝ) + 1))) σ)) (b i)⟫_ℂ).re ≤
      (∑' i, ⟪b i, cfc Real.sqrt
        ((cfc Real.sqrt ρ).comp (σ.comp (cfc Real.sqrt ρ))) (b i)⟫_ℂ).re := by
    intro n
    obtain ⟨-, -, -, -, -⟩ := reg_facts ρ hpρ (hεpos n)
    obtain ⟨-, -, hcomm', -, -⟩ := reg_facts σ hpσ (hεpos n)
    have hLn := reg_contraction ρ σ Y hpρ hpσ hfeas (hεpos n)
    set L := cfc (gR (1 / ((n : ℝ) + 1))) ρ * Y * cfc (gR (1 / ((n : ℝ) + 1))) σ with hLdef
    have hALB : cfc Real.sqrt ρ * L * cfc Real.sqrt σ =
        cfc Real.sqrt ρ * cfc (gR (1 / ((n : ℝ) + 1))) ρ * Y *
          (cfc Real.sqrt σ * cfc (gR (1 / ((n : ℝ) + 1))) σ) := by
      rw [hLdef, ← hcomm']
      simp only [mul_assoc]
    have hfe : ∀ i, (⟪b i, (cfc Real.sqrt ρ * cfc (gR (1 / ((n : ℝ) + 1))) ρ * Y *
        (cfc Real.sqrt σ * cfc (gR (1 / ((n : ℝ) + 1))) σ)) (b i)⟫_ℂ).re =
        (⟪b i, cfc Real.sqrt ρ (L (cfc Real.sqrt σ (b i)))⟫_ℂ).re := by
      intro i
      rw [← hALB]
      rfl
    have hsum := trace_ALB_summable b (cfc Real.sqrt ρ) (cfc Real.sqrt σ) L hA hB hAsa
    rw [tsum_congr hfe, ← Complex.re_tsum hsum,
      trace_swap b (cfc Real.sqrt ρ) (cfc Real.sqrt σ) L hA hB hAsa hBsa]
    exact holder_bound b _ _ _ hAsa hBsa hT hT0 hA hB L hLn
  have hlim : Tendsto (fun n : ℕ => ∑' i, (⟪b i, (cfc Real.sqrt ρ *
      cfc (gR (1 / ((n : ℝ) + 1))) ρ * Y *
      (cfc Real.sqrt σ * cfc (gR (1 / ((n : ℝ) + 1))) σ)) (b i)⟫_ℂ).re) atTop
      (𝓝 (∑' i, (⟪b i, Y (b i)⟫_ℂ).re)) := by
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun i => ‖cfc Real.sqrt ρ (b i)‖ * ‖cfc Real.sqrt σ (b i)‖) ?_ ?_ ?_
    · refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
        ((hA.add hB).div_const 2)
      nlinarith [sq_nonneg (‖cfc Real.sqrt ρ (b i)‖ - ‖cfc Real.sqrt σ (b i)‖)]
    · intro i
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hε0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hlim0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) *
          (‖cfc Real.sqrt σ (b i)‖ + ‖cfc Real.sqrt ρ (b i)‖)) atTop (𝓝 0) := by
        simpa using hε0.mul_const (‖cfc Real.sqrt σ (b i)‖ + ‖cfc Real.sqrt ρ (b i)‖)
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim0
      obtain ⟨-, hasa, -, -, -⟩ := reg_facts ρ hpρ (hεpos n)
      have hb1 : ‖b i‖ = 1 := b.orthonormal.1 i
      set ε := 1 / ((n : ℝ) + 1) with hεdef
      set a := cfc Real.sqrt ρ * cfc (gR ε) ρ with hadef
      set a' := cfc Real.sqrt σ * cfc (gR ε) σ with ha'def
      have e1 : (⟪b i, (a * Y * a') (b i)⟫_ℂ).re - (⟪b i, Y (b i)⟫_ℂ).re =
          -((⟪b i - a (b i), Y (b i)⟫_ℂ).re + (⟪a (b i), Y (b i - a' (b i))⟫_ℂ).re) := by
        have : ⟪b i, (a * Y * a') (b i)⟫_ℂ = ⟪a (b i), Y (a' (b i))⟫_ℂ := by
          rw [sa_symm hasa]; rfl
        rw [this]
        simp only [inner_sub_left, inner_sub_right, map_sub, Complex.sub_re]
        ring
      rw [e1, norm_neg]
      have t1 : ‖⟪b i - a (b i), Y (b i)⟫_ℂ‖ ≤ ε * ‖cfc Real.sqrt σ (b i)‖ := by
        refine (hfeas _ _).trans ?_
        gcongr
        exact reg_gap_apply ρ hpρ (hεpos n) (b i) hb1
      have t2 : ‖⟪a (b i), Y (b i - a' (b i))⟫_ℂ‖ ≤ ‖cfc Real.sqrt ρ (b i)‖ * ε := by
        refine (hfeas _ _).trans ?_
        gcongr
        · exact reg_apply_le ρ hpρ (hεpos n) (b i)
        · exact reg_gap_apply σ hpσ (hεpos n) (b i) hb1
      calc ‖(⟪b i - a (b i), Y (b i)⟫_ℂ).re + (⟪a (b i), Y (b i - a' (b i))⟫_ℂ).re‖
          ≤ ‖⟪b i - a (b i), Y (b i)⟫_ℂ‖ + ‖⟪a (b i), Y (b i - a' (b i))⟫_ℂ‖ := by
            refine (norm_add_le _ _).trans ?_
            gcongr <;> exact (by rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm _)
        _ ≤ ε * ‖cfc Real.sqrt σ (b i)‖ + ‖cfc Real.sqrt ρ (b i)‖ * ε := add_le_add t1 t2
        _ = ε * (‖cfc Real.sqrt σ (b i)‖ + ‖cfc Real.sqrt ρ (b i)‖) := by ring
    · refine Eventually.of_forall (fun n i => ?_)
      obtain ⟨-, hasa, -, -, -⟩ := reg_facts ρ hpρ (hεpos n)
      have e1 : ⟪b i, (cfc Real.sqrt ρ * cfc (gR (1 / ((n : ℝ) + 1))) ρ * Y *
          (cfc Real.sqrt σ * cfc (gR (1 / ((n : ℝ) + 1))) σ)) (b i)⟫_ℂ =
          ⟪(cfc Real.sqrt ρ * cfc (gR (1 / ((n : ℝ) + 1))) ρ) (b i),
            Y ((cfc Real.sqrt σ * cfc (gR (1 / ((n : ℝ) + 1))) σ) (b i))⟫_ℂ := by
        rw [sa_symm hasa]; rfl
      rw [e1, Real.norm_eq_abs]
      refine (Complex.abs_re_le_norm _).trans ((hfeas _ _).trans ?_)
      gcongr
      · exact reg_apply_le ρ hpρ (hεpos n) (b i)
      · exact reg_apply_le σ hpσ (hεpos n) (b i)
  rw [Complex.re_tsum hY]
  exact le_of_tendsto' hlim key

end Fa15Aux

namespace Fa15Aux

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {I : Type*} (b : HilbertBasis I ℂ H)

lemma cR_nonneg {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) := Complex.zero_le_real.mpr hr

lemma mix_pos (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ρ ρ2 : H →L[ℂ] H) (h1 : ρ.IsPositive)
    (h2 : ρ2.IsPositive) : (hilbertMix p ρ ρ2).IsPositive :=
  (h1.smul_of_nonneg (cR_nonneg hp0)).add (h2.smul_of_nonneg (cR_nonneg (by linarith)))

lemma mix_inner_re (p : ℝ) (ρ ρ2 : H →L[ℂ] H) (x : H) :
    (⟪x, hilbertMix p ρ ρ2 x⟫_ℂ).re = p * (⟪x, ρ x⟫_ℂ).re + (1 - p) * (⟪x, ρ2 x⟫_ℂ).re := by
  unfold hilbertMix
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply, inner_add_right, inner_smul_right, inner_smul_right,
    Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]

lemma mix_sqrt_norm (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ρ ρ2 : H →L[ℂ] H)
    (h1 : ρ.IsPositive) (h2 : ρ2.IsPositive) (x : H) :
    ‖cfc Real.sqrt (hilbertMix p ρ ρ2) x‖ ^ 2 =
      p * ‖cfc Real.sqrt ρ x‖ ^ 2 + (1 - p) * ‖cfc Real.sqrt ρ2 x‖ ^ 2 := by
  rw [sq_norm_sqrt _ (mix_pos p hp0 hp1 ρ ρ2 h1 h2), sq_norm_sqrt _ h1, sq_norm_sqrt _ h2,
    mix_inner_re]

lemma mix_hs (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ρ ρ2 : H →L[ℂ] H)
    (h1 : ρ.IsPositive) (h2 : ρ2.IsPositive) (hA1 : HS b (cfc Real.sqrt ρ))
    (hA2 : HS b (cfc Real.sqrt ρ2)) : HS b (cfc Real.sqrt (hilbertMix p ρ ρ2)) := by
  unfold HS
  simp_rw [mix_sqrt_norm p hp0 hp1 ρ ρ2 h1 h2]
  exact (hA1.mul_left p).add (hA2.mul_left (1 - p))

lemma alb_bound (A B K : H →L[ℂ] H) (hAsa : IsSelfAdjoint A) (hK : ‖K‖ ≤ 1) (u v : H) :
    ‖⟪u, A (K (B v))⟫_ℂ‖ ≤ ‖A u‖ * ‖B v‖ := by
  rw [← sa_symm hAsa]
  refine (norm_inner_le_norm _ _).trans ?_
  gcongr
  calc ‖K (B v)‖ ≤ ‖K‖ * ‖B v‖ := K.le_opNorm _
    _ ≤ ‖B v‖ := by nlinarith [norm_nonneg (B v)]

/-- Joint concavity of the root fidelity. -/
lemma fid_concave (ρ ρ2 σ σ2 : H →L[ℂ] H) (hρ : IsTraceClass ρ) (hρ2 : IsTraceClass ρ2)
    (hσ : IsTraceClass σ) (hσ2 : IsTraceClass σ2) (hpρ : ρ.IsPositive) (hpρ2 : ρ2.IsPositive)
    (hpσ : σ.IsPositive) (hpσ2 : σ2.IsPositive) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * hilbertFidelity b ρ σ + (1 - p) * hilbertFidelity b ρ2 σ2 ≤
      hilbertFidelity b (hilbertMix p ρ ρ2) (hilbertMix p σ σ2) := by
  have hq0 : 0 ≤ 1 - p := by linarith
  have hA1 := (sqrt_hs b ρ hρ hpρ).1
  have hA2 := (sqrt_hs b ρ2 hρ2 hpρ2).1
  have hB1 := (sqrt_hs b σ hσ hpσ).1
  have hB2 := (sqrt_hs b σ2 hσ2 hpσ2).1
  refine eps_le_of_forall (fun η hη => ?_)
  obtain ⟨-, K1, hK1, hK1F, -⟩ := fid_approx b ρ σ hρ hσ hpρ hpσ η hη
  obtain ⟨-, K2, hK2, hK2F, -⟩ := fid_approx b ρ2 σ2 hρ2 hσ2 hpρ2 hpσ2 η hη
  set A1 := cfc Real.sqrt ρ with hA1def
  set A2 := cfc Real.sqrt ρ2 with hA2def
  set B1 := cfc Real.sqrt σ with hB1def
  set B2 := cfc Real.sqrt σ2 with hB2def
  have hA1sa : IsSelfAdjoint A1 := sqrt_sa ρ
  have hA2sa : IsSelfAdjoint A2 := sqrt_sa ρ2
  have hB1sa : IsSelfAdjoint B1 := sqrt_sa σ
  have hB2sa : IsSelfAdjoint B2 := sqrt_sa σ2
  set Y : H →L[ℂ] H := (p : ℂ) • (A1 * K1 * B1) + ((1 - p : ℝ) : ℂ) • (A2 * K2 * B2) with hYdef
  have hYapp : ∀ u v, ⟪u, Y v⟫_ℂ = (p : ℂ) * ⟪u, A1 (K1 (B1 v))⟫_ℂ +
      ((1 - p : ℝ) : ℂ) * ⟪u, A2 (K2 (B2 v))⟫_ℂ := by
    intro u v
    rw [hYdef, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply, inner_add_right, inner_smul_right, inner_smul_right]
    rfl
  have hd1 := trace_ALB_summable b A1 B1 K1 hA1 hB1 hA1sa
  have hd2 := trace_ALB_summable b A2 B2 K2 hA2 hB2 hA2sa
  have hYs : Summable fun i => ⟪b i, Y (b i)⟫_ℂ :=
    (summable_congr (fun i => hYapp (b i) (b i))).mpr ((hd1.mul_left _).add (hd2.mul_left _))
  have hYtr : (∑' i, ⟪b i, Y (b i)⟫_ℂ).re =
      p * (∑' i, ⟪b i, K1 (B1 (A1 (b i)))⟫_ℂ).re +
        (1 - p) * (∑' i, ⟪b i, K2 (B2 (A2 (b i)))⟫_ℂ).re := by
    rw [tsum_congr (fun i => hYapp (b i) (b i)), (hd1.mul_left _).tsum_add (hd2.mul_left _),
      tsum_mul_left, tsum_mul_left, trace_swap b A1 B1 K1 hA1 hB1 hA1sa hB1sa,
      trace_swap b A2 B2 K2 hA2 hB2 hA2sa hB2sa, Complex.add_re, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul]
  have hfeas : ∀ u v, ‖⟪u, Y v⟫_ℂ‖ ≤ ‖cfc Real.sqrt (hilbertMix p ρ ρ2) u‖ *
      ‖cfc Real.sqrt (hilbertMix p σ σ2) v‖ := by
    intro u v
    rw [hYapp]
    have e1 : ‖cfc Real.sqrt (hilbertMix p ρ ρ2) u‖ =
        Real.sqrt (p * ‖A1 u‖ ^ 2 + (1 - p) * ‖A2 u‖ ^ 2) := by
      rw [← mix_sqrt_norm p hp0 hp1 ρ ρ2 hpρ hpρ2 u, Real.sqrt_sq (norm_nonneg _)]
    have e2 : ‖cfc Real.sqrt (hilbertMix p σ σ2) v‖ =
        Real.sqrt (p * ‖B1 v‖ ^ 2 + (1 - p) * ‖B2 v‖ ^ 2) := by
      rw [← mix_sqrt_norm p hp0 hp1 σ σ2 hpσ hpσ2 v, Real.sqrt_sq (norm_nonneg _)]
    rw [e1, e2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hp0, abs_of_nonneg hq0]
    have t1 := alb_bound A1 B1 K1 hA1sa hK1 u v
    have t2 := alb_bound A2 B2 K2 hA2sa hK2 u v
    calc p * ‖⟪u, A1 (K1 (B1 v))⟫_ℂ‖ + (1 - p) * ‖⟪u, A2 (K2 (B2 v))⟫_ℂ‖
        ≤ p * ‖A1 u‖ * ‖B1 v‖ + (1 - p) * ‖A2 u‖ * ‖B2 v‖ := by
          rw [mul_assoc, mul_assoc]
          gcongr
      _ ≤ _ := mix_cs hp0 hq0 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
  have hfb := feasible_bound b (hilbertMix p ρ ρ2) (hilbertMix p σ σ2) Y
    (mix_pos p hp0 hp1 ρ ρ2 hpρ hpρ2) (mix_pos p hp0 hp1 σ σ2 hpσ hpσ2)
    (mix_hs b p hp0 hp1 ρ ρ2 hpρ hpρ2 hA1 hA2) (mix_hs b p hp0 hp1 σ σ2 hpσ hpσ2 hB1 hB2)
    hfeas hYs
  rw [hYtr] at hfb
  have m1 := mul_le_mul_of_nonneg_left hK1F hp0
  have m2 := mul_le_mul_of_nonneg_left hK2F hq0
  nlinarith

/-! Orthogonal blocks. -/

lemma sqrt_self_mul (Y : H →L[ℂ] H) (hY : Y.IsPositive) : cfc Real.sqrt (Y * Y) = Y := by
  have hY0 : 0 ≤ Y := (ContinuousLinearMap.nonneg_iff_isPositive Y).mpr hY
  have hsa : IsSelfAdjoint Y := hY.isSelfAdjoint
  have e2 : Y * Y = cfc (fun x : ℝ => x * x) Y := by
    rw [cfc_mul (fun x : ℝ => x) (fun x : ℝ => x) Y, cfc_id' ℝ Y hsa]
  rw [e2, ← cfc_comp' Real.sqrt (fun x : ℝ => x * x) Y]
  conv_rhs => rw [← cfc_id' ℝ Y hsa]
  exact cfc_congr (fun x hx => Real.sqrt_mul_self (spectrum_nonneg_of_nonneg hY0 hx))

lemma sqrt_mul_eq_zero (P W : H →L[ℂ] H) (hP : P.IsPositive) (h : P * W = 0) :
    cfc Real.sqrt P * W = 0 := by
  ext x
  have h1 := sq_norm_sqrt P hP (W x)
  have h2 : P (W x) = 0 := by rw [← ContinuousLinearMap.mul_apply, h]; rfl
  rw [h2, inner_zero_right, Complex.zero_re] at h1
  have h3 : cfc Real.sqrt P (W x) = 0 :=
    norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h1)
  rw [ContinuousLinearMap.mul_apply, h3, ContinuousLinearMap.zero_apply]

lemma star_zero_of {X W : H →L[ℂ] H} (hX : IsSelfAdjoint X) (hW : IsSelfAdjoint W)
    (h : X * W = 0) : W * X = 0 := by
  have := congrArg star h
  rwa [star_mul, star_zero, hX.star_eq, hW.star_eq] at this

lemma orth_sqrt (P Q : H →L[ℂ] H) (hP : P.IsPositive) (hQ : Q.IsPositive) (h : P * Q = 0) :
    cfc Real.sqrt P * cfc Real.sqrt Q = 0 ∧ cfc Real.sqrt Q * cfc Real.sqrt P = 0 := by
  have h1 : cfc Real.sqrt P * Q = 0 := sqrt_mul_eq_zero P Q hP h
  have h2 : Q * cfc Real.sqrt P = 0 := star_zero_of (sqrt_sa P) hQ.isSelfAdjoint h1
  have h3 : cfc Real.sqrt Q * cfc Real.sqrt P = 0 := sqrt_mul_eq_zero Q _ hQ h2
  exact ⟨star_zero_of (sqrt_sa Q) (sqrt_sa P) h3, h3⟩

lemma sqrt_pos (P : H →L[ℂ] H) : (cfc Real.sqrt P).IsPositive :=
  (ContinuousLinearMap.nonneg_iff_isPositive _).mp (cfc_nonneg (fun x _ => Real.sqrt_nonneg x))

lemma conj_pos (A σ : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hσ : σ.IsPositive) :
    (A.comp (σ.comp A)).IsPositive := by
  have := hσ.conj_adjoint A
  rwa [hA.adjoint_eq] at this

/-- Additivity of the fidelity on orthogonal blocks. -/
lemma fid_orth (ρ ρ2 σ σ2 : H →L[ℂ] H) (hρ : IsTraceClass ρ) (hρ2 : IsTraceClass ρ2)
    (hσ : IsTraceClass σ) (hσ2 : IsTraceClass σ2) (hpρ : ρ.IsPositive) (hpρ2 : ρ2.IsPositive)
    (hpσ : σ.IsPositive) (hpσ2 : σ2.IsPositive) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hO : OrthogonalBlocks ρ ρ2 σ σ2) :
    hilbertFidelity b (hilbertMix p ρ ρ2) (hilbertMix p σ σ2) =
      p * hilbertFidelity b ρ σ + (1 - p) * hilbertFidelity b ρ2 σ2 := by
  obtain ⟨h12, h1s2, hs12, -⟩ := hO
  have hq0 : 0 ≤ 1 - p := by linarith
  have hA1 := (sqrt_hs b ρ hρ hpρ).1
  have hA2 := (sqrt_hs b ρ2 hρ2 hpρ2).1
  have hB1 := (sqrt_hs b σ hσ hpσ).1
  have hB2 := (sqrt_hs b σ2 hσ2 hpσ2).1
  have hr12 : ρ * ρ2 = 0 := h12
  have hA12 := orth_sqrt ρ ρ2 hpρ hpρ2 hr12
  have hA1s2 : cfc Real.sqrt ρ * σ2 = 0 := sqrt_mul_eq_zero ρ σ2 hpρ h1s2
  have hs2A1 : σ2 * cfc Real.sqrt ρ = 0 := star_zero_of (sqrt_sa ρ) hpσ2.isSelfAdjoint hA1s2
  have hr2s1 : ρ2 * σ = 0 := star_zero_of hpσ.isSelfAdjoint hpρ2.isSelfAdjoint hs12
  have hA2s1 : cfc Real.sqrt ρ2 * σ = 0 := sqrt_mul_eq_zero ρ2 σ hpρ2 hr2s1
  have hs1A2 : σ * cfc Real.sqrt ρ2 = 0 := star_zero_of (sqrt_sa ρ2) hpσ.isSelfAdjoint hA2s1
  set A1 := cfc Real.sqrt ρ with hA1def
  set A2 := cfc Real.sqrt ρ2 with hA2def
  set s : ℂ := ((Real.sqrt p : ℝ) : ℂ) with hsdef
  set t : ℂ := ((Real.sqrt (1 - p) : ℝ) : ℂ) with htdef
  have hs : s * s = (p : ℂ) := by rw [hsdef, ← Complex.ofReal_mul, Real.mul_self_sqrt hp0]
  have ht : t * t = ((1 - p : ℝ) : ℂ) := by
    rw [htdef, ← Complex.ofReal_mul, Real.mul_self_sqrt hq0]
  set Y : H →L[ℂ] H := s • A1 + t • A2 with hYdef
  have hYpos : Y.IsPositive :=
    ((sqrt_pos ρ).smul_of_nonneg (cR_nonneg (Real.sqrt_nonneg p))).add
      ((sqrt_pos ρ2).smul_of_nonneg (cR_nonneg (Real.sqrt_nonneg (1 - p))))
  have hAA1 : A1 * A1 = ρ := sqrt_mul_sqrt ρ hpρ
  have hAA2 : A2 * A2 = ρ2 := sqrt_mul_sqrt ρ2 hpρ2
  have hYY : Y * Y = hilbertMix p ρ ρ2 := by
    unfold hilbertMix
    rw [hYdef]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, hA12.1, hA12.2,
      smul_zero, add_zero, zero_add, hAA1, hAA2, hs, ht]
  have hsqm : cfc Real.sqrt (hilbertMix p ρ ρ2) = Y := by
    rw [← hYY]; exact sqrt_self_mul Y hYpos
  set T1 := A1 * (σ * A1) with hT1def
  set T2 := A2 * (σ2 * A2) with hT2def
  have hz1 : ∀ X : H →L[ℂ] H, A1 * (σ2 * X) = 0 := fun X => by
    rw [← mul_assoc, hA1s2, zero_mul]
  have hz2 : ∀ X : H →L[ℂ] H, A2 * (σ * X) = 0 := fun X => by
    rw [← mul_assoc, hA2s1, zero_mul]
  have hTm : Y.comp ((hilbertMix p σ σ2).comp Y) =
      ((p : ℂ) * p) • T1 + (((1 - p : ℝ) : ℂ) * ((1 - p : ℝ) : ℂ)) • T2 := by
    show Y * (hilbertMix p σ σ2 * Y) = _
    unfold hilbertMix
    rw [hYdef]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, hs1A2, hs2A1, hz1,
      hz2, smul_zero, add_zero, zero_add]
    rw [hT1def, hT2def]
    congr 1
    · congr 1; linear_combination (p : ℂ) * hs
    · congr 1; linear_combination ((1 - p : ℝ) : ℂ) * ht
  have hT1pos : T1.IsPositive := conj_pos A1 σ (sqrt_sa ρ) hpσ
  have hT2pos : T2.IsPositive := conj_pos A2 σ2 (sqrt_sa ρ2) hpσ2
  have hT12 : T1 * T2 = 0 := by
    calc T1 * T2 = A1 * σ * (A1 * A2) * σ2 * A2 := by simp only [hT1def, hT2def, mul_assoc]
      _ = 0 := by rw [hA12.1]; simp
  have hQ12 := orth_sqrt T1 T2 hT1pos hT2pos hT12
  set W : H →L[ℂ] H := (p : ℂ) • cfc Real.sqrt T1 + ((1 - p : ℝ) : ℂ) • cfc Real.sqrt T2
    with hWdef
  have hWpos : W.IsPositive :=
    ((sqrt_pos T1).smul_of_nonneg (cR_nonneg hp0)).add
      ((sqrt_pos T2).smul_of_nonneg (cR_nonneg hq0))
  have hWW : W * W = ((p : ℂ) * p) • T1 + (((1 - p : ℝ) : ℂ) * ((1 - p : ℝ) : ℂ)) • T2 := by
    rw [hWdef]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, hQ12.1, hQ12.2,
      smul_zero, add_zero, zero_add, sqrt_mul_sqrt T1 hT1pos, sqrt_mul_sqrt T2 hT2pos]
  have hsqT : cfc Real.sqrt (Y.comp ((hilbertMix p σ σ2).comp Y)) = W := by
    rw [hTm, ← hWW]; exact sqrt_self_mul W hWpos
  have hT1 : T1 = A1 * (cfc Real.sqrt σ * cfc Real.sqrt σ) * A1 := by
    rw [sqrt_mul_sqrt σ hpσ, hT1def, mul_assoc]
  have hT2 : T2 = A2 * (cfc Real.sqrt σ2 * cfc Real.sqrt σ2) * A2 := by
    rw [sqrt_mul_sqrt σ2 hpσ2, hT2def, mul_assoc]
  have hT10 : 0 ≤ T1 := (ContinuousLinearMap.nonneg_iff_isPositive _).mpr hT1pos
  have hT20 : 0 ≤ T2 := (ContinuousLinearMap.nonneg_iff_isPositive _).mpr hT2pos
  obtain ⟨-, hs1, -⟩ := sqrtT_hs b A1 (cfc Real.sqrt σ) T1 (sqrt_sa ρ) (sqrt_sa σ) hT1 hT10 hA1 hB1
  obtain ⟨-, hs2, -⟩ := sqrtT_hs b A2 (cfc Real.sqrt σ2) T2 (sqrt_sa ρ2) (sqrt_sa σ2) hT2 hT20
    hA2 hB2
  have hF1 : hilbertFidelity b ρ σ = (∑' i, ⟪b i, cfc Real.sqrt T1 (b i)⟫_ℂ).re := rfl
  have hF2 : hilbertFidelity b ρ2 σ2 = (∑' i, ⟪b i, cfc Real.sqrt T2 (b i)⟫_ℂ).re := rfl
  have hFm : hilbertFidelity b (hilbertMix p ρ ρ2) (hilbertMix p σ σ2) =
      (∑' i, ⟪b i, W (b i)⟫_ℂ).re := by
    unfold hilbertFidelity hilbertTrace
    rw [hsqm, hsqT]
  have hWapp : ∀ i, ⟪b i, W (b i)⟫_ℂ = (p : ℂ) * ⟪b i, cfc Real.sqrt T1 (b i)⟫_ℂ +
      ((1 - p : ℝ) : ℂ) * ⟪b i, cfc Real.sqrt T2 (b i)⟫_ℂ := by
    intro i
    rw [hWdef, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply, inner_add_right, inner_smul_right, inner_smul_right]
  rw [hFm, hF1, hF2, tsum_congr hWapp, (hs1.mul_left _).tsum_add (hs2.mul_left _),
    tsum_mul_left, tsum_mul_left, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]

end Fa15Aux

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {I : Type*} [Countable I] (b : HilbertBasis I ℂ H)
    (rho rho2 sigma sigma2 : H →L[ℂ] H)
    (hrho : IsHilbertDensity b rho) (hrho2 : IsHilbertDensity b rho2)
    (hsigma : IsHilbertDensity b sigma) (hsigma2 : IsHilbertDensity b sigma2)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * hilbertFidelity b rho sigma + (1-p) * hilbertFidelity b rho2 sigma2 ≤
      hilbertFidelity b (hilbertMix p rho rho2) (hilbertMix p sigma sigma2) ∧
    (OrthogonalBlocks rho rho2 sigma sigma2 →
      hilbertFidelity b (hilbertMix p rho rho2) (hilbertMix p sigma sigma2) =
        p * hilbertFidelity b rho sigma + (1-p) * hilbertFidelity b rho2 sigma2) :=
  ⟨Fa15Aux.fid_concave b rho rho2 sigma sigma2 hrho.1 hrho2.1 hsigma.1 hsigma2.1 hrho.2.1
      hrho2.2.1 hsigma.2.1 hsigma2.2.1 p hp0 hp1,
    fun hO => Fa15Aux.fid_orth b rho rho2 sigma sigma2 hrho.1 hrho2.1 hsigma.1 hsigma2.1
      hrho.2.1 hrho2.2.1 hsigma.2.1 hsigma2.2.1 p hp0 hp1 hO⟩
