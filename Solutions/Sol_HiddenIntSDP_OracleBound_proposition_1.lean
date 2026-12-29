import Mathlib
import Definitions.Def_HighDimProb_Deviations_SubgaussianVectorNorm_v2
import Definitions.Def_HiddenIntSDP_OracleBound_Proof

open MeasureTheory ProbabilityTheory

-- ===== Net =====
section
open MeasureTheory Metric Matrix
open scoped Matrix.Norms.L2Operator ENNReal

namespace Fa16

theorem finset_card_le_of_separated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (ε : ℝ) (hε : 0 < ε) (t : Finset E) (ht : ∀ x ∈ t, ‖x‖ ≤ 1)
    (hsep : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → ε < dist x y) :
    (t.card : ℝ) ≤ (1 + 2 / ε) ^ Module.finrank ℝ E := by
  set D := Module.finrank ℝ E
  let μ : Measure E := Measure.addHaar
  have hm0 : μ (ball 0 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hmtop : μ (ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hdisj : (↑t : Set E).PairwiseDisjoint (fun x => ball x (ε / 2)) := by
    intro x hx y hy hxy
    rw [Function.onFun, Set.disjoint_left]
    intro z hzx hzy
    have h1 := hsep x hx y hy hxy
    rw [mem_ball] at hzx hzy
    have := dist_triangle x z y
    rw [dist_comm z x] at hzx
    linarith
  have hsub : (⋃ x ∈ t, ball x (ε / 2)) ⊆ ball 0 (1 + ε / 2) := by
    intro z hz
    simp only [Set.mem_iUnion, exists_prop] at hz
    obtain ⟨x, hx, hzx⟩ := hz
    rw [mem_ball, dist_zero_right]
    rw [mem_ball, dist_eq_norm] at hzx
    have := norm_le_norm_add_norm_sub' z x
    have := ht x hx
    have h3 : ‖z - x‖ = ‖x - z‖ := norm_sub_rev z x
    linarith
  have hunion : μ (⋃ x ∈ t, ball x (ε / 2)) =
      (t.card : ℝ≥0∞) * (ENNReal.ofReal ((ε / 2) ^ D) * μ (ball 0 1)) := by
    rw [measure_biUnion_finset hdisj (fun x _ => measurableSet_ball)]
    simp_rw [Measure.addHaar_ball_of_pos μ _ (by positivity : (0:ℝ) < ε / 2)]
    rw [Finset.sum_const, nsmul_eq_mul]
  have hbig : μ (ball 0 (1 + ε / 2)) = ENNReal.ofReal ((1 + ε / 2) ^ D) * μ (ball 0 1) :=
    Measure.addHaar_ball_of_pos μ _ (by positivity)
  have hle : (t.card : ℝ≥0∞) * ENNReal.ofReal ((ε / 2) ^ D) * μ (ball 0 1) ≤
      ENNReal.ofReal ((1 + ε / 2) ^ D) * μ (ball 0 1) := by
    rw [mul_assoc, ← hunion, ← hbig]
    exact measure_mono hsub
  rw [mul_comm _ (μ (ball 0 1)), mul_comm _ (μ (ball 0 1)),
    ENNReal.mul_le_mul_iff_right hm0 hmtop] at hle
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  have hpos : (0:ℝ) < (ε / 2) ^ D := by positivity
  rw [← le_div_iff₀ hpos] at hle
  calc (t.card : ℝ) ≤ (1 + ε / 2) ^ D / (ε / 2) ^ D := hle
    _ = ((1 + ε / 2) / (ε / 2)) ^ D := by rw [← div_pow]
    _ = (1 + 2 / ε) ^ D := by
        congr 1
        field_simp
        ring

/-- A `1/2`-net of the unit sphere of `ℝ^d` with at most `5^d` points. -/
theorem exists_half_net (d : ℕ) : ∃ N : Finset (EuclideanSpace ℝ (Fin d)),
    (∀ x ∈ N, ‖x‖ = 1) ∧ (N.card : ℝ) ≤ 5 ^ d ∧
    ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 → ∃ y ∈ N, ‖x - y‖ ≤ 1 / 2 := by
  classical
  let P : ℕ → Prop := fun m => ∃ t : Finset (EuclideanSpace ℝ (Fin d)), t.card = m ∧
    (∀ x ∈ t, ‖x‖ = 1) ∧ (∀ x ∈ t, ∀ y ∈ t, x ≠ y → 1 / 2 < dist x y)
  have hb : ∀ m, P m → (m : ℝ) ≤ 5 ^ d := by
    rintro m ⟨t, rfl, h1, h2⟩
    have := finset_card_le_of_separated (E := EuclideanSpace ℝ (Fin d)) (1 / 2) (by norm_num) t
      (fun x hx => (h1 x hx).le) h2
    rw [finrank_euclideanSpace_fin] at this
    norm_num at this
    exact this
  have hbn : ∀ m, P m → m ≤ 5 ^ d := fun m hm => by exact_mod_cast hb m hm
  have hP0 : P 0 := ⟨∅, rfl, by simp, by simp⟩
  obtain ⟨t, htc, ht1, ht2⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le (5 ^ d)) hP0
  refine ⟨t, ht1, ?_, ?_⟩
  · exact hb _ ⟨t, rfl, ht1, ht2⟩
  · intro x hx
    by_contra hcon
    push Not at hcon
    have hxt : x ∉ t := fun h => by have := hcon x h; simp at this; linarith
    have hP : P (Nat.findGreatest P (5 ^ d) + 1) := by
      refine ⟨insert x t, by rw [Finset.card_insert_of_notMem hxt, htc], ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hx
        · exact ht1 y hy
      · intro y hy z hz hyz
        rcases Finset.mem_insert.mp hy with hyx | hy' <;>
          rcases Finset.mem_insert.mp hz with hzx | hz'
        · exact absurd (hyx.trans hzx.symm) hyz
        · rw [hyx, dist_eq_norm]; exact hcon z hz'
        · rw [hzx, dist_eq_norm, norm_sub_rev]; exact hcon y hy'
        · exact ht2 y hy' z hz' hyz
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (hbn _ hP) hP

/-- Norm of a vector controlled by its inner products with a `1/2`-net. -/
theorem norm_le_of_net {d : ℕ} (N : Finset (EuclideanSpace ℝ (Fin d)))
    (hN : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 → ∃ y ∈ N, ‖x - y‖ ≤ 1 / 2)
    (v : EuclideanSpace ℝ (Fin d)) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ y ∈ N, inner ℝ v y ≤ M) : ‖v‖ ≤ 2 * M := by
  by_cases hv : v = 0
  · rw [hv, norm_zero]; linarith
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set u := ‖v‖⁻¹ • v with hu
  have hun : ‖u‖ = 1 := by
    rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne']
  obtain ⟨y, hy, hyd⟩ := hN u hun
  have h1 : inner ℝ v u = ‖v‖ := by
    rw [hu, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have h2 : inner ℝ v u = inner ℝ v y + inner ℝ v (u - y) := by
    rw [inner_sub_right]; ring
  have h3 : inner ℝ v (u - y) ≤ ‖v‖ * ‖u - y‖ := real_inner_le_norm _ _
  have h4 := hM y hy
  nlinarith

/-- Operator norm of a matrix controlled on a `1/2`-net. -/
theorem opNorm_le_of_net {n d : ℕ} (N : Finset (EuclideanSpace ℝ (Fin d)))
    (hN : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 → ∃ y ∈ N, ‖x - y‖ ≤ 1 / 2)
    (A : Matrix (Fin n) (Fin d) ℝ) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ y ∈ N, ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (A *ᵥ y)‖ ≤ M) :
    ‖A‖ ≤ 2 * M := by
  set f := (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin d)).trans
    LinearMap.toContinuousLinearMap A with hf
  have hfx : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖f x‖ = ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (A *ᵥ x)‖ := fun x => rfl
  have hA : ‖A‖ = ‖f‖ := Matrix.l2_opNorm_def A
  have hunit : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 → ‖f x‖ ≤ M + ‖A‖ / 2 := by
    intro x hx
    obtain ⟨y, hy, hyd⟩ := hN x hx
    have e : f x = f y + f (x - y) := by rw [map_sub]; abel
    have h1 : ‖f (x - y)‖ ≤ ‖f‖ * ‖x - y‖ := f.le_opNorm _
    have h2 : ‖f y‖ ≤ M := by rw [hfx]; exact hM y hy
    rw [e]
    calc ‖f y + f (x - y)‖ ≤ ‖f y‖ + ‖f (x - y)‖ := norm_add_le _ _
      _ ≤ M + ‖f‖ * (1 / 2) := by
          gcongr
          exact h1.trans (mul_le_mul_of_nonneg_left hyd (norm_nonneg _))
      _ = M + ‖A‖ / 2 := by rw [hA]; ring
  have hall : ∀ x, ‖f x‖ ≤ (M + ‖A‖ / 2) * ‖x‖ := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set u := ‖x‖⁻¹ • x with hu
    have hun : ‖u‖ = 1 := by
      rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne']
    have hxu : x = ‖x‖ • u := by
      rw [hu, smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]
    have := hunit u hun
    calc ‖f x‖ = ‖x‖ * ‖f u‖ := by
          conv_lhs => rw [hxu]
          rw [map_smul, norm_smul, norm_norm]
      _ ≤ ‖x‖ * (M + ‖A‖ / 2) := mul_le_mul_of_nonneg_left this hxn.le
      _ = (M + ‖A‖ / 2) * ‖x‖ := by ring
  have hb : ‖f‖ ≤ M + ‖A‖ / 2 :=
    f.opNorm_le_bound (by positivity) hall
  rw [← hA] at hb
  linarith

end Fa16

end

-- ===== Psi =====
section
open MeasureTheory ProbabilityTheory

namespace Fa16

/-- From a ψ₂ bound, the exponential square moment at any larger scale. -/
theorem psi_moment {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : Measurable X) {τ t : ℝ} (hτ : 0 < τ) (htt : τ < t)
    (h : HighDimProb.Concentration.subgaussianNorm P X ≤ ENNReal.ofReal τ) :
    Integrable (fun ω => Real.exp (X ω ^ 2 / t ^ 2)) P ∧
      ∫ ω, Real.exp (X ω ^ 2 / t ^ 2) ∂P ≤ 2 := by
  have ht0 : 0 < t := by linarith
  have hlt : HighDimProb.Concentration.subgaussianNorm P X < ENNReal.ofReal t :=
    lt_of_le_of_lt h ((ENNReal.ofReal_lt_ofReal_iff ht0).mpr htt)
  unfold HighDimProb.Concentration.subgaussianNorm at hlt
  simp only [iInf_lt_iff] at hlt
  obtain ⟨t', ht'0, hint, hle, hlt'⟩ := hlt
  have ht't : t' < t := (ENNReal.ofReal_lt_ofReal_iff ht0).mp hlt'
  have hdom : ∀ ω, Real.exp (X ω ^ 2 / t ^ 2) ≤ Real.exp (X ω ^ 2 / t' ^ 2) := by
    intro ω
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    exact pow_le_pow_left₀ ht'0.le ht't.le 2
  have hmeas : AEStronglyMeasurable (fun ω => Real.exp (X ω ^ 2 / t ^ 2)) P :=
    (by fun_prop : Measurable (fun ω => Real.exp (X ω ^ 2 / t ^ 2))).aestronglyMeasurable
  have hI : Integrable (fun ω => Real.exp (X ω ^ 2 / t ^ 2)) P :=
    hint.mono' hmeas (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hdom ω)
  exact ⟨hI, le_trans (integral_mono hI hint hdom) hle⟩

/-- Marginal ψ₂ bound from the vector ψ₂ bound. -/
theorem marginal_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} {τ : ℝ}
    (h : HighDimProb.Deviations.subgaussianVectorNorm P X ≤ ENNReal.ofReal τ)
    (x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ = 1) :
    HighDimProb.Concentration.subgaussianNorm P (fun ω => inner ℝ (X ω) x) ≤
      ENNReal.ofReal τ := by
  refine le_trans ?_ h
  unfold HighDimProb.Deviations.subgaussianVectorNorm
  exact le_iSup (fun y : {v : EuclideanSpace ℝ (Fin d) // ‖v‖ = 1} =>
    HighDimProb.Concentration.subgaussianNorm P (fun ω => inner (𝕜 := ℝ) (X ω) y.1)) ⟨x, hx⟩

end Fa16

end

-- ===== P1a =====
section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Fa16

lemma exp_le_add_exp_sq (y : ℝ) : Real.exp y ≤ y + Real.exp (y ^ 2) := by
  by_cases h1 : |y| ≤ 1
  · have h2 := Real.abs_exp_sub_one_sub_id_le h1
    have h3 := Real.add_one_le_exp (y ^ 2)
    have h4 := (abs_le.mp h2).2
    linarith
  · have h1' : 1 < |y| := lt_of_not_ge h1
    rcases lt_abs.mp h1' with h | h
    · have : y ≤ y ^ 2 := by nlinarith
      have h5 := Real.exp_le_exp.mpr this
      linarith
    · have h3 : Real.exp y ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h4 := Real.add_one_le_exp (y ^ 2)
      nlinarith

lemma exp_mul_le (s a : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Real.exp (s * a) ≤ 1 - s + s * Real.exp a := by
  have := convexOn_exp.2 (Set.mem_univ a) (Set.mem_univ 0) hs0 (by linarith : 0 ≤ 1 - s)
    (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at this
  linarith

lemma abs_le_exp_sq (x t : ℝ) (ht : 0 < t) : |x| ≤ t * Real.exp (x ^ 2 / t ^ 2) := by
  set u := |x| / t with hu
  have hu0 : 0 ≤ u := div_nonneg (abs_nonneg _) ht.le
  have h1 : u ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg (u - 1)]
  have h2 : u ^ 2 = x ^ 2 / t ^ 2 := by rw [hu, div_pow, sq_abs]
  have h3 := Real.add_one_le_exp (u ^ 2)
  have h4 : |x| = t * u := by rw [hu]; field_simp
  rw [h4, ← h2]
  exact mul_le_mul_of_nonneg_left (by linarith) ht.le

/-- Integrability of a variable with a finite exponential square moment. -/
lemma integrable_of_expsq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : Measurable X) {t : ℝ} (ht : 0 < t)
    (hint : Integrable (fun ω => Real.exp (X ω ^ 2 / t ^ 2)) P) : Integrable X P := by
  refine (hint.const_mul t).mono' hX.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact abs_le_exp_sq _ _ ht

/-- Mean-zero variable with `E exp(X²/t²) ≤ 2` has mgf at most `exp(2 c² t²)`. -/
lemma mgf_bound {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) {t : ℝ} (ht : 0 < t)
    (hint : Integrable (fun ω => Real.exp (X ω ^ 2 / t ^ 2)) P)
    (h2 : ∫ ω, Real.exp (X ω ^ 2 / t ^ 2) ∂P ≤ 2) (hmean : ∫ ω, X ω ∂P = 0) (c : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (c * X ω)) ∂P ≤
      ENNReal.ofReal (Real.exp (2 * c ^ 2 * t ^ 2)) := by
  have hXi : Integrable X P := integrable_of_expsq hX ht hint
  set s := c ^ 2 * t ^ 2 with hs
  have hs0 : 0 ≤ s := by positivity
  by_cases hcase : s ≤ 1
  · -- pointwise bound exp(cX) ≤ cX + (1-s) + s exp(X²/t²)
    set B : Ω → ℝ := fun ω => c * X ω + (1 - s) + s * Real.exp (X ω ^ 2 / t ^ 2) with hB
    have hpt : ∀ ω, Real.exp (c * X ω) ≤ B ω := by
      intro ω
      have e1 := exp_le_add_exp_sq (c * X ω)
      have e2 : (c * X ω) ^ 2 = s * (X ω ^ 2 / t ^ 2) := by
        rw [hs]; field_simp
      have e3 := exp_mul_le s (X ω ^ 2 / t ^ 2) hs0 hcase
      rw [e2] at e1
      simp only [hB]
      linarith
    have hBi : Integrable B P :=
      ((hXi.const_mul c).add (integrable_const _)).add (hint.const_mul s)
    have hBint : ∫ ω, B ω ∂P = (1 - s) + s * ∫ ω, Real.exp (X ω ^ 2 / t ^ 2) ∂P := by
      have i0 : Integrable (fun ω => c * X ω) P := hXi.const_mul c
      have i1 : Integrable (fun ω => c * X ω + (1 - s)) P := i0.add (integrable_const _)
      have i2 : Integrable (fun ω => s * Real.exp (X ω ^ 2 / t ^ 2)) P := hint.const_mul s
      simp only [hB]
      rw [integral_add i1 i2, integral_add i0 (integrable_const _), integral_const_mul,
        integral_const_mul, hmean, integral_const]
      simp
    have hB0 : ∀ ω, 0 ≤ B ω := fun ω => le_trans (Real.exp_pos _).le (hpt ω)
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (c * X ω)) ∂P ≤ ∫⁻ ω, ENNReal.ofReal (B ω) ∂P :=
          lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hpt ω)
      _ = ENNReal.ofReal (∫ ω, B ω ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal hBi (Filter.Eventually.of_forall hB0)).symm
      _ ≤ ENNReal.ofReal (Real.exp (2 * c ^ 2 * t ^ 2)) := by
          apply ENNReal.ofReal_le_ofReal
          rw [hBint]
          have e4 : (1 - s) + s * ∫ ω, Real.exp (X ω ^ 2 / t ^ 2) ∂P ≤ 1 + s := by nlinarith
          have e5 := Real.add_one_le_exp s
          have e6 : Real.exp s ≤ Real.exp (2 * c ^ 2 * t ^ 2) :=
            Real.exp_le_exp.mpr (by rw [hs]; nlinarith)
          linarith
  · push Not at hcase
    set B : Ω → ℝ := fun ω => Real.exp s * (3 / 4 + 1 / 4 * Real.exp (X ω ^ 2 / t ^ 2)) with hB
    have hpt : ∀ ω, Real.exp (c * X ω) ≤ B ω := by
      intro ω
      have e1 : c * X ω ≤ s + (1 / 4) * (X ω ^ 2 / t ^ 2) := by
        rw [hs]
        have : 0 ≤ (2 * c * t - X ω / t) ^ 2 := sq_nonneg _
        have e : (2 * c * t - X ω / t) ^ 2 = 4 * (c ^ 2 * t ^ 2) - 4 * (c * X ω) +
            X ω ^ 2 / t ^ 2 := by field_simp; ring
        nlinarith
      have e3 := exp_mul_le (1 / 4) (X ω ^ 2 / t ^ 2) (by norm_num) (by norm_num)
      calc Real.exp (c * X ω) ≤ Real.exp (s + (1 / 4) * (X ω ^ 2 / t ^ 2)) :=
            Real.exp_le_exp.mpr e1
        _ = Real.exp s * Real.exp ((1 / 4) * (X ω ^ 2 / t ^ 2)) := Real.exp_add _ _
        _ ≤ Real.exp s * (3 / 4 + 1 / 4 * Real.exp (X ω ^ 2 / t ^ 2)) := by
            apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
            linarith
    have hBi : Integrable B P :=
      ((integrable_const _).add (hint.const_mul _)).const_mul _
    have hBint : ∫ ω, B ω ∂P = Real.exp s * (3 / 4 + 1 / 4 * ∫ ω, Real.exp (X ω ^ 2 / t ^ 2) ∂P) := by
      have i2 : Integrable (fun ω => 1 / 4 * Real.exp (X ω ^ 2 / t ^ 2)) P := hint.const_mul _
      simp only [hB]
      rw [integral_const_mul, integral_add (integrable_const _) i2,
        integral_const_mul, integral_const]
      simp
    have hB0 : ∀ ω, 0 ≤ B ω := fun ω => le_trans (Real.exp_pos _).le (hpt ω)
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (c * X ω)) ∂P ≤ ∫⁻ ω, ENNReal.ofReal (B ω) ∂P :=
          lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hpt ω)
      _ = ENNReal.ofReal (∫ ω, B ω ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal hBi (Filter.Eventually.of_forall hB0)).symm
      _ ≤ ENNReal.ofReal (Real.exp (2 * c ^ 2 * t ^ 2)) := by
          apply ENNReal.ofReal_le_ofReal
          rw [hBint]
          have e4 : 3 / 4 + 1 / 4 * ∫ ω, Real.exp (X ω ^ 2 / t ^ 2) ∂P ≤ 5 / 4 := by linarith
          have e5 := Real.add_one_le_exp s
          have e6 : Real.exp (2 * c ^ 2 * t ^ 2) = Real.exp s * Real.exp s := by
            rw [← Real.exp_add, hs]; ring_nf
          rw [e6]
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          linarith

end Fa16

end

-- ===== P1b =====
section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Fa16

lemma integrable_vec {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X) {τ : ℝ} (hτ : 0 < τ)
    (h : HighDimProb.Deviations.subgaussianVectorNorm P X ≤ ENNReal.ofReal τ) :
    Integrable X P := by
  have hc : ∀ c : Fin d, Integrable (fun ω => inner ℝ (X ω) (EuclideanSpace.single c (1:ℝ))) P := by
    intro c
    have hu : ‖(EuclideanSpace.single c (1:ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
    have hm := psi_moment (t := 2 * τ) (hX.inner measurable_const) hτ (by linarith)
      (marginal_le h _ hu)
    exact integrable_of_expsq (hX.inner measurable_const) (by positivity) hm.1
  have heq : X = fun ω => ∑ c, (inner ℝ (X ω) (EuclideanSpace.single c (1:ℝ))) •
      (EuclideanSpace.basisFun (Fin d) ℝ c) := by
    funext ω
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (X ω)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [EuclideanSpace.basisFun_repr, EuclideanSpace.inner_single_right]
    simp
  rw [heq]
  exact integrable_finset_sum _ (fun c _ => (hc c).smul_const _)

lemma mean_inner_zero {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X) {τ : ℝ} (hτ : 0 < τ)
    (h : HighDimProb.Deviations.subgaussianVectorNorm P X ≤ ENNReal.ofReal τ)
    (hmean : ∫ ω, X ω ∂P = 0) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, inner ℝ (X ω) v ∂P = 0 := by
  have hc : ∀ ω, inner ℝ (X ω) v = inner ℝ v (X ω) := fun ω => real_inner_comm v (X ω)
  simp_rw [hc]
  rw [integral_inner (integrable_vec hX hτ h) v, hmean, inner_zero_right]

lemma mgf_vec {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X) {τ : ℝ} (hτ : 0 < τ)
    (h : HighDimProb.Deviations.subgaussianVectorNorm P X ≤ ENNReal.ofReal τ)
    (hmean : ∫ ω, X ω ∂P = 0) (v : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (c * inner ℝ (X ω) v)) ∂P ≤
      ENNReal.ofReal (Real.exp (2 * c ^ 2 * (2 * τ) ^ 2 * ‖v‖ ^ 2)) := by
  by_cases hv : v = 0
  · subst hv; simp
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set u := ‖v‖⁻¹ • v with hu
  have hun : ‖u‖ = 1 := by
    rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne']
  have hm := psi_moment (t := 2 * τ) (hX.inner measurable_const) hτ (by linarith)
    (marginal_le h u hun)
  have hmean' := mean_inner_zero hX hτ h hmean u
  have key := mgf_bound (hX.inner measurable_const) (by positivity : (0:ℝ) < 2 * τ) hm.1 hm.2
    hmean' (c * ‖v‖)
  have e : ∀ ω, c * inner ℝ (X ω) v = (c * ‖v‖) * inner ℝ (X ω) u := by
    intro ω
    rw [hu, inner_smul_right]
    field_simp
  simp_rw [e]
  calc _ ≤ _ := key
    _ = _ := by congr 2; ring

lemma mgf_sum {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n d : ℕ} {g : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hmeas : ∀ i, Measurable (g i))
    (hind : iIndepFun g P) {τ : ℝ} (hτ : 0 < τ)
    (hsg : ∀ i, HighDimProb.Deviations.subgaussianVectorNorm P (g i) ≤ ENNReal.ofReal τ)
    (hmean : ∀ i, ∫ ω, g i ω ∂P = 0) (S : Finset (Fin n))
    (v : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (c * inner ℝ (∑ l ∈ S, g l ω) v)) ∂P ≤
      ENNReal.ofReal (Real.exp (2 * c ^ 2 * (2 * τ) ^ 2 * S.card * ‖v‖ ^ 2)) := by
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (c * inner ℝ (∑ l ∈ S, g l ω) v)) =
      ∏ l ∈ S, ENNReal.ofReal (Real.exp (c * inner ℝ (g l ω) v)) := by
    intro ω
    rw [sum_inner, Finset.mul_sum, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (fun l _ => (Real.exp_pos _).le)]
  simp_rw [hpt]
  have hmf : Measurable (fun w : EuclideanSpace ℝ (Fin d) =>
      ENNReal.ofReal (Real.exp (c * inner ℝ w v))) :=
    ENNReal.measurable_ofReal.comp
      (by fun_prop : Continuous fun w : EuclideanSpace ℝ (Fin d) =>
        Real.exp (c * inner ℝ w v)).measurable
  have hind' : iIndepFun (fun l => (fun w : EuclideanSpace ℝ (Fin d) =>
      ENNReal.ofReal (Real.exp (c * inner ℝ w v))) ∘ g l) P := hind.comp _ (fun _ => hmf)
  have := lintegral_prod_eq_prod_lintegral_of_indepFun S _ hind'
    (fun l => hmf.comp (hmeas l))
  simp only [Function.comp_apply] at this
  rw [this]
  calc ∏ l ∈ S, ∫⁻ ω, ENNReal.ofReal (Real.exp (c * inner ℝ (g l ω) v)) ∂P
      ≤ ∏ _l ∈ S, ENNReal.ofReal (Real.exp (2 * c ^ 2 * (2 * τ) ^ 2 * ‖v‖ ^ 2)) :=
        Finset.prod_le_prod' fun l _ => mgf_vec (hmeas l) hτ (hsg l) (hmean l) v c
    _ = ENNReal.ofReal (Real.exp (2 * c ^ 2 * (2 * τ) ^ 2 * S.card * ‖v‖ ^ 2)) := by
        rw [Finset.prod_const, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
        congr 2; ring

/-- Conditional mgf bound: the sum over `S` is independent of `g j`. -/
lemma cond_mgf {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n d : ℕ} {g : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hmeas : ∀ i, Measurable (g i))
    (hind : iIndepFun g P) {τ : ℝ} (hτ : 0 < τ)
    (hsg : ∀ i, HighDimProb.Deviations.subgaussianVectorNorm P (g i) ≤ ENNReal.ofReal τ)
    (hmean : ∀ i, ∫ ω, g i ω ∂P = 0) (S : Finset (Fin n)) (j : Fin n) (hj : j ∉ S)
    (R c : ℝ) :
    ∫⁻ ω, (if ‖g j ω‖ ^ 2 ≤ R then
        ENNReal.ofReal (Real.exp (c * inner ℝ (∑ l ∈ S, g l ω) (g j ω))) else 0) ∂P ≤
      ENNReal.ofReal (Real.exp (2 * c ^ 2 * (2 * τ) ^ 2 * S.card * R)) := by
  set X : Ω → EuclideanSpace ℝ (Fin d) := ∑ l ∈ S, g l with hXdef
  have hXapp : ∀ ω, X ω = ∑ l ∈ S, g l ω := fun ω => by rw [hXdef, Finset.sum_apply]
  have hXm : Measurable X := by
    rw [show X = fun ω => ∑ l ∈ S, g l ω from funext hXapp]
    exact Finset.measurable_sum S (fun l _ => hmeas l)
  have hXY : IndepFun X (g j) P := hind.indepFun_finsetSum_of_notMem hmeas hj
  set F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun p =>
    if ‖p.2‖ ^ 2 ≤ R then ENNReal.ofReal (Real.exp (c * inner ℝ p.1 p.2)) else 0 with hF
  have hFm : Measurable F := by
    apply Measurable.ite
    · exact measurableSet_le (by fun_prop) measurable_const
    · exact ENNReal.measurable_ofReal.comp (by fun_prop : Continuous fun p :
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          Real.exp (c * inner ℝ p.1 p.2)).measurable
    · exact measurable_const
  have hlhs : ∫⁻ ω, (if ‖g j ω‖ ^ 2 ≤ R then
        ENNReal.ofReal (Real.exp (c * inner ℝ (∑ l ∈ S, g l ω) (g j ω))) else 0) ∂P =
      ∫⁻ ω, F (X ω, g j ω) ∂P := by
    refine lintegral_congr fun ω => ?_
    simp only [hF, hXapp]
  rw [hlhs]
  have hpair : Measurable (fun ω => (X ω, g j ω)) := hXm.prodMk (hmeas j)
  rw [← lintegral_map hFm hpair, (indepFun_iff_map_prod_eq_prod_map_map hXm.aemeasurable
    (hmeas j).aemeasurable).mp hXY, lintegral_prod_symm' F hFm]
  have hinner : ∀ y : EuclideanSpace ℝ (Fin d), ∫⁻ x, F (x, y) ∂(P.map X) ≤
      ENNReal.ofReal (Real.exp (2 * c ^ 2 * (2 * τ) ^ 2 * S.card * R)) := by
    intro y
    by_cases hy : ‖y‖ ^ 2 ≤ R
    · have e : ∀ x, F (x, y) = ENNReal.ofReal (Real.exp (c * inner ℝ x y)) := fun x => by
        simp only [hF, if_pos hy]
      simp_rw [e]
      have hm2 : Measurable (fun x : EuclideanSpace ℝ (Fin d) =>
          ENNReal.ofReal (Real.exp (c * inner ℝ x y))) :=
        ENNReal.measurable_ofReal.comp (by fun_prop : Continuous fun x :
          EuclideanSpace ℝ (Fin d) => Real.exp (c * inner ℝ x y)).measurable
      rw [lintegral_map hm2 hXm]
      simp_rw [hXapp]
      calc _ ≤ ENNReal.ofReal (Real.exp (2 * c ^ 2 * (2 * τ) ^ 2 * S.card * ‖y‖ ^ 2)) :=
            mgf_sum hmeas hind hτ hsg hmean S y c
        _ ≤ _ := by
            apply ENNReal.ofReal_le_ofReal
            apply Real.exp_le_exp.mpr
            apply mul_le_mul_of_nonneg_left hy
            positivity
    · have e : ∀ x, F (x, y) = 0 := fun x => by simp only [hF, if_neg hy]
      simp_rw [e]
      simp
  have : IsProbabilityMeasure (P.map (g j)) := Measure.isProbabilityMeasure_map (hmeas j).aemeasurable
  calc ∫⁻ y, ∫⁻ x, F (x, y) ∂(P.map X) ∂(P.map (g j))
      ≤ ∫⁻ _y, ENNReal.ofReal (Real.exp (2 * c ^ 2 * (2 * τ) ^ 2 * S.card * R)) ∂(P.map (g j)) :=
        lintegral_mono hinner
    _ = _ := by simp

/-- Markov step: from an exponential-moment bound to a tail bound. -/
lemma tail_of_mgf {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (A : Set Ω)
    (F : Ω → ℝ≥0∞) (hFm : Measurable F) (a K : ℝ)
    (hsub : A ⊆ {ω | ENNReal.ofReal (Real.exp a) ≤ F ω})
    (hK : ∫⁻ ω, F ω ∂P ≤ ENNReal.ofReal (Real.exp K)) :
    P A ≤ ENNReal.ofReal (Real.exp (K - a)) := by
  have hmk := mul_meas_ge_le_lintegral₀ (hFm.aemeasurable (μ := P)) (ENNReal.ofReal (Real.exp a))
  calc P A ≤ P {ω | ENNReal.ofReal (Real.exp a) ≤ F ω} := measure_mono hsub
    _ = ENNReal.ofReal (Real.exp (-a)) *
          (ENNReal.ofReal (Real.exp a) * P {ω | ENNReal.ofReal (Real.exp a) ≤ F ω}) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
          neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-a)) * ENNReal.ofReal (Real.exp K) := by
        gcongr
        exact hmk.trans hK
    _ = ENNReal.ofReal (Real.exp (K - a)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring

/-- Conditional sub-gaussian tail for `± ⟨∑_{l∈S} g_l, g_j⟩` on `{‖g_j‖² ≤ R}`. -/
lemma cond_tail {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n d : ℕ} {g : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hmeas : ∀ i, Measurable (g i))
    (hind : iIndepFun g P) {τ : ℝ} (hτ : 0 < τ)
    (hsg : ∀ i, HighDimProb.Deviations.subgaussianVectorNorm P (g i) ≤ ENNReal.ofReal τ)
    (hmean : ∀ i, ∫ ω, g i ω ∂P = 0) (S : Finset (Fin n)) (j : Fin n) (hj : j ∉ S)
    (R u c sgn : ℝ) (hc : 0 ≤ c) (hsgn : sgn ^ 2 = 1) :
    P {ω | u ≤ sgn * inner ℝ (∑ l ∈ S, g l ω) (g j ω) ∧ ‖g j ω‖ ^ 2 ≤ R} ≤
      ENNReal.ofReal (Real.exp (2 * c ^ 2 * (2 * τ) ^ 2 * S.card * R - c * u)) := by
  set F : Ω → ℝ≥0∞ := fun ω => if ‖g j ω‖ ^ 2 ≤ R then
      ENNReal.ofReal (Real.exp ((c * sgn) * inner ℝ (∑ l ∈ S, g l ω) (g j ω))) else 0 with hF
  have hFm : Measurable F := by
    apply Measurable.ite
    · exact measurableSet_le (by fun_prop) measurable_const
    · apply ENNReal.measurable_ofReal.comp
      apply Real.measurable_exp.comp
      apply Measurable.const_mul
      exact (Finset.measurable_sum S (fun l _ => hmeas l)).inner (hmeas j)
    · exact measurable_const
  apply tail_of_mgf _ F hFm (c * u)
  · intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    simp only [hF, if_pos hω.2]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hω.1 hc
    linarith [this]
  · have := cond_mgf hmeas hind hτ hsg hmean S j hj R (c * sgn)
    calc ∫⁻ ω, F ω ∂P ≤ _ := this
      _ = _ := by
          congr 2
          rw [mul_pow, hsgn, mul_one]

/-- Tail bound for the norm of one sub-gaussian vector, via a net. -/
lemma norm_tail {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X) {τ : ℝ} (hτ : 0 < τ)
    (h : HighDimProb.Deviations.subgaussianVectorNorm P X ≤ ENNReal.ofReal τ)
    (w : ℝ) (hw : 0 ≤ w) :
    P {ω | 4 * w ^ 2 < ‖X ω‖ ^ 2} ≤
      ENNReal.ofReal (5 ^ d * (Real.exp (-(w ^ 2 / (2 * τ) ^ 2)) * 2)) := by
  obtain ⟨N, hN1, hNc, hN⟩ := exists_half_net d
  set t : ℝ := 2 * τ with ht
  have ht0 : 0 < t := by positivity
  have hsub : {ω | 4 * w ^ 2 < ‖X ω‖ ^ 2} ⊆ ⋃ x ∈ N, {ω | w ^ 2 ≤ (inner ℝ (X ω) x) ^ 2} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_le] at hcon
    have hb : ∀ y ∈ N, inner ℝ (X ω) y ≤ w := by
      intro y hy
      have := hcon y hy
      have h2 : |inner ℝ (X ω) y| < |w| := sq_lt_sq.mp this
      rw [abs_of_nonneg hw] at h2
      exact le_trans (le_abs_self _) h2.le
    have := norm_le_of_net N hN (X ω) w hw hb
    have h3 : ‖X ω‖ ^ 2 ≤ (2 * w) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    nlinarith
  have htail : ∀ x ∈ N, P {ω | w ^ 2 ≤ (inner ℝ (X ω) x) ^ 2} ≤
      ENNReal.ofReal (Real.exp (-(w ^ 2 / t ^ 2)) * 2) := by
    intro x hx
    have hm := psi_moment (t := t) (hX.inner measurable_const) hτ (by linarith)
      (marginal_le h x (hN1 x hx))
    set F : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp ((inner ℝ (X ω) x) ^ 2 / t ^ 2))
      with hF
    have hFm : Measurable F := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (((hX.inner measurable_const).pow_const 2).div_const _))
    have hK : ∫⁻ ω, F ω ∂P ≤ ENNReal.ofReal (Real.exp (Real.log 2)) := by
      rw [Real.exp_log (by norm_num), hF,
        ← ofReal_integral_eq_lintegral_ofReal hm.1
          (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal hm.2
    have := tail_of_mgf (P := P) {ω | w ^ 2 ≤ (inner ℝ (X ω) x) ^ 2} F hFm (w ^ 2 / t ^ 2)
      (Real.log 2) (by
        intro ω hω
        simp only [Set.mem_setOf_eq] at hω ⊢
        simp only [hF]
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        exact div_le_div_of_nonneg_right hω (by positivity)) hK
    calc _ ≤ _ := this
      _ = _ := by
          rw [Real.exp_sub, Real.exp_log (by norm_num), Real.exp_neg]; ring_nf
  calc P {ω | 4 * w ^ 2 < ‖X ω‖ ^ 2} ≤ P (⋃ x ∈ N, {ω | w ^ 2 ≤ (inner ℝ (X ω) x) ^ 2}) :=
        measure_mono hsub
    _ ≤ ∑ x ∈ N, P {ω | w ^ 2 ≤ (inner ℝ (X ω) x) ^ 2} := measure_biUnion_finset_le N _
    _ ≤ ∑ _x ∈ N, ENNReal.ofReal (Real.exp (-(w ^ 2 / t ^ 2)) * 2) := Finset.sum_le_sum htail
    _ = ENNReal.ofReal (N.card * (Real.exp (-(w ^ 2 / t ^ 2)) * 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (p := (N.card : ℝ)) (by positivity),
          ENNReal.ofReal_natCast]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_right hNc (by positivity)

end Fa16

end

-- ===== P2det =====
section
open Matrix
open scoped Matrix.Norms.L2Operator

namespace Fa16
open HiddenIntSDP.OracleBound

lemma block_card' {n k : ℕ} (hk : 2 ≤ k) (sig : Fin n → Fin k) (hbal : Balanced n k sig)
    (a : Fin k) :
    ((Finset.univ.filter (fun i => sig i = a)).card : ℝ) = ell n k := by
  have h := hbal a
  have hk' : (k : ℝ) ≠ 0 := by positivity
  unfold ell
  rw [eq_div_iff hk']
  exact_mod_cast h

lemma ell_pos' {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k) : 0 < ell n k := by
  unfold ell; positivity

lemma frob_eq_trace {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) : frob A B = trace (Aᵀ * B) := by
  unfold frob
  simp only [trace, diag, mul_apply, transpose_apply]
  rw [Finset.sum_comm]

lemma Qm_apply {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k) (sig : Fin n → Fin k) (i j : Fin n) :
    (U sig * (U sig)ᵀ) i j = if sig i = sig j then 1 / ell n k else 0 := by
  have hl := ell_pos' hn hk
  have hs : (1 / Real.sqrt (ell n k)) * (1 / Real.sqrt (ell n k)) = 1 / ell n k := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hl.le]
  rw [mul_apply]
  simp only [transpose_apply, U, Fstar, Matrix.smul_apply, smul_eq_mul]
  by_cases h : sig i = sig j
  · rw [if_pos h, Finset.sum_eq_single (sig i)]
    · rw [if_pos rfl, if_pos h.symm, ← hs]; ring
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : sig i = a
    · have : sig j ≠ a := fun h' => h (ha.trans h'.symm)
      simp [this]
    · simp [ha]

lemma Qm_transpose {n k : ℕ} (sig : Fin n → Fin k) :
    (U sig * (U sig)ᵀ)ᵀ = U sig * (U sig)ᵀ := by
  rw [transpose_mul, transpose_transpose]

lemma Qm_idem {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k) (sig : Fin n → Fin k)
    (hbal : Balanced n k sig) :
    (U sig * (U sig)ᵀ) * (U sig * (U sig)ᵀ) = U sig * (U sig)ᵀ := by
  have hl' : ell n k ≠ 0 := (ell_pos' hn hk).ne'
  ext i j
  rw [mul_apply]
  simp only [Qm_apply hn hk]
  by_cases h : sig i = sig j
  · rw [if_pos h]
    have : ∀ l, (if sig i = sig l then 1 / ell n k else 0) *
        (if sig l = sig j then 1 / ell n k else 0)
        = if sig l = sig i then 1 / ell n k * (1 / ell n k) else 0 := by
      intro l
      by_cases hl : sig l = sig i
      · rw [if_pos hl.symm, if_pos (hl.trans h), if_pos hl]
      · rw [if_neg (Ne.symm hl), if_neg hl, zero_mul]
    rw [Finset.sum_congr rfl (fun l _ => this l), Finset.sum_ite, Finset.sum_const_zero,
      add_zero, Finset.sum_const, nsmul_eq_mul, block_card' hk sig hbal,
      ← mul_assoc, mul_one_div_cancel hl', one_mul]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hl : sig i = sig l
    · have : ¬ sig l = sig j := fun h' => h (hl.trans h')
      rw [if_neg this, mul_zero]
    · rw [if_neg hl, zero_mul]

lemma Ystar_eq {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k) (sig : Fin n → Fin k) :
    Ystar sig = ell n k • (U sig * (U sig)ᵀ) := by
  have hl' : ell n k ≠ 0 := (ell_pos' hn hk).ne'
  ext i j
  rw [Matrix.smul_apply, Qm_apply hn hk, smul_eq_mul]
  show (if sig i = sig j then (1 : ℝ) else 0) = _
  by_cases h : sig i = sig j
  · rw [if_pos h, if_pos h, mul_one_div_cancel hl']
  · rw [if_neg h, if_neg h, mul_zero]

lemma trace_vmv_gram {n d : ℕ} (w : Fin n → ℝ) (G : Matrix (Fin n) (Fin d) ℝ) :
    trace (vecMulVec w w * (G * Gᵀ)) = (Gᵀ *ᵥ w) ⬝ᵥ (Gᵀ *ᵥ w) := by
  rw [vecMulVec_mul, trace_vecMulVec, ← vecMul_vecMul, vecMul_transpose, dotProduct_mulVec,
    ← mulVec_transpose]

lemma dot_self_eq_norm_sq {m : ℕ} (z : Fin m → ℝ) :
    z ⬝ᵥ z = ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin m))‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, pow_two]

lemma gram_bound {n d : ℕ} (w : Fin n → ℝ) (G : Matrix (Fin n) (Fin d) ℝ) :
    trace (vecMulVec w w * (G * Gᵀ)) ≤ ‖G‖ ^ 2 * (w ⬝ᵥ w) := by
  rw [trace_vmv_gram]
  have h1 := Matrix.l2_opNorm_mulVec Gᵀ (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin n))
  have h2 : ‖Gᵀ‖ = ‖G‖ := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact Matrix.l2_opNorm_conjTranspose G
  rw [h2] at h1
  have e1 : (Gᵀ *ᵥ w) ⬝ᵥ (Gᵀ *ᵥ w) =
      ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (Gᵀ *ᵥ (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin n)))‖ ^ 2 := by
    rw [dot_self_eq_norm_sq]; rfl
  rw [e1, dot_self_eq_norm_sq w]
  have h0 : 0 ≤ ‖(EuclideanSpace.equiv (Fin d) ℝ).symm
      (Gᵀ *ᵥ (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin n)))‖ := norm_nonneg _
  calc _ ≤ (‖G‖ * ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin n))‖) ^ 2 :=
        pow_le_pow_left₀ h0 h1 2
    _ = _ := by ring

theorem prop2_det {n k d : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k) (sig : Fin n → Fin k)
    (hbal : Balanced n k sig) (g : Fin n → EuclideanSpace ℝ (Fin d))
    (Y : Matrix (Fin n) (Fin n) ℝ) (hY : SDPFeasible n k Y) :
    S2 sig g Y ≤ (gamma sig Y / ell n k) * ‖Gmat g‖ ^ 2 := by
  classical
  have hl := ell_pos' hn hk
  set Q := U sig * (U sig)ᵀ with hQ
  set G := Gmat g with hG
  set A : Matrix (Fin n) (Fin n) ℝ := 1 - Q with hA
  have hQt : Qᵀ = Q := Qm_transpose sig
  have hQQ : Q * Q = Q := Qm_idem hn hk sig hbal
  have hAt : Aᵀ = A := by rw [hA, transpose_sub, transpose_one, hQt]
  have hAQ : A * Q = 0 := by rw [hA, sub_mul, one_mul, hQQ, sub_self]
  have hQA : Q * A = 0 := by rw [hA, mul_sub, mul_one, hQQ, sub_self]
  have hAA : A * A = A := by
    rw [show A * A = (1 - Q) * A from rfl, sub_mul, one_mul, hQA, sub_zero]
  have hYt : Yᵀ = Y := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hY.2.2.1.1
  have hYst : (Ystar sig)ᵀ = Ystar sig := by
    ext i j; simp [Ystar, transpose_apply, eq_comm]
  have hPT : G * Gᵀ - PT sig (G * Gᵀ) = A * (G * Gᵀ) * A := by
    show G * Gᵀ - (Q * (G * Gᵀ) + (G * Gᵀ) * Q - Q * (G * Gᵀ) * Q) = A * (G * Gᵀ) * A
    rw [hA]; noncomm_ring
  have h1 : S2 sig g Y = frob (Y - Ystar sig) (G * Gᵀ - PT sig (G * Gᵀ)) := rfl
  have hYs : Ystar sig = ell n k • Q := Ystar_eq hn hk sig
  have hQij : ∀ i j, Q i j = if sig i = sig j then 1 / ell n k else 0 :=
    fun i j => Qm_apply hn hk sig i j
  rw [hPT] at h1
  clear_value A Q G
  have hS2 : S2 sig g Y = trace (A * Y * A * (G * Gᵀ)) := by
    rw [h1, frob_eq_trace, transpose_sub, hYt, hYst]
    rw [show (Y - Ystar sig) * (A * (G * Gᵀ) * A) = ((Y - Ystar sig) * A * (G * Gᵀ)) * A by
        simp only [Matrix.mul_assoc], trace_mul_comm,
      show A * ((Y - Ystar sig) * A * (G * Gᵀ)) = (A * (Y - Ystar sig) * A) * (G * Gᵀ) by
        simp only [Matrix.mul_assoc]]
    rw [Matrix.mul_sub, Matrix.sub_mul, hYs, Matrix.mul_smul, Matrix.smul_mul, hAQ,
      Matrix.zero_mul, smul_zero, sub_zero]
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hY.2.2.1
  simp only [star_trivial] at hv
  have hvA : ∀ u : Fin n → ℝ, u ᵥ* A = A *ᵥ u := fun u => by
    rw [← mulVec_transpose, hAt]
  have hAYA : A * Y * A = ∑ r, vecMulVec (A *ᵥ v r) (A *ᵥ v r) := by
    rw [hv, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_vecMulVec, vecMulVec_mul, hvA]
  -- trace identities
  have htrY : trace Y = n := by
    simp [trace, hY.2.1]
  set T : ℝ := ∑ i, ∑ j, (if sig i = sig j then Y i j else 0) with hT
  have htrQY : trace (Q * Y) = T / ell n k := by
    rw [hT, Finset.sum_div]
    simp only [trace, diag, mul_apply, hQij]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hy : Y j i = Y i j := by
      have := congrFun (congrFun hYt i) j
      simpa [transpose_apply] using this
    by_cases h : sig i = sig j
    · rw [if_pos h, if_pos h, hy]; ring
    · rw [if_neg h, if_neg h, zero_mul, zero_div]
  have htrA : trace (A * Y * A) = n - T / ell n k := by
    rw [trace_mul_cycle, hAA, hA, Matrix.sub_mul, Matrix.one_mul, trace_sub, htrY, htrQY]
  have hgam : (n : ℝ) * ell n k - T ≤ gamma sig Y := by
    have hrow : ∀ i : Fin n, ∑ j, (if sig i = sig j then (1 : ℝ) else 0) = ell n k := by
      intro i
      rw [Finset.sum_boole]
      have : (Finset.univ.filter (fun j => sig i = sig j)) =
          (Finset.univ.filter (fun j => sig j = sig i)) := by
        ext j; simp [eq_comm]
      rw [this, block_card' hk sig hbal]
    have hsum : (n : ℝ) * ell n k - T =
        ∑ i, ∑ j, (if sig i = sig j then 1 - Y i j else 0) := by
      have : ∀ i : Fin n, ∑ j, (if sig i = sig j then 1 - Y i j else 0) =
          ell n k - ∑ j, (if sig i = sig j then Y i j else 0) := by
        intro i
        rw [← hrow i, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_sub_distrib, hT]
      simp
    rw [hsum]
    unfold gamma l1
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases h : sig i = sig j
    · rw [if_pos h]
      have : Ystar sig i j = 1 := by simp [Ystar, h]
      rw [Matrix.sub_apply, this]
      rw [abs_sub_comm]; exact le_abs_self _
    · rw [if_neg h]; exact abs_nonneg _
  rw [hS2, hAYA, Finset.sum_mul, trace_sum]
  have hle : ∑ r, trace (vecMulVec (A *ᵥ v r) (A *ᵥ v r) * (G * Gᵀ)) ≤
      ∑ r, ‖G‖ ^ 2 * ((A *ᵥ v r) ⬝ᵥ (A *ᵥ v r)) :=
    Finset.sum_le_sum fun r _ => gram_bound _ _
  have htr2 : ∑ r, (A *ᵥ v r) ⬝ᵥ (A *ᵥ v r) = n - T / ell n k := by
    rw [← htrA, hAYA, trace_sum]
    simp only [trace_vecMulVec]
  rw [← Finset.mul_sum, htr2] at hle
  have hG0 : 0 ≤ ‖G‖ ^ 2 := sq_nonneg _
  have hfin : (n : ℝ) - T / ell n k ≤ gamma sig Y / ell n k := by
    have : (n : ℝ) - T / ell n k = ((n : ℝ) * ell n k - T) / ell n k := by
      field_simp
    rw [this]
    exact div_le_div_of_nonneg_right hgam hl.le
  calc _ ≤ ‖G‖ ^ 2 * ((n : ℝ) - T / ell n k) := hle
    _ ≤ ‖G‖ ^ 2 * (gamma sig Y / ell n k) := mul_le_mul_of_nonneg_left hfin hG0
    _ = _ := by ring

end Fa16

end

-- ===== P1c =====
section
open Matrix

namespace Fa16
open HiddenIntSDP.OracleBound

/-- `Hsum sig g a j = ∑_{l : sig l = a} ⟨g_l, g_j⟩`. -/
noncomputable def Hsum {n k d : ℕ} (sig : Fin n → Fin k) (g : Fin n → EuclideanSpace ℝ (Fin d))
    (a : Fin k) (j : Fin n) : ℝ :=
  ∑ l ∈ Finset.univ.filter (fun l => sig l = a), inner ℝ (g l) (g j)

lemma gram_apply {n d : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    (Gmat g * (Gmat g)ᵀ) i j = inner ℝ (g i) (g j) := by
  simp only [Gmat, mul_apply, transpose_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, star_trivial]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

lemma QM_apply {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k) (sig : Fin n → Fin k)
    (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    ((U sig * (U sig)ᵀ) * M) i j =
      (1 / ell n k) * ∑ l ∈ Finset.univ.filter (fun l => sig l = sig i), M l j := by
  rw [mul_apply]
  simp only [Qm_apply hn hk]
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : sig i = sig l
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h), zero_mul]

lemma MQ_apply {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k) (sig : Fin n → Fin k)
    (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (M * (U sig * (U sig)ᵀ)) i j =
      (1 / ell n k) * ∑ l ∈ Finset.univ.filter (fun l => sig l = sig j), M i l := by
  rw [mul_apply]
  simp only [Qm_apply hn hk]
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : sig l = sig j
  · rw [if_pos h, if_pos h, mul_comm]
  · rw [if_neg h, if_neg h, mul_zero]

theorem S1_le {n k d : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k) (sig : Fin n → Fin k)
    (hbal : Balanced n k sig) (g : Fin n → EuclideanSpace ℝ (Fin d))
    (Y : Matrix (Fin n) (Fin n) ℝ) (B : ℝ) (hB : ∀ a j, |Hsum sig g a j| ≤ B) :
    S1 sig g Y ≤ gamma sig Y * (3 * (B / ell n k)) := by
  have hl := ell_pos' hn hk
  set M := Gmat g * (Gmat g)ᵀ with hM
  set Q := U sig * (U sig)ᵀ with hQ
  have hS1 : S1 sig g Y = frob (Y - Ystar sig) (Q * M + M * Q - Q * M * Q) := rfl
  have hQMb : ∀ i j, |(Q * M) i j| ≤ B / ell n k := by
    intro i j
    rw [hQ, QM_apply hn hk sig M i j]
    have : ∑ l ∈ Finset.univ.filter (fun l => sig l = sig i), M l j = Hsum sig g (sig i) j := by
      unfold Hsum
      exact Finset.sum_congr rfl fun l _ => gram_apply g l j
    rw [this, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / ell n k)]
    calc 1 / ell n k * |Hsum sig g (sig i) j| ≤ 1 / ell n k * B :=
          mul_le_mul_of_nonneg_left (hB _ _) (by positivity)
      _ = B / ell n k := by ring
  have hMQb : ∀ i j, |(M * Q) i j| ≤ B / ell n k := by
    intro i j
    rw [hQ, MQ_apply hn hk sig M i j]
    have : ∑ l ∈ Finset.univ.filter (fun l => sig l = sig j), M i l = Hsum sig g (sig j) i := by
      unfold Hsum
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hM, gram_apply g i l, real_inner_comm]
    rw [this, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / ell n k)]
    calc 1 / ell n k * |Hsum sig g (sig j) i| ≤ 1 / ell n k * B :=
          mul_le_mul_of_nonneg_left (hB _ _) (by positivity)
      _ = B / ell n k := by ring
  have hQMQb : ∀ i j, |(Q * M * Q) i j| ≤ B / ell n k := by
    intro i j
    rw [hQ, MQ_apply hn hk sig (U sig * (U sig)ᵀ * M) i j, ← hQ, abs_mul,
      abs_of_pos (by positivity : (0:ℝ) < 1 / ell n k)]
    have h1 : |∑ l ∈ Finset.univ.filter (fun l => sig l = sig j), (Q * M) i l| ≤
        ∑ _l ∈ Finset.univ.filter (fun l => sig l = sig j), B / ell n k :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => hQMb i l)
    rw [Finset.sum_const, nsmul_eq_mul, block_card' hk sig hbal] at h1
    calc 1 / ell n k * |∑ l ∈ Finset.univ.filter (fun l => sig l = sig j), (Q * M) i l|
        ≤ 1 / ell n k * (ell n k * (B / ell n k)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = B / ell n k := by field_simp
  have hPTb : ∀ i j, |(Q * M + M * Q - Q * M * Q) i j| ≤ 3 * (B / ell n k) := by
    intro i j
    rw [Matrix.sub_apply, Matrix.add_apply]
    have h1 := abs_le.mp (hQMb i j)
    have h2 := abs_le.mp (hMQb i j)
    have h3 := abs_le.mp (hQMQb i j)
    rw [abs_le]
    constructor
    · linarith [h1.1, h2.1, h3.2]
    · linarith [h1.2, h2.2, h3.1]
  rw [hS1]
  unfold frob gamma l1
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  calc (Y - Ystar sig) i j * (Q * M + M * Q - Q * M * Q) i j
      ≤ |(Y - Ystar sig) i j * (Q * M + M * Q - Q * M * Q) i j| := le_abs_self _
    _ = |(Y - Ystar sig) i j| * |(Q * M + M * Q - Q * M * Q) i j| := abs_mul _ _
    _ ≤ |(Y - Ystar sig) i j| * (3 * (B / ell n k)) :=
        mul_le_mul_of_nonneg_left (hPTb i j) (abs_nonneg _)

end Fa16

end

-- ===== P1d =====
section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Fa16
open HiddenIntSDP.OracleBound

lemma Hsum_split {n k d : ℕ} (sig : Fin n → Fin k) (g : Fin n → EuclideanSpace ℝ (Fin d))
    (a : Fin k) (j : Fin n) :
    Hsum sig g a j = (if sig j = a then ‖g j‖ ^ 2 else 0) +
      inner ℝ (∑ l ∈ (Finset.univ.filter (fun l => sig l = a)).erase j, g l) (g j) := by
  unfold Hsum
  rw [sum_inner]
  by_cases h : sig j = a
  · rw [if_pos h, ← Finset.add_sum_erase _ _
      (by simp [h] : j ∈ Finset.univ.filter (fun l => sig l = a)), real_inner_self_eq_norm_sq]
  · rw [if_neg h, zero_add, Finset.erase_eq_of_notMem (by simp [h])]

lemma num_norm (d : ℕ) (L : ℝ) :
    (5 : ℝ) ^ d * (Real.exp (-(2 * d + 1 + 11 * L)) * 2) ≤ Real.exp (-(11 * L)) := by
  have h5 : (5 : ℝ) * Real.exp (-2) ≤ 1 := by
    have : (5 : ℝ) ≤ Real.exp 2 := by
      have := Real.quadratic_le_exp_of_nonneg (x := 2) (by norm_num)
      norm_num at this; linarith
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos 2)]; linarith
  have he : (2 : ℝ) * Real.exp (-1) ≤ 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos 1)]; linarith
  have hsplit : Real.exp (-(2 * d + 1 + 11 * L)) =
      Real.exp (-2) ^ d * Real.exp (-1) * Real.exp (-(11 * L)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [hsplit]
  have hA : (5 : ℝ) ^ d * Real.exp (-2) ^ d ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by positivity) h5
  calc (5 : ℝ) ^ d * (Real.exp (-2) ^ d * Real.exp (-1) * Real.exp (-(11 * L)) * 2)
      = ((5 : ℝ) ^ d * Real.exp (-2) ^ d) * (2 * Real.exp (-1)) * Real.exp (-(11 * L)) := by
        ring
    _ ≤ 1 * 1 * Real.exp (-(11 * L)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hA he (by positivity) zero_le_one)
          (Real.exp_pos _).le
    _ = Real.exp (-(11 * L)) := by ring

lemma ennreal_combo (n k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (n : ℝ≥0∞) * (ENNReal.ofReal x + k * (ENNReal.ofReal x + ENNReal.ofReal x)) =
      ENNReal.ofReal (n * (x + k * (x + x))) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add hx (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add hx hx, ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast]

lemma k_le_n {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k) (sig : Fin n → Fin k)
    (hbal : Balanced n k sig) : k ≤ n := by
  have hb := hbal ⟨0, by omega⟩
  set c := (Finset.univ.filter (fun i => sig i = ⟨0, by omega⟩)).card
  have hc : 1 ≤ c := by
    by_contra h
    have : c = 0 := by omega
    rw [this, zero_mul] at hb
    omega
  calc k = 1 * k := (one_mul k).symm
    _ ≤ c * k := Nat.mul_le_mul_right k hc
    _ = n := hb

theorem prop1_prob (n k d : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (sig : Fin n → Fin k)
    (hbal : Balanced n k sig)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (τ : ℝ) (hτ : 0 < τ)
    (hmeas : ∀ i, Measurable (g i)) (hind : iIndepFun g P)
    (hmean : ∀ i, ∫ ω, g i ω ∂P = 0)
    (hsg : ∀ i, HighDimProb.Deviations.subgaussianVectorNorm P (g i) ≤ ENNReal.ofReal τ)
    (R u : ℝ) (hR : R = 4 * (2 * τ) ^ 2 * (2 * d + 1 + 11 * Real.log n))
    (hu0 : 0 ≤ u) (hu : 88 * (2 * τ) ^ 2 * ell n k * R * Real.log n ≤ u ^ 2) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - (n : ℝ) ^ (-(8 : ℝ)) ≤ (P E).toReal ∧
      ∀ ω ∈ E, ∀ a j, |Hsum sig (fun i => g i ω) a j| ≤ R + u := by
  classical
  set L := Real.log n with hLdef
  have hn0 : (0 : ℝ) < n := by
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hn0]
    have := Real.exp_one_lt_d9
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hl := ell_pos' hn hk
  set t : ℝ := 2 * τ with ht
  have ht0 : 0 < t := by positivity
  have hZ0 : 0 < 2 * (d : ℝ) + 1 + 11 * L := by positivity
  have hRpos : 0 < R := by rw [hR]; positivity
  set w := Real.sqrt (t ^ 2 * (2 * d + 1 + 11 * L)) with hw
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hw2 : w ^ 2 = t ^ 2 * (2 * d + 1 + 11 * L) := Real.sq_sqrt (by positivity)
  have h4w : 4 * w ^ 2 = R := by rw [hw2, hR]; ring
  set K : ℝ := 2 * t ^ 2 * ell n k * R with hK
  have hKpos : 0 < K := by positivity
  set c : ℝ := u / (2 * K) with hc
  have hc0 : 0 ≤ c := by positivity
  -- the exponent bound
  have hexp : ∀ m : ℝ, 0 ≤ m → m ≤ ell n k →
      2 * c ^ 2 * (2 * τ) ^ 2 * m * R - c * u ≤ -(11 * L) := by
    intro m hm0 hm
    have h1 : 2 * c ^ 2 * (2 * τ) ^ 2 * m * R ≤ c ^ 2 * K := by
      have e : c ^ 2 * K = 2 * c ^ 2 * (2 * τ) ^ 2 * ell n k * R := by rw [hK, ht]; ring
      rw [e]
      have : 0 ≤ 2 * c ^ 2 * (2 * τ) ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm this) hRpos.le
    have h2 : c ^ 2 * K - c * u = -(u ^ 2 / (4 * K)) := by
      rw [hc]; field_simp; ring
    have h3 : 11 * L ≤ u ^ 2 / (4 * K) := by
      rw [le_div_iff₀ (by positivity)]
      have e : 11 * L * (4 * K) = 88 * (2 * τ) ^ 2 * ell n k * R * L := by rw [hK, ht]; ring
      rw [e]; exact hu
    linarith
  -- index sets
  set S : Fin k → Fin n → Finset (Fin n) := fun a j =>
    (Finset.univ.filter (fun l => sig l = a)).erase j with hS
  have hSj : ∀ a j, j ∉ S a j := fun a j => Finset.notMem_erase j _
  have hScard : ∀ a j, ((S a j).card : ℝ) ≤ ell n k := by
    intro a j
    rw [← block_card' hk sig hbal a]
    exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)
  set X : Fin k → Fin n → Ω → EuclideanSpace ℝ (Fin d) := fun a j ω => ∑ l ∈ S a j, g l ω
    with hX
  have hXm : ∀ a j, Measurable (X a j) := fun a j =>
    Finset.measurable_sum (S a j) (fun l _ => hmeas l)
  -- the good event
  set E : Set Ω := ⋂ j, ({ω | ‖g j ω‖ ^ 2 ≤ R} ∩
      ⋂ a, {ω | |inner ℝ (X a j ω) (g j ω)| < u}) with hE
  have hEm : MeasurableSet E := by
    refine MeasurableSet.iInter fun j => MeasurableSet.inter ?_ (MeasurableSet.iInter fun a => ?_)
    · exact measurableSet_le ((hmeas j).norm.pow_const 2) measurable_const
    · exact measurableSet_lt (((hXm a j).inner (hmeas j)).abs) measurable_const
  -- bad events
  set A1 : Fin n → Set Ω := fun j => {ω | 4 * w ^ 2 < ‖g j ω‖ ^ 2} with hA1
  set A2 : Fin k → Fin n → ℝ → Set Ω := fun a j s =>
    {ω | u ≤ s * inner ℝ (∑ l ∈ S a j, g l ω) (g j ω) ∧ ‖g j ω‖ ^ 2 ≤ R} with hA2
  set e : ℝ := Real.exp (-(11 * L)) with he
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hPA1 : ∀ j, P (A1 j) ≤ ENNReal.ofReal e := by
    intro j
    calc P (A1 j) ≤ ENNReal.ofReal (5 ^ d * (Real.exp (-(w ^ 2 / (2 * τ) ^ 2)) * 2)) :=
          norm_tail (hmeas j) hτ (hsg j) w hw0
      _ ≤ ENNReal.ofReal e := by
          apply ENNReal.ofReal_le_ofReal
          have : w ^ 2 / (2 * τ) ^ 2 = 2 * d + 1 + 11 * L := by
            rw [hw2, ← ht]; field_simp
          rw [this]
          exact num_norm d L
  have hPA2 : ∀ a j (s : ℝ), s ^ 2 = 1 → P (A2 a j s) ≤ ENNReal.ofReal e := by
    intro a j s hs
    calc P (A2 a j s) ≤ ENNReal.ofReal (Real.exp (2 * c ^ 2 * (2 * τ) ^ 2 * (S a j).card * R
          - c * u)) :=
          cond_tail hmeas hind hτ hsg hmean (S a j) j (hSj a j) R u c s hc0 hs
      _ ≤ ENNReal.ofReal e := by
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          exact hexp _ (Nat.cast_nonneg _) (hScard a j)
  -- complement
  have hsub : Eᶜ ⊆ ⋃ j, (A1 j ∪ ⋃ a, (A2 a j 1 ∪ A2 a j (-1))) := by
    intro ω hω
    simp only [hE, Set.mem_compl_iff, Set.mem_iInter, Set.mem_inter_iff, Set.mem_setOf_eq,
      not_forall] at hω
    obtain ⟨j, hj⟩ := hω
    simp only [Set.mem_iUnion, Set.mem_union, hA1, hA2, Set.mem_setOf_eq]
    refine ⟨j, ?_⟩
    by_cases hR' : ‖g j ω‖ ^ 2 ≤ R
    · have : ∃ a, ¬ |inner ℝ (X a j ω) (g j ω)| < u := by
        by_contra hcon
        push Not at hcon
        exact hj ⟨hR', hcon⟩
      obtain ⟨a, ha⟩ := this
      push Not at ha
      right
      refine ⟨a, ?_⟩
      rcases le_abs.mp ha with h | h
      · left; exact ⟨by simpa [hX] using h, hR'⟩
      · right; exact ⟨by simpa [hX] using h, hR'⟩
    · left
      push Not at hR'
      rw [h4w]; exact hR'
  have hPc : P Eᶜ ≤ ENNReal.ofReal (Real.exp (-(8 * L))) := by
    calc P Eᶜ ≤ P (⋃ j, (A1 j ∪ ⋃ a, (A2 a j 1 ∪ A2 a j (-1)))) := measure_mono hsub
      _ ≤ ∑ j, P (A1 j ∪ ⋃ a, (A2 a j 1 ∪ A2 a j (-1))) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _j : Fin n, (ENNReal.ofReal e + (k : ℝ≥0∞) * (ENNReal.ofReal e + ENNReal.ofReal e)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine (measure_union_le _ _).trans (add_le_add (hPA1 j) ?_)
          refine (measure_iUnion_fintype_le _ _).trans ?_
          calc ∑ a, P (A2 a j 1 ∪ A2 a j (-1))
              ≤ ∑ _a : Fin k, (ENNReal.ofReal e + ENNReal.ofReal e) :=
                Finset.sum_le_sum fun a _ => (measure_union_le _ _).trans
                  (add_le_add (hPA2 a j 1 (by norm_num)) (hPA2 a j (-1) (by norm_num)))
            _ = (k : ℝ≥0∞) * (ENNReal.ofReal e + ENNReal.ofReal e) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (n : ℝ≥0∞) * (ENNReal.ofReal e + (k : ℝ≥0∞) * (ENNReal.ofReal e + ENNReal.ofReal e)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ENNReal.ofReal (n * (e + k * (e + e))) := ennreal_combo n k e he0
      _ ≤ ENNReal.ofReal (Real.exp (-(8 * L))) := by
          apply ENNReal.ofReal_le_ofReal
          have hkn : (k : ℝ) ≤ n := by exact_mod_cast k_le_n hn hk sig hbal
          have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
          have h3' : (1 : ℝ) + 2 * k ≤ (n : ℝ) ^ 2 := by nlinarith
          have h3 : (n : ℝ) * (1 + 2 * k) ≤ (n : ℝ) ^ 3 := by
            calc (n : ℝ) * (1 + 2 * k) ≤ (n : ℝ) * (n : ℝ) ^ 2 :=
                  mul_le_mul_of_nonneg_left h3' hn0.le
              _ = (n : ℝ) ^ 3 := by ring
          have hn3 : (n : ℝ) ^ 3 = Real.exp (3 * L) := by
            rw [hLdef, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul,
              Real.exp_log hn0]
          calc (n : ℝ) * (e + k * (e + e)) = (n : ℝ) * (1 + 2 * k) * e := by ring
            _ ≤ (n : ℝ) ^ 3 * e := mul_le_mul_of_nonneg_right h3 he0
            _ = Real.exp (-(8 * L)) := by
                rw [hn3, he, ← Real.exp_add]; congr 1; ring
  refine ⟨E, hEm, ?_, ?_⟩
  · have h1 : (P E).toReal + (P Eᶜ).toReal = 1 := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        measure_add_measure_compl hEm, measure_univ, ENNReal.toReal_one]
    have h2 : (P Eᶜ).toReal ≤ Real.exp (-(8 * L)) :=
      ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hPc
    have h3 : (n : ℝ) ^ (-(8 : ℝ)) = Real.exp (-(8 * L)) := by
      rw [Real.rpow_def_of_pos hn0, hLdef]; congr 1; ring
    rw [h3]; linarith
  · intro ω hω a j
    simp only [hE, Set.mem_iInter, Set.mem_inter_iff, Set.mem_setOf_eq] at hω
    obtain ⟨hR', hX'⟩ := hω j
    rw [Hsum_split]
    have hb1 : |(if sig j = a then ‖g j ω‖ ^ 2 else 0)| ≤ R := by
      split_ifs
      · rw [abs_of_nonneg (sq_nonneg _)]; exact hR'
      · rw [abs_zero]; exact hRpos.le
    have hb2 : |inner ℝ (∑ l ∈ (Finset.univ.filter (fun l => sig l = a)).erase j, g l ω)
        (g j ω)| ≤ u := (hX' a).le
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ R + u := add_le_add hb1 hb2

end Fa16

end

open HiddenIntSDP.OracleBound

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (n k d : ℕ), 4 ≤ n → 2 ≤ k →
    ∀ (mu : Fin k → EuclideanSpace ℝ (Fin d)) (sig : Fin n → Fin k), Balanced n k sig →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (g : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (τ : ℝ), 0 < τ →
      (∀ i, Measurable (g i)) → ProbabilityTheory.iIndepFun g P →
      (∀ i, ∫ ω, g i ω ∂P = 0) →
      (∀ i, HighDimProb.Deviations.subgaussianVectorNorm P (g i) ≤ ENNReal.ofReal τ) →
      C * (Real.sqrt ((k * d / n : ℝ) * Real.log n) +
        Real.sqrt ((k : ℝ) / n) * Real.log n + k * d / n) ≤ (minSep mu / τ) ^ 2 →
      ∃ E : Set Ω, MeasurableSet E ∧
        1 - (n : ℝ) ^ (-(8 : ℝ)) ≤ (P E).toReal ∧
        ∀ ω ∈ E, ∀ Y : Matrix (Fin n) (Fin n) ℝ,
          IsSDPOpt n k (distMat (fun i => mu (sig i) + g i ω)) Y →
          S1 sig (fun i => g i ω) Y ≤
            (1 / 100 : ℝ) * minSep mu ^ 2 * gamma sig Y := by
  refine ⟨150000, by norm_num, ?_⟩
  intro n k d hn hk mu sig hbal Ω _ P _ g τ hτ hmeas hind hmean hsg hsnr
  set L := Real.log n with hLdef
  set Ψ := Real.sqrt ((k * d / n : ℝ) * L) + Real.sqrt ((k : ℝ) / n) * L + k * d / n with hΨ
  have hn0 : (0 : ℝ) < n := by
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hk0 : (0 : ℝ) < k := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hn0]
    have := Real.exp_one_lt_d9
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hL0 : 0 ≤ L := by linarith
  have hl := Fa16.ell_pos' hn hk
  have hlk : ell n k * ((k : ℝ) / n) = 1 := by unfold ell; field_simp
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast Fa16.k_le_n hn hk sig hbal
  have hkn0 : 0 ≤ (k : ℝ) / n := by positivity
  have hkn1 : (k : ℝ) / n ≤ 1 := by rw [div_le_one hn0]; exact hkn
  have ha0 : 0 ≤ Real.sqrt ((k * d / n : ℝ) * L) := Real.sqrt_nonneg _
  have hb0 : 0 ≤ Real.sqrt ((k : ℝ) / n) * L := mul_nonneg (Real.sqrt_nonneg _) hL0
  have hc0 : 0 ≤ (k * d / n : ℝ) := by positivity
  have hΨ0 : 0 ≤ Ψ := by rw [hΨ]; linarith
  have hlΨd : (d : ℝ) ≤ ell n k * Ψ := by
    have h1 : (k * d / n : ℝ) ≤ Ψ := by rw [hΨ]; linarith
    calc (d : ℝ) = ell n k * (k * d / n : ℝ) := by unfold ell; field_simp
      _ ≤ ell n k * Ψ := mul_le_mul_of_nonneg_left h1 hl.le
  have hlΨL : L ≤ ell n k * Ψ := by
    have hsq : (k : ℝ) / n ≤ Real.sqrt ((k : ℝ) / n) := by
      calc (k : ℝ) / n = Real.sqrt (((k : ℝ) / n) ^ 2) := (Real.sqrt_sq hkn0).symm
        _ ≤ Real.sqrt ((k : ℝ) / n) := Real.sqrt_le_sqrt (by nlinarith)
    have h1 : (k : ℝ) / n * L ≤ Ψ := by
      have := mul_le_mul_of_nonneg_right hsq hL0
      rw [hΨ]; linarith
    calc L = ell n k * ((k : ℝ) / n * L) := by rw [← mul_assoc, hlk, one_mul]
      _ ≤ ell n k * Ψ := mul_le_mul_of_nonneg_left h1 hl.le
  have hΨsq : (k * d / n : ℝ) * L + (k : ℝ) / n * L ^ 2 ≤ Ψ ^ 2 := by
    have e1 : Real.sqrt ((k * d / n : ℝ) * L) ^ 2 = (k * d / n : ℝ) * L :=
      Real.sq_sqrt (mul_nonneg hc0 hL0)
    have e2 : (Real.sqrt ((k : ℝ) / n) * L) ^ 2 = (k : ℝ) / n * L ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hkn0]
    rw [← e1, ← e2, hΨ]
    nlinarith [mul_nonneg ha0 hb0, mul_nonneg ha0 hc0, mul_nonneg hb0 hc0]
  set R : ℝ := 4 * (2 * τ) ^ 2 * (2 * d + 1 + 11 * L) with hR
  set u : ℝ := 260 * τ ^ 2 * (ell n k * Ψ) with hu
  have hu0 : 0 ≤ u := by rw [hu]; have := mul_nonneg hl.le hΨ0; positivity
  have hA : ell n k ^ 2 * ((k * d / n : ℝ) * L + (k : ℝ) / n * L ^ 2) =
      ell n k * (d * L + L ^ 2) := by
    unfold ell; field_simp
  have hτ4 : 0 ≤ τ ^ 4 := by positivity
  have hu2 : 88 * (2 * τ) ^ 2 * ell n k * R * L ≤ u ^ 2 := by
    have hX0 : 0 ≤ ell n k * (d * L + L ^ 2) := by positivity
    have hq : (2 * d + 1 + 11 * L) * L ≤ 12 * (d * L + L ^ 2) := by nlinarith
    calc 88 * (2 * τ) ^ 2 * ell n k * R * L
        = 5632 * τ ^ 4 * ell n k * ((2 * d + 1 + 11 * L) * L) := by rw [hR]; ring
      _ ≤ 5632 * τ ^ 4 * ell n k * (12 * (d * L + L ^ 2)) :=
          mul_le_mul_of_nonneg_left hq (by positivity)
      _ = 67584 * τ ^ 4 * (ell n k * (d * L + L ^ 2)) := by ring
      _ ≤ 67600 * τ ^ 4 * (ell n k * (d * L + L ^ 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hτ4) hX0
      _ = 67600 * τ ^ 4 * (ell n k ^ 2 * ((k * d / n : ℝ) * L + (k : ℝ) / n * L ^ 2)) := by
          rw [hA]
      _ ≤ 67600 * τ ^ 4 * (ell n k ^ 2 * Ψ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΨsq (by positivity))
            (by positivity)
      _ = u ^ 2 := by rw [hu]; ring
  obtain ⟨E, hEm, hPE, hEb⟩ := Fa16.prop1_prob n k d hn hk sig hbal Ω P g τ hτ hmeas hind
    hmean hsg R u hR hu0 hu2
  refine ⟨E, hEm, hPE, fun ω hω Y _ => ?_⟩
  have hS1 := Fa16.S1_le hn hk sig hbal (fun i => g i ω) Y (R + u) (hEb ω hω)
  have hγ : 0 ≤ gamma sig Y := by
    unfold gamma l1
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hRu : R + u ≤ 484 * τ ^ 2 * (ell n k * Ψ) := by
    have hZ : 2 * (d : ℝ) + 1 + 11 * L ≤ 14 * (ell n k * Ψ) := by linarith
    calc R + u = 16 * τ ^ 2 * (2 * d + 1 + 11 * L) + 260 * τ ^ 2 * (ell n k * Ψ) := by
          rw [hR, hu]; ring
      _ ≤ 16 * τ ^ 2 * (14 * (ell n k * Ψ)) + 260 * τ ^ 2 * (ell n k * Ψ) :=
          add_le_add_left (mul_le_mul_of_nonneg_left hZ (by positivity)) _
      _ = 484 * τ ^ 2 * (ell n k * Ψ) := by ring
  have hsep : 150000 * Ψ * τ ^ 2 ≤ minSep mu ^ 2 := by
    have h1 : (minSep mu / τ) ^ 2 * τ ^ 2 = minSep mu ^ 2 := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hτ.ne')]
    rw [← h1]
    exact mul_le_mul_of_nonneg_right hsnr (sq_nonneg _)
  have hdiv : (R + u) / ell n k ≤ 484 * (τ ^ 2 * Ψ) := by
    rw [div_le_iff₀ hl]
    calc R + u ≤ 484 * τ ^ 2 * (ell n k * Ψ) := hRu
      _ = 484 * (τ ^ 2 * Ψ) * ell n k := by ring
  have hτΨ : 0 ≤ τ ^ 2 * Ψ := by positivity
  have hsep' : 150000 * (τ ^ 2 * Ψ) ≤ minSep mu ^ 2 := by
    calc 150000 * (τ ^ 2 * Ψ) = 150000 * Ψ * τ ^ 2 := by ring
      _ ≤ _ := hsep
  have hfin : 3 * ((R + u) / ell n k) ≤ minSep mu ^ 2 / 100 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith
  calc S1 sig (fun i => g i ω) Y ≤ gamma sig Y * (3 * ((R + u) / ell n k)) := hS1
    _ ≤ gamma sig Y * (minSep mu ^ 2 / 100) := mul_le_mul_of_nonneg_left hfin hγ
    _ = 1 / 100 * minSep mu ^ 2 * gamma sig Y := by ring
