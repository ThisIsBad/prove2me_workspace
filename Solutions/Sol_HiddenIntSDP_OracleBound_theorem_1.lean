import Mathlib
import Definitions.Def_HighDimProb_Deviations_SubgaussianVectorNorm_v2
import Definitions.Def_HiddenIntSDP_OracleBound_Model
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

-- ===== P2prob =====
section
open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix.Norms.L2Operator ENNReal

namespace Fa16
open HiddenIntSDP.OracleBound

lemma gmat_mulVec {n d : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    (Gmat g *ᵥ x) i = inner ℝ (g i) x := by
  simp [Gmat, Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct, mul_comm]

lemma norm_equiv_symm_sq {n : ℕ} (v : Fin n → ℝ) :
    ‖(EuclideanSpace.equiv (Fin n) ℝ).symm v‖ ^ 2 = ∑ i, v i ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; rfl

lemma exp_numeric (n d : ℕ) (c : ℝ) (hc : c ≤ 5 ^ d) (_hc0 : 0 ≤ c) :
    c * (2 ^ n * Real.exp (-(2 * ((n : ℝ) + d)))) ≤ Real.exp (-(n : ℝ) / 2) := by
  have h5 : (5 : ℝ) * Real.exp (-2) ≤ 1 := by
    have : (5 : ℝ) ≤ Real.exp 2 := by
      have := Real.quadratic_le_exp_of_nonneg (x := 2) (by norm_num)
      norm_num at this; linarith
    have h2 : Real.exp (-2) = (Real.exp 2)⁻¹ := Real.exp_neg 2
    rw [h2]
    rw [mul_inv_le_iff₀ (Real.exp_pos 2)]; linarith
  have h2 : (2 : ℝ) * Real.exp (-2) ≤ Real.exp (-1 / 2) := by
    have : (2 : ℝ) ≤ Real.exp (3 / 2) := by
      have := Real.add_one_le_exp (3 / 2 : ℝ); linarith
    have e : Real.exp (-1 / 2) = Real.exp (3 / 2) * Real.exp (-2) := by
      rw [← Real.exp_add]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
  have hsplit : Real.exp (-(2 * ((n : ℝ) + d))) = Real.exp (-2) ^ d * Real.exp (-2) ^ n := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have hA : (5 : ℝ) ^ d * Real.exp (-2) ^ d ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by positivity) h5
  have hB : (2 : ℝ) ^ n * Real.exp (-2) ^ n ≤ Real.exp (-(n : ℝ) / 2) := by
    rw [← mul_pow]
    calc (2 * Real.exp (-2)) ^ n ≤ Real.exp (-1 / 2) ^ n :=
          pow_le_pow_left₀ (by positivity) h2 n
      _ = Real.exp (-(n : ℝ) / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hsplit]
  calc c * (2 ^ n * (Real.exp (-2) ^ d * Real.exp (-2) ^ n))
      ≤ 5 ^ d * (2 ^ n * (Real.exp (-2) ^ d * Real.exp (-2) ^ n)) := by
        gcongr
    _ = (5 ^ d * Real.exp (-2) ^ d) * (2 ^ n * Real.exp (-2) ^ n) := by ring
    _ ≤ 1 * Real.exp (-(n : ℝ) / 2) := by
        apply mul_le_mul hA hB (by positivity) (by norm_num)
    _ = Real.exp (-(n : ℝ) / 2) := one_mul _

theorem prop2_prob (n d : ℕ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (g : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (τ : ℝ) (hτ : 0 < τ)
    (hmeas : ∀ i, Measurable (g i)) (hind : ProbabilityTheory.iIndepFun g P)
    (hsg : ∀ i, HighDimProb.Deviations.subgaussianVectorNorm P (g i) ≤ ENNReal.ofReal τ) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - Real.exp (-(n : ℝ) / 2) ≤ (P E).toReal ∧
      ∀ ω ∈ E, ‖Gmat (fun i => g i ω)‖ ^ 2 ≤ 32 * τ ^ 2 * (n + d) := by
  obtain ⟨N, hN1, hNc, hN⟩ := exists_half_net d
  set t : ℝ := 2 * τ with ht
  have ht0 : 0 < t := by positivity
  set s : ℝ := 2 * t ^ 2 * (n + d) with hs
  have hs0 : 0 ≤ s := by positivity
  set Z : EuclideanSpace ℝ (Fin d) → Ω → ℝ := fun x ω => ∑ i, (inner ℝ (g i ω) x) ^ 2 with hZ
  have hZm : ∀ x, Measurable (Z x) := by
    intro x
    apply Finset.measurable_sum
    intro i _
    exact ((hmeas i).inner measurable_const).pow_const 2
  set E : Set Ω := ⋂ x ∈ N, {ω | Z x ω < s} with hE
  have hEm : MeasurableSet E :=
    Finset.measurableSet_biInter N (fun x _ => measurableSet_lt (hZm x) measurable_const)
  have htail : ∀ x ∈ N, P {ω | s ≤ Z x ω} ≤
      ENNReal.ofReal (Real.exp (-(s / t ^ 2)) * 2 ^ n) := by
    intro x hx
    have hmom : ∀ i, Integrable (fun ω => Real.exp ((inner ℝ (g i ω) x) ^ 2 / t ^ 2)) P ∧
        ∫ ω, Real.exp ((inner ℝ (g i ω) x) ^ 2 / t ^ 2) ∂P ≤ 2 := fun i =>
      psi_moment ((hmeas i).inner measurable_const) hτ (by linarith)
        (marginal_le (hsg i) x (hN1 x hx))
    set F : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (Z x ω / t ^ 2)) with hF
    have hFm : Measurable F :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((hZm x).div_const _))
    have hsub : {ω | s ≤ Z x ω} ⊆ {ω | ENNReal.ofReal (Real.exp (s / t ^ 2)) ≤ F ω} := by
      intro ω hω
      simp only [Set.mem_setOf_eq] at hω ⊢
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_right hω (by positivity)
    have hprod : ∀ ω, F ω = ∏ i, ENNReal.ofReal (Real.exp ((inner ℝ (g i ω) x) ^ 2 / t ^ 2)) := by
      intro ω
      rw [hF]
      simp only
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le), ← Real.exp_sum,
        Finset.sum_div]
    have hind' : iIndepFun (fun i => (fun v : EuclideanSpace ℝ (Fin d) =>
        ENNReal.ofReal (Real.exp ((inner ℝ v x) ^ 2 / t ^ 2))) ∘ g i) P :=
      hind.comp _ (fun i => ENNReal.measurable_ofReal.comp
        (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin d) =>
          Real.exp ((inner ℝ v x) ^ 2 / t ^ 2)).measurable)
    have hlint : ∫⁻ ω, F ω ∂P ≤ ENNReal.ofReal (2 ^ n) := by
      simp_rw [hprod]
      have := lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind'
        (fun i => (ENNReal.measurable_ofReal.comp
        (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin d) =>
          Real.exp ((inner ℝ v x) ^ 2 / t ^ 2)).measurable).comp (hmeas i))
      simp only [Function.comp_apply] at this
      rw [this]
      calc ∏ i, ∫⁻ ω, ENNReal.ofReal (Real.exp ((inner ℝ (g i ω) x) ^ 2 / t ^ 2)) ∂P
          ≤ ∏ _i : Fin n, ENNReal.ofReal 2 := by
            apply Finset.prod_le_prod'
            intro i _
            rw [← ofReal_integral_eq_lintegral_ofReal (hmom i).1
              (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le)]
            exact ENNReal.ofReal_le_ofReal (hmom i).2
        _ = ENNReal.ofReal (2 ^ n) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ENNReal.ofReal_pow (by norm_num)]
    have hmk := mul_meas_ge_le_lintegral₀ (hFm.aemeasurable (μ := P)) (ENNReal.ofReal (Real.exp (s / t ^ 2)))
    calc P {ω | s ≤ Z x ω} ≤ P {ω | ENNReal.ofReal (Real.exp (s / t ^ 2)) ≤ F ω} :=
          measure_mono hsub
      _ = ENNReal.ofReal (Real.exp (-(s / t ^ 2))) *
            (ENNReal.ofReal (Real.exp (s / t ^ 2)) *
              P {ω | ENNReal.ofReal (Real.exp (s / t ^ 2)) ≤ F ω}) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
            neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (Real.exp (-(s / t ^ 2))) * ENNReal.ofReal (2 ^ n) := by
          gcongr
          exact hmk.trans hlint
      _ = ENNReal.ofReal (Real.exp (-(s / t ^ 2)) * 2 ^ n) :=
          (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
  have hst : s / t ^ 2 = 2 * ((n : ℝ) + d) := by
    rw [hs]; field_simp
  have hcompl : P Eᶜ ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) / 2)) := by
    have hsub : Eᶜ ⊆ ⋃ x ∈ N, {ω | s ≤ Z x ω} := by
      intro ω hω
      simp only [hE, Set.mem_compl_iff, Set.mem_iInter, Set.mem_setOf_eq, not_forall,
        not_lt] at hω
      obtain ⟨x, hx, h⟩ := hω
      simp only [Set.mem_iUnion, Set.mem_setOf_eq]
      exact ⟨x, hx, h⟩
    calc P Eᶜ ≤ P (⋃ x ∈ N, {ω | s ≤ Z x ω}) := measure_mono hsub
      _ ≤ ∑ x ∈ N, P {ω | s ≤ Z x ω} := measure_biUnion_finset_le N _
      _ ≤ ∑ _x ∈ N, ENNReal.ofReal (Real.exp (-(s / t ^ 2)) * 2 ^ n) :=
          Finset.sum_le_sum htail
      _ = ENNReal.ofReal (N.card * (Real.exp (-(s / t ^ 2)) * 2 ^ n)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (p := (N.card : ℝ)) (by positivity),
            ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) / 2)) := by
          apply ENNReal.ofReal_le_ofReal
          rw [hst, mul_comm (Real.exp _)]
          exact exp_numeric n d _ hNc (by positivity)
  refine ⟨E, hEm, ?_, ?_⟩
  · have h1 : (P E).toReal + (P Eᶜ).toReal = 1 := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        measure_add_measure_compl hEm, measure_univ, ENNReal.toReal_one]
    have h2 : (P Eᶜ).toReal ≤ Real.exp (-(n : ℝ) / 2) :=
      ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hcompl
    linarith
  · intro ω hω
    simp only [hE, Set.mem_iInter, Set.mem_setOf_eq] at hω
    have hb : ∀ y ∈ N, ‖(EuclideanSpace.equiv (Fin n) ℝ).symm
        (Gmat (fun i => g i ω) *ᵥ y)‖ ≤ Real.sqrt s := by
      intro y hy
      apply Real.le_sqrt_of_sq_le
      rw [norm_equiv_symm_sq]
      simp only [gmat_mulVec]
      exact (hω y hy).le
    have := opNorm_le_of_net N hN (Gmat (fun i => g i ω)) (Real.sqrt s) (Real.sqrt_nonneg _) hb
    have h0 : 0 ≤ ‖Gmat (fun i => g i ω)‖ := norm_nonneg _
    have hsq : ‖Gmat (fun i => g i ω)‖ ^ 2 ≤ (2 * Real.sqrt s) ^ 2 :=
      pow_le_pow_left₀ h0 this 2
    rw [mul_pow, Real.sq_sqrt hs0] at hsq
    calc ‖Gmat (fun i => g i ω)‖ ^ 2 ≤ 2 ^ 2 * s := hsq
      _ = 32 * τ ^ 2 * (n + d) := by rw [hs, ht]; ring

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

-- ===== P1e =====
section
open MeasureTheory ProbabilityTheory

namespace Fa16
open HiddenIntSDP.OracleBound

theorem prop1_sol :
    ∀ (n k d : ℕ), 4 ≤ n → 2 ≤ k →
    ∀ (mu : Fin k → EuclideanSpace ℝ (Fin d)) (sig : Fin n → Fin k), Balanced n k sig →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (g : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (τ : ℝ), 0 < τ →
      (∀ i, Measurable (g i)) → ProbabilityTheory.iIndepFun g P →
      (∀ i, ∫ ω, g i ω ∂P = 0) →
      (∀ i, HighDimProb.Deviations.subgaussianVectorNorm P (g i) ≤ ENNReal.ofReal τ) →
      (150000 : ℝ) * (Real.sqrt ((k * d / n : ℝ) * Real.log n) +
        Real.sqrt ((k : ℝ) / n) * Real.log n + k * d / n) ≤ (minSep mu / τ) ^ 2 →
      ∃ E : Set Ω, MeasurableSet E ∧
        1 - (n : ℝ) ^ (-(8 : ℝ)) ≤ (P E).toReal ∧
        ∀ ω ∈ E, ∀ Y : Matrix (Fin n) (Fin n) ℝ,
          IsSDPOpt n k (distMat (fun i => mu (sig i) + g i ω)) Y →
          S1 sig (fun i => g i ω) Y ≤
            (1 / 100 : ℝ) * minSep mu ^ 2 * gamma sig Y := by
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

end Fa16

end

-- ===== P2e =====
section
open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

namespace Fa16
open HiddenIntSDP.OracleBound

theorem prop2_sol :
    ∀ (n k d : ℕ), 4 ≤ n → 2 ≤ k →
    ∀ (mu : Fin k → EuclideanSpace ℝ (Fin d)) (sig : Fin n → Fin k), Balanced n k sig →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (g : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (τ : ℝ), 0 < τ →
      (∀ i, Measurable (g i)) → ProbabilityTheory.iIndepFun g P →
      (∀ i, ∫ ω, g i ω ∂P = 0) →
      (∀ i, HighDimProb.Deviations.subgaussianVectorNorm P (g i) ≤ ENNReal.ofReal τ) →
      (3200 : ℝ) * k * (d / n + 1 : ℝ) ≤ (minSep mu / τ) ^ 2 →
        ∃ E : Set Ω, MeasurableSet E ∧
          1 - Real.exp (-(n : ℝ) / 2) ≤ (P E).toReal ∧
          ∀ ω ∈ E, ∀ Y : Matrix (Fin n) (Fin n) ℝ,
            SDPFeasible n k Y →
            (gamma sig Y / ell n k) * ‖Gmat (fun i => g i ω)‖ ^ 2 ≤
              (1 / 100 : ℝ) * minSep mu ^ 2 * gamma sig Y := by
  intro n k d hn hk mu sig hbal Ω _ P _ g τ hτ hmeas hind _ hsg hsnr
  obtain ⟨E, hEm, hPE, hE⟩ := Fa16.prop2_prob n d Ω P g τ hτ hmeas hind hsg
  refine ⟨E, hEm, hPE, fun ω hω Y hY => ?_⟩
  have hG := hE ω hω
  have hl := Fa16.ell_pos' hn hk
  have hγ : 0 ≤ gamma sig Y := by
    unfold gamma l1
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hn0 : (0 : ℝ) < n := by
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hk0 : (0 : ℝ) < k := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h1 : (minSep mu / τ) ^ 2 * τ ^ 2 = minSep mu ^ 2 := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hτ.ne')]
  have h2 : ell n k * (3200 * k * (d / n + 1)) = 3200 * (d + n) := by
    unfold ell
    field_simp <;> ring
  have hkey : ‖Gmat (fun i => g i ω)‖ ^ 2 ≤ ell n k * minSep mu ^ 2 / 100 := by
    calc ‖Gmat (fun i => g i ω)‖ ^ 2 ≤ 32 * τ ^ 2 * (n + d) := hG
      _ = ell n k * (3200 * k * (d / n + 1)) * τ ^ 2 / 100 := by rw [h2]; ring
      _ ≤ ell n k * ((minSep mu / τ) ^ 2) * τ ^ 2 / 100 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsnr hl.le)
            (sq_nonneg _)
      _ = ell n k * minSep mu ^ 2 / 100 := by rw [mul_assoc, h1]
  have hc : gamma sig Y / ell n k * ell n k = gamma sig Y := div_mul_cancel₀ _ hl.ne'
  calc gamma sig Y / ell n k * ‖Gmat (fun i => g i ω)‖ ^ 2
      ≤ gamma sig Y / ell n k * (ell n k * minSep mu ^ 2 / 100) :=
        mul_le_mul_of_nonneg_left hkey (div_nonneg hγ hl.le)
    _ = (gamma sig Y / ell n k * ell n k) * minSep mu ^ 2 / 100 := by ring
    _ = 1 / 100 * minSep mu ^ 2 * gamma sig Y := by rw [hc]; ring

end Fa16

end

-- ===== DetB =====
section
namespace Fa16.DetB
open HiddenIntSDP.OracleBound




lemma knap_aux {ι : Type*} [DecidableEq ι] (b x : ι → ℝ) :
    ∀ (m : ℕ) (J : Finset ι) (B : ℝ), J.card = m → 0 ≤ B → (∀ j ∈ J, 0 ≤ x j ∧ x j ≤ 1) →
    0 ≤ ∑ j ∈ J, b j * x j + B →
    ∃ S ⊆ J, 0 ≤ ∑ j ∈ S, b j + B ∧ ∑ j ∈ J, x j ≤ (S.card : ℝ) + 1 := by
  intro m
  induction m generalizing x with
  | zero =>
    intro J B hc hB hx h
    have : J = ∅ := Finset.card_eq_zero.mp hc
    subst this
    exact ⟨∅, by simp, by simpa using hB, by simp⟩
  | succ m ih =>
    intro J B hc hB hx h
    have hne : J.Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨j1, hj1, hmax⟩ := Finset.exists_max_image J b hne
    have hcard : (J.erase j1).card = m := by rw [Finset.card_erase_of_mem hj1]; omega
    have hsumJ : ∑ j ∈ J, x j = x j1 + ∑ j ∈ J.erase j1, x j := by
      rw [Finset.add_sum_erase _ _ hj1]
    have hsumJb : ∑ j ∈ J, b j * x j = b j1 * x j1 + ∑ j ∈ J.erase j1, b j * x j := by
      rw [Finset.add_sum_erase _ (fun j => b j * x j) hj1]
    obtain ⟨hx1, hx1'⟩ := hx j1 hj1
    have hx' : ∀ j ∈ J.erase j1, 0 ≤ x j ∧ x j ≤ 1 := fun j hj => hx j (Finset.mem_of_mem_erase hj)
    by_cases hb : 0 ≤ b j1
    · obtain ⟨S', hS', h1, h2⟩ := ih x (J.erase j1) (B + b j1) hcard (by linarith) hx'
        (by nlinarith)
      have hnot : j1 ∉ S' := fun hm => by simpa using hS' hm
      refine ⟨insert j1 S', ?_, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hj1
        · exact Finset.mem_of_mem_erase (hS' hj)
      · rw [Finset.sum_insert hnot]; linarith
      · rw [Finset.card_insert_of_notMem hnot, hsumJ]; push_cast; linarith
    · push_neg at hb
      by_cases hs : ∑ j ∈ J, x j ≤ 1
      · exact ⟨∅, by simp, by simpa using hB, by simp; linarith⟩
      push_neg at hs
      have hle : ∑ j ∈ J, b j * x j ≤ b j1 * ∑ j ∈ J, x j := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j hj => by
          have := hmax j hj
          have := (hx j hj).1
          nlinarith
      have hB1 : 0 ≤ B + b j1 := by nlinarith
      have hle' : ∑ j ∈ J.erase j1, b j * x j ≤ b j1 * ∑ j ∈ J.erase j1, x j := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j hj => by
          have := hmax j (Finset.mem_of_mem_erase hj)
          have := (hx' j hj).1
          nlinarith
      set T := ∑ j ∈ J.erase j1, x j with hT
      have hTpos : 0 < T := by linarith
      set δ := 1 - x j1 with hδ
      have hδT : δ < T := by linarith
      set c := (T - δ) / T with hc
      have hc0 : 0 ≤ c := div_nonneg (by linarith) hTpos.le
      have hc1 : c ≤ 1 := by rw [hc, div_le_one hTpos]; linarith
      obtain ⟨S', hS', h1, h2⟩ := ih (fun j => c * x j) (J.erase j1) (B + b j1) hcard hB1
        (fun j hj => ⟨mul_nonneg hc0 (hx' j hj).1, by nlinarith [hx' j hj]⟩)
        (by
          have e1 : ∑ j ∈ J.erase j1, b j * (c * x j) = c * ∑ j ∈ J.erase j1, b j * x j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          rw [e1]
          have e2 : c * T = T - δ := by rw [hc]; field_simp
          -- c*Σbx ≥ Σbx - δ b1 ... via (1-c) = δ/T
          have e3 : (1 - c) * T = δ := by nlinarith
          have : (1 - c) * (∑ j ∈ J.erase j1, b j * x j) ≤ (1 - c) * (b j1 * T) :=
            mul_le_mul_of_nonneg_left hle' (by linarith)
          nlinarith)
      have hnot : j1 ∉ S' := fun hm => by simpa using hS' hm
      refine ⟨insert j1 S', ?_, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hj1
        · exact Finset.mem_of_mem_erase (hS' hj)
      · rw [Finset.sum_insert hnot]; linarith
      · rw [Finset.card_insert_of_notMem hnot, hsumJ]
        have e4 : ∑ j ∈ J.erase j1, c * x j = c * T := by rw [← Finset.mul_sum]
        have e2 : c * T = T - δ := by rw [hc]; field_simp
        rw [e4, e2] at h2
        push_cast; linarith

lemma psd_le_one {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (hP : Y.PosSemidef)
    (hd : ∀ i, Y i i = 1) (i j : Fin n) : Y i j ≤ 1 := by
  by_cases h : i = j
  · subst h; rw [hd]
  have h1 := hP.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1 : Fin n → ℝ)
  have hs : Y j i = Y i j := by
    have := hP.1.apply i j
    simpa using this
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_sub_distrib, sub_mul, mul_sub,
    Finset.sum_ite_eq, h, Ne.symm h, hd] at h1
  linarith

lemma block_card {n k : ℕ} (hk : 2 ≤ k) (sig : Fin n → Fin k) (hbal : Balanced n k sig) (a : Fin k) :
    ((Finset.univ.filter (fun i => sig i = a)).card : ℝ) = ell n k := by
  have h := hbal a
  have hk' : (k : ℝ) ≠ 0 := by positivity
  unfold ell
  rw [eq_div_iff hk']
  exact_mod_cast h

lemma ell_pos {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k) : 0 < ell n k := by
  unfold ell; positivity

lemma row_sum_D {n k : ℕ} (hk : 2 ≤ k) (sig : Fin n → Fin k) (hbal : Balanced n k sig)
    (Y : Matrix (Fin n) (Fin n) ℝ) (hY : SDPFeasible n k Y) (j : Fin n) :
    ∑ i, (Y - Ystar sig) j i = 0 := by
  have h1 : ∑ i, Y j i = ell n k := by
    have := congrFun hY.1 j
    simpa [Matrix.mulVec, dotProduct, ell] using this
  have h2 : ∑ i, Ystar sig j i = ell n k := by
    have : ∑ i, Ystar sig j i = ((Finset.univ.filter (fun i => sig i = sig j)).card : ℝ) := by
      unfold Ystar
      rw [Finset.sum_boole]
      simp only [eq_comm]
    rw [this, block_card hk sig hbal]
  simp [Matrix.sub_apply, Finset.sum_sub_distrib, h1, h2]

lemma col_sum_D {n k : ℕ} (hk : 2 ≤ k) (sig : Fin n → Fin k) (hbal : Balanced n k sig)
    (Y : Matrix (Fin n) (Fin n) ℝ) (hY : SDPFeasible n k Y) (i : Fin n) :
    ∑ j, (Y - Ystar sig) j i = 0 := by
  have := row_sum_D hk sig hbal Y hY i
  have hs : ∀ j, (Y - Ystar sig) j i = (Y - Ystar sig) i j := by
    intro j
    have h1 : Y j i = Y i j := by
      have := hY.2.2.1.1.apply i j
      simpa using this
    have h2 : Ystar sig j i = Ystar sig i j := by
      unfold Ystar; simp [eq_comm]
    simp [Matrix.sub_apply, h1, h2]
  rw [Finset.sum_congr rfl (fun j _ => hs j)]; exact this

lemma beta_self {n k d : ℕ} (mu : Fin k → EuclideanSpace ℝ (Fin d)) (sig : Fin n → Fin k)
    (g : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin n) : HiddenIntSDP.OracleBound.beta mu sig g j (sig j) = 0 := by
  simp [HiddenIntSDP.OracleBound.beta]

lemma step1 {n k d : ℕ} (mu : Fin k → EuclideanSpace ℝ (Fin d)) (sig : Fin n → Fin k)
    (g : Fin n → EuclideanSpace ℝ (Fin d)) (D : Matrix (Fin n) (Fin n) ℝ)
    (hR : ∀ j, ∑ i, D j i = 0) (hC : ∀ i, ∑ j, D j i = 0) :
    ∑ j, ∑ i, D j i * HiddenIntSDP.OracleBound.beta mu sig g j (sig i) =
      frob D (Gmat g * (EH mu sig).transpose) + (1 / 4 : ℝ) * frob D (EH mu sig * (EH mu sig).transpose) := by
  have hpt : ∀ j i, D j i * HiddenIntSDP.OracleBound.beta mu sig g j (sig i) =
      D j i * (Gmat g * (EH mu sig).transpose) j i
      + (1 / 4 : ℝ) * (D j i * (EH mu sig * (EH mu sig).transpose) j i)
      - D j i * (@inner ℝ _ _ (mu (sig j)) (g j) + (1/8 : ℝ) * ‖mu (sig j)‖ ^ 2)
      - (1/8 : ℝ) * (D j i * ‖mu (sig i)‖ ^ 2) := by
    intro j i
    have e1 : (Gmat g * (EH mu sig).transpose) j i = @inner ℝ _ _ (mu (sig i)) (g j) := by
      simp [Matrix.mul_apply, Gmat, EH, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    have e2 : (EH mu sig * (EH mu sig).transpose) j i = @inner ℝ _ _ (mu (sig i)) (mu (sig j)) := by
      simp [Matrix.mul_apply, EH, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    have e3 : ‖mu (sig j) - mu (sig i)‖ ^ 2 = ‖mu (sig j)‖ ^ 2 - 2 * @inner ℝ _ _ (mu (sig j)) (mu (sig i)) + ‖mu (sig i)‖ ^ 2 :=
      norm_sub_sq_real _ _
    have e4 : @inner ℝ _ _ (mu (sig i) - mu (sig j)) (g j) = @inner ℝ _ _ (mu (sig i)) (g j) - @inner ℝ _ _ (mu (sig j)) (g j) := inner_sub_left _ _ _
    have e5 : @inner ℝ _ _ (mu (sig i)) (mu (sig j)) = @inner ℝ _ _ (mu (sig j)) (mu (sig i)) := real_inner_comm _ _
    rw [e1, e2, e5]
    unfold HiddenIntSDP.OracleBound.beta kappa
    rw [e4, e3]
    ring
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : ∑ j, ∑ i, D j i * (@inner ℝ _ _ (mu (sig j)) (g j) + (1/8 : ℝ) * ‖mu (sig j)‖ ^ 2) = 0 := by
    apply Finset.sum_eq_zero; intro j _
    rw [← Finset.sum_mul, hR j, zero_mul]
  have h2 : ∑ j, ∑ i, D j i * ‖mu (sig i)‖ ^ 2 = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro i _
    rw [← Finset.sum_mul, hC i, zero_mul]
  unfold frob
  rw [h1, h2]; ring

lemma ip_bdd {n k d : ℕ} (mu : Fin k → EuclideanSpace ℝ (Fin d)) (sig : Fin n → Fin k)
    (g : Fin n → EuclideanSpace ℝ (Fin d)) :
    BddAbove {v : ℝ | ∃ X : Matrix (Fin n) (Fin k) ℝ,
    IPFeasible sig X ∧ 0 ≤ ipObj mu sig g X ∧
    v = ∑ j, ∑ a ∈ Finset.univ.filter (fun a => a ≠ sig j), X j a} := by
  refine ⟨n, ?_⟩
  rintro v ⟨X, hX, -, rfl⟩
  calc ∑ j, ∑ a ∈ Finset.univ.filter (fun a => a ≠ sig j), X j a ≤ ∑ _j : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => hX.2 j
    _ = n := by simp

lemma ip_ge {n k d : ℕ} (mu : Fin k → EuclideanSpace ℝ (Fin d)) (sig : Fin n → Fin k)
    (g : Fin n → EuclideanSpace ℝ (Fin d)) (S : Finset (Fin n)) (am : Fin n → Fin k)
    (ham : ∀ j, am j ≠ sig j) (hS : 0 ≤ ∑ j ∈ S, HiddenIntSDP.OracleBound.beta mu sig g j (am j)) :
    (S.card : ℝ) ≤ IP1 mu sig g := by
  classical
  apply le_csSup (ip_bdd mu sig g)
  let X : Matrix (Fin n) (Fin k) ℝ := fun j a => if j ∈ S ∧ a = am j then 1 else 0
  have hrow : ∀ j, ∑ a ∈ Finset.univ.filter (fun a => a ≠ sig j), X j a = if j ∈ S then 1 else 0 := by
    intro j
    by_cases hj : j ∈ S
    · simp only [X, hj, true_and, if_true]
      rw [Finset.sum_ite_eq' ]
      simp [ham j]
    · simp [X, hj]
  refine ⟨X, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro j a _
    by_cases h : j ∈ S ∧ a = am j <;> simp [X, h]
  · intro j; rw [hrow]; split_ifs <;> simp
  · have : ipObj mu sig g X = ∑ j ∈ S, HiddenIntSDP.OracleBound.beta mu sig g j (am j) := by
      unfold ipObj
      have : ∀ j, ∑ a ∈ Finset.univ.filter (fun a => a ≠ sig j), HiddenIntSDP.OracleBound.beta mu sig g j a * X j a =
          if j ∈ S then HiddenIntSDP.OracleBound.beta mu sig g j (am j) else 0 := by
        intro j
        by_cases hj : j ∈ S
        · simp only [X, hj, true_and, if_true, mul_ite, mul_one, mul_zero]
          rw [Finset.sum_ite_eq']
          simp [ham j]
        · simp [X, hj]
      rw [Finset.sum_congr rfl fun j _ => this j]
      simp [Finset.sum_ite_mem]
    rw [this]; exact hS
  · simp only [hrow]
    simp

lemma sum_split {k : ℕ} (f : Fin k → ℝ) (c : Fin k) :
    ∑ a, f a = f c + ∑ a ∈ Finset.univ.filter (fun a => a ≠ c), f a := by
  have := Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => a = c) f
  rw [Finset.filter_eq' ] at this
  simp only [Finset.mem_univ, if_true, Finset.sum_singleton] at this
  rw [← this]

lemma eta_diff {n k d : ℕ} (mu : Fin k → EuclideanSpace ℝ (Fin d)) (sig : Fin n → Fin k)
    (g : Fin n → EuclideanSpace ℝ (Fin d)) (F : Matrix (Fin n) (Fin k) ℝ)
    (hF : ∀ j, ∑ a, F j a = 1) :
    eta mu sig g F - eta mu sig g (Fstar sig) = -8 * ipObj mu sig g F := by
  have hrow : ∀ j, ∑ a, ‖hbar mu sig g j - mu a‖ ^ 2 * F j a - ‖hbar mu sig g j - mu (sig j)‖ ^ 2
      = -8 * ∑ a ∈ Finset.univ.filter (fun a => a ≠ sig j), HiddenIntSDP.OracleBound.beta mu sig g j a * F j a := by
    intro j
    rw [sum_split _ (sig j), Finset.mul_sum]
    have h1 := hF j
    rw [sum_split _ (sig j)] at h1
    have hc : ∀ a, ‖hbar mu sig g j - mu a‖ ^ 2 - ‖hbar mu sig g j - mu (sig j)‖ ^ 2
        = -8 * HiddenIntSDP.OracleBound.beta mu sig g j a := by
      intro a
      unfold hbar HiddenIntSDP.OracleBound.beta kappa
      have e1 : mu (sig j) + (2 * (1 / 8 : ℝ))⁻¹ • g j - mu a = (mu (sig j) - mu a) + (4 : ℝ) • g j := by
        norm_num; abel
      have e2 : mu (sig j) + (2 * (1 / 8 : ℝ))⁻¹ • g j - mu (sig j) = (4 : ℝ) • g j := by
        norm_num
      rw [e1, e2, norm_add_sq_real, inner_smul_right, norm_smul]
      have e3 : @inner ℝ _ _ (mu a - mu (sig j)) (g j) = - @inner ℝ _ _ (mu (sig j) - mu a) (g j) := by
        rw [← inner_neg_left]; congr 1; abel
      rw [e3, norm_sub_rev (mu (sig j)) (mu a)]
      simp [mul_pow, Real.norm_eq_abs]
      ring
    have hsum : ∑ a ∈ Finset.univ.filter (fun a => a ≠ sig j), ‖hbar mu sig g j - mu a‖ ^ 2 * F j a
        - ‖hbar mu sig g j - mu (sig j)‖ ^ 2 * (1 - F j (sig j))
        = ∑ a ∈ Finset.univ.filter (fun a => a ≠ sig j), -8 * (HiddenIntSDP.OracleBound.beta mu sig g j a * F j a) := by
      have : 1 - F j (sig j) = ∑ a ∈ Finset.univ.filter (fun a => a ≠ sig j), F j a := by linarith
      rw [this, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have := hc a
      linear_combination F j a * this
    have h0 : ‖hbar mu sig g j - mu (sig j)‖ ^ 2 * F j (sig j) - ‖hbar mu sig g j - mu (sig j)‖ ^ 2 * 1
        = ‖hbar mu sig g j - mu (sig j)‖ ^ 2 * (F j (sig j) - 1) := by ring
    linarith [hsum]
  unfold eta ipObj
  have : ∑ j, ∑ a, ‖hbar mu sig g j - mu a‖ ^ 2 * Fstar sig j a =
      ∑ j, ‖hbar mu sig g j - mu (sig j)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Fstar]
  rw [this, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => hrow j

lemma half_l1 {n k : ℕ} (sig : Fin n → Fin k) (F : Matrix (Fin n) (Fin k) ℝ)
    (hF : IsAssignment F) :
    (1 / 2 : ℝ) * l1 (F - Fstar sig) =
      ∑ j, ∑ a ∈ Finset.univ.filter (fun a => a ≠ sig j), F j a := by
  unfold l1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hnn : ∀ a, 0 ≤ F j a := fun a => by rcases hF.1 j a with h | h <;> rw [h] <;> norm_num
  have h1 := hF.2 j
  rw [sum_split _ (sig j)] at h1
  have hs0 : 0 ≤ ∑ a ∈ Finset.univ.filter (fun a => a ≠ sig j), F j a :=
    Finset.sum_nonneg fun a _ => hnn a
  rw [sum_split _ (sig j)]
  have : ∑ a ∈ Finset.univ.filter (fun a => a ≠ sig j), |(F - Fstar sig) j a| =
      ∑ a ∈ Finset.univ.filter (fun a => a ≠ sig j), F j a := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have : a ≠ sig j := by simpa using ha
    simp [Fstar, Ne.symm this, abs_of_nonneg (hnn a)]
  rw [this]
  have h2 : |(F - Fstar sig) j (sig j)| = 1 - F j (sig j) := by
    simp [Fstar]
    rw [abs_of_nonpos (by linarith)]; ring
  rw [h2]; linarith

lemma zero_one_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h01 : ∀ i ∈ s, f i = 0 ∨ f i = 1)
    (hle : ∑ i ∈ s, f i ≤ 1) : ∑ i ∈ s, f i = 0 ∨ ∑ i ∈ s, f i = 1 := by
  by_cases h : ∀ i ∈ s, f i = 0
  · left; exact Finset.sum_eq_zero h
  · right
    push_neg at h
    obtain ⟨i, hi, hne⟩ := h
    have h1 : f i = 1 := (h01 i hi).resolve_left hne
    have hnn : ∀ i ∈ s, 0 ≤ f i := fun i hi => by rcases h01 i hi with h | h <;> rw [h] <;> norm_num
    have := Finset.single_le_sum hnn hi
    linarith

lemma ip_eq_oracle {n k d : ℕ} (mu : Fin k → EuclideanSpace ℝ (Fin d)) (sig : Fin n → Fin k)
    (g : Fin n → EuclideanSpace ℝ (Fin d)) : IP1 mu sig g = oracleErr mu sig g := by
  unfold IP1 oracleErr
  congr 1
  ext v
  constructor
  · rintro ⟨X, ⟨h01, hle⟩, hobj, rfl⟩
    let F : Matrix (Fin n) (Fin k) ℝ := fun j a =>
      if a = sig j then 1 - ∑ a' ∈ Finset.univ.filter (fun a => a ≠ sig j), X j a' else X j a
    have hFne : ∀ j a, a ≠ sig j → F j a = X j a := fun j a h => by simp [F, h]
    have hFeq : ∀ j, F j (sig j) = 1 - ∑ a' ∈ Finset.univ.filter (fun a => a ≠ sig j), X j a' :=
      fun j => by simp [F]
    have hsumF : ∀ j, ∑ a ∈ Finset.univ.filter (fun a => a ≠ sig j), F j a =
        ∑ a ∈ Finset.univ.filter (fun a => a ≠ sig j), X j a := fun j =>
      Finset.sum_congr rfl fun a ha => hFne j a (by simpa using ha)
    have hass : IsAssignment F := by
      refine ⟨fun j a => ?_, fun j => ?_⟩
      · by_cases h : a = sig j
        · subst h
          rw [hFeq]
          rcases zero_one_sum _ _ (fun a ha => h01 j a (by simpa using ha)) (hle j) with h | h
          · right; rw [h]; norm_num
          · left; rw [h]; norm_num
        · rw [hFne j a h]; exact h01 j a h
      · rw [sum_split _ (sig j), hsumF, hFeq]; ring
    have hdiff := eta_diff mu sig g F hass.2
    have hobjF : ipObj mu sig g F = ipObj mu sig g X := by
      unfold ipObj
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a ha => ?_
      rw [hFne j a (by simpa using ha)]
    refine ⟨F, hass, ?_, ?_⟩
    · rw [hobjF] at hdiff; linarith
    · rw [half_l1 sig F hass]
      exact Finset.sum_congr rfl fun j _ => (hsumF j).symm
  · rintro ⟨F, hass, hη, rfl⟩
    have hdiff := eta_diff mu sig g F hass.2
    have hnn : ∀ j a, 0 ≤ F j a := fun j a => by rcases hass.1 j a with h | h <;> rw [h] <;> norm_num
    refine ⟨F, ⟨fun j a _ => hass.1 j a, fun j => ?_⟩, ?_, half_l1 sig F hass⟩
    · have h1 := hass.2 j
      rw [sum_split _ (sig j)] at h1
      linarith [hnn j (sig j)]
    · linarith
lemma exists_other {n k : ℕ} (hk : 2 ≤ k) (sig : Fin n → Fin k) (j : Fin n) :
    ∃ a : Fin k, a ≠ sig j := by
  by_cases h : sig j = ⟨0, by omega⟩
  · exact ⟨⟨1, by omega⟩, by rw [h]; simp [Fin.ext_iff]⟩
  · exact ⟨⟨0, by omega⟩, fun h' => h h'.symm⟩

theorem gamma_le {n k d : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k)
    (mu : Fin k → EuclideanSpace ℝ (Fin d)) (sig : Fin n → Fin k)
    (hbal : Balanced n k sig) (g : Fin n → EuclideanSpace ℝ (Fin d))
    (Y : Matrix (Fin n) (Fin n) ℝ) (hY : SDPFeasible n k Y)
    (h17 : 0 ≤ S3 mu sig g Y + (1 / 4 : ℝ) * S4 mu sig Y) :
    gamma sig Y ≤ 4 * ell n k * IP1 mu sig g := by
  classical
  have hℓ := ell_pos hn hk
  have hR := row_sum_D hk sig hbal Y hY
  have hC := col_sum_D hk sig hbal Y hY
  have h0 : 0 ≤ ∑ j, ∑ i, (Y - Ystar sig) j i * HiddenIntSDP.OracleBound.beta mu sig g j (sig i) := by
    rw [step1 mu sig g _ hR hC]; unfold S3 S4 at h17; exact h17
  have hex : ∀ j, ∃ a : Fin k, a ≠ sig j ∧ ∀ a', a' ≠ sig j → HiddenIntSDP.OracleBound.beta mu sig g j a' ≤ HiddenIntSDP.OracleBound.beta mu sig g j a := by
    intro j
    obtain ⟨a0, ha0⟩ := exists_other hk sig j
    obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (fun a => a ≠ sig j))
      (HiddenIntSDP.OracleBound.beta mu sig g j) ⟨a0, by simpa using ha0⟩
    exact ⟨a, by simpa using ha, fun a' h => hmax a' (by simpa using h)⟩
  choose am ham hmax using hex
  set b : Fin n → ℝ := fun j => HiddenIntSDP.OracleBound.beta mu sig g j (am j) with hb
  set y : Fin n → ℝ := fun j => ∑ i, if sig i = sig j then 0 else Y j i with hy
  set yin : Fin n → ℝ := fun j => ∑ i, if sig i = sig j then Y j i else 0 with hyin
  have hYnn : ∀ i j, 0 ≤ Y i j := hY.2.2.2
  have hYle : ∀ i j, Y i j ≤ 1 := fun i j => psd_le_one Y hY.2.2.1 hY.2.1 i j
  have hrowY : ∀ j, ∑ i, Y j i = ell n k := by
    intro j
    have := congrFun hY.1 j
    simpa [Matrix.mulVec, dotProduct, ell] using this
  have hsplit : ∀ j, yin j + y j = ell n k := by
    intro j
    rw [← hrowY j, hy, hyin, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  have hy0 : ∀ j, 0 ≤ y j := fun j => Finset.sum_nonneg fun i _ => by
    split_ifs
    · exact le_rfl
    · exact hYnn _ _
  have hyin0 : ∀ j, 0 ≤ yin j := fun j => Finset.sum_nonneg fun i _ => by
    split_ifs
    · exact hYnn _ _
    · exact le_rfl
  have hyl : ∀ j, y j ≤ ell n k := fun j => by linarith [hsplit j, hyin0 j]
  -- gamma = 2 * sum y
  have hgam : gamma sig Y = 2 * ∑ j, y j := by
    unfold gamma l1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpt : ∀ i, |(Y - Ystar sig) j i| = 2 * (if sig i = sig j then 0 else Y j i) - (Y - Ystar sig) j i := by
      intro i
      by_cases h : sig i = sig j
      · have : Ystar sig j i = 1 := by simp [Ystar, h]
        simp only [h, if_true, Matrix.sub_apply, this]
        rw [abs_of_nonpos (by linarith [hYle j i])]; ring
      · have : Ystar sig j i = 0 := by simp [Ystar, Ne.symm h, ne_comm.mp h]
        simp only [h, if_false, Matrix.sub_apply, this]
        rw [abs_of_nonneg (by linarith [hYnn j i])]; ring
    rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_sub_distrib, hR j, ← Finset.mul_sum]
    simp [hy]
  -- main inequality
  have hrowle : ∀ j, ∑ i, (Y - Ystar sig) j i * HiddenIntSDP.OracleBound.beta mu sig g j (sig i) ≤ b j * y j := by
    intro j
    rw [hy, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : sig i = sig j
    · simp only [h, if_true, mul_zero, beta_self, mul_zero, le_refl]
    · have : Ystar sig j i = 0 := by simp [Ystar, Ne.symm h]
      simp only [h, if_false, Matrix.sub_apply, this, sub_zero]
      have := hmax j (sig i) h
      have := hYnn j i
      nlinarith
  have hby : 0 ≤ ∑ j, b j * y j := le_trans h0 (Finset.sum_le_sum fun j _ => hrowle j)
  set x : Fin n → ℝ := fun j => y j / ell n k with hx
  have hbx : 0 ≤ ∑ j ∈ Finset.univ, b j * x j + 0 := by
    have : ∑ j ∈ Finset.univ, b j * x j = (∑ j, b j * y j) / ell n k := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by simp [hx]; ring
    rw [this]; simpa using div_nonneg hby hℓ.le
  obtain ⟨S, -, hS1, hS2⟩ := knap_aux b x n Finset.univ 0 (by simp) le_rfl
    (fun j _ => ⟨div_nonneg (hy0 j) hℓ.le, (div_le_one hℓ).mpr (hyl j)⟩) hbx
  have hIPS : (S.card : ℝ) ≤ IP1 mu sig g := ip_ge mu sig g S am ham (by simpa using hS1)
  have hsumx : ∑ j, x j ≤ 2 * IP1 mu sig g := by
    by_cases hpos : ∃ j, 0 ≤ b j
    · obtain ⟨j0, hj0⟩ := hpos
      have h1 : ((({j0} : Finset (Fin n)).card : ℕ) : ℝ) ≤ IP1 mu sig g :=
        ip_ge mu sig g {j0} am ham (by simpa using hj0)
      simp at h1
      linarith
    · push_neg at hpos
      have hz : ∀ j, x j = 0 := by
        by_contra hcon
        push_neg at hcon
        obtain ⟨j1, hj1⟩ := hcon
        have hxpos : 0 < x j1 := lt_of_le_of_ne (div_nonneg (hy0 j1) hℓ.le) (Ne.symm hj1)
        have : ∑ j, b j * x j < 0 := by
          apply Finset.sum_neg'
          · intro j _
            exact mul_nonpos_of_nonpos_of_nonneg (hpos j).le (div_nonneg (hy0 j) hℓ.le)
          · exact ⟨j1, Finset.mem_univ _, mul_neg_of_neg_of_pos (hpos j1) hxpos⟩
        simp at hbx; linarith
      simp only [hz, Finset.sum_const_zero]
      have : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
      linarith
  rw [hgam]
  have : ∑ j, y j = ell n k * ∑ j, x j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by simp [hx]; field_simp
  rw [this]
  nlinarith

theorem solution {n k d : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k)
    (mu : Fin k → EuclideanSpace ℝ (Fin d)) (sig : Fin n → Fin k)
    (hbal : Balanced n k sig) (g : Fin n → EuclideanSpace ℝ (Fin d))
    (Y : Matrix (Fin n) (Fin n) ℝ) (hY : SDPFeasible n k Y)
    (h17 : 0 ≤ S3 mu sig g Y + (1 / 4 : ℝ) * S4 mu sig Y) :
    gamma sig Y ≤ 4 * ell n k * IP1 mu sig g ∧
    IP1 mu sig g = oracleErr mu sig g :=
  ⟨gamma_le hn hk mu sig hbal g Y hY h17, ip_eq_oracle mu sig g⟩

end Fa16.DetB

end

-- ===== T1 =====
section
open MeasureTheory ProbabilityTheory

namespace Fa16
open HiddenIntSDP.OracleBound

lemma ystar_row {n k : ℕ} (hk : 2 ≤ k) (sig : Fin n → Fin k) (hbal : Balanced n k sig)
    (j : Fin n) : ∑ i, Ystar sig j i = ell n k := by
  have : ∑ i, Ystar sig j i = ((Finset.univ.filter (fun i => sig i = sig j)).card : ℝ) := by
    unfold Ystar
    rw [Finset.sum_boole]
    simp only [eq_comm]
  rw [this, DetB.block_card hk sig hbal]

lemma ystar_nonneg {n k : ℕ} (sig : Fin n → Fin k) (i j : Fin n) : 0 ≤ Ystar sig i j := by
  unfold Ystar; split_ifs <;> norm_num

lemma ystar_feasible {n k : ℕ} (hk : 2 ≤ k) (sig : Fin n → Fin k) (hbal : Balanced n k sig) :
    SDPFeasible n k (Ystar sig) := by
  refine ⟨?_, ?_, ?_, fun i j => ystar_nonneg sig i j⟩
  · funext i
    simp only [Matrix.mulVec, dotProduct, mul_one]
    rw [ystar_row hk sig hbal i]
    rfl
  · intro i; simp [Ystar]
  · have : Ystar sig = Fstar sig * Matrix.conjTranspose (Fstar sig) := by
      ext i j
      simp only [Ystar, Fstar, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
      rw [Finset.sum_eq_single (sig i) (fun b _ hb => by rw [if_neg (Ne.symm hb), zero_mul])
        (by simp)]
      rw [if_pos rfl, one_mul]
      by_cases h : sig i = sig j
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (Ne.symm h)]
    rw [this]
    exact Matrix.posSemidef_self_mul_conjTranspose _

lemma frob_sub_left {m : ℕ} (A B C : Matrix (Fin m) (Fin m) ℝ) :
    frob (A - B) C = frob A C - frob B C := by
  unfold frob
  simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma frob_sub_right {m : ℕ} (D A B : Matrix (Fin m) (Fin m) ℝ) :
    frob D (A - B) = frob D A - frob D B := by
  unfold frob
  simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma eGE {n k d : ℕ} (mu : Fin k → EuclideanSpace ℝ (Fin d)) (sig : Fin n → Fin k)
    (g : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    (Gmat g * (EH mu sig).transpose) i j = inner ℝ (mu (sig j)) (g i) := by
  simp [Matrix.mul_apply, Gmat, EH, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

lemma eEE {n k d : ℕ} (mu : Fin k → EuclideanSpace ℝ (Fin d)) (sig : Fin n → Fin k)
    (i j : Fin n) :
    (EH mu sig * (EH mu sig).transpose) i j = inner ℝ (mu (sig j)) (mu (sig i)) := by
  simp [Matrix.mul_apply, EH, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

lemma expand {n k d : ℕ} (mu : Fin k → EuclideanSpace ℝ (Fin d)) (sig : Fin n → Fin k)
    (g : Fin n → EuclideanSpace ℝ (Fin d)) (D : Matrix (Fin n) (Fin n) ℝ)
    (hR : ∀ i, ∑ j, D i j = 0) (hC : ∀ j, ∑ i, D i j = 0) (hsym : ∀ i j, D j i = D i j) :
    frob D (distMat (fun i => mu (sig i) + g i)) =
      -2 * (frob D (Gmat g * (Gmat g).transpose) + 2 * frob D (Gmat g * (EH mu sig).transpose)
        + frob D (EH mu sig * (EH mu sig).transpose)) := by
  have hpt : ∀ i j, D i j * distMat (fun i => mu (sig i) + g i) i j =
      D i j * ‖mu (sig i) + g i‖ ^ 2 + D i j * ‖mu (sig j) + g j‖ ^ 2
      - 2 * (D i j * inner ℝ (g i) (g j)) - 2 * (D i j * inner ℝ (mu (sig j)) (g i))
      - 2 * (D i j * inner ℝ (mu (sig i)) (g j))
      - 2 * (D i j * inner ℝ (mu (sig j)) (mu (sig i))) := by
    intro i j
    have e1 := norm_sub_sq_real (mu (sig i) + g i) (mu (sig j) + g j)
    have e2 : inner ℝ (mu (sig i) + g i) (mu (sig j) + g j) =
        inner ℝ (mu (sig j)) (mu (sig i)) + inner ℝ (mu (sig i)) (g j) +
        inner ℝ (mu (sig j)) (g i) + inner ℝ (g i) (g j) := by
      rw [inner_add_left, inner_add_right, inner_add_right,
        real_inner_comm (mu (sig j)) (mu (sig i)), real_inner_comm (mu (sig j)) (g i)]
      ring
    simp only [distMat]
    rw [e1, e2]
    ring
  have h1 : ∑ i, ∑ j, D i j * ‖mu (sig i) + g i‖ ^ 2 = 0 := by
    apply Finset.sum_eq_zero; intro i _
    rw [← Finset.sum_mul, hR i, zero_mul]
  have h2 : ∑ i, ∑ j, D i j * ‖mu (sig j) + g j‖ ^ 2 = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro j _
    rw [← Finset.sum_mul, hC j, zero_mul]
  have h3 : ∑ i, ∑ j, D i j * inner ℝ (mu (sig i)) (g j) =
      ∑ i, ∑ j, D i j * inner ℝ (mu (sig j)) (g i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsym]
  have hsum : frob D (distMat (fun i => mu (sig i) + g i)) =
      ∑ i, ∑ j, D i j * ‖mu (sig i) + g i‖ ^ 2 + ∑ i, ∑ j, D i j * ‖mu (sig j) + g j‖ ^ 2
      - 2 * ∑ i, ∑ j, D i j * inner ℝ (g i) (g j)
      - 2 * ∑ i, ∑ j, D i j * inner ℝ (mu (sig j)) (g i)
      - 2 * ∑ i, ∑ j, D i j * inner ℝ (mu (sig i)) (g j)
      - 2 * ∑ i, ∑ j, D i j * inner ℝ (mu (sig j)) (mu (sig i)) := by
    unfold frob
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpt i j]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  have hG : frob D (Gmat g * (Gmat g).transpose) = ∑ i, ∑ j, D i j * inner ℝ (g i) (g j) := by
    unfold frob; simp only [gram_apply]
  have hGE : frob D (Gmat g * (EH mu sig).transpose) =
      ∑ i, ∑ j, D i j * inner ℝ (mu (sig j)) (g i) := by
    unfold frob; simp only [eGE]
  have hEE : frob D (EH mu sig * (EH mu sig).transpose) =
      ∑ i, ∑ j, D i j * inner ℝ (mu (sig j)) (mu (sig i)) := by
    unfold frob; simp only [eEE]
  rw [hsum, hG, hGE, hEE, h1, h2, h3]
  ring

lemma S4_gen {n k d : ℕ} (mu : Fin k → EuclideanSpace ℝ (Fin d)) (sig : Fin n → Fin k)
    (D : Matrix (Fin n) (Fin n) ℝ)
    (hR : ∀ i, ∑ j, D i j = 0) (hC : ∀ j, ∑ i, D i j = 0) :
    frob D (EH mu sig * (EH mu sig).transpose) =
      -(1 / 2) * ∑ i, ∑ j, D i j * ‖mu (sig i) - mu (sig j)‖ ^ 2 := by
  have hpt : ∀ i j, D i j * (EH mu sig * (EH mu sig).transpose) i j =
      (1 / 2) * (D i j * ‖mu (sig i)‖ ^ 2) + (1 / 2) * (D i j * ‖mu (sig j)‖ ^ 2)
      - (1 / 2) * (D i j * ‖mu (sig i) - mu (sig j)‖ ^ 2) := by
    intro i j
    rw [eEE, norm_sub_sq_real, real_inner_comm (mu (sig i)) (mu (sig j))]
    ring
  have h1 : ∑ i, ∑ j, D i j * ‖mu (sig i)‖ ^ 2 = 0 := by
    apply Finset.sum_eq_zero; intro i _
    rw [← Finset.sum_mul, hR i, zero_mul]
  have h2 : ∑ i, ∑ j, D i j * ‖mu (sig j)‖ ^ 2 = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro j _
    rw [← Finset.sum_mul, hC j, zero_mul]
  calc frob D (EH mu sig * (EH mu sig).transpose)
      = ∑ i, ∑ j, ((1 / 2) * (D i j * ‖mu (sig i)‖ ^ 2) + (1 / 2) * (D i j * ‖mu (sig j)‖ ^ 2)
        - (1 / 2) * (D i j * ‖mu (sig i) - mu (sig j)‖ ^ 2)) := by
        unfold frob
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpt i j
    _ = (1 / 2) * ∑ i, ∑ j, D i j * ‖mu (sig i)‖ ^ 2 + (1 / 2) * ∑ i, ∑ j, D i j * ‖mu (sig j)‖ ^ 2
        - (1 / 2) * ∑ i, ∑ j, D i j * ‖mu (sig i) - mu (sig j)‖ ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = -(1 / 2) * ∑ i, ∑ j, D i j * ‖mu (sig i) - mu (sig j)‖ ^ 2 := by
        rw [h1, h2]; ring

lemma minSep_le' {k d : ℕ} (mu : Fin k → EuclideanSpace ℝ (Fin d)) (a b : Fin k) (h : a ≠ b) :
    minSep mu ≤ ‖mu a - mu b‖ := by
  unfold minSep
  exact ciInf_le ⟨0, by rintro _ ⟨p, rfl⟩; exact norm_nonneg _⟩
    (⟨(a, b), h⟩ : {p : Fin k × Fin k // p.1 ≠ p.2})

lemma minSep_nonneg' {k d : ℕ} (mu : Fin k → EuclideanSpace ℝ (Fin d)) : 0 ≤ minSep mu := by
  unfold minSep
  exact Real.iInf_nonneg fun _ => norm_nonneg _

lemma S4_le {n k d : ℕ} (hk : 2 ≤ k) (mu : Fin k → EuclideanSpace ℝ (Fin d))
    (sig : Fin n → Fin k) (hbal : Balanced n k sig) (Y : Matrix (Fin n) (Fin n) ℝ)
    (hY : SDPFeasible n k Y) :
    S4 mu sig Y ≤ -(minSep mu ^ 2 * gamma sig Y / 4) := by
  have hR : ∀ i, ∑ j, (Y - Ystar sig) i j = 0 := DetB.row_sum_D hk sig hbal Y hY
  have hC : ∀ j, ∑ i, (Y - Ystar sig) i j = 0 := DetB.col_sum_D hk sig hbal Y hY
  have hpt : ∀ i j, minSep mu ^ 2 / 2 * (|(Y - Ystar sig) i j| + (Y - Ystar sig) i j) ≤
      (Y - Ystar sig) i j * ‖mu (sig i) - mu (sig j)‖ ^ 2 := by
    intro i j
    have hDij : (Y - Ystar sig) i j = Y i j - (if sig i = sig j then 1 else 0) := by
      rw [Matrix.sub_apply]; rfl
    rw [hDij]
    by_cases h : sig i = sig j
    · rw [if_pos h, h, sub_self, norm_zero]
      have := DetB.psd_le_one Y hY.2.2.1 hY.2.1 i j
      rw [abs_of_nonpos (by linarith)]
      have e : minSep mu ^ 2 / 2 * (-(Y i j - 1) + (Y i j - 1)) = 0 := by ring
      rw [e]
      simp
    · rw [if_neg h, sub_zero, abs_of_nonneg (hY.2.2.2 i j)]
      have hm := minSep_le' mu (sig i) (sig j) h
      have hm0 := minSep_nonneg' mu
      have hsq : minSep mu ^ 2 ≤ ‖mu (sig i) - mu (sig j)‖ ^ 2 := pow_le_pow_left₀ hm0 hm 2
      nlinarith [hY.2.2.2 i j]
  have hsumD : ∑ i, ∑ j, (Y - Ystar sig) i j = 0 :=
    Finset.sum_eq_zero fun i _ => hR i
  have hlow : minSep mu ^ 2 / 2 * gamma sig Y ≤
      ∑ i, ∑ j, (Y - Ystar sig) i j * ‖mu (sig i) - mu (sig j)‖ ^ 2 := by
    calc minSep mu ^ 2 / 2 * gamma sig Y
        = ∑ i, ∑ j, minSep mu ^ 2 / 2 * (|(Y - Ystar sig) i j| + (Y - Ystar sig) i j) := by
          unfold gamma l1
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, hsumD, mul_zero, add_zero]
      _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
  unfold S4
  rw [S4_gen mu sig _ hR hC]
  linarith

lemma oracle_attained {n k d : ℕ} (mu : Fin k → EuclideanSpace ℝ (Fin d))
    (sig : Fin n → Fin k) (g : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∃ F : Matrix (Fin n) (Fin k) ℝ, IsAssignment F ∧
      eta mu sig g F ≤ eta mu sig g (Fstar sig) ∧
      oracleErr mu sig g = (1 / 2 : ℝ) * l1 (F - Fstar sig) := by
  classical
  set S := {v : ℝ | ∃ F : Matrix (Fin n) (Fin k) ℝ,
    IsAssignment F ∧ eta mu sig g F ≤ eta mu sig g (Fstar sig) ∧
    v = (1 / 2 : ℝ) * l1 (F - Fstar sig)} with hS
  have hT : {F : Matrix (Fin n) (Fin k) ℝ | ∀ j a, F j a = 0 ∨ F j a = 1}.Finite := by
    refine Set.Finite.subset (Set.Finite.pi (fun _ : Fin n => Set.Finite.pi
      (fun _ : Fin k => (Set.finite_singleton (1 : ℝ)).insert 0))) ?_
    intro F hF
    exact Set.mem_univ_pi.mpr fun j => Set.mem_univ_pi.mpr fun a => by
      rcases hF j a with h | h <;> simp [h]
  have hfin : S.Finite := by
    refine (hT.image (fun F => (1 / 2 : ℝ) * l1 (F - Fstar sig))).subset ?_
    rintro v ⟨F, hF, _, rfl⟩
    exact ⟨F, hF.1, rfl⟩
  have hne : S.Nonempty := by
    refine ⟨(1 / 2 : ℝ) * l1 (Fstar sig - Fstar sig), Fstar sig, ⟨?_, ?_⟩, le_refl _, rfl⟩
    · intro j a; unfold Fstar; split_ifs <;> simp
    · intro j; simp [Fstar]
  obtain ⟨F, hF, hFe, hv⟩ := hne.csSup_mem hfin
  exact ⟨F, hF, hFe, hv⟩

lemma l1_ystar {n k : ℕ} (hk : 2 ≤ k) (sig : Fin n → Fin k) (hbal : Balanced n k sig) :
    l1 (Ystar sig) = n * ell n k := by
  unfold l1
  calc ∑ i, ∑ j, |Ystar sig i j| = ∑ i, ∑ j, Ystar sig i j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          abs_of_nonneg (ystar_nonneg sig i j)
    _ = ∑ _i : Fin n, ell n k := Finset.sum_congr rfl fun i _ => ystar_row hk sig hbal i
    _ = n * ell n k := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma l1_fstar {n k : ℕ} (sig : Fin n → Fin k) : l1 (Fstar sig) = n := by
  unfold l1
  have h : ∀ j a, |Fstar sig j a| = Fstar sig j a := fun j a =>
    abs_of_nonneg (by unfold Fstar; split_ifs <;> norm_num)
  simp only [h]
  simp [Fstar]

lemma prob_tail (n : ℕ) (hn : 4 ≤ n) :
    (n : ℝ) ^ (-(8 : ℝ)) + Real.exp (-(n : ℝ) / 2) ≤
      (n : ℝ) ^ (-(1 : ℝ)) + 2 * Real.exp (-(n : ℝ)) := by
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn0' : (n : ℝ) ≠ 0 := hn0.ne'
  have hq : (0 : ℝ) < 1 + n := by linarith
  have hq' : (1 + (n : ℝ)) ≠ 0 := hq.ne'
  have h8 : (n : ℝ) ^ (-(8 : ℝ)) = ((n : ℝ) ^ 8)⁻¹ := by
    rw [Real.rpow_neg hn0.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h1 : (n : ℝ) ^ (-(1 : ℝ)) = (n : ℝ)⁻¹ := Real.rpow_neg_one _
  have hA : ((n : ℝ) ^ 8)⁻¹ ≤ ((n : ℝ) * (1 + n))⁻¹ := by
    apply inv_anti₀ (by positivity)
    have e1 : (1 : ℝ) + n ≤ (n : ℝ) ^ 2 := by nlinarith
    have e2 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc (n : ℝ) * (1 + n) ≤ (n : ℝ) * (n : ℝ) ^ 7 :=
          mul_le_mul_of_nonneg_left (e1.trans e2) hn0.le
      _ = (n : ℝ) ^ 8 := by ring
  have hB : Real.exp (-(n : ℝ) / 2) ≤ (1 + (n : ℝ))⁻¹ := by
    have e : -(n : ℝ) / 2 = -((n : ℝ) / 2) := by ring
    rw [e, Real.exp_neg]
    apply inv_anti₀ hq
    have := Real.quadratic_le_exp_of_nonneg (x := (n : ℝ) / 2) (by positivity)
    nlinarith
  have hC : ((n : ℝ) * (1 + n))⁻¹ + (1 + (n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
    field_simp
  have hE : 0 ≤ Real.exp (-(n : ℝ)) := (Real.exp_pos _).le
  rw [h8, h1]
  linarith

theorem thm1 :
    ∃ Cs : ℝ, 0 < Cs ∧ ∃ C : ℝ, 1 ≤ C ∧
    ∀ (n k d : ℕ), 4 ≤ n → 2 ≤ k →
    ∀ (mu : Fin k → EuclideanSpace ℝ (Fin d)) (sig : Fin n → Fin k), Balanced n k sig →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (g : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (τ : ℝ), 0 < τ →
      (∀ i, Measurable (g i)) → ProbabilityTheory.iIndepFun g P →
      (∀ i, ∫ ω, g i ω ∂P = 0) →
      (∀ i, HighDimProb.Deviations.subgaussianVectorNorm P (g i) ≤ ENNReal.ofReal τ) →
      Cs * (Real.sqrt ((k * d / n : ℝ) * Real.log n) + k * d / n + k) ≤
        (minSep mu / τ) ^ 2 →
      ∃ E : Set Ω, MeasurableSet E ∧
        1 - (n : ℝ) ^ (-C) - 2 * Real.exp (-(n : ℝ)) ≤ (P E).toReal ∧
        ∀ ω ∈ E, ∀ Y : Matrix (Fin n) (Fin n) ℝ,
          IsSDPOpt n k (distMat (fun i => mu (sig i) + g i ω)) Y →
          ∃ F, IsAssignment F ∧
            eta mu sig (fun i => g i ω) F ≤ eta mu sig (fun i => g i ω) (Fstar sig) ∧
            l1 (Y - Ystar sig) / l1 (Ystar sig) ≤
              2 * (l1 (F - Fstar sig) / l1 (Fstar sig)) := by
  refine ⟨300000, by norm_num, 1, le_refl _, ?_⟩
  intro n k d hn hk mu sig hbal Ω _ P _ g τ hτ hmeas hind hmean hsg hsnr
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hl := ell_pos' hn hk
  -- SNR conversions
  have hlog : Real.log n ≤ 2 * Real.sqrt n := by
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
    have h1 := Real.log_le_sub_one_of_pos hs
    have h2 : Real.log (Real.sqrt n) = Real.log n / 2 := Real.log_sqrt hn0.le
    linarith
  have hsqk : Real.sqrt ((k : ℝ) / n) * Real.log n ≤ 2 * k := by
    have e : Real.sqrt ((k : ℝ) / n) * Real.sqrt n = Real.sqrt k := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp
    have hk1 : Real.sqrt k ≤ k := by
      have : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      calc Real.sqrt k ≤ Real.sqrt ((k : ℝ) ^ 2) := Real.sqrt_le_sqrt this
        _ = k := Real.sqrt_sq hk0.le
    calc Real.sqrt ((k : ℝ) / n) * Real.log n
        ≤ Real.sqrt ((k : ℝ) / n) * (2 * Real.sqrt n) :=
          mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg _)
      _ = 2 * (Real.sqrt ((k : ℝ) / n) * Real.sqrt n) := by ring
      _ = 2 * Real.sqrt k := by rw [e]
      _ ≤ 2 * k := by linarith
  have hA0 : 0 ≤ Real.sqrt ((k * d / n : ℝ) * Real.log n) := Real.sqrt_nonneg _
  have hc0 : 0 ≤ (k * d / n : ℝ) := by positivity
  have hsnr1 : (150000 : ℝ) * (Real.sqrt ((k * d / n : ℝ) * Real.log n) +
      Real.sqrt ((k : ℝ) / n) * Real.log n + k * d / n) ≤ (minSep mu / τ) ^ 2 := by
    refine le_trans ?_ hsnr
    linarith
  have hsnr2 : (3200 : ℝ) * k * (d / n + 1 : ℝ) ≤ (minSep mu / τ) ^ 2 := by
    refine le_trans ?_ hsnr
    have e : (3200 : ℝ) * k * (d / n + 1 : ℝ) = 3200 * ((k * d / n : ℝ) + k) := by ring
    rw [e]
    linarith
  obtain ⟨E1, hE1m, hPE1, hE1⟩ :=
    prop1_sol n k d hn hk mu sig hbal Ω P g τ hτ hmeas hind hmean hsg hsnr1
  obtain ⟨E2, hE2m, hPE2, hE2⟩ :=
    prop2_sol n k d hn hk mu sig hbal Ω P g τ hτ hmeas hind hmean hsg hsnr2
  refine ⟨E1 ∩ E2, hE1m.inter hE2m, ?_, ?_⟩
  · have hu := measure_union_add_inter (μ := P) E1 hE2m
    have hu' := congrArg ENNReal.toReal hu
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hu'
    have hle : (P (E1 ∪ E2)).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
    have ht := prob_tail n hn
    linarith
  · intro ω hω Y hopt
    have hY := hopt.1
    have hS1 := hE1 ω hω.1 Y hopt
    have hS2' := hE2 ω hω.2 Y hY
    have hS2 := prop2_det hn hk sig hbal (fun i => g i ω) Y hY
    have hS4 := S4_le hk mu sig hbal Y hY
    -- optimality
    have hR : ∀ i, ∑ j, (Y - Ystar sig) i j = 0 := DetB.row_sum_D hk sig hbal Y hY
    have hC : ∀ j, ∑ i, (Y - Ystar sig) i j = 0 := DetB.col_sum_D hk sig hbal Y hY
    have hsym : ∀ i j, (Y - Ystar sig) j i = (Y - Ystar sig) i j := by
      intro i j
      have h1 : Y j i = Y i j := by
        have := hY.2.2.1.1.apply i j
        simpa using this
      have h2 : Ystar sig j i = Ystar sig i j := by
        unfold Ystar; simp [eq_comm]
      simp [Matrix.sub_apply, h1, h2]
    have hopt' := hopt.2 (Ystar sig) (ystar_feasible hk sig hbal)
    have hneg : frob (Y - Ystar sig) (distMat (fun i => mu (sig i) + g i ω)) ≤ 0 := by
      rw [frob_sub_left]; linarith
    rw [expand mu sig (fun i => g i ω) _ hR hC hsym] at hneg
    have hS12 : S1 sig (fun i => g i ω) Y + S2 sig (fun i => g i ω) Y =
        frob (Y - Ystar sig) (Gmat (fun i => g i ω) * (Gmat (fun i => g i ω)).transpose) := by
      unfold S1 S2
      dsimp only
      rw [frob_sub_right]
      ring
    have hS3 : S3 mu sig (fun i => g i ω) Y =
        frob (Y - Ystar sig) (Gmat (fun i => g i ω) * (EH mu sig).transpose) := rfl
    have hS4' : S4 mu sig Y = frob (Y - Ystar sig) (EH mu sig * (EH mu sig).transpose) := rfl
    have hγ : 0 ≤ gamma sig Y := by
      unfold gamma l1
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    have hmγ : 0 ≤ minSep mu ^ 2 * gamma sig Y := mul_nonneg (sq_nonneg _) hγ
    have h17 : 0 ≤ S3 mu sig (fun i => g i ω) Y + (1 / 4 : ℝ) * S4 mu sig Y := by
      rw [hS3, hS4']
      rw [hS4'] at hS4
      have hsum := hS12
      linarith
    obtain ⟨hγle, hIP⟩ := DetB.solution hn hk mu sig hbal (fun i => g i ω) Y hY h17
    obtain ⟨F, hF, hFe, hFv⟩ := oracle_attained mu sig (fun i => g i ω)
    refine ⟨F, hF, hFe, ?_⟩
    rw [l1_ystar hk sig hbal, l1_fstar sig, div_le_iff₀ (mul_pos hn0 hl)]
    have hg : l1 (Y - Ystar sig) = gamma sig Y := rfl
    rw [hg]
    have e : 2 * (l1 (F - Fstar sig) / n) * (n * ell n k) =
        2 * ell n k * l1 (F - Fstar sig) * ((n : ℝ) / n) := by ring
    rw [e, div_self hn0.ne', mul_one]
    rw [hIP, hFv] at hγle
    linarith

end Fa16

end

open HiddenIntSDP.OracleBound

theorem solution :
    ∃ Cs : ℝ, 0 < Cs ∧ ∃ C : ℝ, 1 ≤ C ∧
    ∀ (n k d : ℕ), 4 ≤ n → 2 ≤ k →
    ∀ (mu : Fin k → EuclideanSpace ℝ (Fin d)) (sig : Fin n → Fin k), Balanced n k sig →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (g : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (τ : ℝ), 0 < τ →
      (∀ i, Measurable (g i)) → ProbabilityTheory.iIndepFun g P →
      (∀ i, ∫ ω, g i ω ∂P = 0) →
      (∀ i, HighDimProb.Deviations.subgaussianVectorNorm P (g i) ≤ ENNReal.ofReal τ) →
      Cs * (Real.sqrt ((k * d / n : ℝ) * Real.log n) + k * d / n + k) ≤
        (minSep mu / τ) ^ 2 →
      ∃ E : Set Ω, MeasurableSet E ∧
        1 - (n : ℝ) ^ (-C) - 2 * Real.exp (-(n : ℝ)) ≤ (P E).toReal ∧
        ∀ ω ∈ E, ∀ Y : Matrix (Fin n) (Fin n) ℝ,
          IsSDPOpt n k (distMat (fun i => mu (sig i) + g i ω)) Y →
          ∃ F, IsAssignment F ∧
            eta mu sig (fun i => g i ω) F ≤ eta mu sig (fun i => g i ω) (Fstar sig) ∧
            l1 (Y - Ystar sig) / l1 (Ystar sig) ≤
              2 * (l1 (F - Fstar sig) / l1 (Fstar sig)) :=
  Fa16.thm1
