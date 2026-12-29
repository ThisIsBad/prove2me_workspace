import Mathlib
import Definitions.Def_HighDimProb_Deviations_SubgaussianVectorNorm_v2
import Definitions.Def_HiddenIntSDP_OracleBound_Proof

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

-- ===== Net =====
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

-- ===== Psi =====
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

-- ===== P2prob =====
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

-- ===== P2det =====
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

open HiddenIntSDP.OracleBound

theorem solution :
    (∀ (n k d : ℕ), 4 ≤ n → 2 ≤ k →
      ∀ (sig : Fin n → Fin k), Balanced n k sig →
      ∀ (g : Fin n → EuclideanSpace ℝ (Fin d))
        (Y : Matrix (Fin n) (Fin n) ℝ), SDPFeasible n k Y →
        S2 sig g Y ≤ (gamma sig Y / ell n k) * ‖Gmat g‖ ^ 2) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ (n k d : ℕ), 4 ≤ n → 2 ≤ k →
    ∀ (mu : Fin k → EuclideanSpace ℝ (Fin d)) (sig : Fin n → Fin k), Balanced n k sig →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (g : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (τ : ℝ), 0 < τ →
      (∀ i, Measurable (g i)) → ProbabilityTheory.iIndepFun g P →
      (∀ i, ∫ ω, g i ω ∂P = 0) →
      (∀ i, HighDimProb.Deviations.subgaussianVectorNorm P (g i) ≤ ENNReal.ofReal τ) →
      C * k * (d / n + 1 : ℝ) ≤ (minSep mu / τ) ^ 2 →
        ∃ E : Set Ω, MeasurableSet E ∧
          1 - Real.exp (-(n : ℝ) / 2) ≤ (P E).toReal ∧
          ∀ ω ∈ E, ∀ Y : Matrix (Fin n) (Fin n) ℝ,
            SDPFeasible n k Y →
            (gamma sig Y / ell n k) * ‖Gmat (fun i => g i ω)‖ ^ 2 ≤
              (1 / 100 : ℝ) * minSep mu ^ 2 * gamma sig Y := by
  refine ⟨fun n k d hn hk sig hbal g Y hY => Fa16.prop2_det hn hk sig hbal g Y hY,
    3200, by norm_num, ?_⟩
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
