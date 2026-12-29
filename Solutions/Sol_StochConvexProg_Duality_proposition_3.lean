import Mathlib
import Definitions.Def_StochConvexProg_Duality_Problem
import Definitions.Def_StochConvexProg_Duality_Dual

open MeasureTheory

namespace Fa7P

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

lemma cont_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {φ : E → ℝ} (h : ConvexOn ℝ Set.univ φ) : Continuous φ := by
  have := h.continuousOn_interior
  rw [interior_univ, continuousOn_univ] at this
  exact this

lemma conv_ub {ι : Type*} [Fintype ι] [DecidableEq ι] {φ : (ι → ℝ) → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) {R : ℝ} (hR : 0 ≤ R) (z : ι → ℝ) (hz : ‖z‖ ≤ R) :
    φ z ≤ ∑ i, (|φ (Pi.single i ((Fintype.card ι : ℝ) * R))| +
      |φ (Pi.single i (-((Fintype.card ι : ℝ) * R)))|) + |φ 0| := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : z = 0 := Subsingleton.elim _ _
    subst this; simp [le_abs_self]
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have hN1 : 1 ≤ N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have hNpos : 0 < N := by linarith
  have hz_eq : z = ∑ i, (1/N) • Pi.single i (N * z i) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
    field_simp
  have h1 : φ z ≤ ∑ i, (1/N) • φ (Pi.single i (N * z i)) := by
    conv_lhs => rw [hz_eq]
    apply hφ.map_sum_le
    · intro i _; positivity
    · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← hN]; field_simp
    · intro i _; exact Set.mem_univ _
  have h2 : ∀ i, φ (Pi.single i (N * z i)) ≤
      |φ (Pi.single i (N * R))| + |φ (Pi.single i (-(N * R)))| := by
    intro i
    have hzi : |z i| ≤ R := by
      have := norm_le_pi_norm z i
      rw [Real.norm_eq_abs] at this
      linarith
    have hseg1 : N * z i ∈ segment ℝ (-(N*R)) (N*R) := by
      rw [segment_eq_Icc (by nlinarith)]
      have := abs_le.mp hzi
      constructor <;> nlinarith
    have hseg : Pi.single i (N * z i) ∈ segment ℝ (Pi.single i (-(N*R)) : ι → ℝ)
        (Pi.single i (N * R)) := by
      obtain ⟨a, b, ha, hb, hab, he⟩ := hseg1
      refine ⟨a, b, ha, hb, hab, ?_⟩
      rw [← he]
      ext j
      by_cases h : j = i
      · subst h; simp
      · simp [Pi.single_apply, h]
    have := hφ.le_max_of_mem_segment (Set.mem_univ _) (Set.mem_univ _) hseg
    refine this.trans (max_le ?_ ?_)
    · linarith [le_abs_self (φ (Pi.single i (-(N*R)))), abs_nonneg (φ (Pi.single i (N*R)))]
    · linarith [le_abs_self (φ (Pi.single i (N*R))), abs_nonneg (φ (Pi.single i (-(N*R))))]
  calc φ z ≤ ∑ i, (1/N) • φ (Pi.single i (N * z i)) := h1
    _ ≤ ∑ i, (|φ (Pi.single i (N * R))| + |φ (Pi.single i (-(N * R)))|) := by
        apply Finset.sum_le_sum; intro i _
        rw [smul_eq_mul]
        have h3 := h2 i
        have h0 : 0 ≤ |φ (Pi.single i (N * R))| + |φ (Pi.single i (-(N * R)))| := by positivity
        have hN2 : 1/N ≤ 1 := by rw [div_le_one hNpos]; exact hN1
        have hN3 : 0 ≤ 1/N := by positivity
        nlinarith [mul_nonneg hN3 (sub_nonneg.mpr h3), mul_nonneg (sub_nonneg.mpr hN2) h0]
    _ ≤ _ := le_add_of_nonneg_right (abs_nonneg _)

/-- explicit upper bound of a convex function of two vector variables on a box -/
noncomputable def ubP {a b : ℕ} (φ : (Fin a → ℝ) × (Fin b → ℝ) → ℝ) (R : ℝ) : ℝ :=
  (∑ i : Fin a, (|φ (Pi.single i ((Fintype.card (Fin a) : ℝ) * (2 * R)), 0)| +
      |φ (Pi.single i (-((Fintype.card (Fin a) : ℝ) * (2 * R))), 0)|) + |φ (0, 0)|) +
  (∑ j : Fin b, (|φ (0, Pi.single j ((Fintype.card (Fin b) : ℝ) * (2 * R)))| +
      |φ (0, Pi.single j (-((Fintype.card (Fin b) : ℝ) * (2 * R))))|) + |φ (0, 0)|)

lemma ubP_nonneg {a b : ℕ} (φ : (Fin a → ℝ) × (Fin b → ℝ) → ℝ) (R : ℝ) : 0 ≤ ubP φ R := by
  unfold ubP; positivity

lemma conv_ub2 {a b : ℕ} {φ : (Fin a → ℝ) × (Fin b → ℝ) → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {R : ℝ} (hR : 0 ≤ R) (x : Fin a → ℝ) (y : Fin b → ℝ) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    φ (x, y) ≤ ubP φ R := by
  have hc1 : ConvexOn ℝ Set.univ (fun z : Fin a → ℝ => φ (z, 0)) := by
    refine ⟨convex_univ, fun u _ v _ α β hα hβ hαβ => ?_⟩
    have := hφ.2 (Set.mem_univ (u, (0 : Fin b → ℝ))) (Set.mem_univ (v, (0 : Fin b → ℝ))) hα hβ hαβ
    simpa [Prod.smul_mk, Prod.mk_add_mk] using this
  have hc2 : ConvexOn ℝ Set.univ (fun z : Fin b → ℝ => φ (0, z)) := by
    refine ⟨convex_univ, fun u _ v _ α β hα hβ hαβ => ?_⟩
    have := hφ.2 (Set.mem_univ ((0 : Fin a → ℝ), u)) (Set.mem_univ ((0 : Fin a → ℝ), v)) hα hβ hαβ
    simpa [Prod.smul_mk, Prod.mk_add_mk] using this
  have hb1 := conv_ub hc1 (by linarith : (0:ℝ) ≤ 2 * R) ((2:ℝ) • x) (by
    rw [norm_smul]; norm_num; linarith)
  have hb2 := conv_ub hc2 (by linarith : (0:ℝ) ≤ 2 * R) ((2:ℝ) • y) (by
    rw [norm_smul]; norm_num; linarith)
  have hmid : φ (x, y) ≤ (1/2 : ℝ) • φ ((2:ℝ) • x, 0) + (1/2 : ℝ) • φ (0, (2:ℝ) • y) := by
    have := hφ.2 (Set.mem_univ ((2:ℝ) • x, (0 : Fin b → ℝ))) (Set.mem_univ ((0 : Fin a → ℝ), (2:ℝ) • y))
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    have heq : ((1/2:ℝ) • ((2:ℝ) • x, (0 : Fin b → ℝ)) + (1/2:ℝ) • ((0 : Fin a → ℝ), (2:ℝ) • y))
        = (x, y) := by
      rw [Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk, smul_smul, smul_smul]; norm_num
    rw [heq] at this
    exact this
  have e1 : (0 : (Fin a → ℝ) × (Fin b → ℝ)) = (0, 0) := rfl
  try simp only [smul_eq_mul] at hmid
  unfold ubP
  have p1 : 0 ≤ ∑ i : Fin a, (|φ (Pi.single i ((Fintype.card (Fin a) : ℝ) * (2 * R)), 0)| +
      |φ (Pi.single i (-((Fintype.card (Fin a) : ℝ) * (2 * R))), 0)|) + |φ (0, 0)| := by positivity
  have p2 : 0 ≤ ∑ j : Fin b, (|φ (0, Pi.single j ((Fintype.card (Fin b) : ℝ) * (2 * R)))| +
      |φ (0, Pi.single j (-((Fintype.card (Fin b) : ℝ) * (2 * R))))|) + |φ (0, 0)| := by positivity
  linarith

/-- linear-growth lower bound for a convex function -/
lemma conv_lb {a b : ℕ} {φ : (Fin a → ℝ) × (Fin b → ℝ) → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (x : Fin a → ℝ) (y : Fin b → ℝ) :
    -((2 + ‖x‖ + ‖y‖) * (|φ (0, 0)| + ubP φ 1)) ≤ φ (x, y) := by
  set D : ℝ := 1 + ‖x‖ + ‖y‖ with hD
  have hD1 : 1 ≤ D := by rw [hD]; linarith [norm_nonneg x, norm_nonneg y]
  have hDpos : 0 < D := by linarith
  set B := ubP φ 1 with hB
  have hB0 : 0 ≤ B := ubP_nonneg φ 1
  have hQ : φ (-(1/D) • x, -(1/D) • y) ≤ B := by
    apply conv_ub2 hφ (by norm_num)
    · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
      rw [div_mul_eq_mul_div, one_mul, div_le_one hDpos]; linarith [norm_nonneg y]
    · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
      rw [div_mul_eq_mul_div, one_mul, div_le_one hDpos]; linarith [norm_nonneg x]
  set l : ℝ := 1 / (D + 1) with hl
  have hl0 : 0 ≤ l := by positivity
  have hl1 : 0 ≤ 1 - l := by rw [hl, sub_nonneg, div_le_one (by linarith)]; linarith
  have key := hφ.2 (Set.mem_univ (x, y)) (Set.mem_univ (-(1/D) • x, -(1/D) • y)) hl0 hl1
    (by ring)
  have hzero : l • (x, y) + (1 - l) • (-(1/D) • x, -(1/D) • y) = (0, 0) := by
    have hc : l + (1 - l) * (-(1/D)) = 0 := by rw [hl]; field_simp; ring
    ext i
    · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Prod.fst_zero, Pi.zero_apply]
      linear_combination (x i) * hc
    · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Prod.snd_zero, Pi.zero_apply]
      linear_combination (y i) * hc
  rw [hzero, smul_eq_mul, smul_eq_mul] at key
  have h1 : (D + 1) * l = 1 := by rw [hl]; field_simp
  have h2 : (D + 1) * (1 - l) = D := by rw [mul_sub, h1]; ring
  have key2 : (D + 1) * φ (0, 0) ≤ φ (x, y) + D * φ (-(1/D) • x, -(1/D) • y) := by
    have := mul_le_mul_of_nonneg_left key (by linarith : (0:ℝ) ≤ D + 1)
    calc (D + 1) * φ (0, 0) ≤ (D + 1) * (l * φ (x, y) + (1 - l) * φ (-(1/D) • x, -(1/D) • y)) := this
      _ = ((D + 1) * l) * φ (x, y) + ((D + 1) * (1 - l)) * φ (-(1/D) • x, -(1/D) • y) := by ring
      _ = _ := by rw [h1, h2, one_mul]
  have h3 : -|φ (0, 0)| ≤ φ (0, 0) := neg_abs_le _
  have h4 : D * φ (-(1/D) • x, -(1/D) • y) ≤ D * B := mul_le_mul_of_nonneg_left hQ hDpos.le
  have h5 : 2 + ‖x‖ + ‖y‖ = D + 1 := by rw [hD]; ring
  rw [h5]
  nlinarith [abs_nonneg (φ (0, 0))]

end Fa7P

namespace Fa7P

open StochConvexProg.Duality

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

variable {S : Type*} [MeasurableSpace S] {σ : Measure S} [IsProbabilityMeasure σ]
  {n₁ n₂ m₁ m₂ : ℕ}

/-! ### problem-specific measurability and integrability -/

def g0 (pr : Problem S σ n₁ n₂ m₁ m₂) (s : S) : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) → ℝ :=
  fun ξ => pr.f₂₀ s ξ.1 ξ.2

def gi (pr : Problem S σ n₁ n₂ m₁ m₂) (i : Fin m₂) (s : S) :
    (Fin n₁ → ℝ) × (Fin n₂ → ℝ) → ℝ :=
  fun ξ => pr.f₂ i s ξ.1 ξ.2

lemma g0_cont (pr : Problem S σ n₁ n₂ m₁ m₂) (s : S) : Continuous (g0 pr s) :=
  cont_of_convex (pr.f₂₀_convex s)

lemma gi_cont (pr : Problem S σ n₁ n₂ m₁ m₂) (i : Fin m₂) (s : S) : Continuous (gi pr i s) :=
  cont_of_convex (pr.f₂_convex i s)

lemma f10_cont (pr : Problem S σ n₁ n₂ m₁ m₂) : Continuous pr.f₁₀ := cont_of_convex pr.f₁₀_convex

lemma f1_cont (pr : Problem S σ n₁ n₂ m₁ m₂) (i : Fin m₁) : Continuous (pr.f₁ i) :=
  cont_of_convex (pr.f₁_convex i)

lemma g0_meas (pr : Problem S σ n₁ n₂ m₁ m₂) :
    Measurable (fun q : ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) × S => g0 pr q.2 q.1) :=
  measurable_uncurry_of_continuous_of_measurable (u := fun ξ s => g0 pr s ξ)
    (fun s => g0_cont pr s) (fun ξ => pr.f₂₀_measurable ξ.1 ξ.2)

lemma gi_meas (pr : Problem S σ n₁ n₂ m₁ m₂) (i : Fin m₂) :
    Measurable (fun q : ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) × S => gi pr i q.2 q.1) :=
  measurable_uncurry_of_continuous_of_measurable (u := fun ξ s => gi pr i s ξ)
    (fun s => gi_cont pr i s) (fun ξ => pr.f₂_measurable i ξ.1 ξ.2)

lemma comp_meas (pr : Problem S σ n₁ n₂ m₁ m₂) (x₁ : Fin n₁ → ℝ) {x₂ : S → Fin n₂ → ℝ}
    (hx : Measurable x₂) : Measurable (fun s => pr.f₂₀ s x₁ (x₂ s)) :=
  (g0_meas pr).comp ((measurable_const.prodMk hx).prodMk measurable_id)

lemma compi_meas (pr : Problem S σ n₁ n₂ m₁ m₂) (i : Fin m₂) (x₁ : Fin n₁ → ℝ)
    {x₂ : S → Fin n₂ → ℝ} (hx : Measurable x₂) : Measurable (fun s => pr.f₂ i s x₁ (x₂ s)) :=
  (gi_meas pr i).comp ((measurable_const.prodMk hx).prodMk measurable_id)

noncomputable def Mf (pr : Problem S σ n₁ n₂ m₁ m₂) (s : S) : ℝ :=
  |pr.f₂₀ s 0 0| + ubP (g0 pr s) 1

lemma Mf_nonneg (pr : Problem S σ n₁ n₂ m₁ m₂) (s : S) : 0 ≤ Mf pr s := by
  unfold Mf; have := ubP_nonneg (g0 pr s) 1; positivity

lemma ubP_int (pr : Problem S σ n₁ n₂ m₁ m₂) (R : ℝ) :
    Integrable (fun s => ubP (g0 pr s) R) σ := by
  unfold ubP g0
  dsimp only
  refine Integrable.add (Integrable.add (integrable_finset_sum _ (fun i _ =>
    ((pr.f₂₀_integrable _ _).abs).add (pr.f₂₀_integrable _ _).abs)) (pr.f₂₀_integrable _ _).abs)
    (Integrable.add (integrable_finset_sum _ (fun i _ =>
    ((pr.f₂₀_integrable _ _).abs).add (pr.f₂₀_integrable _ _).abs)) (pr.f₂₀_integrable _ _).abs)

lemma Mf_int (pr : Problem S σ n₁ n₂ m₁ m₂) : Integrable (Mf pr) σ :=
  (pr.f₂₀_integrable 0 0).abs.add (ubP_int pr 1)

lemma f20_lb (pr : Problem S σ n₁ n₂ m₁ m₂) (s : S) (x₁ : Fin n₁ → ℝ) (x₂ : Fin n₂ → ℝ) :
    -((2 + ‖x₁‖ + ‖x₂‖) * Mf pr s) ≤ pr.f₂₀ s x₁ x₂ :=
  conv_lb (φ := g0 pr s) (pr.f₂₀_convex s) x₁ x₂

lemma f20_ub (pr : Problem S σ n₁ n₂ m₁ m₂) (s : S) {R : ℝ} (hR : 0 ≤ R) (x₁ : Fin n₁ → ℝ)
    (x₂ : Fin n₂ → ℝ) (h1 : ‖x₁‖ ≤ R) (h2 : ‖x₂‖ ≤ R) : pr.f₂₀ s x₁ x₂ ≤ ubP (g0 pr s) R :=
  conv_ub2 (φ := g0 pr s) (pr.f₂₀_convex s) hR x₁ x₂ h1 h2

lemma linf_ae_le {E : Type*} [NormedAddCommGroup E] (x : Lp E ⊤ σ) :
    ∀ᵐ s ∂σ, ‖(x : S → E) s‖ ≤ ‖x‖ := by
  filter_upwards [ae_le_eLpNormEssSup (f := (x : S → E)) (μ := σ)] with s hs
  rw [Lp.norm_def, eLpNorm_exponent_top]
  have hne : eLpNormEssSup (x : S → E) σ ≠ ⊤ := by
    have := Lp.eLpNorm_ne_top x
    rwa [eLpNorm_exponent_top] at this
  have := ENNReal.toReal_mono hne hs
  simpa using this

lemma INT (pr : Problem S σ n₁ n₂ m₁ m₂) (x₁ : Fin n₁ → ℝ) (x₂ : Lp (Fin n₂ → ℝ) ⊤ σ) :
    Integrable (fun s => pr.f₂₀ s x₁ (x₂ s)) σ := by
  set R := max ‖x₁‖ ‖x₂‖ with hR
  have hR0 : 0 ≤ R := le_max_of_le_left (norm_nonneg _)
  refine ((ubP_int pr R).add ((Mf_int pr).const_mul (2 + 2 * R))).mono'
    (comp_meas pr x₁ (Lp.stronglyMeasurable x₂).measurable).aestronglyMeasurable ?_
  filter_upwards [linf_ae_le x₂] with s hs
  have h1 := f20_lb pr s x₁ (x₂ s)
  have h2 := f20_ub pr s hR0 x₁ (x₂ s) (le_max_left _ _) (hs.trans (le_max_right _ _))
  have h3 := Mf_nonneg pr s
  have h4 := ubP_nonneg (g0 pr s) R
  have h5 : ‖x₁‖ + ‖(x₂ : S → Fin n₂ → ℝ) s‖ ≤ 2 * R := by
    have := le_max_left ‖x₁‖ ‖x₂‖
    have := hs.trans (le_max_right ‖x₁‖ ‖x₂‖)
    linarith
  show ‖pr.f₂₀ s x₁ (x₂ s)‖ ≤ ubP (g0 pr s) R + (2 + 2 * R) * Mf pr s
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · nlinarith
  · nlinarith

/-! ### Hilbert space machinery -/

noncomputable abbrev eu (n : ℕ) : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm

lemma inner_eu {n : ℕ} (a b : Fin n → ℝ) : inner ℝ (eu n a) (eu n b) = a ⬝ᵥ b := by
  simp [eu, PiLp.inner_apply, dotProduct, mul_comm]

lemma norm_le_eu {n : ℕ} (a : Fin n → ℝ) : ‖a‖ ≤ ‖eu n a‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun i => ?_)
  have := PiLp.norm_apply_le (eu n a) i
  simpa using this

lemma abs_dot_le {n : ℕ} (a b : Fin n → ℝ) : |a ⬝ᵥ b| ≤ n * (‖a‖ * ‖b‖) := by
  unfold dotProduct
  calc |∑ i, a i * b i| ≤ ∑ i, |a i * b i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ‖a‖ * ‖b‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul (norm_le_pi_norm a i) (norm_le_pi_norm b i) (abs_nonneg _) (norm_nonneg _)
    _ = n * (‖a‖ * ‖b‖) := by simp

lemma aesm_dot {n : ℕ} {f g : S → Fin n → ℝ} (hf : AEStronglyMeasurable f σ)
    (hg : AEStronglyMeasurable g σ) : AEStronglyMeasurable (fun s => f s ⬝ᵥ g s) σ := by
  have hc : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.1 ⬝ᵥ p.2) :=
    continuous_fst.dotProduct continuous_snd
  exact hc.comp_aestronglyMeasurable (hf.prodMk hg)

variable (σ) in
noncomputable abbrev HH (n : ℕ) := Lp (EuclideanSpace ℝ (Fin n)) 2 σ

lemma memW {b : ℕ} {r : S → ℝ} (hr : MemLp r 2 σ) (x : Lp (Fin b → ℝ) ⊤ σ) :
    MemLp (fun s => r s • eu b (x s)) 2 σ := by
  have hx : MemLp (fun s => eu b (x s)) ⊤ σ :=
    (eu b : (Fin b → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin b)).comp_memLp x
  exact hx.smul hr

noncomputable def coW {b : ℕ} {r : S → ℝ} (hr : MemLp r 2 σ) :
    Lp (Fin b → ℝ) ⊤ σ →ₗ[ℝ] HH σ b where
  toFun x := (memW hr x).toLp _
  map_add' x y := by
    apply Lp.ext
    filter_upwards [(memW hr (x+y)).coeFn_toLp, (memW hr x).coeFn_toLp, (memW hr y).coeFn_toLp,
      Lp.coeFn_add x y, Lp.coeFn_add ((memW hr x).toLp _) ((memW hr y).toLp _)]
      with s h1 h2 h3 h4 h5
    rw [h5, h1, Pi.add_apply, h2, h3, h4, Pi.add_apply, map_add, smul_add]
  map_smul' c x := by
    apply Lp.ext
    filter_upwards [(memW hr (c • x)).coeFn_toLp, (memW hr x).coeFn_toLp, Lp.coeFn_smul c x,
      Lp.coeFn_smul c ((memW hr x).toLp _)] with s h1 h2 h3 h4
    rw [RingHom.id_apply, h4, h1, Pi.smul_apply, h2, h3, Pi.smul_apply, map_smul, smul_comm]

lemma coW_ae {b : ℕ} {r : S → ℝ} (hr : MemLp r 2 σ) (x : Lp (Fin b → ℝ) ⊤ σ) :
    (coW hr x : S → EuclideanSpace ℝ (Fin b)) =ᵐ[σ] fun s => r s • eu b (x s) :=
  (memW hr x).coeFn_toLp

/-- a.e.-convergent subsequence from convergence of the embeddings -/
lemma sub_ae {b : ℕ} {r : S → ℝ} (hr : MemLp r 2 σ) (hpos : ∀ s, 0 < r s)
    {x : ℕ → Lp (Fin b → ℝ) ⊤ σ} {x0 : Lp (Fin b → ℝ) ⊤ σ}
    (h : Filter.Tendsto (fun k => coW hr (x k)) Filter.atTop (nhds (coW hr x0))) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ s ∂σ, Filter.Tendsto (fun j => (x (ns j) : S → Fin b → ℝ) s) Filter.atTop
        (nhds ((x0 : S → Fin b → ℝ) s)) := by
  have hm : TendstoInMeasure σ (fun k => (coW hr (x k) : S → EuclideanSpace ℝ (Fin b)))
      Filter.atTop (coW hr x0) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
    · intro m; exact Lp.aestronglyMeasurable _
    · exact Lp.aestronglyMeasurable _
    · exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp h
  obtain ⟨ns, hns, hae⟩ := hm.exists_seq_tendsto_ae
  refine ⟨ns, hns, ?_⟩
  have h2 : ∀ᵐ s ∂σ, ∀ k, (coW hr (x k) : S → EuclideanSpace ℝ (Fin b)) s = r s • eu b (x k s) :=
    ae_all_iff.mpr (fun k => coW_ae hr (x k))
  filter_upwards [hae, h2, coW_ae hr x0] with s h1 h2 h3
  have hc : Continuous (fun z : EuclideanSpace ℝ (Fin b) => (eu b).symm ((r s)⁻¹ • z)) :=
    (eu b).symm.continuous.comp (continuous_const_smul _)
  have := (hc.tendsto _).comp h1
  have hne : r s ≠ 0 := (hpos s).ne'
  convert this using 1
  · funext j
    simp only [Function.comp, h2, smul_smul, inv_mul_cancel₀ hne, one_smul,
      ContinuousLinearEquiv.symm_apply_apply]
  · rw [h3]
    simp only [smul_smul, inv_mul_cancel₀ hne, one_smul, ContinuousLinearEquiv.symm_apply_apply]

/-- Cauchy–Schwarz bound for the weighted embedding -/
lemma cs_bound {b : ℕ} {r : S → ℝ} (hr : MemLp r 2 σ) (hr0 : ∀ s, 0 ≤ r s) {M : S → ℝ}
    (hM : ∀ s, M s ≤ r s ^ 2) (hM0 : ∀ s, 0 ≤ M s) (hMint : Integrable M σ)
    (x : Lp (Fin b → ℝ) ⊤ σ) :
    ∫ s, M s * ‖(x : S → Fin b → ℝ) s‖ ∂σ ≤ ‖hr.toLp r‖ * ‖coW hr x‖ := by
  set h := coW hr x with hh
  have hnm : MemLp (fun s => ‖(h : S → EuclideanSpace ℝ (Fin b)) s‖) 2 σ := (Lp.memLp h).norm
  have hinner := real_inner_le_norm (hr.toLp r) (hnm.toLp _)
  rw [L2.inner_def] at hinner
  have hnorm : ‖hnm.toLp _‖ = ‖h‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm, Lp.norm_def]
  rw [hnorm] at hinner
  have heq : (fun s => inner ℝ ((hr.toLp r : S → ℝ) s) ((hnm.toLp _ : S → ℝ) s)) =ᵐ[σ]
      fun s => r s * ‖(h : S → EuclideanSpace ℝ (Fin b)) s‖ := by
    filter_upwards [hr.coeFn_toLp, hnm.coeFn_toLp] with s h1 h2
    rw [h1, h2]; simp [mul_comm]
  rw [integral_congr_ae heq] at hinner
  have hint2 : Integrable (fun s => r s * ‖(h : S → EuclideanSpace ℝ (Fin b)) s‖) σ :=
    (L2.integrable_inner (𝕜 := ℝ) (hr.toLp r) (hnm.toLp _)).congr heq
  refine le_trans (integral_mono_ae ?_ hint2 ?_) hinner
  · refine (hMint.mul_const ‖x‖).mono' ((hMint.aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable x).norm) ?_
    filter_upwards [linf_ae_le x] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hM0 s) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left hs (hM0 s)
  · filter_upwards [coW_ae hr x] with s hs
    rw [hh, hs, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hr0 s)]
    calc M s * ‖(x : S → Fin b → ℝ) s‖ ≤ r s ^ 2 * ‖(x : S → Fin b → ℝ) s‖ :=
          mul_le_mul_of_nonneg_right (hM s) (norm_nonneg _)
      _ = r s * (r s * ‖(x : S → Fin b → ℝ) s‖) := by ring
      _ ≤ r s * (r s * ‖eu b ((x : S → Fin b → ℝ) s)‖) := by
          gcongr
          · exact hr0 s
          · exact hr0 s
          · exact norm_le_eu _

/-- decomposition of a continuous linear functional on `ℝᵃ × L²` along the embedding -/
lemma decomp {a b : ℕ} {r : S → ℝ} (hr : MemLp r 2 σ)
    (f : StrongDual ℝ ((Fin a → ℝ) × HH σ b)) :
    ∃ v : (Fin a → ℝ) × Lp (Fin b → ℝ) 1 σ, ∀ z : (Fin a → ℝ) × Lp (Fin b → ℝ) ⊤ σ,
      f (z.1, coW hr z.2) = z.1 ⬝ᵥ v.1 + ∫ s, z.2 s ⬝ᵥ v.2 s ∂σ := by
  set gH : HH σ b := (InnerProductSpace.toDual ℝ (HH σ b)).symm
    (f.comp (ContinuousLinearMap.inr ℝ (Fin a → ℝ) (HH σ b))) with hgH
  have hm1 : MemLp (fun s => (eu b).symm ((gH : S → EuclideanSpace ℝ (Fin b)) s)) 2 σ :=
    ((eu b).symm : EuclideanSpace ℝ (Fin b) →L[ℝ] (Fin b → ℝ)).comp_memLp gH
  have hm2 : MemLp (fun s => r s • (eu b).symm ((gH : S → EuclideanSpace ℝ (Fin b)) s)) 1 σ :=
    hm1.smul hr
  refine ⟨(fun i => f ((fun j => if i = j then (1:ℝ) else 0), 0), hm2.toLp _), ?_⟩
  intro z
  have hsplit : f (z.1, coW hr z.2) = f (z.1, 0) + f (0, coW hr z.2) := by
    rw [← map_add]; simp
  rw [hsplit]
  congr 1
  · have := LinearMap.pi_apply_eq_sum_univ
      (f.comp (ContinuousLinearMap.inl ℝ (Fin a → ℝ) (HH σ b))).toLinearMap z.1
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, smul_eq_mul] at this
    rw [this]
    rfl
  · have h1 : f (0, coW hr z.2) = inner ℝ gH (coW hr z.2) := by
      rw [hgH, InnerProductSpace.toDual_symm_apply]; rfl
    rw [h1, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [coW_ae hr z.2, hm2.coeFn_toLp] with s h2 h3
    rw [h2, h3, inner_smul_right, dotProduct_smul, smul_eq_mul]
    congr 1

end Fa7P

namespace Fa7P

open StochConvexProg.Duality

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

variable {S : Type*} [MeasurableSpace S] {σ : Measure S} [IsProbabilityMeasure σ]
  {n₁ n₂ m₁ m₂ : ℕ}

lemma fatou {g : ℕ → S → ℝ} {g0 : S → ℝ} (hg0 : ∀ k, 0 ≤ᵐ[σ] g k)
    (hint : ∀ k, Integrable (g k) σ) (hG : Integrable g0 σ)
    (hlim : ∀ᵐ s ∂σ, Filter.Tendsto (fun k => g k s) Filter.atTop (nhds (g0 s)))
    {c : ℕ → ℝ} {c0 : ℝ} (hc : ∀ k, ∫ s, g k s ∂σ ≤ c k)
    (hc0 : Filter.Tendsto c Filter.atTop (nhds c0)) : ∫ s, g0 s ∂σ ≤ c0 := by
  have hg00 : 0 ≤ᵐ[σ] g0 := by
    filter_upwards [hlim, ae_all_iff.mpr hg0] with s h1 h2
    exact ge_of_tendsto' h1 (fun k => h2 k)
  have hcnn : 0 ≤ c0 := ge_of_tendsto' hc0 (fun k => (integral_nonneg_of_ae (hg0 k)).trans (hc k))
  have hl1 : ∫⁻ s, ENNReal.ofReal (g0 s) ∂σ =
      ∫⁻ s, Filter.liminf (fun k => ENNReal.ofReal (g k s)) Filter.atTop ∂σ := by
    apply lintegral_congr_ae
    filter_upwards [hlim] with s hs
    exact ((ENNReal.tendsto_ofReal hs).liminf_eq).symm
  have hl2 := lintegral_liminf_le' (μ := σ) (u := Filter.atTop)
    (f := fun k s => ENNReal.ofReal (g k s))
    (fun k => (hint k).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
  have hl3 : ∀ k, ∫⁻ s, ENNReal.ofReal (g k s) ∂σ ≤ ENNReal.ofReal (c k) := by
    intro k
    rw [← ofReal_integral_eq_lintegral_ofReal (hint k) (hg0 k)]
    exact ENNReal.ofReal_le_ofReal (hc k)
  have hl4 : Filter.liminf (fun k => ∫⁻ s, ENNReal.ofReal (g k s) ∂σ) Filter.atTop ≤
      ENNReal.ofReal c0 := by
    rw [← (ENNReal.tendsto_ofReal hc0).liminf_eq]
    exact Filter.liminf_le_liminf (Filter.Eventually.of_forall hl3)
  have hfin : ∫⁻ s, ENNReal.ofReal (g0 s) ∂σ ≤ ENNReal.ofReal c0 := by
    rw [hl1]; exact hl2.trans hl4
  rw [integral_eq_lintegral_of_nonneg_ae hg00 hG.aestronglyMeasurable]
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfin
  rwa [ENNReal.toReal_ofReal hcnn] at this

lemma F_le_iff (pr : Problem S σ n₁ n₂ m₁ m₂) (x : XSpace σ n₁ n₂) (u : USpace σ m₁ m₂) (R : ℝ) :
    pr.F x u ≤ (R : EReal) ↔
      pr.Feasible x u ∧ pr.f₁₀ x.1 + ∫ s, pr.f₂₀ s x.1 (x.2 s) ∂σ ≤ R := by
  unfold Problem.F
  split_ifs with h
  · simp only [h, true_and]; exact EReal.coe_le_coe_iff
  · simp [h]

lemma F_ne_bot (pr : Problem S σ n₁ n₂ m₁ m₂) (x : XSpace σ n₁ n₂) (u : USpace σ m₁ m₂) :
    pr.F x u ≠ ⊥ := by
  unfold Problem.F
  split_ifs <;> simp

/-- the embedding of `X × U` into a normed space -/
noncomputable def TT {r : S → ℝ} (hr : MemLp r 2 σ) :
    (XSpace σ n₁ n₂ × USpace σ m₁ m₂) →ₗ[ℝ]
      (((Fin n₁ → ℝ) × HH σ n₂) × ((Fin m₁ → ℝ) × HH σ m₂)) :=
  LinearMap.prodMap (LinearMap.prodMap LinearMap.id (coW hr))
    (LinearMap.prodMap LinearMap.id (coW (memLp_const (1:ℝ))))

lemma TT_apply {r : S → ℝ} (hr : MemLp r 2 σ) (p : XSpace σ n₁ n₂ × USpace σ m₁ m₂) :
    TT hr p = ((p.1.1, coW hr p.1.2), (p.2.1, coW (memLp_const (1:ℝ)) p.2.2)) := rfl

/-- key closedness lemma -/
theorem KL (pr : Problem S σ n₁ n₂ m₁ m₂) {r : S → ℝ} (hr : MemLp r 2 σ) (hpos : ∀ s, 0 < r s)
    (hM : ∀ s, Mf pr s ≤ r s ^ 2) {p : ℕ → XSpace σ n₁ n₂ × USpace σ m₁ m₂}
    {p0 : XSpace σ n₁ n₂ × USpace σ m₁ m₂} {R : ℝ} (hA : ∀ k, pr.F (p k).1 (p k).2 ≤ R)
    (hT : Filter.Tendsto (fun k => TT hr (p k)) Filter.atTop (nhds (TT hr p0))) :
    pr.F p0.1 p0.2 ≤ R := by
  have hA' := fun k => (F_le_iff pr _ _ R).mp (hA k)
  simp only [TT_apply] at hT
  have h1 : Filter.Tendsto (fun k => (p k).1.1) Filter.atTop (nhds p0.1.1) :=
    hT.fst_nhds.fst_nhds
  have h2 : Filter.Tendsto (fun k => coW hr (p k).1.2) Filter.atTop (nhds (coW hr p0.1.2)) :=
    hT.fst_nhds.snd_nhds
  have h3 : Filter.Tendsto (fun k => (p k).2.1) Filter.atTop (nhds p0.2.1) :=
    hT.snd_nhds.fst_nhds
  have h4 : Filter.Tendsto (fun k => coW (memLp_const (1:ℝ)) (p k).2.2) Filter.atTop
      (nhds (coW (memLp_const (1:ℝ)) p0.2.2)) :=
    hT.snd_nhds.snd_nhds
  obtain ⟨ns1, hns1, hae1⟩ := sub_ae hr hpos h2
  obtain ⟨ns2, hns2, hae2⟩ := sub_ae (memLp_const (1:ℝ)) (fun _ => one_pos)
    (h4.comp hns1.tendsto_atTop)
  set φ := ns1 ∘ ns2 with hφ
  have hφm : StrictMono φ := hns1.comp hns2
  have hφt : Filter.Tendsto φ Filter.atTop Filter.atTop := hφm.tendsto_atTop
  have hx2 : ∀ᵐ s ∂σ, Filter.Tendsto (fun j => ((p (φ j)).1.2 : S → Fin n₂ → ℝ) s)
      Filter.atTop (nhds ((p0.1.2 : S → Fin n₂ → ℝ) s)) := by
    filter_upwards [hae1] with s hs
    exact hs.comp hns2.tendsto_atTop
  have hu2 : ∀ᵐ s ∂σ, Filter.Tendsto (fun j => ((p (φ j)).2.2 : S → Fin m₂ → ℝ) s)
      Filter.atTop (nhds ((p0.2.2 : S → Fin m₂ → ℝ) s)) := hae2
  have h1φ := h1.comp hφt
  have h3φ := h3.comp hφt
  have h2φ := h2.comp hφt
  -- feasibility of the limit
  have hfeas : pr.Feasible p0.1 p0.2 := by
    refine ⟨?_, ?_, ?_⟩
    · exact pr.C₁_closed.mem_of_tendsto h1 (Filter.Eventually.of_forall (fun k => (hA' k).1.1))
    · intro i
      exact le_of_tendsto_of_tendsto' (((f1_cont pr i).tendsto _).comp h1)
        (((continuous_apply i).tendsto _).comp h3) (fun k => (hA' k).1.2.1 i)
    · have hall : ∀ᵐ s ∂σ, ∀ k, ((p k).1.2 : S → Fin n₂ → ℝ) s ∈ pr.C₂ ∧
          ∀ i, pr.f₂ i s (p k).1.1 (((p k).1.2 : S → Fin n₂ → ℝ) s) ≤
            ((p k).2.2 : S → Fin m₂ → ℝ) s i :=
        ae_all_iff.mpr (fun k => (hA' k).1.2.2)
      filter_upwards [hall, hx2, hu2] with s hs hxs hus
      refine ⟨pr.C₂_closed.mem_of_tendsto hxs
        (Filter.Eventually.of_forall (fun j => (hs (φ j)).1)), fun i => ?_⟩
      have hcomp : Filter.Tendsto (fun j => pr.f₂ i s (p (φ j)).1.1 (((p (φ j)).1.2 : S → _) s))
          Filter.atTop (nhds (pr.f₂ i s p0.1.1 ((p0.1.2 : S → _) s))) :=
        ((gi_cont pr i s).tendsto _).comp (h1φ.prodMk_nhds hxs)
      exact le_of_tendsto_of_tendsto' hcomp (((continuous_apply i).tendsto _).comp hus)
        (fun j => (hs (φ j)).2 i)
  refine (F_le_iff pr _ _ R).mpr ⟨hfeas, ?_⟩
  -- objective via Fatou
  set M := Mf pr with hMdef
  have hM0 : ∀ s, 0 ≤ M s := Mf_nonneg pr
  have hMint : Integrable M σ := Mf_int pr
  set a : ℕ → Fin n₁ → ℝ := fun j => (p (φ j)).1.1 with ha
  set b : ℕ → Lp (Fin n₂ → ℝ) ⊤ σ := fun j => (p (φ j)).1.2 with hb
  set a0 := p0.1.1 with ha0
  set b0 := p0.1.2 with hb0
  have hbint : ∀ y : Lp (Fin n₂ → ℝ) ⊤ σ, Integrable (fun s => ‖(y : S → Fin n₂ → ℝ) s‖ * M s) σ := by
    intro y
    refine (hMint.const_mul ‖y‖).mono' ((Lp.aestronglyMeasurable y).norm.mul
      hMint.aestronglyMeasurable) ?_
    filter_upwards [linf_ae_le y] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hM0 s))]
    exact mul_le_mul_of_nonneg_right hs (hM0 s)
  let gk : ℕ → S → ℝ := fun j s => pr.f₂₀ s (a j) ((b j : S → Fin n₂ → ℝ) s) +
    (2 + ‖a j‖) * M s + ‖(b j : S → Fin n₂ → ℝ) s‖ * M s
  let gz : S → ℝ := fun s => pr.f₂₀ s a0 ((b0 : S → Fin n₂ → ℝ) s) +
    (2 + ‖a0‖) * M s + ‖(b0 : S → Fin n₂ → ℝ) s‖ * M s
  have hgk_int : ∀ j, Integrable (gk j) σ := fun j =>
    ((INT pr (a j) (b j)).add (hMint.const_mul _)).add (hbint (b j))
  have hgz_int : Integrable gz σ := ((INT pr a0 b0).add (hMint.const_mul _)).add (hbint b0)
  have hgk_nn : ∀ j, 0 ≤ᵐ[σ] gk j := by
    intro j
    refine Filter.Eventually.of_forall (fun s => ?_)
    have := f20_lb pr s (a j) ((b j : S → Fin n₂ → ℝ) s)
    simp only [gk, Pi.zero_apply]
    nlinarith [hM0 s]
  have hgk_int_eq : ∀ j, ∫ s, gk j s ∂σ = ∫ s, pr.f₂₀ s (a j) ((b j : S → Fin n₂ → ℝ) s) ∂σ +
      (2 + ‖a j‖) * ∫ s, M s ∂σ + ∫ s, ‖(b j : S → Fin n₂ → ℝ) s‖ * M s ∂σ := by
    intro j
    have i1 : Integrable (fun s => pr.f₂₀ s (a j) ((b j : S → Fin n₂ → ℝ) s) +
        (2 + ‖a j‖) * M s) σ := (INT pr (a j) (b j)).add (hMint.const_mul _)
    have e1 : ∫ s, gk j s ∂σ = ∫ s, (pr.f₂₀ s (a j) ((b j : S → Fin n₂ → ℝ) s) +
        (2 + ‖a j‖) * M s) ∂σ + ∫ s, ‖(b j : S → Fin n₂ → ℝ) s‖ * M s ∂σ :=
      integral_add i1 (hbint (b j))
    have e2 : ∫ s, (pr.f₂₀ s (a j) ((b j : S → Fin n₂ → ℝ) s) + (2 + ‖a j‖) * M s) ∂σ =
        ∫ s, pr.f₂₀ s (a j) ((b j : S → Fin n₂ → ℝ) s) ∂σ + ∫ s, (2 + ‖a j‖) * M s ∂σ :=
      integral_add (INT pr (a j) (b j)) (hMint.const_mul _)
    rw [e1, e2, integral_const_mul]
  have hgz_int_eq : ∫ s, gz s ∂σ = ∫ s, pr.f₂₀ s a0 ((b0 : S → Fin n₂ → ℝ) s) ∂σ +
      (2 + ‖a0‖) * ∫ s, M s ∂σ + ∫ s, ‖(b0 : S → Fin n₂ → ℝ) s‖ * M s ∂σ := by
    have i1 : Integrable (fun s => pr.f₂₀ s a0 ((b0 : S → Fin n₂ → ℝ) s) +
        (2 + ‖a0‖) * M s) σ := (INT pr a0 b0).add (hMint.const_mul _)
    have e1 : ∫ s, gz s ∂σ = ∫ s, (pr.f₂₀ s a0 ((b0 : S → Fin n₂ → ℝ) s) +
        (2 + ‖a0‖) * M s) ∂σ + ∫ s, ‖(b0 : S → Fin n₂ → ℝ) s‖ * M s ∂σ :=
      integral_add i1 (hbint b0)
    have e2 : ∫ s, (pr.f₂₀ s a0 ((b0 : S → Fin n₂ → ℝ) s) + (2 + ‖a0‖) * M s) ∂σ =
        ∫ s, pr.f₂₀ s a0 ((b0 : S → Fin n₂ → ℝ) s) ∂σ + ∫ s, (2 + ‖a0‖) * M s ∂σ :=
      integral_add (INT pr a0 b0) (hMint.const_mul _)
    rw [e1, e2, integral_const_mul]
  -- convergence of the weighted norms
  have hnormconv : Filter.Tendsto (fun j => ∫ s, ‖(b j : S → Fin n₂ → ℝ) s‖ * M s ∂σ)
      Filter.atTop (nhds (∫ s, ‖(b0 : S → Fin n₂ → ℝ) s‖ * M s ∂σ)) := by
    have hd : Filter.Tendsto (fun j => ‖coW hr (b j) - coW hr b0‖) Filter.atTop (nhds 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp h2φ
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_)
      (by simpa using hd.const_mul ‖hr.toLp r‖)
    rw [← integral_sub (hbint (b j)) (hbint b0)]
    calc ‖∫ s, (‖(b j : S → Fin n₂ → ℝ) s‖ * M s - ‖(b0 : S → Fin n₂ → ℝ) s‖ * M s) ∂σ‖
        ≤ ∫ s, M s * ‖((b j - b0 : Lp (Fin n₂ → ℝ) ⊤ σ) : S → Fin n₂ → ℝ) s‖ ∂σ := by
          refine norm_integral_le_of_norm_le ?_ ?_
          · exact (hMint.const_mul ‖b j - b0‖).mono' (hMint.aestronglyMeasurable.mul
              (Lp.aestronglyMeasurable _).norm) (by
                filter_upwards [linf_ae_le (b j - b0)] with s hs
                rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hM0 s) (norm_nonneg _)),
                  mul_comm]
                exact mul_le_mul_of_nonneg_right hs (hM0 s))
          · filter_upwards [Lp.coeFn_sub (b j) b0] with s hs
            rw [hs, Pi.sub_apply, ← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (hM0 s), mul_comm]
            exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (hM0 s)
      _ ≤ ‖hr.toLp r‖ * ‖coW hr (b j - b0)‖ :=
          cs_bound hr (fun s => (hpos s).le) hM hM0 hMint (b j - b0)
      _ = (eLpNorm r 2 σ).toReal * ‖coW hr (b j) - coW hr b0‖ := by rw [map_sub, Lp.norm_toLp]
  have hc0 : Filter.Tendsto (fun j => R - pr.f₁₀ (a j) + (2 + ‖a j‖) * ∫ s, M s ∂σ +
      ∫ s, ‖(b j : S → Fin n₂ → ℝ) s‖ * M s ∂σ) Filter.atTop
      (nhds (R - pr.f₁₀ a0 + (2 + ‖a0‖) * ∫ s, M s ∂σ +
        ∫ s, ‖(b0 : S → Fin n₂ → ℝ) s‖ * M s ∂σ)) := by
    refine ((tendsto_const_nhds.sub (((f10_cont pr).tendsto _).comp h1φ)).add
      ((tendsto_const_nhds.add ((continuous_norm.tendsto _).comp h1φ)).mul_const _)).add
      hnormconv
  have hlimg : ∀ᵐ s ∂σ, Filter.Tendsto (fun j => gk j s) Filter.atTop (nhds (gz s)) := by
    filter_upwards [hx2] with s hs
    have hf : Filter.Tendsto (fun j => pr.f₂₀ s (a j) ((b j : S → Fin n₂ → ℝ) s)) Filter.atTop
        (nhds (pr.f₂₀ s a0 ((b0 : S → Fin n₂ → ℝ) s))) :=
      ((g0_cont pr s).tendsto _).comp (h1φ.prodMk_nhds hs)
    exact (hf.add ((tendsto_const_nhds.add ((continuous_norm.tendsto _).comp h1φ)).mul_const _)).add
      (((continuous_norm.tendsto _).comp hs).mul_const _)
  have hfat := fatou hgk_nn hgk_int hgz_int hlimg (c := fun j => R - pr.f₁₀ (a j) +
      (2 + ‖a j‖) * ∫ s, M s ∂σ + ∫ s, ‖(b j : S → Fin n₂ → ℝ) s‖ * M s ∂σ)
    (fun j => by rw [hgk_int_eq]; linarith [(hA' (φ j)).2]) hc0
  rw [hgz_int_eq] at hfat
  linarith

end Fa7P

namespace Fa7P

open StochConvexProg.Duality

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

variable {S : Type*} [MeasurableSpace S] {σ : Measure S} [IsProbabilityMeasure σ]
  {n₁ n₂ m₁ m₂ : ℕ}

lemma int_dot {b : ℕ} (x : Lp (Fin b → ℝ) ⊤ σ) (w : Lp (Fin b → ℝ) 1 σ) :
    Integrable (fun s => (x : S → Fin b → ℝ) s ⬝ᵥ (w : S → Fin b → ℝ) s) σ := by
  refine ((L1.integrable_coeFn w).norm.const_mul (b * ‖x‖)).mono'
    (aesm_dot (Lp.aestronglyMeasurable x) (Lp.aestronglyMeasurable w)) ?_
  filter_upwards [linf_ae_le x] with s hs
  rw [Real.norm_eq_abs]
  calc _ ≤ b * (‖(x : S → Fin b → ℝ) s‖ * ‖(w : S → Fin b → ℝ) s‖) := abs_dot_le _ _
    _ ≤ b * (‖x‖ * ‖(w : S → Fin b → ℝ) s‖) := by gcongr
    _ = _ := by ring

/-- the pairing with a fixed `L¹` function as a linear map -/
noncomputable def pairL {b : ℕ} (w : Lp (Fin b → ℝ) 1 σ) : Lp (Fin b → ℝ) ⊤ σ →ₗ[ℝ] ℝ where
  toFun x := ∫ s, (x : S → Fin b → ℝ) s ⬝ᵥ (w : S → Fin b → ℝ) s ∂σ
  map_add' x y := by
    rw [← integral_add (int_dot x w) (int_dot y w)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add x y] with s hs
    rw [hs, Pi.add_apply, add_dotProduct]
  map_smul' c x := by
    rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c x] with s hs
    rw [hs, Pi.smul_apply, smul_dotProduct, smul_eq_mul]

lemma pairL_cont {b : ℕ} (w : Lp (Fin b → ℝ) 1 σ) :
    Continuous (fun x : Lp (Fin b → ℝ) ⊤ σ => ∫ s, (x : S → Fin b → ℝ) s ⬝ᵥ (w : S → Fin b → ℝ) s ∂σ) := by
  have := AddMonoidHomClass.continuous_of_bound (pairL w) (b * ∫ s, ‖(w : S → Fin b → ℝ) s‖ ∂σ)
    (fun x => by
      show ‖∫ s, (x : S → Fin b → ℝ) s ⬝ᵥ (w : S → Fin b → ℝ) s ∂σ‖ ≤ _
      calc ‖∫ s, (x : S → Fin b → ℝ) s ⬝ᵥ (w : S → Fin b → ℝ) s ∂σ‖
          ≤ ∫ s, b * ‖x‖ * ‖(w : S → Fin b → ℝ) s‖ ∂σ := by
            refine norm_integral_le_of_norm_le ((L1.integrable_coeFn w).norm.const_mul _) ?_
            filter_upwards [linf_ae_le x] with s hs
            rw [Real.norm_eq_abs]
            calc _ ≤ b * (‖(x : S → Fin b → ℝ) s‖ * ‖(w : S → Fin b → ℝ) s‖) := abs_dot_le _ _
              _ ≤ b * (‖x‖ * ‖(w : S → Fin b → ℝ) s‖) := by gcongr
              _ = _ := by ring
        _ = b * ‖x‖ * ∫ s, ‖(w : S → Fin b → ℝ) s‖ ∂σ := integral_const_mul _ _
        _ = _ := by ring)
  exact this

lemma weakLp_cont {b : ℕ} (w : Lp (Fin b → ℝ) 1 σ) :
    @Continuous (Lp (Fin b → ℝ) ⊤ σ) ℝ (weakLinf σ b) _
      (fun x => ∫ s, (x : S → Fin b → ℝ) s ⬝ᵥ (w : S → Fin b → ℝ) s ∂σ) := by
  unfold weakLinf
  exact continuous_iInf_dom (i := w) continuous_induced_dom

lemma weakX_cont (v : VSpace σ n₁ n₂) :
    @Continuous (XSpace σ n₁ n₂) ℝ (weakX σ n₁ n₂) _ (fun x => pairXV x v) := by
  unfold weakX
  exact continuous_iInf_dom (i := v) continuous_induced_dom

lemma weakU_cont (y : YSpace σ m₁ m₂) :
    @Continuous (USpace σ m₁ m₂) ℝ (weakU σ m₁ m₂) _ (fun u => pairUY u y) := by
  unfold weakU
  exact continuous_iInf_dom (i := y) continuous_induced_dom

lemma pair_cont (v : VSpace σ n₁ n₂) (y : YSpace σ m₁ m₂) :
    @Continuous (XSpace σ n₁ n₂ × USpace σ m₁ m₂) ℝ
      (@instTopologicalSpaceProd _ _ (weakX σ n₁ n₂) (weakU σ m₁ m₂)) _
      (fun p => pairXV p.1 v + pairUY p.2 y) := by
  have hA := @Continuous.comp _ _ _ (@instTopologicalSpaceProd _ _ (weakX σ n₁ n₂) (weakU σ m₁ m₂))
    (weakX σ n₁ n₂) _ Prod.fst (fun x => pairXV x v) (weakX_cont v)
    (@continuous_fst _ _ (weakX σ n₁ n₂) (weakU σ m₁ m₂))
  have hB := @Continuous.comp _ _ _ (@instTopologicalSpaceProd _ _ (weakX σ n₁ n₂) (weakU σ m₁ m₂))
    (weakU σ m₁ m₂) _ Prod.snd (fun u => pairUY u y) (weakU_cont y)
    (@continuous_snd _ _ (weakX σ n₁ n₂) (weakU σ m₁ m₂))
  exact @Continuous.add _ _ _ _ _ (@instTopologicalSpaceProd _ _ (weakX σ n₁ n₂) (weakU σ m₁ m₂))
    _ _ hA hB

/-- convex combination inequality for `F` -/
lemma F_comb (pr : Problem S σ n₁ n₂ m₁ m₂) {p q : XSpace σ n₁ n₂ × USpace σ m₁ m₂} {R R' : ℝ}
    (hp : pr.F p.1 p.2 ≤ R) (hq : pr.F q.1 q.2 ≤ R') {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : pr.F (a • p + b • q).1 (a • p + b • q).2 ≤ ((a * R + b * R' : ℝ) : EReal) := by
  obtain ⟨⟨hp1, hp2, hp3⟩, hpo⟩ := (F_le_iff pr _ _ R).mp hp
  obtain ⟨⟨hq1, hq2, hq3⟩, hqo⟩ := (F_le_iff pr _ _ R').mp hq
  have ex2 : ((a • p + b • q).1.2 : S → Fin n₂ → ℝ) =ᵐ[σ]
      fun s => a • (p.1.2 : S → Fin n₂ → ℝ) s + b • (q.1.2 : S → Fin n₂ → ℝ) s := by
    filter_upwards [Lp.coeFn_add (a • p.1.2) (b • q.1.2), Lp.coeFn_smul a p.1.2,
      Lp.coeFn_smul b q.1.2] with s h1 h2 h3
    show ((a • p.1.2 + b • q.1.2 : Lp (Fin n₂ → ℝ) ⊤ σ) : S → Fin n₂ → ℝ) s = _
    rw [h1, Pi.add_apply, h2, h3]; rfl
  have eu2 : ((a • p + b • q).2.2 : S → Fin m₂ → ℝ) =ᵐ[σ]
      fun s => a • (p.2.2 : S → Fin m₂ → ℝ) s + b • (q.2.2 : S → Fin m₂ → ℝ) s := by
    filter_upwards [Lp.coeFn_add (a • p.2.2) (b • q.2.2), Lp.coeFn_smul a p.2.2,
      Lp.coeFn_smul b q.2.2] with s h1 h2 h3
    show ((a • p.2.2 + b • q.2.2 : Lp (Fin m₂ → ℝ) ⊤ σ) : S → Fin m₂ → ℝ) s = _
    rw [h1, Pi.add_apply, h2, h3]; rfl
  have ex1 : (a • p + b • q).1.1 = a • p.1.1 + b • q.1.1 := rfl
  have eu1 : (a • p + b • q).2.1 = a • p.2.1 + b • q.2.1 := rfl
  refine (F_le_iff pr _ _ _).mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [ex1]; exact pr.C₁_convex hp1 hq1 ha hb hab
  · intro i
    rw [ex1, eu1]
    have := (pr.f₁_convex i).2 (Set.mem_univ p.1.1) (Set.mem_univ q.1.1) ha hb hab
    simp only [smul_eq_mul] at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hp2 i, hq2 i]
  · filter_upwards [hp3, hq3, ex2, eu2] with s h1 h2 h3 h4
    rw [h3, h4, ex1]
    refine ⟨pr.C₂_convex h1.1 h2.1 ha hb hab, fun i => ?_⟩
    have := (pr.f₂_convex i s).2 (Set.mem_univ (p.1.1, (p.1.2 : S → Fin n₂ → ℝ) s))
      (Set.mem_univ (q.1.1, (q.1.2 : S → Fin n₂ → ℝ) s)) ha hb hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [h1.2 i, h2.2 i]
  · rw [ex1]
    have hI1 := INT pr p.1.1 p.1.2
    have hI2 := INT pr q.1.1 q.1.2
    have hI := INT pr (a • p.1.1 + b • q.1.1) (a • p + b • q).1.2
    have hle : ∫ s, pr.f₂₀ s (a • p.1.1 + b • q.1.1) (((a • p + b • q).1.2 : S → Fin n₂ → ℝ) s) ∂σ ≤
        ∫ s, (a * pr.f₂₀ s p.1.1 ((p.1.2 : S → Fin n₂ → ℝ) s) +
          b * pr.f₂₀ s q.1.1 ((q.1.2 : S → Fin n₂ → ℝ) s)) ∂σ := by
      refine integral_mono_ae hI ((hI1.const_mul a).add (hI2.const_mul b)) ?_
      filter_upwards [ex2] with s hs
      rw [hs]
      have := (pr.f₂₀_convex s).2 (Set.mem_univ (p.1.1, (p.1.2 : S → Fin n₂ → ℝ) s))
        (Set.mem_univ (q.1.1, (q.1.2 : S → Fin n₂ → ℝ) s)) ha hb hab
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at this
      exact this
    rw [integral_add (hI1.const_mul a) (hI2.const_mul b), integral_const_mul,
      integral_const_mul] at hle
    have := (pr.f₁₀_convex).2 (Set.mem_univ p.1.1) (Set.mem_univ q.1.1) ha hb hab
    simp only [smul_eq_mul] at this
    nlinarith

theorem F_econvex (pr : Problem S σ n₁ n₂ m₁ m₂) :
    EConvex (fun p : XSpace σ n₁ n₂ × USpace σ m₁ m₂ => pr.F p.1 p.2) := by
  intro z hz z' hz' a b ha hb hab
  have := F_comb pr (p := z.1) (q := z'.1) hz hz' ha hb hab
  exact this

theorem F_somewhere (pr : Problem S σ n₁ n₂ m₁ m₂) :
    ∃ p : XSpace σ n₁ n₂ × USpace σ m₁ m₂, pr.F p.1 p.2 ≠ ⊤ := by
  classical
  obtain ⟨x₁, hx₁⟩ := pr.C₁_nonempty
  obtain ⟨c₂, hc₂⟩ := pr.C₂_nonempty
  choose B hB using fun i => pr.f₂_bounded i x₁ c₂
  let w : S → Fin m₂ → ℝ := fun s i => pr.f₂ i s x₁ c₂
  have hwm : Measurable w := measurable_pi_lambda _ (fun i => pr.f₂_measurable i x₁ c₂)
  have hwb : ∀ s, ‖w s‖ ≤ ∑ i, |B i| := by
    intro s
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => ?_)
    rw [Real.norm_eq_abs]
    exact (hB i s).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (B j)) (Finset.mem_univ i)))
  have hwL : MemLp w ⊤ σ := memLp_top_of_bound hwm.aestronglyMeasurable _ (ae_of_all _ hwb)
  have hcL : MemLp (fun _ : S => c₂) ⊤ σ := memLp_const c₂
  refine ⟨((x₁, hcL.toLp _), ((fun i => pr.f₁ i x₁), hwL.toLp _)), ?_⟩
  have hfeas : pr.Feasible (x₁, hcL.toLp _) ((fun i => pr.f₁ i x₁), hwL.toLp _) := by
    refine ⟨hx₁, fun i => le_refl _, ?_⟩
    filter_upwards [hcL.coeFn_toLp, hwL.coeFn_toLp] with s h1 h2
    refine ⟨?_, fun i => ?_⟩
    · show (hcL.toLp _ : S → Fin n₂ → ℝ) s ∈ pr.C₂
      rw [h1]; exact hc₂
    · show pr.f₂ i s x₁ ((hcL.toLp _ : S → Fin n₂ → ℝ) s) ≤ (hwL.toLp _ : S → Fin m₂ → ℝ) s i
      rw [h1, h2]
  unfold Problem.F
  rw [if_pos hfeas]
  exact EReal.coe_ne_top _

theorem F_weak_lsc (pr : Problem S σ n₁ n₂ m₁ m₂) :
    @LowerSemicontinuous (XSpace σ n₁ n₂ × USpace σ m₁ m₂) EReal
      (@instTopologicalSpaceProd _ _ (weakX σ n₁ n₂) (weakU σ m₁ m₂)) _
      (fun p : XSpace σ n₁ n₂ × USpace σ m₁ m₂ => pr.F p.1 p.2) := by
  set r : S → ℝ := fun s => Real.sqrt (1 + Mf pr s) with hrdef
  have hpos : ∀ s, 0 < r s := fun s => Real.sqrt_pos.mpr (by linarith [Mf_nonneg pr s])
  have hr2 : ∀ s, r s ^ 2 = 1 + Mf pr s := fun s => Real.sq_sqrt (by linarith [Mf_nonneg pr s])
  have hM : ∀ s, Mf pr s ≤ r s ^ 2 := fun s => by rw [hr2]; linarith
  have hr : MemLp r 2 σ := by
    have hm : AEStronglyMeasurable r σ :=
      Real.continuous_sqrt.comp_aestronglyMeasurable
        ((Mf_int pr).aestronglyMeasurable.const_add 1)
    rw [memLp_two_iff_integrable_sq hm]
    have : (fun s => r s ^ 2) = fun s => 1 + Mf pr s := funext hr2
    rw [this]
    exact (integrable_const 1).add (Mf_int pr)
  rw [@lowerSemicontinuous_iff_isClosed_preimage _
    (@instTopologicalSpaceProd _ _ (weakX σ n₁ n₂) (weakU σ m₁ m₂))]
  intro y
  induction y using EReal.rec with
  | bot =>
    have : (fun p : XSpace σ n₁ n₂ × USpace σ m₁ m₂ => pr.F p.1 p.2) ⁻¹' Set.Iic ⊥ = ∅ := by
      ext p; simp [F_ne_bot]
    rw [this]; exact @isClosed_empty _ (@instTopologicalSpaceProd _ _ (weakX σ n₁ n₂) (weakU σ m₁ m₂))
  | top =>
    have : (fun p : XSpace σ n₁ n₂ × USpace σ m₁ m₂ => pr.F p.1 p.2) ⁻¹' Set.Iic ⊤ = Set.univ := by
      ext p; simp
    rw [this]; exact @isClosed_univ _ (@instTopologicalSpaceProd _ _ (weakX σ n₁ n₂) (weakU σ m₁ m₂))
  | coe R =>
    set A := (fun p : XSpace σ n₁ n₂ × USpace σ m₁ m₂ => pr.F p.1 p.2) ⁻¹' Set.Iic (R : EReal)
      with hAdef
    have hconv : Convex ℝ A := by
      intro p hp q hq a b ha hb hab
      have := F_comb pr (p := p) (q := q) (R := R) (R' := R) hp hq ha hb hab
      show pr.F (a • p + b • q).1 (a • p + b • q).2 ≤ (R : EReal)
      rwa [← add_mul, hab, one_mul] at this
    rw [← @isOpen_compl_iff _ _ (@instTopologicalSpaceProd _ _ (weakX σ n₁ n₂) (weakU σ m₁ m₂)),
      @isOpen_iff_forall_mem_open _ (@instTopologicalSpaceProd _ _ (weakX σ n₁ n₂) (weakU σ m₁ m₂))]
    intro p0 hp0
    have hnot : TT hr p0 ∉ closure (TT hr '' A) := by
      intro hcl
      rw [mem_closure_iff_seq_limit] at hcl
      obtain ⟨z, hzA, hzlim⟩ := hcl
      choose p hpA hpz using hzA
      apply hp0
      have hlim : Filter.Tendsto (fun k => TT hr (p k)) Filter.atTop (nhds (TT hr p0)) := by
        have : (fun k => TT hr (p k)) = z := funext hpz
        rw [this]; exact hzlim
      exact KL pr hr hpos hM (p := p) (fun k => hpA k) hlim
    obtain ⟨f, c, hfc, hfA⟩ := geometric_hahn_banach_point_closed
      ((hconv.linear_image (TT hr)).closure) isClosed_closure hnot
    set fX := f.comp (ContinuousLinearMap.inl ℝ ((Fin n₁ → ℝ) × HH σ n₂) ((Fin m₁ → ℝ) × HH σ m₂))
    set fU := f.comp (ContinuousLinearMap.inr ℝ ((Fin n₁ → ℝ) × HH σ n₂) ((Fin m₁ → ℝ) × HH σ m₂))
    obtain ⟨v, hv⟩ := decomp hr fX
    obtain ⟨y, hy⟩ := decomp (memLp_const (1:ℝ)) fU
    have hfT : ∀ p, f (TT hr p) = pairXV p.1 v + pairUY p.2 y := by
      intro p
      rw [TT_apply]
      have hs : f ((p.1.1, coW hr p.1.2), (p.2.1, coW (memLp_const (1:ℝ)) p.2.2)) =
          fX (p.1.1, coW hr p.1.2) + fU (p.2.1, coW (memLp_const (1:ℝ)) p.2.2) := by
        simp only [fX, fU, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
          ContinuousLinearMap.inr_apply, ← map_add]
        simp
      rw [hs, hv p.1, hy p.2]
      rfl
    refine ⟨{p | pairXV p.1 v + pairUY p.2 y < c}, ?_, ?_, ?_⟩
    · intro p hp hpA
      have h1 := hfA (TT hr p) (subset_closure ⟨p, hpA, rfl⟩)
      rw [hfT] at h1
      exact absurd hp (not_lt.mpr h1.le)
    · exact @isOpen_lt ℝ _ _ _ _ (@instTopologicalSpaceProd _ _ (weakX σ n₁ n₂) (weakU σ m₁ m₂))
        _ _ (pair_cont v y) (@continuous_const _ _
          (@instTopologicalSpaceProd _ _ (weakX σ n₁ n₂) (weakU σ m₁ m₂)) _ c)
    · show pairXV p0.1 v + pairUY p0.2 y < c
      rw [← hfT]; exact hfc

lemma std_le_weak :
    (instTopologicalSpaceProd : TopologicalSpace (XSpace σ n₁ n₂ × USpace σ m₁ m₂)) ≤
      @instTopologicalSpaceProd _ _ (weakX σ n₁ n₂) (weakU σ m₁ m₂) := by
  rw [← continuous_id_iff_le]
  have hX : @Continuous (XSpace σ n₁ n₂) (XSpace σ n₁ n₂) _ (weakX σ n₁ n₂) id := by
    unfold weakX
    rw [continuous_iInf_rng]
    intro v
    rw [continuous_induced_rng]
    exact (continuous_fst.dotProduct continuous_const).add ((pairL_cont v.2).comp continuous_snd)
  have hU : @Continuous (USpace σ m₁ m₂) (USpace σ m₁ m₂) _ (weakU σ m₁ m₂) id := by
    unfold weakU
    rw [continuous_iInf_rng]
    intro y
    rw [continuous_induced_rng]
    exact (continuous_fst.dotProduct continuous_const).add ((pairL_cont y.2).comp continuous_snd)
  exact @Continuous.prodMk _ _ _ (weakX σ n₁ n₂) (weakU σ m₁ m₂) _ Prod.fst Prod.snd
    (@Continuous.comp _ _ _ _ _ (weakX σ n₁ n₂) Prod.fst id hX continuous_fst)
    (@Continuous.comp _ _ _ _ _ (weakU σ m₁ m₂) Prod.snd id hU continuous_snd)

theorem F_lsc (pr : Problem S σ n₁ n₂ m₁ m₂) :
    LowerSemicontinuous (fun p : XSpace σ n₁ n₂ × USpace σ m₁ m₂ => pr.F p.1 p.2) := by
  intro p y hy
  exact Filter.Eventually.filter_mono (nhds_mono std_le_weak) (F_weak_lsc pr p y hy)

end Fa7P

open StochConvexProg.Duality in
theorem solution {S : Type*} [MeasurableSpace S] {σ : Measure S}
    [IsProbabilityMeasure σ] {n₁ n₂ m₁ m₂ : ℕ} (pr : Problem S σ n₁ n₂ m₁ m₂) :
    EConvex (fun p : XSpace σ n₁ n₂ × USpace σ m₁ m₂ => pr.F p.1 p.2) ∧
      (∃ p : XSpace σ n₁ n₂ × USpace σ m₁ m₂, pr.F p.1 p.2 ≠ ⊤) ∧
      LowerSemicontinuous (fun p : XSpace σ n₁ n₂ × USpace σ m₁ m₂ => pr.F p.1 p.2) ∧
      @LowerSemicontinuous (XSpace σ n₁ n₂ × USpace σ m₁ m₂) EReal
        (@instTopologicalSpaceProd _ _ (weakX σ n₁ n₂) (weakU σ m₁ m₂)) _
        (fun p : XSpace σ n₁ n₂ × USpace σ m₁ m₂ => pr.F p.1 p.2) :=
  ⟨Fa7P.F_econvex pr, Fa7P.F_somewhere pr, Fa7P.F_lsc pr, Fa7P.F_weak_lsc pr⟩
