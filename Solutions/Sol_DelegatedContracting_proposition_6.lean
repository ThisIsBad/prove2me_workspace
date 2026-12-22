import Mathlib
import Definitions.Def_DelegatedContracting_Resale

set_option linter.all false
open MeasureTheory ProbabilityTheory DelegatedContracting

namespace DC6

abbrev I := unitInterval
abbrev X4 : Type := ℝ × ℝ × ℝ × ℝ
local instance mtop : MeasurableSpace (Menu X4) := ⊤
theorem mtop_meas {β : Type*} [MeasurableSpace β] (f : Menu X4 → β) : Measurable f :=
  fun _ _ => trivial

noncomputable abbrev νb : Measure I := volume

theorem cdf_vol {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : DelegatedContracting.cdf νb x = x := by
  unfold DelegatedContracting.cdf
  have : {θ : unitInterval | (θ:ℝ) ≤ x} = Set.Iic ⟨x, hx⟩ := by ext; simp [← Subtype.coe_le_coe]
  rw [this, unitInterval.volume_Iic]; simp [hx.1]

/-- the spikes -/
noncomputable def g (n : ℕ) (θ : I) : ℝ := if (θ:ℝ) ≤ 1 / ((n:ℝ) + 1) then (n:ℝ) + 1 else 0

theorem g_meas (n : ℕ) : Measurable (g n) :=
  Measurable.ite (measurable_subtype_coe measurableSet_Iic) measurable_const measurable_const

theorem g0 (θ : I) : g 0 θ = 1 := by simp [g, θ.2.2]

theorem g_int (n : ℕ) : Integrable (g n) νb ∧ ∫ θ, g n θ ∂νb = 1 := by
  have hn : (0:ℝ) < (n:ℝ) + 1 := by positivity
  have hmem : 1 / ((n:ℝ) + 1) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity, by rw [div_le_one hn]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]⟩
  have hms : MeasurableSet {θ : I | (θ:ℝ) ≤ 1 / ((n:ℝ) + 1)} := measurable_subtype_coe measurableSet_Iic
  have h1 : g n = Set.indicator {θ : I | (θ:ℝ) ≤ 1 / ((n:ℝ) + 1)} (fun _ => (n:ℝ) + 1) := by
    funext θ; simp [g, Set.indicator]
  refine ⟨by rw [h1]; exact (integrable_const _).indicator hms, ?_⟩
  rw [h1, integral_indicator hms]
  have h2 := cdf_vol hmem
  unfold DelegatedContracting.cdf at h2
  simp only [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ]
  rw [h2]; field_simp

theorem g_ev {θ : I} (h : (0:ℝ) < θ) : ∃ N, ∀ n ≥ N, g n θ = 0 := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt h
  refine ⟨N, fun n hn => ?_⟩
  unfold g
  rw [if_neg]
  rw [not_le]
  refine lt_of_le_of_lt ?_ hN
  apply one_div_le_one_div_of_le (by positivity)
  have : (N:ℝ) ≤ n := by exact_mod_cast hn
  linarith

noncomputable def pr (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)
theorem pr_pos (n : ℕ) : 0 < pr n := by unfold pr; positivity

theorem pr_sum : HasSum pr 1 := by
  have h1 := (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_right (1/2)
  have h2 : (fun n : ℕ => (1/2:ℝ) ^ n * (1/2)) = pr := by funext n; simp [pr, pow_succ]
  have h3 : ((1:ℝ) - 1/2)⁻¹ * (1/2) = 1 := by norm_num
  rw [h2, h3] at h1
  exact h1

noncomputable def pmf : PMF ℕ := ⟨fun n => ENNReal.ofReal (pr n), by
  refine ENNReal.summable.hasSum_iff.2 ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (pr_pos n).le) pr_sum.summable, pr_sum.tsum_eq,
    ENNReal.ofReal_one]⟩

noncomputable def ρ : Measure ℕ := pmf.toMeasure
instance : IsProbabilityMeasure ρ := PMF.toMeasure.isProbabilityMeasure _

theorem ρ_real (n : ℕ) : ρ.real {n} = pr n := by
  rw [measureReal_def, ρ, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton n)]
  exact ENNReal.toReal_ofReal (pr_pos n).le

theorem ρ_int {f : ℕ → ℝ} {N : ℕ} (h : ∀ n ≥ N, f n = 0) :
    Integrable f ρ ∧ ∫ n, f n ∂ρ = ∑ n ∈ Finset.range N, pr n * f n := by
  have hi : Integrable f ρ := by
    refine Integrable.mono' (integrable_const (∑ i ∈ Finset.range N, |f i|))
      (measurable_from_nat).aestronglyMeasurable (Filter.Eventually.of_forall fun n => ?_)
    rw [Real.norm_eq_abs]
    by_cases hn : n < N
    · exact Finset.single_le_sum (f := fun i => |f i|) (fun i _ => abs_nonneg _) (Finset.mem_range.2 hn)
    · rw [h n (not_lt.1 hn), abs_zero]; exact Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨hi, ?_⟩
  rw [integral_countable' hi, tsum_eq_sum (s := Finset.range N)]
  · simp [ρ_real]
  · intro n hn; rw [h n (not_lt.1 (fun h => hn (Finset.mem_range.2 h)))]; simp

/-- transfers paid by the delegate at menu `n` -/
noncomputable def H (M : ℝ) (n : ℕ) (θ : I) : ℝ := M * (g n θ - g (n + 1) θ) / pr n

theorem H_meas (M : ℝ) (n : ℕ) : Measurable (H M n) :=
  (((g_meas n).sub (g_meas (n+1))).const_mul M).div_const _

theorem H_int (M : ℝ) (n : ℕ) : Integrable (H M n) νb ∧ ∫ θ, H M n θ ∂νb = 0 := by
  have h1 := g_int n
  have h2 := g_int (n + 1)
  refine ⟨((h1.1.sub h2.1).const_mul M).div_const _, ?_⟩
  unfold H
  rw [integral_div, integral_const_mul, integral_sub h1.1 h2.1, h1.2, h2.2]; simp

theorem H_sum (M : ℝ) {θ : I} (h : (0:ℝ) < θ) :
    Integrable (fun n => H M n θ) ρ ∧ ∫ n, H M n θ ∂ρ = M := by
  obtain ⟨N, hN⟩ := g_ev h
  have h1 := ρ_int (f := fun n => H M n θ) (N := N) (fun n hn => by
    simp [H, hN n hn, hN (n+1) (by omega)])
  refine ⟨h1.1, h1.2.trans ?_⟩
  have : ∀ n ∈ Finset.range N, pr n * H M n θ = M * (g n θ - g (n+1) θ) := by
    intro n _; unfold H; have := (pr_pos n).ne'; field_simp
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum, Finset.sum_range_sub' (fun n => g n θ), hN N le_rfl, g0]
  ring

/-- the menus -/
def C (n : ℕ) : Menu X4 := Menu.ofSet (insert (0, 0, 0, (n:ℝ) + 1) {z | z.1 = 0 ∧ z.2.1 = 0 ∧ z.2.2.2 = 0})

theorem mem_C {n : ℕ} {z : X4} : z ∈ Menu.toSet (C n) ↔
    z = (0, 0, 0, (n:ℝ) + 1) ∨ (z.1 = 0 ∧ z.2.1 = 0 ∧ z.2.2.2 = 0) := Iff.rfl

theorem C_inj : Function.Injective C := by
  intro m n h
  have h1 : ((0, 0, 0, (m:ℝ) + 1) : X4) ∈ Menu.toSet (C n) := by
    rw [← h]; exact mem_C.2 (Or.inl rfl)
  rcases mem_C.1 h1 with h2 | h2
  · simp only [Prod.mk.injEq, true_and] at h2
    have : (m:ℝ) = n := by linarith
    exact_mod_cast this
  · have h3 : (m:ℝ) + 1 = 0 := h2.2.2
    have := (Nat.cast_nonneg m : (0:ℝ) ≤ m); linarith

theorem C_ne (n : ℕ) : C n ≠ optOutMenu ((0, 0, 0, 0) : X4) := by
  intro h
  have h1 : ((0, 0, 1, 0) : X4) ∈ Menu.toSet (C n) := mem_C.2 (Or.inr ⟨rfl, rfl, rfl⟩)
  rw [h] at h1
  have : ((0, 0, 1, 0) : X4) = (0, 0, 0, 0) := h1
  simp at this

noncomputable def dec : Menu X4 → ℕ := Function.extend C (fun n => n + 1) (fun _ => 0)
theorem dec_C (n : ℕ) : dec (C n) = n + 1 := C_inj.extend_apply _ _ _
theorem dec_o : dec (optOutMenu (0, 0, 0, 0)) = 0 :=
  Function.extend_apply' _ _ _ (by rintro ⟨n, hn⟩; exact C_ne n hn)

noncomputable def K (M : ℝ) : ℕ → I → ℝ
  | 0, _ => 0
  | n + 1, θ => H M n θ

theorem K_meas (M : ℝ) : Measurable (fun p : ℕ × I => K M p.1 p.2) := by
  refine measurable_from_prod_countable_right fun n => ?_
  cases n with
  | zero => exact measurable_const
  | succ n => exact H_meas M n

noncomputable def fz (M : ℝ) (p : Menu X4 × I) : X4 := (0, 0, K M (dec p.1) p.2, 0)

theorem fz_meas (M : ℝ) : Measurable (fz M) := by
  have h : Measurable (fun p : Menu X4 × I => K M (dec p.1) p.2) :=
    (K_meas M).comp (((mtop_meas dec).comp measurable_fst).prodMk measurable_snd)
  exact measurable_const.prodMk (measurable_const.prodMk (h.prodMk measurable_const))

theorem fz_C (M : ℝ) (n : ℕ) (θ : I) : fz M (C n, θ) = (0, 0, H M n θ, 0) := by
  unfold fz; simp only [dec_C]; rfl
theorem fz_o (M : ℝ) (θ : I) : fz M (optOutMenu (0, 0, 0, 0), θ) = (0, 0, 0, 0) := by
  unfold fz; simp only [dec_o]; rfl

noncomputable def Q (M : ℝ) : Profile I I X4 :=
  ⟨fun _ => ρ.map C, Kernel.deterministic (fz M) (fz_meas M), fun _ _ => Measure.dirac 0⟩

theorem C_meas : Measurable C := measurable_from_nat

theorem Qσ (M : ℝ) (p) : (Q M).σ₂ p = Measure.dirac (fz M p) :=
  Kernel.deterministic_apply (fz_meas M) p

theorem Q_out (M : ℝ) (θ : I × I) :
    outcomeLaw (Q M) θ = ρ.map (fun n => ((0, 0, H M n θ.2, 0) : X4)) := by
  have hz : Measurable (fun n => ((0, 0, H M n θ.2, 0) : X4)) := measurable_from_nat
  ext s hs
  unfold outcomeLaw
  rw [Measure.bind_apply hs (mtop_meas _).aemeasurable]
  show ∫⁻ C', (Q M).σ₂ (C', θ.2) s ∂(ρ.map C) = _
  rw [lintegral_map (mtop_meas _) C_meas, Measure.map_apply hz hs]
  simp only [Qσ, fz_C]
  simp only [Measure.dirac_apply' _ hs]
  have : (fun n => s.indicator (1 : X4 → ENNReal) ((0, 0, H M n θ.2, 0) : X4)) =
      ((fun n => ((0, 0, H M n θ.2, 0) : X4)) ⁻¹' s).indicator 1 := by
    funext n
    by_cases h : ((0, 0, H M n θ.2, 0) : X4) ∈ s
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show n ∈ _ from h)]; rfl
    · rw [Set.indicator_of_notMem h]; symm; first | exact if_neg h | simp [Set.indicator, h]
  rw [this, lintegral_indicator_one (hz hs)]

theorem envκ (b : I) : (resaleEnv νb).κ b = νb := Kernel.const_apply _ _

theorem Q_aval (M : ℝ) (D : Menu X4) (x : I) (z : X4) :
    agentValue (resaleEnv νb) (Q M) D x z = (x:ℝ) * z.2.1 - z.2.2.2 := by
  show ∫ _, ((x:ℝ) * z.2.1 - z.2.2.2) ∂(Measure.dirac (0:I)) = _
  simp

theorem Q_in (M : ℝ) (b x : I) (p) :
    ∫ z, (resaleEnv νb).u₁ z b x ∂((Q M).σ₂ p) = - K M (dec p.1) p.2 := by
  show ∫ z : X4, ((b:ℝ) * z.1 - z.2.2.1) ∂((Q M).σ₂ p) = _
  rw [Qσ, integral_dirac]; simp [fz]

theorem K_int (M : ℝ) (n : ℕ) : Integrable (K M n) νb ∧ ∫ θ, K M n θ ∂νb = 0 := by
  cases n with
  | zero => exact ⟨integrable_const (0:ℝ), by simp [K]⟩
  | succ n => exact H_int M n

theorem Q_dval (M : ℝ) (b : I) (D : Menu X4) : delegateValue (resaleEnv νb) (Q M) b D = 0 := by
  unfold delegateValue
  simp only [envκ, Q_in]
  rw [integral_neg, (K_int M _).2, neg_zero]

theorem Q_pbe (M : ℝ) : IsPBE (resaleEnv νb) (Set.range C) (Q M) := by
  refine ⟨fun _ => Measure.isProbabilityMeasure_map C_meas.aemeasurable,
    Kernel.isMarkovKernel_deterministic (fz_meas M), fun _ _ => Measure.dirac.isProbabilityMeasure, ?_, ?_⟩
  · intro D hD x
    refine ⟨fun z _ => ?_, ?_⟩
    · show Integrable (fun _ => (x:ℝ) * z.2.1 - z.2.2.2) (Measure.dirac (0:I))
      exact integrable_const _
    · simp only [Q_aval]
      rw [Qσ, ae_dirac_eq]
      simp only [Filter.eventually_pure]
      have hz0 : ∀ z ∈ available (resaleEnv νb).o D, (x:ℝ) * z.2.1 - z.2.2.2 ≤ 0 := by
        rintro z (h | h)
        · rw [show z = (0, 0, 0, 0) from h]; simp
        · rcases hD with h' | ⟨n, rfl⟩
          · rw [h'] at h; rw [show z = (0, 0, 0, 0) from h]; simp
          · rcases mem_C.1 h with h1 | h1
            · rw [h1]; have := (Nat.cast_nonneg n : (0:ℝ) ≤ n); simp; linarith
            · rw [h1.2.1, h1.2.2]; simp
      refine ⟨?_, fun z hz => (hz0 z hz).trans (by simp [fz])⟩
      rcases hD with h' | ⟨n, rfl⟩
      · have h'' : D = optOutMenu (0, 0, 0, 0) := h'
        subst h''
        rw [fz_o]; exact Or.inl rfl
      · rw [fz_C]; exact Or.inr (mem_C.2 (Or.inr ⟨rfl, rfl, rfl⟩))
  · intro b
    refine ⟨fun D hD => ⟨Filter.Eventually.of_forall fun x => ?_, ?_⟩, ?_⟩
    · rw [Qσ]; exact integrable_dirac (by simp)
    · simp only [envκ, Q_in]; exact (K_int M _).1.neg
    · show ∀ᵐ D ∂(ρ.map C), _
      simp only [Q_dval, le_refl, implies_true, and_true]
      rw [ae_map_iff C_meas.aemeasurable (by trivial)]
      exact Filter.Eventually.of_forall fun n => Or.inr ⟨n, rfl⟩

theorem ae_pos : ∀ᵐ θ : I × I ∂(νb.prod νb), (0:ℝ) < θ.2 := by
  have h1 : ∀ᵐ x : I ∂νb, (0:ℝ) < x := by
    have h2 : νb {x : I | ¬ (0:ℝ) < x} = 0 := by
      have : {x : I | ¬ (0:ℝ) < x} = Set.Iic 0 := by
        ext x; simp only [Set.mem_setOf_eq, not_lt, Set.mem_Iic, ← Subtype.coe_le_coe]; rfl
      rw [this, unitInterval.volume_Iic]; simp
    exact h2
  exact Measure.quasiMeasurePreserving_snd.ae h1

theorem Q_rev (M : ℝ) {θ : I × I} (h : (0:ℝ) < θ.2) :
    Integrable (fun x => sellerRevenue x θ) (outcomeLaw (Q M) θ) ∧
    ∫ x, sellerRevenue x θ ∂(outcomeLaw (Q M) θ) = M := by
  have hz : Measurable (fun n => ((0, 0, H M n θ.2, 0) : X4)) := measurable_from_nat
  have hs : Measurable (fun x => sellerRevenue x θ) := by unfold sellerRevenue; fun_prop
  rw [Q_out, integrable_map_measure hs.aestronglyMeasurable hz.aemeasurable,
    integral_map hz.aemeasurable hs.aestronglyMeasurable]
  have h1 := H_sum M h
  simp only [Function.comp_def, sellerRevenue, add_zero]
  exact h1

theorem Q_wd (M : ℝ) : ExpectedPayoffWellDefined (νb.prod νb) (Q M) sellerRevenue ∧
    expectedPayoff (νb.prod νb) (Q M) sellerRevenue = M := by
  have h : (fun θ => ∫ x, sellerRevenue x θ ∂(outcomeLaw (Q M) θ)) =ᵐ[νb.prod νb] fun _ => M := by
    filter_upwards [ae_pos] with θ hθ; exact (Q_rev M hθ).2
  refine ⟨⟨?_, (integrable_const M).congr h.symm⟩, ?_⟩
  · filter_upwards [ae_pos] with θ hθ; exact (Q_rev M hθ).1
  · unfold expectedPayoff; rw [integral_congr_ae h]; simp

end DC6

open DC6 in
theorem solution : ¬ (∀ (νG νF : MeasureTheory.Measure unitInterval)
    [IsProbabilityMeasure νG] [IsProbabilityMeasure νF] (g f : ℝ → ℝ)
    (hg : HasDensity νG g) (hf : HasDensity νF f)
    (hgpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < g x) (hfpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < f x)
    (hIHRG : MonotoneOn (fun x => g x / (1 - DelegatedContracting.cdf νG x)) (Set.Ico 0 1))
    (hIHRF : MonotoneOn (fun x => f x / (1 - DelegatedContracting.cdf νF x)) (Set.Ico 0 1))
    (hgains : ∀ p ∈ Set.Ico (0 : ℝ) 1, ∀ v ∈ Set.Icc p 1,
      (DelegatedContracting.cdf νF v - DelegatedContracting.cdf νF p) /
        (1 - DelegatedContracting.cdf νF p) ≤
      (DelegatedContracting.cdf νG v - DelegatedContracting.cdf νG p) /
        (1 - DelegatedContracting.cdf νG p))
    (pLow r : ℝ) (hpLow : pLow ∈ Set.Icc (0 : ℝ) 1)
    (hpLow0 : virtualValue (DelegatedContracting.cdf νF) f pLow = 0)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hr0 : virtualValue (DelegatedContracting.cdf νG) g r = 0)
    (φ : ℝ → ℝ) (hφ : ∀ x ∈ Set.Icc pLow 1,
      φ x ∈ Set.Icc (0 : ℝ) 1 ∧ virtualValue (DelegatedContracting.cdf νG) g (φ x) =
        virtualValue (DelegatedContracting.cdf νF) f x),
    (∀ p ∈ Set.Icc pLow 1,
      0 ≤ discount (DelegatedContracting.cdf νF) f pLow r φ p ∧
        discount (DelegatedContracting.cdf νF) f pLow r φ p ≤ p) ∧
    ∃ P : @Profile unitInterval unitInterval (ℝ × ℝ × ℝ × ℝ) _ _ _ ⊤,
      @IsPBE unitInterval unitInterval (ℝ × ℝ × ℝ × ℝ) _ _ _ ⊤ (resaleEnv νF)
        (resaleContractSpace (DelegatedContracting.cdf νF) f pLow r φ) P ∧
      @ExpectedPayoffWellDefined unitInterval unitInterval (ℝ × ℝ × ℝ × ℝ) _ _ _ ⊤
        (νG.prod νF) P sellerRevenue ∧
      ∀ (𝒞 : Set (Menu (ℝ × ℝ × ℝ × ℝ)))
        (P' : @Profile unitInterval unitInterval (ℝ × ℝ × ℝ × ℝ) _ _ _ ⊤),
        IsContractingRights 𝒞 → (∀ C ∈ 𝒞, Menu.toSet C ⊆ feasibleResale) →
        @IsPBE unitInterval unitInterval (ℝ × ℝ × ℝ × ℝ) _ _ _ ⊤ (resaleEnv νF) 𝒞 P' →
        @ExpectedPayoffWellDefined unitInterval unitInterval (ℝ × ℝ × ℝ × ℝ) _ _ _ ⊤
          (νG.prod νF) P' sellerRevenue →
        @expectedPayoff unitInterval unitInterval (ℝ × ℝ × ℝ × ℝ) _ _ _ ⊤ (νG.prod νF) P'
            sellerRevenue ≤
          @expectedPayoff unitInterval unitInterval (ℝ × ℝ × ℝ × ℝ) _ _ _ ⊤ (νG.prod νF) P
            sellerRevenue) := by
  intro H
  have hd : HasDensity νb (fun _ => 1) :=
    ⟨fun _ _ => zero_le_one, fun x hx => by rw [cdf_vol hx]; simp⟩
  have hm : MonotoneOn (fun x => (1:ℝ) / (1 - DelegatedContracting.cdf νb x)) (Set.Ico 0 1) := by
    intro a ha b hb hab
    dsimp only
    rw [cdf_vol ⟨ha.1, ha.2.le⟩, cdf_vol ⟨hb.1, hb.2.le⟩]
    exact one_div_le_one_div_of_le (by linarith [hb.2]) (by linarith)
  have hv : virtualValue (DelegatedContracting.cdf νb) (fun _ => 1) (1/2) = 0 := by
    unfold virtualValue; rw [cdf_vol (by constructor <;> norm_num)]; norm_num
  obtain ⟨-, P, -, -, hopt⟩ := H νb νb (fun _ => 1) (fun _ => 1) hd hd (fun _ _ => one_pos)
    (fun _ _ => one_pos) hm hm (fun _ _ _ _ => le_rfl) (1/2) (1/2) (by constructor <;> norm_num) hv
    (by constructor <;> norm_num) hv id (fun x hx => ⟨⟨le_trans (by norm_num) hx.1, hx.2⟩, rfl⟩)
  let M := @expectedPayoff unitInterval unitInterval (ℝ × ℝ × ℝ × ℝ) _ _ _ ⊤ (νb.prod νb) P
            sellerRevenue + 1
  have h1 := hopt (Set.range C) (Q M) (by
      rintro _ ⟨n, rfl⟩; exact ⟨_, mem_C.2 (Or.inl rfl)⟩)
    (by
      rintro _ ⟨n, rfl⟩ z hz
      rcases mem_C.1 hz with h | h
      · rw [h]; exact ⟨Or.inl rfl, Or.inl rfl, by norm_num⟩
      · exact ⟨Or.inl h.1, Or.inl h.2.1, by rw [h.1, h.2.1]; norm_num⟩)
    (Q_pbe M) (Q_wd M).1
  have h2 := (Q_wd M).2
  have h3 : M ≤ M - 1 := by
    calc M = _ := h2.symm
      _ ≤ _ := h1
      _ = M - 1 := by simp [M]
  linarith

