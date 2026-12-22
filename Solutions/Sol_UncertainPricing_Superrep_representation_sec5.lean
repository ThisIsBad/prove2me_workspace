import Mathlib
import Definitions.Def_UncertainPricing_Superrep_Setting
import Definitions.Def_UncertainPricing_Superrep_Compact

namespace UncertainPricing.Superrep

open MeasureTheory Filter Topology BoundedContinuousFunction
open scoped ENNReal

section lscApprox

variable {X : Type*} [PseudoMetricSpace X]

noncomputable def lipReg (f : X → ℝ≥0∞) (n : ℕ) (x : X) : ℝ≥0∞ :=
  ⨅ y, (min (f y) n + n * edist x y)

lemma lipReg_le (f : X → ℝ≥0∞) (n : ℕ) (x : X) : lipReg f n x ≤ min (f x) n := by
  refine (iInf_le _ x).trans ?_
  simp

lemma lipReg_mono (f : X → ℝ≥0∞) (x : X) : Monotone (fun n => lipReg f n x) := by
  intro m n h
  refine iInf_mono fun y => ?_
  have : (m : ℝ≥0∞) ≤ n := by exact_mod_cast h
  gcongr

lemma lipReg_ne_top (f : X → ℝ≥0∞) (n : ℕ) (x : X) : lipReg f n x ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) ((lipReg_le f n x).trans (min_le_right _ _))

lemma lipReg_lip (f : X → ℝ≥0∞) (n : ℕ) (x z : X) :
    lipReg f n x ≤ lipReg f n z + n * edist x z := by
  unfold lipReg
  rw [ENNReal.iInf_add]
  refine le_iInf fun y => (iInf_le _ y).trans ?_
  calc min (f y) n + n * edist x y ≤ min (f y) n + n * (edist x z + edist z y) := by
        gcongr; exact edist_triangle _ _ _
    _ = _ := by ring

lemma lipReg_cont (f : X → ℝ≥0∞) (n : ℕ) : Continuous (fun x => (lipReg f n x).toReal) := by
  refine (LipschitzWith.of_dist_le_mul (K := n) fun x z => ?_).continuous
  have key : ∀ x z, (lipReg f n x).toReal ≤ (lipReg f n z).toReal + n * dist x z := by
    intro x z
    have h := lipReg_lip f n x z
    have h2 := ENNReal.toReal_mono (by
      exact ENNReal.add_ne_top.2 ⟨lipReg_ne_top f n z,
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (edist_ne_top _ _)⟩) h
    rw [ENNReal.toReal_add (lipReg_ne_top f n z)
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (edist_ne_top _ _)), ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ← dist_edist] at h2
    exact h2
  rw [Real.dist_eq, abs_sub_le_iff]
  constructor
  · have := key x z; simp only [NNReal.coe_natCast]; linarith
  · have := key z x; rw [dist_comm z x] at this; simp only [NNReal.coe_natCast]; linarith

lemma lipReg_iSup (f : X → ℝ≥0∞) (hf : LowerSemicontinuous f) (x : X) :
    ⨆ n, lipReg f n x = f x := by
  refine le_antisymm (iSup_le fun n => (lipReg_le f n x).trans (min_le_left _ _)) ?_
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨c', hcc', hc'⟩ := exists_between hc
  have hc't : c' ≠ ⊤ := ne_top_of_lt hc'
  have h1 := hf x c' hc'
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨n, hn⟩ := exists_nat_ge (max c'.toReal (c'.toReal / ε))
  refine hcc'.trans_le (le_iSup_of_le n (le_iInf fun y => ?_))
  have hn1 : c' ≤ n := by
    rw [← ENNReal.ofReal_toReal hc't, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans hn)
  by_cases hy : dist y x < ε
  · exact (le_min (hball hy).le hn1).trans le_self_add
  · push Not at hy
    refine le_trans ?_ le_add_self
    rw [edist_comm, edist_dist, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
      ← ENNReal.ofReal_toReal hc't]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : c'.toReal / ε ≤ n := (le_max_right _ _).trans hn
    calc c'.toReal = c'.toReal / ε * ε := by field_simp
      _ ≤ n * dist y x := by gcongr

end lscApprox

section capBase

variable {T : ℝ}

/-- `L²` norm of an extended nonnegative function. -/
noncomputable def NP (P : Measure (Ω T)) (f : Ω T → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ ω, f ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ)

noncomputable def nE (Ps : Set (Measure (Ω T))) (f : Ω T → ℝ≥0∞) : ℝ≥0∞ := ⨆ P ∈ Ps, NP P f

noncomputable def capE (Ps : Set (Measure (Ω T))) (g : Ω T → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (f : Ω T → ℝ≥0∞) (_ : LowerSemicontinuous f) (_ : ∀ ω, g ω ≤ f ω), nE Ps f

lemma NP_mono {P : Measure (Ω T)} {f g : Ω T → ℝ≥0∞} (h : ∀ ω, f ω ≤ g ω) : NP P f ≤ NP P g := by
  unfold NP
  gcongr with ω
  exact h ω

lemma nE_mono {Ps : Set (Measure (Ω T))} {f g : Ω T → ℝ≥0∞} (h : ∀ ω, f ω ≤ g ω) :
    nE Ps f ≤ nE Ps g := iSup₂_mono fun _ _ => NP_mono h

lemma NP_le_nE {Ps : Set (Measure (Ω T))} {P} (hP : P ∈ Ps) (f : Ω T → ℝ≥0∞) :
    NP P f ≤ nE Ps f := le_iSup₂ (f := fun P (_ : P ∈ Ps) => NP P f) P hP

lemma eLpNorm_eq_NP (P : Measure (Ω T)) (φ : Ω T → ℝ) :
    eLpNorm φ 2 P = NP P (fun ω => ‖φ ω‖ₑ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp [NP]

lemma NP_iSup {P : Measure (Ω T)} (f : ℕ → Ω T → ℝ≥0∞) (hf : ∀ n, Measurable (f n))
    (hm : ∀ ω, Monotone fun n => f n ω) : NP P (fun ω => ⨆ n, f n ω) = ⨆ n, NP P (f n) := by
  unfold NP
  have h1 : ∀ ω, (⨆ n, f n ω) ^ (2 : ℝ) = ⨆ n, f n ω ^ (2 : ℝ) := fun ω =>
    (ENNReal.orderIsoRpow 2 (by norm_num)).map_iSup _
  simp_rw [h1]
  rw [lintegral_iSup (fun n => (hf n).pow_const _)
    (fun m n h ω => ENNReal.rpow_le_rpow (hm ω h) (by norm_num))]
  exact (ENNReal.orderIsoRpow (1/2) (by norm_num)).map_iSup _

lemma capLsc_eq (Ps : Set (Measure (Ω T))) (f : Ω T → ℝ≥0∞) (hf : LowerSemicontinuous f) :
    capLsc Ps f = nE Ps f := by
  apply le_antisymm
  · refine iSup₂_le fun φ hφ => iSup₂_mono fun P _ => ?_
    rw [eLpNorm_eq_NP]
    refine NP_mono fun ω => ?_
    rw [Real.enorm_eq_ofReal (hφ ω).1]
    exact (hφ ω).2
  · refine iSup₂_le fun P hP => ?_
    have h1 : f = fun ω => ⨆ n, lipReg f n ω := by
      funext ω; exact (lipReg_iSup f hf ω).symm
    have hmeas : ∀ n, Measurable (lipReg f n) := by
      intro n
      have : lipReg f n = fun ω => ENNReal.ofReal (lipReg f n ω).toReal := by
        funext ω; exact (ENNReal.ofReal_toReal (lipReg_ne_top f n ω)).symm
      rw [this]
      exact (lipReg_cont f n).measurable.ennreal_ofReal
    rw [h1, NP_iSup _ hmeas (lipReg_mono f)]
    refine iSup_le fun n => ?_
    let φ : Ω T →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun ω => (lipReg f n ω).toReal) (lipReg_cont f n) n (fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        have := ENNReal.toReal_mono (ENNReal.natCast_ne_top n)
          ((lipReg_le f n ω).trans (min_le_right _ _))
        simpa using this)
    rw [← h1]
    refine le_trans ?_ (le_iSup₂ (f := fun (φ : Ω T →ᵇ ℝ)
      (_ : ∀ ω, 0 ≤ φ ω ∧ ENNReal.ofReal (φ ω) ≤ f ω) => capCb Ps φ) φ ?_)
    · refine le_trans ?_ (le_iSup₂ (f := fun P (_ : P ∈ Ps) => eLpNorm (φ : Ω T → ℝ) 2 P) P hP)
      rw [eLpNorm_eq_NP]
      refine NP_mono fun ω => ?_
      change _ ≤ ‖(lipReg f n ω).toReal‖ₑ
      rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (lipReg_ne_top f n ω)]
    · intro ω
      refine ⟨ENNReal.toReal_nonneg, ?_⟩
      change ENNReal.ofReal (lipReg f n ω).toReal ≤ _
      rw [ENNReal.ofReal_toReal (lipReg_ne_top f n ω)]
      exact (lipReg_le f n ω).trans (min_le_left _ _)

lemma cap_eq (Ps : Set (Measure (Ω T))) (g : Ω T → ℝ) :
    cap Ps g = capE Ps (fun ω => ‖g ω‖ₑ) := by
  unfold cap capE
  refine iInf_congr fun f => iInf_congr fun hf => ?_
  rw [capLsc_eq Ps f hf]

variable {Ps : Set (Measure (Ω T))}

lemma capE_mono {f g : Ω T → ℝ≥0∞} (h : ∀ ω, f ω ≤ g ω) : capE Ps f ≤ capE Ps g :=
  iInf_mono fun _ => iInf_mono fun _ => iInf_mono' fun hu => ⟨fun ω => (h ω).trans (hu ω), le_rfl⟩

lemma capE_le {f g : Ω T → ℝ≥0∞} (hf : LowerSemicontinuous f) (h : ∀ ω, g ω ≤ f ω) :
    capE Ps g ≤ nE Ps f := iInf_le_of_le f (iInf₂_le hf h)

lemma capE_lt {g : Ω T → ℝ≥0∞} {c : ℝ≥0∞} (h : capE Ps g < c) :
    ∃ f, LowerSemicontinuous f ∧ (∀ ω, g ω ≤ f ω) ∧ nE Ps f < c := by
  unfold capE at h
  simp only [iInf_lt_iff] at h
  obtain ⟨f, hf, hg, hc⟩ := h
  exact ⟨f, hf, hg, hc⟩

lemma nE_le_capE (g : Ω T → ℝ≥0∞) : nE Ps g ≤ capE Ps g :=
  le_iInf₂ fun _ _ => le_iInf fun hu => nE_mono hu

lemma capE_lsc {f : Ω T → ℝ≥0∞} (hf : LowerSemicontinuous f) : capE Ps f = nE Ps f :=
  le_antisymm (capE_le hf fun _ => le_rfl) (nE_le_capE f)

lemma cap_cont {f : Ω T → ℝ} (hf : Continuous f) : cap Ps f = nE Ps (fun ω => ‖f ω‖ₑ) := by
  rw [cap_eq]; exact capE_lsc hf.enorm.lowerSemicontinuous

lemma NP_add_le {P : Measure (Ω T)} {f g : Ω T → ℝ≥0∞} (hf : AEMeasurable f P)
    (hg : AEMeasurable g P) : NP P (fun ω => f ω + g ω) ≤ NP P f + NP P g :=
  ENNReal.lintegral_Lp_add_le hf hg (by norm_num)

lemma nE_add_le {f g : Ω T → ℝ≥0∞} (hf : ∀ P ∈ Ps, AEMeasurable f P)
    (hg : ∀ P ∈ Ps, AEMeasurable g P) : nE Ps (fun ω => f ω + g ω) ≤ nE Ps f + nE Ps g :=
  iSup₂_le fun _ hP => (NP_add_le (hf _ hP) (hg _ hP)).trans
    (add_le_add (NP_le_nE hP _) (NP_le_nE hP _))

lemma nE_sum_le {f : ℕ → Ω T → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) (n : ℕ) :
    nE Ps (fun ω => ∑ i ∈ Finset.range n, f i ω) ≤ ∑ i ∈ Finset.range n, nE Ps (f i) := by
  induction n with
  | zero => simp [nE, NP]
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    refine (nE_add_le (fun _ _ => (Finset.measurable_sum _ fun i _ => hf i).aemeasurable)
      (fun _ _ => (hf n).aemeasurable)).trans ?_
    gcongr

lemma nE_tsum_le {f : ℕ → Ω T → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) :
    nE Ps (fun ω => ∑' i, f i ω) ≤ ∑' i, nE Ps (f i) := by
  refine iSup₂_le fun P hP => ?_
  simp_rw [ENNReal.tsum_eq_iSup_nat]
  rw [NP_iSup _ (fun n => Finset.measurable_sum _ fun i _ => hf i)
    (fun ω m n h => Finset.sum_le_sum_of_subset (Finset.range_mono h))]
  refine iSup_mono fun n => ?_
  exact (NP_le_nE hP _).trans (nE_sum_le hf n)

lemma capE_tsum_le (g : ℕ → Ω T → ℝ≥0∞) :
    capE Ps (fun ω => ∑' i, g i ω) ≤ ∑' i, capE Ps (g i) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin => ?_
  obtain ⟨δ, hδ, hδs⟩ := ENNReal.exists_pos_sum_of_countable
    (ENNReal.coe_ne_zero.2 hε.ne') ℕ
  have h1 : ∀ i, ∃ f, LowerSemicontinuous f ∧ (∀ ω, g i ω ≤ f ω) ∧
      nE Ps f < capE Ps (g i) + δ i := fun i => capE_lt
    (ENNReal.lt_add_right (ENNReal.ne_top_of_tsum_ne_top hfin.ne i)
      (ENNReal.coe_ne_zero.2 (hδ i).ne'))
  choose f hf hg hc using h1
  calc capE Ps (fun ω => ∑' i, g i ω) ≤ nE Ps (fun ω => ∑' i, f i ω) :=
        capE_le (lowerSemicontinuous_tsum hf) fun ω => ENNReal.tsum_le_tsum fun i => hg i ω
    _ ≤ ∑' i, nE Ps (f i) := nE_tsum_le fun i => (hf i).measurable
    _ ≤ ∑' i, (capE Ps (g i) + δ i) := ENNReal.tsum_le_tsum fun i => (hc i).le
    _ ≤ _ := by rw [ENNReal.tsum_add]; gcongr

lemma capE_zero : capE Ps (fun _ => 0) = 0 := by
  rw [capE_lsc lowerSemicontinuous_const]; simp [nE, NP]

lemma capE_add_le (f g : Ω T → ℝ≥0∞) :
    capE Ps (fun ω => f ω + g ω) ≤ capE Ps f + capE Ps g := by
  have h := capE_tsum_le (Ps := Ps) (fun i => if i = 0 then f else if i = 1 then g else fun _ => 0)
  have e1 : ∀ ω, ∑' i : ℕ, (if i = 0 then f else if i = 1 then g else fun _ => 0) ω = f ω + g ω := by
    intro ω
    rw [tsum_eq_sum (s := Finset.range 2)]
    · simp [Finset.sum_range_succ]
    · intro b hb
      have : ¬ b < 2 := by simpa using hb
      rw [if_neg (by omega), if_neg (by omega)]
  simp_rw [e1] at h
  refine h.trans (le_of_eq ?_)
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro b hb
    have : ¬ b < 2 := by simpa using hb
    rw [if_neg (by omega), if_neg (by omega), capE_zero]

lemma cap_add_le (f g : Ω T → ℝ) : cap Ps (fun ω => f ω + g ω) ≤ cap Ps f + cap Ps g := by
  simp_rw [cap_eq]
  exact (capE_mono fun ω => enorm_add_le _ _).trans (capE_add_le _ _)

lemma cap_sub_le (f g : Ω T → ℝ) : cap Ps (fun ω => f ω - g ω) ≤ cap Ps f + cap Ps g := by
  simp_rw [cap_eq]
  exact (capE_mono fun ω => enorm_sub_le).trans (capE_add_le _ _)

lemma cap_comm (f g : Ω T → ℝ) : cap Ps (fun ω => f ω - g ω) = cap Ps (fun ω => g ω - f ω) := by
  simp_rw [cap_eq, enorm_sub_rev]

lemma cap_mono {f g : Ω T → ℝ} (h : ∀ ω, |f ω| ≤ |g ω|) : cap Ps f ≤ cap Ps g := by
  simp_rw [cap_eq]
  refine capE_mono fun ω => ?_
  rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (h ω)

lemma cap_tri (f g k : Ω T → ℝ) :
    cap Ps (fun ω => f ω - k ω) ≤ cap Ps (fun ω => f ω - g ω) + cap Ps (fun ω => g ω - k ω) := by
  refine le_trans (le_of_eq ?_) (cap_add_le _ _)
  congr 1; funext ω; ring

lemma NP_const_mul {P : Measure (Ω T)} (c : ℝ≥0∞) (hc : c ≠ ⊤) (f : Ω T → ℝ≥0∞) :
    NP P (fun ω => c * f ω) = c * NP P f := by
  unfold NP
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hc),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
  norm_num

lemma nE_const_mul (c : ℝ≥0∞) (hc : c ≠ ⊤) (f : Ω T → ℝ≥0∞) :
    nE Ps (fun ω => c * f ω) = c * nE Ps f := by
  unfold nE
  simp_rw [NP_const_mul c hc, ENNReal.mul_iSup]

lemma capE_const_mul_le (c : ℝ≥0∞) (hc : c ≠ ⊤) (f : Ω T → ℝ≥0∞) :
    capE Ps (fun ω => c * f ω) ≤ c * capE Ps f := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp [capE_zero]
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hc)]
  refine le_iInf₂ fun u hu => le_iInf fun hfu => ?_
  rw [ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hc), mul_comm, ← nE_const_mul c hc]
  refine capE_le ?_ fun ω => by gcongr; exact hfu ω
  exact (ENNReal.continuous_const_mul hc).comp_lowerSemicontinuous hu
    (fun a b h => by dsimp; gcongr)

lemma cap_const_mul_le (c : ℝ) (f : Ω T → ℝ) :
    cap Ps (fun ω => c * f ω) ≤ ENNReal.ofReal |c| * cap Ps f := by
  simp_rw [cap_eq, enorm_mul, Real.enorm_eq_ofReal_abs c]
  exact capE_const_mul_le _ ENNReal.ofReal_ne_top _

end capBase

section polar

variable {T : ℝ} {Ps : Set (Measure (Ω T))}

lemma isPolar_iff (A : Set (Ω T)) :
    IsPolar Ps A ↔ capE Ps (A.indicator fun _ => 1) = 0 := by
  unfold IsPolar
  rw [cap_eq]
  have : (fun ω => ‖A.indicator (1 : Ω T → ℝ) ω‖ₑ) = A.indicator fun _ => (1 : ℝ≥0∞) := by
    funext ω
    by_cases h : ω ∈ A <;> simp [h]
  rw [this]

lemma IsPolar.mono {A A' : Set (Ω T)} (h : IsPolar Ps A) (h' : A' ⊆ A) : IsPolar Ps A' := by
  rw [isPolar_iff] at *
  refine le_antisymm (h ▸ capE_mono fun ω => ?_) bot_le
  exact Set.indicator_le_indicator_of_subset h' (fun _ => zero_le) ω

lemma IsPolar.iUnion {A : ℕ → Set (Ω T)} (h : ∀ n, IsPolar Ps (A n)) : IsPolar Ps (⋃ n, A n) := by
  simp_rw [isPolar_iff] at *
  refine le_antisymm ((capE_mono (g := fun ω => ∑' n, (A n).indicator (fun _ => 1) ω)
    fun ω => ?_).trans ((capE_tsum_le _).trans (by simp [h]))) bot_le
  by_cases hω : ω ∈ ⋃ n, A n
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hω
    rw [Set.indicator_of_mem hω]
    refine le_trans ?_ (ENNReal.le_tsum n)
    rw [Set.indicator_of_mem hn]
  · rw [Set.indicator_of_notMem hω]; exact zero_le

lemma meas_rpow_le_NP {A : Set (Ω T)} {f : Ω T → ℝ≥0∞} (hf : Measurable f)
    (hA : ∀ ω ∈ A, 1 ≤ f ω) (P : Measure (Ω T)) : (P A) ^ (1 / 2 : ℝ) ≤ NP P f := by
  unfold NP
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  have h := mul_meas_ge_le_lintegral (μ := P) (hf.pow_const (2 : ℝ)) 1
  rw [one_mul] at h
  refine (measure_mono fun ω hω => ?_).trans h
  exact ENNReal.one_le_rpow (hA ω hω) (by norm_num)

lemma IsPolar.null {A : Set (Ω T)} (h : IsPolar Ps A) {P : Measure (Ω T)} (hP : P ∈ Ps) :
    P A = 0 := by
  rw [isPolar_iff] at h
  have h2 : (P A) ^ (1/2 : ℝ) = 0 := by
    refine le_antisymm (le_of_forall_gt fun ε hε => ?_) bot_le
    rw [← h] at hε
    obtain ⟨f, hf, hA, hlt⟩ := capE_lt hε
    refine ((meas_rpow_le_NP hf.measurable (fun ω hω => ?_) P).trans (NP_le_nE hP f)).trans_lt hlt
    have := hA ω
    rwa [Set.indicator_of_mem hω] at this
  rw [ENNReal.rpow_eq_zero_iff] at h2
  rcases h2 with h2 | h2
  · exact h2.1
  · norm_num at h2

lemma QS.mono {p q : Ω T → Prop} (h : QS Ps p) (hpq : ∀ ω, p ω → q ω) : QS Ps q := by
  obtain ⟨A, hA, h⟩ := h
  exact ⟨A, hA, fun ω hω => hpq ω (h ω hω)⟩

lemma QS.all {p : ℕ → Ω T → Prop} (h : ∀ n, QS Ps (p n)) : QS Ps (fun ω => ∀ n, p n ω) := by
  choose A hA h using h
  refine ⟨⋃ n, A n, IsPolar.iUnion hA, fun ω hω n => h n ω fun hn => hω (Set.mem_iUnion.2 ⟨n, hn⟩)⟩

lemma QS.and {p q : Ω T → Prop} (hp : QS Ps p) (hq : QS Ps q) : QS Ps (fun ω => p ω ∧ q ω) := by
  have := QS.all (Ps := Ps) (p := fun n => if n = 0 then p else q) (fun n => by
    by_cases h : n = 0 <;> simp [h, hp, hq])
  exact this.mono fun ω h => ⟨by simpa using h 0, by simpa using h 1⟩

lemma QS.ae {p : Ω T → Prop} (h : QS Ps p) {P : Measure (Ω T)} (hP : P ∈ Ps) : ∀ᵐ ω ∂P, p ω := by
  obtain ⟨A, hA, h⟩ := h
  refine measure_mono_null (fun ω hω => ?_) (hA.null hP)
  by_contra hn
  exact hω (h ω hn)

lemma QS.of_forall {p : Ω T → Prop} (h : ∀ ω, p ω) : QS Ps p :=
  ⟨∅, by rw [isPolar_iff]; simp [capE_zero], fun ω _ => h ω⟩

lemma isPolar_of_forall {A : Set (Ω T)} {g : Ω T → ℝ≥0∞} (hg : capE Ps g ≠ ⊤)
    (h : ∀ c : ℝ≥0∞, c ≠ 0 → c ≠ ⊤ → ∀ ω ∈ A, 1 ≤ c * g ω) : IsPolar Ps A := by
  rw [isPolar_iff]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  rw [zero_add]
  have hK : capE Ps g + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hg, ENNReal.one_ne_top⟩
  have hK0 : capE Ps g + 1 ≠ 0 := by simp
  have hc0 : (ε : ℝ≥0∞) / (capE Ps g + 1) ≠ 0 := by
    rw [Ne, ENNReal.div_eq_zero_iff]; push Not; exact ⟨by exact_mod_cast hε.ne', hK⟩
  have hc1 : (ε : ℝ≥0∞) / (capE Ps g + 1) ≠ ⊤ := ENNReal.div_ne_top ENNReal.coe_ne_top hK0
  calc capE Ps (A.indicator fun _ => 1)
      ≤ capE Ps (fun ω => (ε : ℝ≥0∞) / (capE Ps g + 1) * g ω) := capE_mono fun ω => by
        by_cases hω : ω ∈ A
        · rw [Set.indicator_of_mem hω]; exact h _ hc0 hc1 ω hω
        · rw [Set.indicator_of_notMem hω]; exact zero_le
    _ ≤ (ε : ℝ≥0∞) / (capE Ps g + 1) * capE Ps g := capE_const_mul_le _ hc1 _
    _ ≤ (ε : ℝ≥0∞) / (capE Ps g + 1) * (capE Ps g + 1) := by gcongr; exact le_self_add
    _ = ε := ENNReal.div_mul_cancel hK0 hK

lemma qs_tsum {g : ℕ → Ω T → ℝ≥0∞} (h : ∑' n, capE Ps (g n) ≠ ⊤) :
    QS Ps (fun ω => ∑' n, g n ω ≠ ⊤) := by
  refine ⟨{ω | ∑' n, g n ω = ⊤}, isPolar_of_forall
    (ne_top_of_le_ne_top h (capE_tsum_le g)) fun c hc _ ω hω => ?_, fun ω hω => hω⟩
  have : ∑' n, g n ω = ⊤ := hω
  rw [this, ENNReal.mul_top hc]; exact le_top

lemma qs_of_capE_zero {g : Ω T → ℝ≥0∞} (h : capE Ps g = 0) : QS Ps (fun ω => g ω = 0) := by
  refine (qs_tsum (Ps := Ps) (g := fun _ => g) (by simp [h])).mono fun ω hω => ?_
  by_contra hne
  exact hω (ENNReal.tsum_const_eq_top_of_ne_zero hne)

lemma capE_le_of_qs {f g : Ω T → ℝ≥0∞} (h : QS Ps (fun ω => f ω ≤ g ω)) :
    capE Ps f ≤ capE Ps g := by
  obtain ⟨A, hA, h⟩ := h
  rw [isPolar_iff] at hA
  calc capE Ps f ≤ capE Ps (fun ω => g ω + ∑' _ : ℕ, A.indicator (fun _ => 1) ω) :=
        capE_mono fun ω => by
          by_cases hω : ω ∈ A
          · rw [Set.indicator_of_mem hω, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero, add_top]
            exact le_top
          · exact (h ω hω).trans le_self_add
    _ ≤ capE Ps g + ∑' _ : ℕ, capE Ps (A.indicator fun _ => 1) :=
        (capE_add_le _ _).trans (by gcongr; exact capE_tsum_le _)
    _ = capE Ps g := by simp [hA]

lemma cap_zero_qs {f : Ω T → ℝ} (h : cap Ps f = 0) : QS Ps (fun ω => f ω = 0) := by
  rw [cap_eq] at h
  exact (qs_of_capE_zero h).mono fun ω h => by simpa using h

lemma hlf (n : ℕ) : (0 : ℝ≥0∞) < (1 / 2) ^ n := ENNReal.pow_pos (by simp) n

lemma exists_fast {u : ℕ → ℝ≥0∞} (hu : Tendsto u atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, u (φ k) ≤ (1 / 2) ^ k := by
  have h : ∀ k : ℕ, ∀ᶠ n in atTop, u n ≤ (1 / 2 : ℝ≥0∞) ^ k := fun k =>
    hu.eventually_le_const (hlf k)
  obtain ⟨φ, h1, h2⟩ := extraction_forall_of_eventually h
  exact ⟨φ, h1, h2⟩

/-- completeness of `cap`. -/
lemma cap_complete (f : ℕ → Ω T → ℝ)
    (h : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, cap Ps (fun ω => f m ω - f n ω) < ε) :
    ∃ g : Ω T → ℝ, Tendsto (fun n => cap Ps (fun ω => f n ω - g ω)) atTop (𝓝 0) := by
  have h1 : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ m ≥ n, cap Ps (fun ω => f m ω - f n ω) ≤ (1 / 2 : ℝ≥0∞) ^ k := by
    intro k
    obtain ⟨N, hN⟩ := h ((1/2) ^ k) (hlf k)
    exact eventually_atTop.2 ⟨N, fun n hn m hm => (hN m (hn.trans hm) n hn).le⟩
  obtain ⟨φ, hφ, hφ2⟩ := extraction_forall_of_eventually h1
  let d : ℕ → Ω T → ℝ≥0∞ := fun k ω => ‖f (φ (k+1)) ω - f (φ k) ω‖ₑ
  have hd : ∀ k, capE Ps (d k) ≤ (1/2) ^ k := fun k => by
    have := hφ2 k (φ (k+1)) (hφ.monotone (Nat.le_succ k))
    rwa [cap_eq] at this
  have hgeo : ∀ m : ℕ, ∑' k, (1/2 : ℝ≥0∞) ^ (k + m) = 2 * (1/2) ^ m := by
    intro m
    simp_rw [pow_add]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    congr 1
    rw [one_div, ENNReal.one_sub_inv_two, inv_inv]
  have hq := qs_tsum (Ps := Ps) (g := d) (ne_top_of_le_ne_top (b := 2 * (1/2) ^ 0) (by simp)
    ((ENNReal.tsum_le_tsum hd).trans (hgeo 0).le))
  have hconv : ∀ ω, ∑' n, d n ω ≠ ⊤ → ∃ x, Tendsto (fun k => f (φ k) ω) atTop (𝓝 x) := by
    intro ω hω
    refine cauchySeq_tendsto_of_complete (cauchySeq_of_edist_le_of_tsum_ne_top (fun k => d k ω)
      (fun k => ?_) hω)
    rw [edist_comm, edist_eq_enorm_sub]
  classical
  let g : Ω T → ℝ := fun ω => if hω : ∑' n, d n ω ≠ ⊤ then (hconv ω hω).choose else 0
  have hg : ∀ m, cap Ps (fun ω => f (φ m) ω - g ω) ≤ 2 * (1/2) ^ m := by
    intro m
    rw [cap_eq, ← hgeo m]
    refine (capE_le_of_qs (g := fun ω => ∑' k, d (k + m) ω) (hq.mono fun ω hω => ?_)).trans
      ((capE_tsum_le _).trans (ENNReal.tsum_le_tsum fun k => hd (k + m)))
    have h3 : Tendsto (fun k => f (φ k) ω) atTop (𝓝 (g ω)) := by
      have := (hconv ω hω).choose_spec
      simp only [g, dif_pos hω]; exact this
    have := edist_le_tsum_of_edist_le_of_tendsto (fun k => d k ω) (f := fun k => f (φ k) ω)
      (fun k => by rw [edist_comm, edist_eq_enorm_sub]) h3 m
    rw [edist_eq_enorm_sub] at this
    refine this.trans (le_of_eq ?_)
    simp_rw [add_comm m]
  refine ⟨g, ?_⟩
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε.ne').ne'
  obtain ⟨N, hN⟩ := h (ε / 2) (pos_iff_ne_zero.2 hε2)
  have h4 : Tendsto (fun m : ℕ => 2 * (1/2 : ℝ≥0∞) ^ m) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := 2) (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (r := 1/2) (by simp)) (Or.inr (by simp))
    simpa using this
  obtain ⟨m, hm1, hm2⟩ := ((h4.eventually_le_const (pos_iff_ne_zero.2 hε2)).and
    (eventually_ge_atTop N)).exists
  refine ⟨N, fun n hn => (cap_tri _ (f (φ m)) _).trans ?_⟩
  rw [← ENNReal.add_halves ε]
  exact add_le_add (hN n hn _ (hm2.trans (hφ.id_le m))).le ((hg m).trans hm1)

lemma InL.congr {f g : Ω T → ℝ} (hf : InL Ps f) (h : QS Ps (fun ω => f ω = g ω)) : InL Ps g := by
  obtain ⟨φ, hφ⟩ := hf
  refine ⟨φ, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hφ (fun _ => bot_le)
    fun n => ?_⟩
  simp only [cap_eq]
  exact capE_le_of_qs (h.mono fun ω h => by rw [h])

lemma InL.of_forall {f : Ω T → ℝ} (h : ∀ ε > 0, ∃ g, InL Ps g ∧ cap Ps (fun ω => g ω - f ω) ≤ ε) :
    InL Ps f := by
  have h1 : ∀ n : ℕ, ∃ φ : Ω T →ᵇ ℝ, cap Ps (fun ω => φ ω - f ω) ≤ 2 * (1/2) ^ n := by
    intro n
    have hp : (0 : ℝ≥0∞) < (1/2) ^ n := hlf n
    obtain ⟨g, ⟨φ, hφ⟩, hgf⟩ := h _ hp
    obtain ⟨m, hm⟩ := (hφ.eventually_le_const hp).exists
    exact ⟨φ m, (cap_tri _ g _).trans (by rw [two_mul]; exact add_le_add hm hgf)⟩
  choose φ hφ using h1
  refine ⟨φ, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le) hφ⟩
  have := ENNReal.Tendsto.const_mul (a := 2) (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (r := 1/2) (by simp)) (Or.inr (by simp))
  simpa using this

lemma InL.of_tendsto {f : Ω T → ℝ} {g : ℕ → Ω T → ℝ} (hg : ∀ n, InL Ps (g n))
    (h : Tendsto (fun n => cap Ps (fun ω => g n ω - f ω)) atTop (𝓝 0)) : InL Ps f := by
  refine InL.of_forall fun ε hε => ?_
  obtain ⟨n, hn⟩ := (h.eventually_le_const hε).exists
  exact ⟨g n, hg n, hn⟩

lemma InL.bcf (φ : Ω T →ᵇ ℝ) : InL Ps φ :=
  ⟨fun _ => φ, by simp [cap_eq, capE_zero]⟩

lemma InL.lip2 {f g : Ω T → ℝ} (hf : InL Ps f) (hg : InL Ps g) (F : ℝ → ℝ → ℝ) (K : ℝ)
    (hF : Continuous fun p : ℝ × ℝ => F p.1 p.2)
    (hL : ∀ a b a' b', |F a b - F a' b'| ≤ K * |a - a'| + K * |b - b'|) (hK : 0 ≤ K) :
    InL Ps (fun ω => F (f ω) (g ω)) := by
  obtain ⟨φ, hφ⟩ := hf
  obtain ⟨ψ, hψ⟩ := hg
  have hb : ∀ n ω, ‖F (φ n ω) (ψ n ω)‖ ≤ |F 0 0| + (K * ‖φ n‖ + K * ‖ψ n‖) := by
    intro n ω
    have h1 := hL (φ n ω) (ψ n ω) 0 0
    have h2 := (φ n).norm_coe_le_norm ω
    have h3 := (ψ n).norm_coe_le_norm ω
    rw [Real.norm_eq_abs] at *
    simp only [sub_zero] at h1
    have := abs_sub_abs_le_abs_sub (F (φ n ω) (ψ n ω)) (F 0 0)
    have h4 := mul_le_mul_of_nonneg_left h2 hK
    have h5 := mul_le_mul_of_nonneg_left h3 hK
    linarith
  refine ⟨fun n => BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ω => F (φ n ω) (ψ n ω)) (hF.comp ((φ n).continuous.prodMk (ψ n).continuous)) _ (hb n), ?_⟩
  have hlim : Tendsto (fun n => ENNReal.ofReal |K| * cap Ps (fun ω => φ n ω - f ω) +
      ENNReal.ofReal |K| * cap Ps (fun ω => ψ n ω - g ω)) atTop (𝓝 0) := by
    have := (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal |K|) hφ (Or.inr ENNReal.ofReal_ne_top)).add
      (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal |K|) hψ (Or.inr ENNReal.ofReal_ne_top))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
    fun n => ?_
  calc cap Ps (fun ω => F (φ n ω) (ψ n ω) - F (f ω) (g ω))
      ≤ cap Ps (fun ω => K * |φ n ω - f ω| + K * |ψ n ω - g ω|) := cap_mono fun ω => by
        refine (hL _ _ _ _).trans (le_abs_self _)
    _ ≤ cap Ps (fun ω => K * |φ n ω - f ω|) + cap Ps (fun ω => K * |ψ n ω - g ω|) := cap_add_le _ _
    _ ≤ _ := by
      refine add_le_add ((cap_const_mul_le _ _).trans ?_) ((cap_const_mul_le _ _).trans ?_)
      · gcongr; exact cap_mono fun ω => by rw [abs_abs]
      · gcongr; exact cap_mono fun ω => by rw [abs_abs]

lemma InL.add {f g : Ω T → ℝ} (hf : InL Ps f) (hg : InL Ps g) : InL Ps (fun ω => f ω + g ω) :=
  hf.lip2 hg (fun a b => a + b) 1 (by fun_prop) (fun a b a' b' => by
    rw [one_mul, one_mul, show a + b - (a' + b') = (a - a') + (b - b') by ring]
    exact abs_add_le _ _) zero_le_one

lemma InL.const_mul {f : Ω T → ℝ} (hf : InL Ps f) (c : ℝ) : InL Ps (fun ω => c * f ω) :=
  hf.lip2 hf (fun a _ => c * a) |c| (by fun_prop) (fun a b a' b' => by
    rw [← mul_sub, abs_mul]; have : 0 ≤ |c| * |b - b'| := by positivity
    linarith) (abs_nonneg c)

lemma InL.const (c : ℝ) : InL Ps (fun _ => c) := InL.bcf (BoundedContinuousFunction.const _ c)

lemma InL.sub {f g : Ω T → ℝ} (hf : InL Ps f) (hg : InL Ps g) : InL Ps (fun ω => f ω - g ω) := by
  simpa [sub_eq_add_neg] using hf.add (hg.const_mul (-1))

lemma InL.pos {f : Ω T → ℝ} (hf : InL Ps f) : InL Ps (fun ω => max (f ω) 0) :=
  hf.lip2 hf (fun a _ => max a 0) 1 (by fun_prop) (fun a b a' b' => by
    have := abs_max_sub_max_le_abs a a' 0
    have h2 := abs_nonneg (b - b'); linarith) zero_le_one

lemma InL.exists_ae {f : Ω T → ℝ} (hf : InL Ps f) : ∃ φ : ℕ → (Ω T →ᵇ ℝ),
    Tendsto (fun n => cap Ps (fun ω => φ n ω - f ω)) atTop (𝓝 0) ∧
    QS Ps (fun ω => Tendsto (fun n => φ n ω) atTop (𝓝 (f ω))) := by
  obtain ⟨φ, hφ⟩ := hf
  obtain ⟨k, hk, hk2⟩ := exists_fast hφ
  refine ⟨fun n => φ (k n), hφ.comp hk.tendsto_atTop, ?_⟩
  have := qs_tsum (Ps := Ps) (g := fun n ω => ‖φ (k n) ω - f ω‖ₑ) (by
    refine ne_top_of_le_ne_top (b := ∑' n : ℕ, (1/2 : ℝ≥0∞) ^ n) ?_ (ENNReal.tsum_le_tsum fun n => ?_)
    · rw [ENNReal.tsum_geometric, one_div, ENNReal.one_sub_inv_two, inv_inv]; simp
    · have := hk2 n
      rwa [cap_eq] at this)
  refine this.mono fun ω hω => ?_
  rw [tendsto_iff_edist_tendsto_0]
  simp_rw [edist_eq_enorm_sub]
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω

lemma InL.aesm {f : Ω T → ℝ} (hf : InL Ps f) {P : Measure (Ω T)}
    (hP : ∀ A, IsPolar Ps A → P A = 0) : AEStronglyMeasurable f P := by
  obtain ⟨φ, _, A, hA, h⟩ := hf.exists_ae
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (φ n).continuous.aestronglyMeasurable) (f := fun n ω => φ n ω) ?_
  refine measure_mono_null (fun ω hω => ?_) (hP A hA)
  by_contra hn
  exact hω (h ω hn)

lemma InL.cap_eq_nE {f : Ω T → ℝ} (hf : InL Ps f) : cap Ps f = nE Ps (fun ω => ‖f ω‖ₑ) := by
  refine le_antisymm ?_ (by rw [cap_eq]; exact nE_le_capE _)
  have hfm : ∀ P ∈ Ps, AEStronglyMeasurable f P := fun P hP => hf.aesm fun A hA => hA.null hP
  obtain ⟨φ, hφ⟩ := hf
  have h1 : ∀ n, cap Ps f ≤ 2 * cap Ps (fun ω => φ n ω - f ω) + nE Ps (fun ω => ‖f ω‖ₑ) := by
    intro n
    calc cap Ps f ≤ cap Ps (fun ω => f ω - φ n ω) + cap Ps (φ n) := by
          refine le_trans (le_of_eq ?_) (cap_add_le _ _); congr 1; funext ω; ring
      _ ≤ cap Ps (fun ω => φ n ω - f ω) + (cap Ps (fun ω => φ n ω - f ω) +
            nE Ps (fun ω => ‖f ω‖ₑ)) := by
          rw [cap_comm f]
          gcongr
          rw [cap_cont (φ n).continuous]
          calc nE Ps (fun ω => ‖φ n ω‖ₑ) ≤ nE Ps (fun ω => ‖φ n ω - f ω‖ₑ + ‖f ω‖ₑ) :=
                nE_mono fun ω => by
                  refine le_trans (le_of_eq ?_) (enorm_add_le _ _); congr 1; ring
            _ ≤ _ := nE_add_le
                (fun P hP => ((φ n).continuous.aestronglyMeasurable.sub (hfm P hP)).enorm)
                (fun P hP => (hfm P hP).enorm)
            _ ≤ _ := by gcongr; rw [cap_eq]; exact nE_le_capE _
      _ = _ := by rw [two_mul, add_assoc]
  have h2 : Tendsto (fun n => 2 * cap Ps (fun ω => φ n ω - f ω) + nE Ps (fun ω => ‖f ω‖ₑ)) atTop
      (𝓝 (2 * 0 + nE Ps (fun ω => ‖f ω‖ₑ))) :=
    (ENNReal.Tendsto.const_mul hφ (Or.inr (by simp))).add tendsto_const_nhds
  rw [mul_zero, zero_add] at h2
  exact ge_of_tendsto' h2 h1

lemma NP_zero_of_ae {P : Measure (Ω T)} {f : Ω T → ℝ≥0∞} (h : ∀ᵐ ω ∂P, f ω = 0) : NP P f = 0 := by
  unfold NP
  rw [lintegral_congr_ae (g := fun _ => 0) (h.mono fun ω h => by simp [h])]
  simp

lemma InL.qs_le_zero {f : Ω T → ℝ} (hf : InL Ps f) (h : ∀ P ∈ Ps, ∀ᵐ ω ∂P, f ω ≤ 0) :
    QS Ps (fun ω => f ω ≤ 0) := by
  have h1 : cap Ps (fun ω => max (f ω) 0) = 0 := by
    rw [hf.pos.cap_eq_nE]
    refine le_antisymm (iSup₂_le fun P hP => ?_) bot_le
    rw [NP_zero_of_ae]
    exact (h P hP).mono fun ω hω => by simp [max_eq_right hω]
  exact (cap_zero_qs h1).mono fun ω hω => max_eq_right_iff.1 hω

lemma InL.qs_le {f g : Ω T → ℝ} (hf : InL Ps f) (hg : InL Ps g)
    (h : ∀ P ∈ Ps, ∀ᵐ ω ∂P, f ω ≤ g ω) : QS Ps (fun ω => f ω ≤ g ω) :=
  ((hf.sub hg).qs_le_zero fun P hP => (h P hP).mono fun ω h => sub_nonpos.2 h).mono
    fun ω h => sub_nonpos.1 h

lemma InL.qs_eq {f g : Ω T → ℝ} (hf : InL Ps f) (hg : InL Ps g)
    (h : ∀ P ∈ Ps, ∀ᵐ ω ∂P, f ω = g ω) : QS Ps (fun ω => f ω = g ω) :=
  ((hf.qs_le hg fun P hP => (h P hP).mono fun ω h => h.le).and
    (hg.qs_le hf fun P hP => (h P hP).mono fun ω h => h.ge)).mono fun ω h => le_antisymm h.1 h.2

end polar

end UncertainPricing.Superrep

namespace UncertainPricing.Superrep

open MeasureTheory Filter Topology BoundedContinuousFunction
open scoped ENNReal

section good

variable {T : ℝ}

abbrev TT (T : ℝ) := Set.Icc (0 : ℝ) T

lemma dist_le {T : ℝ} (μU : StieltjesFunction ℝ) {s t : TT T} (h : s ≤ t) : μU s ≤ μU t :=
  μU.mono h

lemma canon_le (s : TT T) : (canonFilt T s : MeasurableSpace (Ω T)) ≤ borel (Ω T) :=
  (canonFilt T).le s

lemma canon_mono {s t : TT T} (h : s ≤ t) :
    (canonFilt T s : MeasurableSpace (Ω T)) ≤ canonFilt T t := (canonFilt T).mono h

lemma meas_B {s t : TT T} (h : s ≤ t) : Measurable[canonFilt T t] (B s : Ω T → ℝ) := by
  have h1 : MeasurableSpace.comap (B s : Ω T → ℝ) inferInstance ≤ canonFilt T t :=
    le_iSup₂ (f := fun (s : TT T) (_ : s ≤ t) =>
      MeasurableSpace.comap (B s : Ω T → ℝ) inferInstance) s h
  exact Measurable.mono (comap_measurable (B s : Ω T → ℝ)) h1 le_rfl

/-- What is needed about a measure `P ∈ Ps`. -/
structure Good (μU : StieltjesFunction ℝ) (P : Measure (Ω T)) : Prop where
  prob : IsProbabilityMeasure P
  memLp : ∀ t, MemLp (B t) 2 P
  mart : ∀ s t : TT T, s ≤ t → ∀ Z : Ω T → ℝ, Measurable[canonFilt T s] Z →
    Integrable (fun ω => Z ω * (B t ω - B s ω)) P → ∫ ω, Z ω * (B t ω - B s ω) ∂P = 0
  var : ∀ s t : TT T, s ≤ t → ∀ Z : Ω T → ℝ≥0∞, Measurable[canonFilt T s] Z →
    ∫⁻ ω, Z ω * ENNReal.ofReal ((B t ω - B s ω) ^ 2) ∂P ≤
      ENNReal.ofReal (μU t - μU s) * ∫⁻ ω, Z ω ∂P

lemma mart_orth {P : Measure (Ω T)} [IsProbabilityMeasure P] {M : TT T → Ω T → ℝ}
    (hM : Martingale M (canonFilt T) P) {s t : TT T} (hst : s ≤ t) {Z : Ω T → ℝ}
    (hZ : Measurable[canonFilt T s] Z) (hi : Integrable (fun ω => Z ω * (M t ω - M s ω)) P) :
    ∫ ω, Z ω * (M t ω - M s ω) ∂P = 0 := by
  have hd : Integrable (fun ω => M t ω - M s ω) P := (hM.integrable t).sub (hM.integrable s)
  have h0 : P[fun ω => M t ω - M s ω | canonFilt T s] =ᵐ[P] 0 := by
    have h1 := condExp_sub (hM.integrable t) (hM.integrable s) (canonFilt T s)
    have h2 := hM.condExp_ae_eq hst
    have h3 := hM.condExp_ae_eq (le_refl s)
    have h1' : P[fun ω => M t ω - M s ω | canonFilt T s] =ᵐ[P]
      P[M t | canonFilt T s] - P[M s | canonFilt T s] := h1
    filter_upwards [h1', h2, h3] with ω e1 e2 e3
    rw [e1, Pi.sub_apply, e2, e3]; simp
  have h4 := condExp_mul_of_stronglyMeasurable_left (μ := P) (m := canonFilt T s)
    (f := Z) (g := fun ω => M t ω - M s ω) hZ.stronglyMeasurable hi hd
  have h5 : ∫ ω, Z ω * (M t ω - M s ω) ∂P =
      ∫ ω, (P[fun ω => Z ω * (M t ω - M s ω) | canonFilt T s]) ω ∂P :=
    (integral_condExp ((canonFilt T).le s)).symm
  rw [h5]
  have h6 : (P[fun ω => Z ω * (M t ω - M s ω) | canonFilt T s]) =ᵐ[P] 0 := by
    have h4' : (P[fun ω => Z ω * (M t ω - M s ω) | canonFilt T s]) =ᵐ[P]
      Z * P[fun ω => M t ω - M s ω | canonFilt T s] := h4
    filter_upwards [h4', h0] with ω e1 e2
    rw [e1, Pi.mul_apply, e2]; simp
  rw [integral_congr_ae h6]; simp

lemma good_of {μU : StieltjesFunction ℝ} (h0 : μU 0 = 0) (hT : 0 ≤ T) {P : Measure (Ω T)}
    (hP : IsMartingaleMeasure P ∧ HypU μU P) : Good μU P := by
  obtain ⟨⟨hprob, hM⟩, A, ⟨hAad, hApath, hAM⟩, hAμ⟩ := hP
  have hAm : ∀ t, Measurable (A t) := fun t =>
    ((hAad t).measurable).mono ((canonFilt T).le t) le_rfl
  have hAb : ∀ t, ∀ᵐ ω ∂P, ‖A t ω‖ ≤ μU t := by
    intro t
    filter_upwards [hApath, hAμ] with ω h1 h2
    have hz := h1.2.2 (Set.left_mem_Icc.2 hT)
    have h3 := h1.2.1 (show (⟨0, Set.left_mem_Icc.2 hT⟩ : TT T) ≤ t from t.2.1)
    have h4 := h2 ⟨0, Set.left_mem_Icc.2 hT⟩ t t.2.1
    simp only at h3 h4
    rw [hz] at h3 h4
    rw [Real.norm_eq_abs, abs_of_nonneg h3]
    simpa [h0] using h4
  have hAi : ∀ t, Integrable (A t) P := fun t =>
    Integrable.of_bound (hAm t).aestronglyMeasurable _ (hAb t)
  have hsq : ∀ t, Integrable (fun ω => B t ω ^ 2) P := by
    intro t
    have := (hAM.integrable t).add (hAi t)
    refine this.congr (Eventually.of_forall fun ω => ?_)
    simp
  have hmem : ∀ t, MemLp (B t) 2 P := fun t =>
    (memLp_two_iff_integrable_sq (measurable_B t).aestronglyMeasurable).2 (hsq t)
  refine ⟨hprob, hmem, fun s t hst Z hZ hi => mart_orth hM hst hZ hi, ?_⟩
  intro s t hst Z hZ
  have hd2 : Measurable fun ω : Ω T => ENNReal.ofReal ((B t ω - B s ω) ^ 2) :=
    (((measurable_B t).sub (measurable_B s)).pow_const 2).ennreal_ofReal
  have hset : ∀ S, MeasurableSet[canonFilt T s] S →
      ∫⁻ ω in S, ENNReal.ofReal ((B t ω - B s ω) ^ 2) ∂P ≤ ENNReal.ofReal (μU t - μU s) * P S := by
    intro S hS
    have hS' : MeasurableSet S := (canonFilt T).le s S hS
    let Z' : Ω T → ℝ := S.indicator fun _ => 1
    have hZ' : Measurable[canonFilt T s] Z' := measurable_const.indicator hS
    have hZm : Measurable Z' := hZ'.mono ((canonFilt T).le s) le_rfl
    have hZb : ∀ ω, ‖Z' ω‖ ≤ 1 := fun ω => by
      by_cases h : ω ∈ S <;> simp [Z', h]
    have hZ0 : ∀ ω, 0 ≤ Z' ω := fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω
    have hdi : Integrable (fun ω => (B t ω - B s ω) ^ 2) P :=
      (memLp_two_iff_integrable_sq ((measurable_B t).sub
        (measurable_B s)).aestronglyMeasurable).1 ((hmem t).sub (hmem s))
    have hBd : Integrable (fun ω => B s ω * (B t ω - B s ω)) P :=
      (hmem s).integrable_mul ((hmem t).sub (hmem s))
    have e1 : ∫ ω, (Z' ω * B s ω) * (B t ω - B s ω) ∂P = 0 := by
      refine mart_orth hM hst (hZ'.mul (meas_B le_rfl)) ?_
      have := hBd.bdd_mul (c := 1) hZm.aestronglyMeasurable (Eventually.of_forall hZb)
      refine this.congr (Eventually.of_forall fun ω => ?_)
      simp [mul_assoc]
    have e2 : ∫ ω, Z' ω * ((B t ω ^ 2 - A t ω) - (B s ω ^ 2 - A s ω)) ∂P = 0 := by
      refine mart_orth hAM hst hZ' ?_
      exact ((hAM.integrable t).sub (hAM.integrable s)).bdd_mul (c := 1)
        hZm.aestronglyMeasurable (Eventually.of_forall hZb)
    have i1 : Integrable (fun ω => (Z' ω * B s ω) * (B t ω - B s ω)) P := by
      have := hBd.bdd_mul (c := 1) hZm.aestronglyMeasurable (Eventually.of_forall hZb)
      refine this.congr (Eventually.of_forall fun ω => ?_)
      simp [mul_assoc]
    have i2 : Integrable (fun ω => Z' ω * ((B t ω ^ 2 - A t ω) - (B s ω ^ 2 - A s ω))) P :=
      ((hAM.integrable t).sub (hAM.integrable s)).bdd_mul (c := 1)
        hZm.aestronglyMeasurable (Eventually.of_forall hZb)
    have i3 : Integrable (fun ω => Z' ω * (A t ω - A s ω)) P :=
      ((hAi t).sub (hAi s)).bdd_mul (c := 1) hZm.aestronglyMeasurable (Eventually.of_forall hZb)
    have e3 : ∫ ω, Z' ω * (B t ω - B s ω) ^ 2 ∂P = ∫ ω, Z' ω * (A t ω - A s ω) ∂P := by
      have : (fun ω => Z' ω * (B t ω - B s ω) ^ 2) = fun ω =>
          (Z' ω * ((B t ω ^ 2 - A t ω) - (B s ω ^ 2 - A s ω)) + Z' ω * (A t ω - A s ω)) -
            2 * ((Z' ω * B s ω) * (B t ω - B s ω)) := by funext ω; ring
      have i23 : Integrable (fun ω => Z' ω * ((B t ω ^ 2 - A t ω) - (B s ω ^ 2 - A s ω)) +
        Z' ω * (A t ω - A s ω)) P := i2.add i3
      rw [this, integral_sub i23 (i1.const_mul 2), integral_add i2 i3, e2,
        integral_const_mul, e1]
      ring
    have e4 : ∫ ω, Z' ω * (A t ω - A s ω) ∂P ≤ ∫ ω, Z' ω * (μU t - μU s) ∂P := by
      refine integral_mono_ae i3 ?_ ?_
      · exact (Integrable.of_bound hZm.aestronglyMeasurable 1 (Eventually.of_forall hZb)).mul_const _
      · filter_upwards [hAμ] with ω h2
        exact mul_le_mul_of_nonneg_left (h2 s t hst) (hZ0 ω)
    have e5 : ∫⁻ ω in S, ENNReal.ofReal ((B t ω - B s ω) ^ 2) ∂P =
        ENNReal.ofReal (∫ ω, Z' ω * (B t ω - B s ω) ^ 2 ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hdi.bdd_mul (c := 1) hZm.aestronglyMeasurable
        (Eventually.of_forall hZb)) (Eventually.of_forall fun ω => mul_nonneg (hZ0 ω) (sq_nonneg _)),
        ← lintegral_indicator hS']
      refine lintegral_congr fun ω => ?_
      by_cases h : ω ∈ S <;> simp [Z', h]
    rw [e5, e3]
    refine (ENNReal.ofReal_le_ofReal e4).trans (le_of_eq ?_)
    rw [integral_mul_const, integral_indicator hS', mul_comm,
      ENNReal.ofReal_mul (sub_nonneg.2 (dist_le μU hst))]
    congr 1
    simp [Measure.real]
  -- from sets to functions
  have hZm : Measurable Z := hZ.mono ((canonFilt T).le s) le_rfl
  let ν : Measure (Ω T) := P.withDensity fun ω => ENNReal.ofReal ((B t ω - B s ω) ^ 2)
  have h1 : ∫⁻ ω, Z ω * ENNReal.ofReal ((B t ω - B s ω) ^ 2) ∂P = ∫⁻ ω, Z ω ∂ν := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hd2 hZm]
    refine lintegral_congr fun ω => ?_
    simp [mul_comm]
  have h2 : ν.trim ((canonFilt T).le s) ≤
      ENNReal.ofReal (μU t - μU s) • P.trim ((canonFilt T).le s) := by
    refine Measure.le_iff.2 fun S hS => ?_
    rw [Measure.smul_apply, trim_measurableSet_eq _ hS, trim_measurableSet_eq _ hS,
      withDensity_apply _ ((canonFilt T).le s S hS), smul_eq_mul]
    exact hset S hS
  rw [h1, ← lintegral_trim ((canonFilt T).le s) hZ, ← lintegral_trim ((canonFilt T).le s) hZ]
  refine (lintegral_mono' h2 le_rfl).trans ?_
  rw [lintegral_smul_measure, smul_eq_mul]

end good

section elem

variable {T : ℝ}

/-- common form of `proc` and `integral`. -/
noncomputable def ElemIntegrand.gen (h : ElemIntegrand T) (φ : TT T → ℝ) (ω : Ω T) : ℝ :=
  ∑ i : Fin (h.N + 1), h.k i ω * (φ (h.t i.succ) - φ (h.t i.castSucc))

lemma ind_Ioc {a b : TT T} (hab : a ≤ b) (s : ℝ) :
    (Set.Ioc (a : ℝ) (b : ℝ)).indicator (fun _ => (1 : ℝ)) s =
      (if s ≤ (b : ℝ) then 1 else 0) - (if s ≤ (a : ℝ) then 1 else 0) := by
  have h : (a : ℝ) ≤ b := hab
  by_cases h1 : s ≤ a
  · have h2 : s ≤ b := h1.trans h
    simp [h1, h2]
  · by_cases h2 : s ≤ b
    · simp [h1, h2, not_le.1 h1]
    · simp [h1, h2]

lemma ElemIntegrand.proc_eq (h : ElemIntegrand T) (s : ℝ) (ω : Ω T) :
    h.proc s ω = h.gen (fun x => if s ≤ (x : ℝ) then 1 else 0) ω := by
  unfold ElemIntegrand.proc ElemIntegrand.gen
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ind_Ioc (h.mono (Fin.castSucc_lt_succ).le)]

lemma ElemIntegrand.integral_eq (h : ElemIntegrand T) (ω : Ω T) :
    h.integral ω = h.gen (fun x => B x ω) ω := rfl

structure Blk (T : ℝ) where
  a : TT T
  b : TT T
  hab : a ≤ b
  k : Ω T →ᵇ ℝ
  meas : Measurable[canonFilt T a] (k : Ω T → ℝ)

noncomputable def Lgen (l : List (Blk T)) (φ : TT T → ℝ) (ω : Ω T) : ℝ :=
  (l.map fun c => c.k ω * (φ c.b - φ c.a)).sum

noncomputable def Lproc (l : List (Blk T)) (s : ℝ) (ω : Ω T) : ℝ :=
  Lgen l (fun x => if s ≤ (x : ℝ) then 1 else 0) ω

noncomputable def Lint (l : List (Blk T)) (ω : Ω T) : ℝ := Lgen l (fun x => B x ω) ω

lemma sum_fin_ite (ψ : ℕ → ℝ) (M a b : ℕ) (hab : a ≤ b) (hb : b ≤ M) :
    ∑ j : Fin M, (if a ≤ (j : ℕ) ∧ (j : ℕ) < b then ψ (j + 1) - ψ j else 0) = ψ b - ψ a := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if a ≤ j ∧ j < b then ψ (j + 1) - ψ j else 0) M,
    ← Finset.sum_filter]
  have : (Finset.range M).filter (fun j => a ≤ j ∧ j < b) = Finset.Ico a b := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨h.2.trans_le hb, h⟩
  rw [this]
  exact Finset.sum_Ico_sub ψ hab

/-- refinement of the subdivision of an elementary integrand. -/
lemma refine_elem (h : ElemIntegrand T) (M : ℕ) (u : Fin (M + 2) → TT T) (hu : StrictMono u)
    (hr : ∀ i, ∃ p, u p = h.t i) :
    ∃ k : Fin (M + 1) → Ω T →ᵇ ℝ, (∀ j, Measurable[canonFilt T (u j.castSucc)] (k j : Ω T → ℝ)) ∧
      ∀ φ ω, ∑ j : Fin (M + 1), k j ω * (φ (u j.succ) - φ (u j.castSucc)) = h.gen φ ω := by
  choose p hp using hr
  have hpm : ∀ i : Fin (h.N + 1), p i.castSucc ≤ p i.succ := by
    intro i
    rw [← hu.le_iff_le, hp, hp]
    exact h.mono (Fin.castSucc_lt_succ).le
  classical
  refine ⟨fun j => ∑ i : Fin (h.N + 1),
    if (p i.castSucc : ℕ) ≤ j ∧ (j : ℕ) < p i.succ then h.k i else 0, fun j => ?_, fun φ ω => ?_⟩
  · have : ((∑ i : Fin (h.N + 1), if (p i.castSucc : ℕ) ≤ j ∧ (j : ℕ) < p i.succ
        then h.k i else 0 : Ω T →ᵇ ℝ) : Ω T → ℝ) = fun ω => ∑ i : Fin (h.N + 1),
        (if (p i.castSucc : ℕ) ≤ j ∧ (j : ℕ) < p i.succ then h.k i ω else 0) := by
      funext ω
      rw [BoundedContinuousFunction.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> rfl
    rw [this]
    refine Finset.measurable_sum _ fun i _ => ?_
    split_ifs with hc
    · refine (h.meas i).mono (canon_mono ?_) le_rfl
      rw [← hp]
      exact hu.monotone (Fin.le_def.2 hc.1)
    · exact measurable_const
  · unfold ElemIntegrand.gen
    have h1 : ∀ j : Fin (M + 1), (∑ i : Fin (h.N + 1),
        (if (p i.castSucc : ℕ) ≤ j ∧ (j : ℕ) < p i.succ then h.k i else 0) : Ω T →ᵇ ℝ) ω *
        (φ (u j.succ) - φ (u j.castSucc)) = ∑ i : Fin (h.N + 1), h.k i ω *
        (if (p i.castSucc : ℕ) ≤ j ∧ (j : ℕ) < p i.succ then
          (φ (u j.succ) - φ (u j.castSucc)) else 0) := by
      intro j
      rw [BoundedContinuousFunction.sum_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    let ψ : ℕ → ℝ := fun m => if hm : m < M + 2 then φ (u ⟨m, hm⟩) else 0
    have hψ : ∀ q : Fin (M + 2), ψ q = φ (u q) := fun q => by simp [ψ, q.2]
    have h2 := sum_fin_ite ψ (M + 1) (p i.castSucc) (p i.succ) (Fin.le_def.1 (hpm i))
      (Nat.lt_succ_iff.1 (p i.succ).2)
    rw [hψ, hψ, hp, hp] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 : ψ ((j : ℕ) + 1) = φ (u j.succ) := by rw [← hψ]; simp
    have e2 : ψ (j : ℕ) = φ (u j.castSucc) := by rw [← hψ]; simp
    rw [e1, e2]

lemma exists_add (hT : 0 < T) (h1 h2 : ElemIntegrand T) :
    ∃ h : ElemIntegrand T, ∀ φ ω, h.gen φ ω = h1.gen φ ω + h2.gen φ ω := by
  classical
  let S : Finset (TT T) := Finset.univ.image h1.t ∪ Finset.univ.image h2.t
  have m1 : ∀ i, h1.t i ∈ S := fun i => by simp [S]
  have m2 : ∀ i, h2.t i ∈ S := fun i => by simp [S]
  have hne : h1.t 0 ≠ h1.t (Fin.last _) := by
    intro h
    have h3 := h1.start
    rw [h, h1.last] at h3
    exact hT.ne' h3
  have hc : 1 < S.card := Finset.one_lt_card.2 ⟨_, m1 0, _, m1 (Fin.last _), hne⟩
  obtain ⟨M, hM⟩ : ∃ M, S.card = M + 2 := ⟨S.card - 2, by omega⟩
  let u : Fin (M + 2) → TT T := S.orderEmbOfFin hM
  have hu : StrictMono u := (S.orderEmbOfFin hM).strictMono
  have hr : ∀ x ∈ S, ∃ p, u p = x := by
    intro x hx
    have : x ∈ Set.range (S.orderEmbOfFin hM) := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    exact this
  obtain ⟨k1, hk1, e1⟩ := refine_elem h1 M u hu fun i => hr _ (m1 i)
  obtain ⟨k2, hk2, e2⟩ := refine_elem h2 M u hu fun i => hr _ (m2 i)
  refine ⟨⟨M, u, hu.monotone, ?_, ?_, fun j => k1 j + k2 j, fun j => ?_⟩, fun φ ω => ?_⟩
  · obtain ⟨p, hp⟩ := hr _ (m1 0)
    have h3 : u 0 ≤ u p := hu.monotone (Fin.zero_le p)
    rw [hp] at h3
    have h4 : (u 0 : ℝ) ≤ h1.t 0 := h3
    rw [h1.start] at h4
    exact le_antisymm h4 (u 0).2.1
  · obtain ⟨p, hp⟩ := hr _ (m1 (Fin.last _))
    have h3 : u p ≤ u (Fin.last _) := hu.monotone (Fin.le_last p)
    rw [hp] at h3
    have h4 : (h1.t (Fin.last _) : ℝ) ≤ u (Fin.last _) := h3
    rw [h1.last] at h4
    exact le_antisymm (u (Fin.last _)).2.2 h4
  · exact (hk1 j).add (hk2 j)
  · rw [← e1, ← e2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [BoundedContinuousFunction.coe_add, Pi.add_apply]
    ring

lemma exists_blk (hT : 0 < T) (c : Blk T) :
    ∃ h : ElemIntegrand T, ∀ φ ω, h.gen φ ω = c.k ω * (φ c.b - φ c.a) := by
  let z : TT T := ⟨0, Set.left_mem_Icc.2 hT.le⟩
  let e : TT T := ⟨T, Set.right_mem_Icc.2 hT.le⟩
  refine ⟨⟨2, ![z, c.a, c.b, e], ?_, rfl, rfl, ![0, c.k, 0], ?_⟩, fun φ ω => ?_⟩
  · have h1 : z ≤ c.a := c.a.2.1
    have h2 : c.b ≤ e := c.b.2.2
    refine Fin.monotone_iff_le_succ.2 fun i => ?_
    fin_cases i
    · exact h1
    · exact c.hab
    · exact h2
  · intro i
    fin_cases i
    · exact measurable_const
    · exact c.meas
    · exact measurable_const
  · unfold ElemIntegrand.gen
    rw [Fin.sum_univ_three]
    change (0 : ℝ) * _ + c.k ω * (φ c.b - φ c.a) + 0 * _ = _
    ring

lemma exists_elem (hT : 0 < T) (l : List (Blk T)) :
    ∃ h : ElemIntegrand T, ∀ φ ω, h.gen φ ω = Lgen l φ ω := by
  induction l with
  | nil =>
    let z : TT T := ⟨0, Set.left_mem_Icc.2 hT.le⟩
    obtain ⟨h, hh⟩ := exists_blk hT ⟨z, z, le_rfl, 0, measurable_const⟩
    exact ⟨h, fun φ ω => by rw [hh]; simp [Lgen]⟩
  | cons c l ih =>
    obtain ⟨h1, hh1⟩ := exists_blk hT c
    obtain ⟨h2, hh2⟩ := ih
    obtain ⟨h, hh⟩ := exists_add hT h1 h2
    exact ⟨h, fun φ ω => by rw [hh, hh1, hh2]; simp [Lgen]⟩

noncomputable def ElemIntegrand.toL (h : ElemIntegrand T) : List (Blk T) :=
  List.ofFn fun i : Fin (h.N + 1) =>
    ⟨h.t i.castSucc, h.t i.succ, h.mono (Fin.castSucc_lt_succ).le, h.k i, h.meas i⟩

lemma ElemIntegrand.toL_gen (h : ElemIntegrand T) (φ : TT T → ℝ) (ω : Ω T) :
    Lgen h.toL φ ω = h.gen φ ω := by
  unfold Lgen ElemIntegrand.toL ElemIntegrand.gen
  rw [List.map_ofFn, List.sum_ofFn]
  rfl

lemma Lgen_append (l l' : List (Blk T)) (φ : TT T → ℝ) (ω : Ω T) :
    Lgen (l ++ l') φ ω = Lgen l φ ω + Lgen l' φ ω := by simp [Lgen]

lemma Lproc_append (l l' : List (Blk T)) (s : ℝ) (ω : Ω T) :
    Lproc (l ++ l') s ω = Lproc l s ω + Lproc l' s ω := Lgen_append _ _ _ _

lemma Lint_append (l l' : List (Blk T)) (ω : Ω T) :
    Lint (l ++ l') ω = Lint l ω + Lint l' ω := Lgen_append _ _ _ _

/-- multiplication by `c`. -/
noncomputable def Blk.smul (c : ℝ) (x : Blk T) : Blk T :=
  ⟨x.a, x.b, x.hab, c • x.k, x.meas.const_smul c⟩

lemma Lgen_smul (c : ℝ) (l : List (Blk T)) (φ : TT T → ℝ) (ω : Ω T) :
    Lgen (l.map (Blk.smul c)) φ ω = c * Lgen l φ ω := by
  unfold Lgen
  rw [List.map_map, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp [Blk.smul, mul_assoc]

lemma Lproc_smul (c : ℝ) (l : List (Blk T)) (s : ℝ) (ω : Ω T) :
    Lproc (l.map (Blk.smul c)) s ω = c * Lproc l s ω := Lgen_smul _ _ _ _

lemma Lint_smul (c : ℝ) (l : List (Blk T)) (ω : Ω T) :
    Lint (l.map (Blk.smul c)) ω = c * Lint l ω := Lgen_smul _ _ _ _

lemma Lproc_measurable (l : List (Blk T)) :
    Measurable (fun p : ℝ × Ω T => Lproc l p.1 p.2) := by
  induction l with
  | nil => simp [Lproc, Lgen]
  | cons c l ih =>
    have : (fun p : ℝ × Ω T => Lproc (c :: l) p.1 p.2) = fun p =>
      c.k p.2 * ((if p.1 ≤ (c.b : ℝ) then 1 else 0) - (if p.1 ≤ (c.a : ℝ) then 1 else 0)) +
        Lproc l p.1 p.2 := by
      funext p; simp [Lproc, Lgen]
    rw [this]
    refine Measurable.add (Measurable.mul (c.k.continuous.measurable.comp measurable_snd) ?_) ih
    refine Measurable.sub ?_ ?_ <;>
    exact Measurable.ite (measurableSet_le measurable_fst measurable_const) measurable_const
      measurable_const

lemma Lint_continuous (l : List (Blk T)) : Continuous (Lint l) := by
  induction l with
  | nil =>
    have : Lint ([] : List (Blk T)) = fun _ => 0 := by funext ω; simp [Lint, Lgen]
    rw [this]; exact continuous_const
  | cons c l ih =>
    have : Lint (c :: l) = fun ω => c.k ω * (B c.b ω - B c.a ω) + Lint l ω := by
      funext ω; simp [Lint, Lgen]
    rw [this]
    exact (c.k.continuous.mul ((continuous_B _).sub (continuous_B _))).add ih

lemma ElemIntegrand.proc_toL (h : ElemIntegrand T) (s : ℝ) (ω : Ω T) :
    Lproc h.toL s ω = h.proc s ω := by rw [h.proc_eq]; exact h.toL_gen _ _

lemma ElemIntegrand.integral_toL (h : ElemIntegrand T) (ω : Ω T) :
    Lint h.toL ω = h.integral ω := h.toL_gen _ _

lemma exists_elem' (hT : 0 < T) (l : List (Blk T)) :
    ∃ h : ElemIntegrand T, (∀ s ω, h.proc s ω = Lproc l s ω) ∧ ∀ ω, h.integral ω = Lint l ω := by
  obtain ⟨h, hh⟩ := exists_elem hT l
  exact ⟨h, fun s ω => by rw [h.proc_eq, hh]; rfl, fun ω => by rw [h.integral_eq, hh]; rfl⟩

end elem

end UncertainPricing.Superrep

namespace UncertainPricing.Superrep

open MeasureTheory Filter Topology BoundedContinuousFunction
open scoped ENNReal

section normHsec

variable {T : ℝ} {Ps : Set (Measure (Ω T))} {μU : StieltjesFunction ℝ}

noncomputable def nH (P : Measure (Ω T)) (μU : StieltjesFunction ℝ) (h : ℝ → Ω T → ℝ) : ℝ≥0∞ :=
  (∫⁻ ω, ∫⁻ s in Set.Ioc 0 T, ‖h s ω‖ₑ ^ 2 ∂μU.measure ∂P) ^ (1 / 2 : ℝ)

lemma nH_le_normH {P : Measure (Ω T)} (hP : P ∈ Ps) (h : ℝ → Ω T → ℝ) :
    nH P μU h ≤ normH Ps μU h := le_iSup₂ (f := fun P (_ : P ∈ Ps) => nH P μU h) P hP

lemma normH_le {h : ℝ → Ω T → ℝ} {c : ℝ≥0∞} (H : ∀ P ∈ Ps, nH P μU h ≤ c) :
    normH Ps μU h ≤ c := iSup₂_le H

lemma nH_add_le (P : Measure (Ω T)) {p q : ℝ → Ω T → ℝ}
    (hp : Measurable (fun z : ℝ × Ω T => p z.1 z.2))
    (hq : Measurable (fun z : ℝ × Ω T => q z.1 z.2)) :
    nH P μU (fun s ω => p s ω + q s ω) ≤ nH P μU p + nH P μU q := by
  have key : ∀ r : ℝ → Ω T → ℝ, Measurable (fun z : ℝ × Ω T => r z.1 z.2) → nH P μU r =
      (∫⁻ z : Ω T × ℝ, ‖r z.2 z.1‖ₑ ^ (2 : ℝ) ∂(P.prod (μU.measure.restrict (Set.Ioc 0 T))))
        ^ (1 / 2 : ℝ) := by
    intro r hr
    have hm : Measurable (fun z : Ω T × ℝ => ‖r z.2 z.1‖ₑ ^ (2 : ℝ)) :=
      ((hr.comp measurable_swap).enorm).pow_const _
    rw [lintegral_prod _ hm.aemeasurable]
    simp [nH]
  have hp' : Measurable (fun z : Ω T × ℝ => ‖p z.2 z.1‖ₑ) := (hp.comp measurable_swap).enorm
  have hq' : Measurable (fun z : Ω T × ℝ => ‖q z.2 z.1‖ₑ) := (hq.comp measurable_swap).enorm
  rw [key _ (hp.add hq), key _ hp, key _ hq]
  refine le_trans ?_ (ENNReal.lintegral_Lp_add_le hp'.aemeasurable hq'.aemeasurable (by norm_num))
  gcongr with z
  exact enorm_add_le _ _

lemma normH_add_le {p q : ℝ → Ω T → ℝ} (hp : Measurable (fun z : ℝ × Ω T => p z.1 z.2))
    (hq : Measurable (fun z : ℝ × Ω T => q z.1 z.2)) :
    normH Ps μU (fun s ω => p s ω + q s ω) ≤ normH Ps μU p + normH Ps μU q :=
  normH_le fun P hP => (nH_add_le P hp hq).trans (add_le_add (nH_le_normH hP _) (nH_le_normH hP _))

lemma normH_smul (c : ℝ) (p : ℝ → Ω T → ℝ) :
    normH Ps μU (fun s ω => c * p s ω) = ENNReal.ofReal |c| * normH Ps μU p := by
  unfold normH
  simp_rw [ENNReal.mul_iSup]
  refine iSup_congr fun P => iSup_congr fun _ => ?_
  simp_rw [enorm_mul, mul_pow]
  have hc : ‖c‖ₑ ^ 2 ≠ ⊤ := by simp
  simp_rw [lintegral_const_mul' _ _ hc]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), Real.enorm_eq_ofReal_abs]
  congr 1
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

lemma normH_neg_sub (p q : ℝ → Ω T → ℝ) :
    normH Ps μU (fun s ω => p s ω - q s ω) = normH Ps μU (fun s ω => q s ω - p s ω) := by
  unfold normH
  simp_rw [enorm_sub_rev]

lemma normH_tri {p q r : ℝ → Ω T → ℝ} (hp : Measurable (fun z : ℝ × Ω T => p z.1 z.2))
    (hq : Measurable (fun z : ℝ × Ω T => q z.1 z.2))
    (hr : Measurable (fun z : ℝ × Ω T => r z.1 z.2)) :
    normH Ps μU (fun s ω => p s ω - r s ω) ≤
      normH Ps μU (fun s ω => p s ω - q s ω) + normH Ps μU (fun s ω => q s ω - r s ω) := by
  refine le_trans (le_of_eq ?_) (normH_add_le (hp.sub hq) (hq.sub hr))
  congr 1; funext s ω; ring

/-- pathwise isometry datum -/
lemma proc_sq_lintegral (h : ElemIntegrand T) (ω : Ω T) :
    ∑ i : Fin (h.N + 1), ‖h.k i ω‖ₑ ^ 2 * ENNReal.ofReal (μU (h.t i.succ) - μU (h.t i.castSucc)) ≤
      ∫⁻ s in Set.Ioc 0 T, ‖h.proc s ω‖ₑ ^ 2 ∂μU.measure := by
  have h1 : ∀ i : Fin (h.N + 1), ‖h.k i ω‖ₑ ^ 2 *
      ENNReal.ofReal (μU (h.t i.succ) - μU (h.t i.castSucc)) =
      ∫⁻ s in Set.Ioc 0 T, (Set.Ioc (h.t i.castSucc : ℝ) (h.t i.succ)).indicator
        (fun _ => ‖h.k i ω‖ₑ ^ 2) s ∂μU.measure := by
    intro i
    rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.2 (Set.Ioc_subset_Ioc (h.t i.castSucc).2.1 (h.t i.succ).2.2),
      lintegral_const, Measure.restrict_apply_univ, StieltjesFunction.measure_Ioc]
  simp_rw [h1]
  rw [← lintegral_finset_sum _ fun i _ => measurable_const.indicator measurableSet_Ioc]
  refine lintegral_mono fun s => ?_
  by_cases hs : ∃ i : Fin (h.N + 1), s ∈ Set.Ioc (h.t i.castSucc : ℝ) (h.t i.succ)
  · obtain ⟨i, hi⟩ := hs
    have hj : ∀ j : Fin (h.N + 1), j ≠ i → s ∉ Set.Ioc (h.t j.castSucc : ℝ) (h.t j.succ) := by
      intro j hji hj
      rcases lt_or_gt_of_ne hji with hlt | hlt
      · have : h.t j.succ ≤ h.t i.castSucc := h.mono (Fin.le_def.2 (by simpa using Fin.lt_def.1 hlt))
        have h3 : (h.t j.succ : ℝ) ≤ h.t i.castSucc := this
        linarith [hi.1, hj.2]
      · have : h.t i.succ ≤ h.t j.castSucc := h.mono (Fin.le_def.2 (by simpa using Fin.lt_def.1 hlt))
        have h3 : (h.t i.succ : ℝ) ≤ h.t j.castSucc := this
        linarith [hi.2, hj.1]
    unfold ElemIntegrand.proc
    rw [Finset.sum_eq_single i (fun j _ hji => Set.indicator_of_notMem (hj j hji) _) (by simp),
      Finset.sum_eq_single i (fun j _ hji => by rw [Set.indicator_of_notMem (hj j hji), mul_zero])
        (by simp), Set.indicator_of_mem hi, Set.indicator_of_mem hi, mul_one]
  · push Not at hs
    rw [Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem (hs i) _]
    exact zero_le

section
variable {P : Measure (Ω T)} (hP : Good μU P)
include hP

lemma Good.inc_memLp (s t : TT T) (k : Ω T →ᵇ ℝ) :
    MemLp (fun ω => k ω * (B t ω - B s ω)) 2 P := by
  have h1 : MemLp (fun ω => ‖k‖ * (B t ω - B s ω)) 2 P :=
    ((hP.memLp t).sub (hP.memLp s)).const_mul _
  refine h1.mono (k.continuous.aestronglyMeasurable.mul
    ((continuous_B t).sub (continuous_B s)).aestronglyMeasurable) (Eventually.of_forall fun ω => ?_)
  rw [norm_mul, norm_mul, norm_norm]
  gcongr
  exact k.norm_coe_le_norm ω

lemma Good.elem_memLp (h : ElemIntegrand T) : MemLp h.integral 2 P := by
  have := memLp_finset_sum (p := 2) (μ := P) (s := Finset.univ)
    (f := fun (i : Fin (h.N + 1)) ω => h.k i ω * (B (h.t i.succ) ω - B (h.t i.castSucc) ω))
    fun i _ => hP.inc_memLp _ _ _
  exact this

lemma Good.elem_mean (h : ElemIntegrand T) : ∫ ω, h.integral ω ∂P = 0 := by
  haveI := hP.prob
  unfold ElemIntegrand.integral
  rw [integral_finset_sum _ fun i _ => (hP.inc_memLp _ _ _).integrable (by norm_num)]
  refine Finset.sum_eq_zero fun i _ => ?_
  exact hP.mart _ _ (h.mono (Fin.castSucc_lt_succ).le) _ (h.meas i)
    ((hP.inc_memLp _ _ _).integrable (by norm_num))

lemma Good.isometry (h : ElemIntegrand T) :
    NP P (fun ω => ‖h.integral ω‖ₑ) ≤ nH P μU h.proc := by
  haveI := hP.prob
  let X : Fin (h.N + 1) → Ω T → ℝ :=
    fun i ω => h.k i ω * (B (h.t i.succ) ω - B (h.t i.castSucc) ω)
  have hX : ∀ i, MemLp (X i) 2 P := fun i => hP.inc_memLp _ _ _
  have hXX : ∀ i j, Integrable (fun ω => X i ω * X j ω) P := fun i j =>
    (hX i).integrable_mul (hX j)
  have horth : ∀ i j, i < j → ∫ ω, X i ω * X j ω ∂P = 0 := by
    intro i j hij
    have hle : h.t i.succ ≤ h.t j.castSucc :=
      h.mono (Fin.le_def.2 (by simpa using Fin.lt_def.1 hij))
    have hle' : h.t i.castSucc ≤ h.t j.castSucc :=
      (h.mono (Fin.castSucc_lt_succ).le).trans hle
    have e : (fun ω => X i ω * X j ω) = fun ω => (X i ω * h.k j ω) *
        (B (h.t j.succ) ω - B (h.t j.castSucc) ω) := by funext ω; simp only [X]; ring
    have hi := hXX i j
    rw [e] at hi ⊢
    refine hP.mart _ _ (h.mono (Fin.castSucc_lt_succ).le) _ ?_ hi
    exact ((((h.meas i).mono (canon_mono hle') le_rfl).mul
      ((meas_B hle).sub (meas_B hle'))).mul (h.meas j))
  have h2 : ∫ ω, h.integral ω ^ 2 ∂P = ∑ i, ∫ ω, X i ω * X i ω ∂P := by
    have e : (fun ω => h.integral ω ^ 2) = fun ω => ∑ i, ∑ j, X i ω * X j ω := by
      funext ω
      rw [← Finset.sum_mul_sum, sq]; rfl
    rw [e, integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hXX i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum _ fun j _ => hXX i j]
    refine Finset.sum_eq_single i (fun j _ hji => ?_) (by simp)
    rcases lt_or_gt_of_ne hji with hlt | hlt
    · rw [← horth j i hlt]; congr 1; funext ω; ring
    · exact horth i j hlt
  have h3 : ∫⁻ ω, ‖h.integral ω‖ₑ ^ (2 : ℝ) ∂P = ENNReal.ofReal (∫ ω, h.integral ω ^ 2 ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hP.elem_memLp h).integrable_sq
      (Eventually.of_forall fun ω => sq_nonneg _)]
    refine lintegral_congr fun ω => ?_
    rw [Real.enorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  unfold NP nH
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  rw [h3, h2, ENNReal.ofReal_sum_of_nonneg fun i _ => integral_nonneg fun ω => mul_self_nonneg _]
  refine le_trans ?_ (lintegral_mono fun ω => proc_sq_lintegral h ω)
  rw [lintegral_finset_sum _ fun i _ =>
    ((h.k i).continuous.measurable.enorm.pow_const 2).mul_const _]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hXX i i) (Eventually.of_forall fun ω => mul_self_nonneg _),
    lintegral_mul_const _ ((h.k i).continuous.measurable.enorm.pow_const 2), mul_comm]
  refine le_trans (le_of_eq ?_) (hP.var _ _ (h.mono (Fin.castSucc_lt_succ).le)
    (fun ω => ‖h.k i ω‖ₑ ^ 2) ((measurable_enorm.pow_const 2).comp (h.meas i)))
  refine lintegral_congr fun ω => ?_
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs,
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1; simp only [X]; ring

end

lemma elem_cap_le (hPs : ∀ P ∈ Ps, Good μU P) (h : ElemIntegrand T) :
    cap Ps h.integral ≤ normH Ps μU h.proc := by
  have hc : Continuous h.integral := by
    have : h.integral = Lint h.toL := by funext ω; exact (h.integral_toL ω).symm
    rw [this]; exact Lint_continuous _
  rw [cap_cont hc]
  exact iSup₂_le fun P hP => ((hPs P hP).isometry h).trans (nH_le_normH hP _)

lemma lint_cap_le (hT : 0 < T) (hPs : ∀ P ∈ Ps, Good μU P) (l : List (Blk T)) :
    cap Ps (Lint l) ≤ normH Ps μU (Lproc l) := by
  obtain ⟨h, h1, h2⟩ := exists_elem' hT l
  have := elem_cap_le hPs h
  have e1 : h.integral = Lint l := funext h2
  have e2 : h.proc = Lproc l := by funext s ω; exact h1 s ω
  rwa [e1, e2] at this

end normHsec

section limits

variable {T : ℝ} {Ps : Set (Measure (Ω T))} {μU : StieltjesFunction ℝ}

lemma cap_subseq {f : ℕ → Ω T → ℝ} {g : Ω T → ℝ}
    (hf : Tendsto (fun n => cap Ps (fun ω => f n ω - g ω)) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ QS Ps (fun ω => Tendsto (fun n => f (k n) ω) atTop (𝓝 (g ω))) := by
  obtain ⟨k, hk, hk2⟩ := exists_fast hf
  refine ⟨k, hk, ?_⟩
  have := qs_tsum (Ps := Ps) (g := fun n ω => ‖f (k n) ω - g ω‖ₑ) (by
    refine ne_top_of_le_ne_top (b := ∑' n : ℕ, (1/2 : ℝ≥0∞) ^ n) ?_ (ENNReal.tsum_le_tsum fun n => ?_)
    · rw [ENNReal.tsum_geometric, one_div, ENNReal.one_sub_inv_two, inv_inv]; simp
    · have := hk2 n
      rwa [cap_eq] at this)
  refine this.mono fun ω hω => ?_
  rw [tendsto_iff_edist_tendsto_0]
  simp_rw [edist_eq_enorm_sub]
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω

lemma aesm_of_cap {f : ℕ → Ω T → ℝ} {g : Ω T → ℝ} (hc : ∀ n, Continuous (f n))
    (hf : Tendsto (fun n => cap Ps (fun ω => f n ω - g ω)) atTop (𝓝 0)) {P : Measure (Ω T)}
    (hP : ∀ A, IsPolar Ps A → P A = 0) : AEStronglyMeasurable g P := by
  obtain ⟨k, _, A, hA, h⟩ := cap_subseq hf
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (hc (k n)).aestronglyMeasurable) (f := fun n ω => f (k n) ω) ?_
  refine measure_mono_null (fun ω hω => ?_) (hP A hA)
  by_contra hn
  exact hω (h ω hn)

lemma memLp_of_cap {f : ℕ → Ω T → ℝ} {g : Ω T → ℝ} (hc : ∀ n, Continuous (f n))
    (hf : Tendsto (fun n => cap Ps (fun ω => f n ω - g ω)) atTop (𝓝 0)) {P : Measure (Ω T)}
    (hP : P ∈ Ps) (hm : ∀ n, MemLp (f n) 2 P) :
    MemLp g 2 P ∧ Tendsto (fun n => eLpNorm (fun ω => f n ω - g ω) 2 P) atTop (𝓝 0) := by
  have hg : AEStronglyMeasurable g P := aesm_of_cap hc hf fun A hA => hA.null hP
  have h1 : ∀ n, eLpNorm (fun ω => f n ω - g ω) 2 P ≤ cap Ps (fun ω => f n ω - g ω) := fun n => by
    rw [eLpNorm_eq_NP, cap_eq]; exact (NP_le_nE hP _).trans (nE_le_capE _)
  refine ⟨?_, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf (fun _ => bot_le) h1⟩
  obtain ⟨n, hn⟩ := (hf.eventually_lt_const (u := 1) (by simp)).exists
  have h2 : MemLp (fun ω => f n ω - g ω) 2 P :=
    ⟨(hc n).aestronglyMeasurable.sub hg, ((h1 n).trans_lt hn).trans (by simp)⟩
  have h3 := (hm n).sub h2
  refine h3.ae_eq (Eventually.of_forall fun ω => ?_)
  simp

lemma mean_of_L2 {f : ℕ → Ω T → ℝ} {g : Ω T → ℝ} {P : Measure (Ω T)} [IsProbabilityMeasure P]
    (hf : Tendsto (fun n => eLpNorm (fun ω => f n ω - g ω) 2 P) atTop (𝓝 0))
    (hm : ∀ n, MemLp (f n) 2 P) (hg : MemLp g 2 P) :
    Tendsto (fun n => ∫ ω, f n ω ∂P) atTop (𝓝 (∫ ω, g ω ∂P)) := by
  refine tendsto_integral_of_L1' g (hg.integrable (by norm_num)).aestronglyMeasurable
    (Eventually.of_forall fun n => (hm n).integrable (by norm_num)) ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf (fun _ => bot_le)
    fun n => ?_
  exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) ((hm n).sub hg).aestronglyMeasurable

lemma InKOn.basic {a b : ℝ} {g : Ω T → ℝ} (hPs : ∀ P ∈ Ps, Good μU P) (hg : InKOn Ps μU a b g)
    {P : Measure (Ω T)} (hP : P ∈ Ps) : MemLp g 2 P ∧ ∫ ω, g ω ∂P = 0 := by
  obtain ⟨hs, _, _, hlim⟩ := hg
  haveI := (hPs P hP).prob
  have hc : ∀ n, Continuous (hs n).integral := fun n => by
    have : (hs n).integral = Lint (hs n).toL := by funext ω; exact ((hs n).integral_toL ω).symm
    rw [this]; exact Lint_continuous _
  obtain ⟨h1, h2⟩ := memLp_of_cap hc hlim hP fun n => (hPs P hP).elem_memLp _
  refine ⟨h1, ?_⟩
  have h3 := mean_of_L2 h2 (fun n => (hPs P hP).elem_memLp _) h1
  simp_rw [(hPs P hP).elem_mean] at h3
  exact (tendsto_nhds_unique h3 tendsto_const_nhds)

lemma InKOn.lin (hT : 0 < T) {a b : ℝ} {g1 g2 : Ω T → ℝ} (c : ℝ) (h1 : InKOn Ps μU a b g1)
    (h2 : InKOn Ps μU a b g2) : InKOn Ps μU a b (fun ω => c * g1 ω + g2 ω) := by
  obtain ⟨x, x1, x2, x3⟩ := h1
  obtain ⟨y, y1, y2, y3⟩ := h2
  choose z hz1 hz2 using fun n => exists_elem' hT ((x n).toL.map (Blk.smul c) ++ (y n).toL)
  have p1 : ∀ n s ω, (z n).proc s ω = c * (x n).proc s ω + (y n).proc s ω := fun n s ω => by
    rw [hz1, Lproc_append, Lproc_smul, ElemIntegrand.proc_toL, ElemIntegrand.proc_toL]
  have p2 : ∀ n ω, (z n).integral ω = c * (x n).integral ω + (y n).integral ω := fun n ω => by
    rw [hz2, Lint_append, Lint_smul, ElemIntegrand.integral_toL, ElemIntegrand.integral_toL]
  have hmeas : ∀ h : ElemIntegrand T, Measurable (fun z : ℝ × Ω T => h.proc z.1 z.2) := fun h => by
    have := Lproc_measurable h.toL
    simpa only [h.proc_toL] using this
  refine ⟨z, fun n s ω hs => by rw [p1, x1 n s ω hs, y1 n s ω hs]; ring, fun ε hε => ?_, ?_⟩
  · have hK : ENNReal.ofReal |c| + 1 ≠ ⊤ := by simp
    have hK0 : ENNReal.ofReal |c| + 1 ≠ 0 := by simp
    have he2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
    obtain ⟨N1, hN1⟩ := x2 (ε / 2 / (ENNReal.ofReal |c| + 1)) (ENNReal.div_pos he2.ne' hK)
    obtain ⟨N2, hN2⟩ := y2 (ε / 2) he2
    refine ⟨max N1 N2, fun m hm n hn => ?_⟩
    have e : (fun s ω => (z m).proc s ω - (z n).proc s ω) = fun s ω =>
        c * ((x m).proc s ω - (x n).proc s ω) + ((y m).proc s ω - (y n).proc s ω) := by
      funext s ω; rw [p1, p1]; ring
    rw [e]
    refine (normH_add_le (((hmeas _).sub (hmeas _)).const_mul c)
      ((hmeas _).sub (hmeas _))).trans_lt ?_
    rw [normH_smul]
    have h3 := hN1 m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn)
    have h4 := hN2 m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)
    rw [← ENNReal.add_halves ε]
    refine ENNReal.add_lt_add_of_le_of_lt ?_ ?_ h4
    · refine ne_top_of_le_ne_top (b := (ENNReal.ofReal |c| + 1) *
        normH Ps μU (fun s ω => (x m).proc s ω - (x n).proc s ω)) ?_ (by gcongr; exact le_self_add)
      exact ENNReal.mul_ne_top hK h3.ne_top
    · calc _ ≤ (ENNReal.ofReal |c| + 1) * (ε / 2 / (ENNReal.ofReal |c| + 1)) := by
            gcongr; exact le_self_add
        _ = ε / 2 := ENNReal.mul_div_cancel hK0 hK
  · have hlim : Tendsto (fun n => ENNReal.ofReal |c| * cap Ps (fun ω => (x n).integral ω - g1 ω) +
        cap Ps (fun ω => (y n).integral ω - g2 ω)) atTop (𝓝 0) := by
      have := (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal |c|) x3
        (Or.inr ENNReal.ofReal_ne_top)).add y3
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
      fun n => ?_
    have e : (fun ω => (z n).integral ω - (c * g1 ω + g2 ω)) = fun ω =>
        c * ((x n).integral ω - g1 ω) + ((y n).integral ω - g2 ω) := by
      funext ω; rw [p2]; ring
    dsimp only
    rw [e]
    exact (cap_add_le _ _).trans (by gcongr; exact cap_const_mul_le _ _)

lemma normH_zero : normH Ps μU (fun _ _ => 0) = 0 := by simp [normH]

lemma InKOn.zero (hT : 0 < T) (a b : ℝ) : InKOn Ps μU a b (fun _ => 0) := by
  obtain ⟨h, h1, h2⟩ := exists_elem' hT []
  have e1 : ∀ s ω, h.proc s ω = 0 := fun s ω => by rw [h1]; simp [Lproc, Lgen]
  have e2 : ∀ ω, h.integral ω = 0 := fun ω => by rw [h2]; simp [Lint, Lgen]
  refine ⟨fun _ => h, fun _ s ω _ => e1 s ω, fun ε hε => ⟨0, fun m _ n _ => ?_⟩, ?_⟩
  · simp only [e1, sub_zero, normH_zero]; exact hε
  · simp [e2, cap_eq, capE_zero]

lemma InKOn.mono {a b a' b' : ℝ} {g : Ω T → ℝ} (h : InKOn Ps μU a b g) (ha : a' ≤ a) (hb : b ≤ b') :
    InKOn Ps μU a' b' g := by
  obtain ⟨x, x1, x2, x3⟩ := h
  exact ⟨x, fun n s ω hs => x1 n s ω fun h => hs ⟨ha.trans_lt h.1, h.2.trans hb⟩, x2, x3⟩

end limits

section lam

variable {T : ℝ} {Ps : Set (Measure (Ω T))} {μU : StieltjesFunction ℝ}

lemma Lam_le {f g : Ω T → ℝ} {a : ℝ} (hg : InK Ps μU g) (h : QS Ps (fun ω => f ω ≤ a + g ω)) :
    Lam Ps μU f ≤ a := sInf_le ⟨a, rfl, g, hg, h⟩

lemma Lam_lt {f : Ω T → ℝ} {c : EReal} (h : Lam Ps μU f < c) :
    ∃ a : ℝ, (a : EReal) < c ∧ ∃ g, InK Ps μU g ∧ QS Ps (fun ω => f ω ≤ a + g ω) := by
  obtain ⟨x, ⟨a, rfl, hg⟩, hx⟩ := sInf_lt_iff.1 h
  exact ⟨a, hx, hg⟩

lemma le_Lam {f : Ω T → ℝ} {c : EReal}
    (h : ∀ a : ℝ, ∀ g, InK Ps μU g → QS Ps (fun ω => f ω ≤ a + g ω) → c ≤ a) :
    c ≤ Lam Ps μU f := by
  refine le_sInf ?_
  rintro x ⟨a, rfl, g, hg, hq⟩
  exact h a g hg hq

lemma Lam_mono {f f' : Ω T → ℝ} (h : QS Ps (fun ω => f ω ≤ f' ω)) :
    Lam Ps μU f ≤ Lam Ps μU f' :=
  le_Lam fun _ _ hg hq => Lam_le hg ((h.and hq).mono fun _ h => h.1.trans h.2)

lemma Lam_const_le (hT : 0 < T) (c : ℝ) : Lam Ps μU (fun _ => c) ≤ c :=
  Lam_le (InKOn.zero hT 0 T) (QS.of_forall fun _ => by simp)

lemma Lam_add_le (hT : 0 < T) {f f' : Ω T → ℝ} {x y : ℝ} (h1 : Lam Ps μU f ≤ x)
    (h2 : Lam Ps μU f' ≤ y) : Lam Ps μU (fun ω => f ω + f' ω) ≤ (x + y : ℝ) := by
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz => ?_
  have hz' : x + y < z := by exact_mod_cast hz
  obtain ⟨a, ha, g, hg, hq⟩ := Lam_lt (h1.trans_lt
    (show (x : EReal) < ((x + (z - (x + y)) / 2 : ℝ) : EReal) by
      exact_mod_cast (by linarith : x < x + (z - (x + y)) / 2)))
  obtain ⟨a', ha', g', hg', hq'⟩ := Lam_lt (h2.trans_lt
    (show (y : EReal) < ((y + (z - (x + y)) / 2 : ℝ) : EReal) by
      exact_mod_cast (by linarith : y < y + (z - (x + y)) / 2)))
  have b1 : a < x + (z - (x + y)) / 2 := by exact_mod_cast ha
  have b2 : a' < y + (z - (x + y)) / 2 := by exact_mod_cast ha'
  refine (Lam_le (a := a + a') (InKOn.lin hT 1 hg hg') ((hq.and hq').mono fun ω h => ?_)).trans ?_
  · linarith [h.1, h.2]
  · exact_mod_cast (by linarith : a + a' ≤ z)

lemma Lam_smul_le (hT : 0 < T) {f : Ω T → ℝ} {x c : ℝ} (hc : 0 ≤ c) (h1 : Lam Ps μU f ≤ x) :
    Lam Ps μU (fun ω => c * f ω) ≤ (c * x : ℝ) := by
  rcases hc.eq_or_lt with rfl | hc
  · simpa using Lam_const_le (Ps := Ps) (μU := μU) hT 0
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz => ?_
  have hz' : c * x < z := by exact_mod_cast hz
  obtain ⟨a, ha, g, hg, hq⟩ := Lam_lt (h1.trans_lt (show (x : EReal) < ((z / c : ℝ) : EReal) by
      exact_mod_cast (by rwa [lt_div_iff₀ hc, mul_comm])))
  have b1 : a < z / c := by exact_mod_cast ha
  rw [lt_div_iff₀ hc] at b1
  refine (Lam_le (a := c * a) (InKOn.lin hT c hg (InKOn.zero hT 0 T)) (hq.mono fun ω h => ?_)).trans ?_
  · have := mul_le_mul_of_nonneg_left h hc.le
    linarith
  · exact_mod_cast (by linarith : c * a ≤ z)

lemma integral_le_of_qs (hPs : ∀ P ∈ Ps, Good μU P) {f g : Ω T → ℝ} {a : ℝ} (hg : InK Ps μU g)
    (h : QS Ps (fun ω => f ω ≤ a + g ω)) {P : Measure (Ω T)} (hP : P ∈ Ps) (hf : Integrable f P) :
    ∫ ω, f ω ∂P ≤ a := by
  haveI := (hPs P hP).prob
  obtain ⟨h1, h2⟩ := InKOn.basic hPs hg hP
  have hi := h1.integrable (by norm_num)
  have := integral_mono_ae hf ((integrable_const a).add hi) (h.ae hP)
  simp only [Pi.add_apply] at this
  rw [integral_add (integrable_const a) hi, h2] at this
  simpa using this

lemma le_Lam_of_le (hPs : ∀ P ∈ Ps, Good μU P) (hne : Ps.Nonempty) {f : Ω T → ℝ} {c : ℝ}
    (h : QS Ps (fun ω => c ≤ f ω)) : (c : EReal) ≤ Lam Ps μU f := by
  obtain ⟨P, hP⟩ := hne
  haveI := (hPs P hP).prob
  refine le_Lam fun a g hg hq => ?_
  have := integral_le_of_qs hPs hg (f := fun _ => c) (a := a)
    ((h.and hq).mono fun ω h => h.1.trans h.2) hP (integrable_const c)
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at this
  exact_mod_cast this

lemma Lam_empty (hT : 0 < T) (f : Ω T → ℝ) : Lam (∅ : Set (Measure (Ω T))) μU f = ⊥ := by
  rw [EReal.eq_bot_iff_forall_lt]
  intro y
  have : Lam (∅ : Set (Measure (Ω T))) μU f ≤ ((y - 1 : ℝ) : EReal) :=
    Lam_le (InKOn.zero hT 0 T) ⟨Set.univ, by
      rw [isPolar_iff]
      refine le_antisymm ((capE_le (f := fun _ => 1) lowerSemicontinuous_const fun ω => ?_).trans
        ?_) bot_le
      · simp
      · simp [nE], fun ω h => absurd (Set.mem_univ ω) h⟩
  exact this.trans_lt (by exact_mod_cast (by linarith : y - 1 < y))

/-- real valued version on bounded functions -/
lemma Lam_coe (hT : 0 < T) (hPs : ∀ P ∈ Ps, Good μU P) (hne : Ps.Nonempty) (f : Ω T →ᵇ ℝ) :
    Lam Ps μU f = ((Lam Ps μU f).toReal : EReal) ∧ (Lam Ps μU f).toReal ≤ ‖f‖ := by
  have h1 : Lam Ps μU f ≤ (‖f‖ : ℝ) :=
    (Lam_mono (QS.of_forall fun ω => (le_abs_self _).trans (f.norm_coe_le_norm ω))).trans
      (Lam_const_le hT _)
  have h2 : ((-‖f‖ : ℝ) : EReal) ≤ Lam Ps μU f := le_Lam_of_le hPs hne
    (QS.of_forall fun ω => (abs_le.1 (f.norm_coe_le_norm ω)).1)
  have h3 : Lam Ps μU f = ((Lam Ps μU f).toReal : EReal) := by
    refine (EReal.coe_toReal ?_ ?_).symm
    · exact ne_top_of_le_ne_top (EReal.coe_ne_top _) h1
    · exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h2
  refine ⟨h3, ?_⟩
  rw [h3] at h1
  exact_mod_cast h1

end lam

end UncertainPricing.Superrep

namespace UncertainPricing.Superrep

open MeasureTheory Filter Topology BoundedContinuousFunction
open scoped ENNReal

section extsec

variable {T : ℝ}

lemma ext_unit (f : Ω T →ᵇ ℝ) (ω : Ω T) : ext f (stoneCechUnit ω) = f ω := by
  have h := congrFun (stoneCechExtend_extends (continuous_toIcc f)) ω
  change ((stoneCechExtend (continuous_toIcc f) (stoneCechUnit ω) : Set.Icc (-‖f‖) ‖f‖) : ℝ) = _
  have h' : stoneCechExtend (continuous_toIcc f) (stoneCechUnit ω) = toIcc f ω := h
  rw [h']; rfl

lemma ext_unique (f : Ω T →ᵇ ℝ) (g : C(Ωt T, ℝ)) (h : ∀ ω, g (stoneCechUnit ω) = f ω) :
    ext f = g := by
  ext x
  have := (denseRange_stoneCechUnit (α := Ω T)).equalizer (ext f).continuous g.continuous
    (funext fun ω => by simp [ext_unit, h])
  exact congrFun this x

/-- restriction to `Ω`. -/
noncomputable def resΩ (g : C(Ωt T, ℝ)) : Ω T →ᵇ ℝ :=
  (BoundedContinuousFunction.mkOfCompact g).compContinuous ⟨stoneCechUnit, continuous_stoneCechUnit⟩

lemma resΩ_apply (g : C(Ωt T, ℝ)) (ω : Ω T) : resΩ g ω = g (stoneCechUnit ω) := rfl

lemma ext_res (g : C(Ωt T, ℝ)) : ext (resΩ g) = g := ext_unique _ _ fun _ => rfl

lemma res_ext (f : Ω T →ᵇ ℝ) : resΩ (ext f) = f := by
  ext ω; rw [resΩ_apply, ext_unit]

end extsec

section rep

variable {T : ℝ} {Ps : Set (Measure (Ω T))} {μU : StieltjesFunction ℝ}

lemma exists_dominated (hT : 0 < T) (hPs : ∀ P ∈ Ps, Good μU P) (hne : Ps.Nonempty)
    (f : Ω T →ᵇ ℝ) : ∃ L : (Ω T →ᵇ ℝ) →ₗ[ℝ] ℝ, L f = (Lam Ps μU f).toReal ∧
      ∀ g : Ω T →ᵇ ℝ, L g ≤ (Lam Ps μU g).toReal := by
  let N : (Ω T →ᵇ ℝ) → ℝ := fun g => (Lam Ps μU g).toReal
  have hN : ∀ g : Ω T →ᵇ ℝ, Lam Ps μU g = (N g : EReal) := fun g => (Lam_coe hT hPs hne g).1
  have hle : ∀ (g : Ω T →ᵇ ℝ) (x : ℝ), Lam Ps μU g ≤ x → N g ≤ x := fun g x h => by
    rw [hN] at h; exact_mod_cast h
  have hadd : ∀ g g', N (g + g') ≤ N g + N g' := fun g g' =>
    hle _ _ (Lam_add_le hT (hN g).le (hN g').le)
  have hsm : ∀ c : ℝ, 0 ≤ c → ∀ g, N (c • g) ≤ c * N g := fun c hc g =>
    hle _ _ (Lam_smul_le hT hc (hN g).le)
  have hhom : ∀ c : ℝ, 0 < c → ∀ g, N (c • g) = c * N g := by
    intro c hc g
    refine le_antisymm (hsm c hc.le g) ?_
    have := hsm c⁻¹ (inv_nonneg.2 hc.le) (c • g)
    rw [inv_smul_smul₀ hc.ne'] at this
    calc c * N g ≤ c * (c⁻¹ * N (c • g)) := by gcongr
      _ = N (c • g) := by field_simp
  have hN0 : N 0 = 0 := by
    have h1 : N 0 ≤ 0 := hle _ _ (Lam_const_le hT 0)
    have h2 := hadd 0 0
    rw [add_zero] at h2; linarith
  have hneg : ∀ c : ℝ, c * N f ≤ N (c • f) := by
    intro c
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · have h1 := hadd (c • f) ((-c) • f)
      rw [← add_smul, add_neg_cancel, zero_smul, hN0, hhom (-c) (by linarith)] at h1
      linarith
    · simp [hN0]
    · exact (hhom c hc f).ge
  have hH : ∀ c : ℝ, c • f = 0 → c • N f = 0 := by
    intro c hc
    by_cases h : c = 0
    · simp [h]
    · have hf : f = 0 := (smul_eq_zero.1 hc).resolve_left h
      rw [hf, hN0, smul_zero]
  let L0 : (Ω T →ᵇ ℝ) →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton' f (N f) hH
  obtain ⟨L, hL1, hL2⟩ := exists_extension_of_le_sublinear L0 N hhom hadd (by
    rintro ⟨x, hx⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [LinearPMap.mkSpanSingleton'_apply]
    exact hneg c)
  refine ⟨L, ?_, hL2⟩
  have hmem : f ∈ L0.domain := Submodule.mem_span_singleton_self f
  have := hL1 ⟨f, hmem⟩
  rw [this]
  have h2 := LinearPMap.mkSpanSingleton'_apply f (N f) hH (1 : ℝ) (by rw [one_smul]; exact hmem)
  simp only [one_smul] at h2
  exact h2.trans (by simp [N])

lemma exists_Q (hT : 0 < T) (hPs : ∀ P ∈ Ps, Good μU P) (hne : Ps.Nonempty)
    (f : Ω T →ᵇ ℝ) : ∃ Q ∈ Qset Ps μU, Lam Ps μU f = ((∫ x, ext f x ∂Q : ℝ) : EReal) := by
  obtain ⟨L, hLf, hL⟩ := exists_dominated hT hPs hne f
  have hle : ∀ (g : Ω T →ᵇ ℝ) (x : ℝ), Lam Ps μU g ≤ x → L g ≤ x := fun g x h => by
    rw [(Lam_coe hT hPs hne g).1] at h; exact (hL g).trans (by exact_mod_cast h)
  have hconst : ∀ c : ℝ, L (BoundedContinuousFunction.const _ c) ≤ c := fun c =>
    hle _ _ (Lam_const_le hT c)
  have hone : L (BoundedContinuousFunction.const _ 1) = 1 := by
    refine le_antisymm (hconst 1) ?_
    have h1 := hconst (-1)
    have h2 : (BoundedContinuousFunction.const (Ω T) (-1 : ℝ)) =
      -(BoundedContinuousFunction.const (Ω T) (1 : ℝ)) := by ext; simp
    rw [h2, map_neg] at h1
    linarith
  have hpos : ∀ g : Ω T →ᵇ ℝ, (∀ ω, 0 ≤ g ω) → 0 ≤ L g := by
    intro g hg
    have h1 : L (-g) ≤ 0 := hle _ _ ((Lam_mono (QS.of_forall fun ω => by
      simpa using hg ω)).trans (Lam_const_le hT 0))
    rw [map_neg] at h1
    linarith
  let L' : CompactlySupportedContinuousMap (Ωt T) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun g => L (resΩ g.toContinuousMap)
      map_add' := fun g g' => by rw [← map_add]; rfl
      map_smul' := fun c g => by rw [RingHom.id_apply, ← map_smul]; rfl }
  let Λ : CompactlySupportedContinuousMap (Ωt T) ℝ →ₚ[ℝ] ℝ :=
    PositiveLinearMap.mk₀ L' fun g hg => hpos _ fun ω => hg (stoneCechUnit ω)
  let Q := RealRMK.rieszMeasure Λ
  have hQ : ∀ g : Ω T →ᵇ ℝ, ∫ x, ext g x ∂Q = L g := by
    intro g
    have := RealRMK.integral_rieszMeasure Λ
      ⟨ext g, HasCompactSupport.of_compactSpace _⟩
    refine this.trans ?_
    change L (resΩ (ext g)) = L g
    rw [res_ext]
  have hQp : IsProbabilityMeasure Q := by
    have h1 := hQ (BoundedContinuousFunction.const _ 1)
    have h2 : ext (BoundedContinuousFunction.const (Ω T) (1:ℝ)) = ContinuousMap.const _ 1 :=
      ext_unique _ _ fun ω => rfl
    rw [hone, h2] at h1
    simp only [ContinuousMap.const_apply, integral_const, smul_eq_mul, mul_one] at h1
    refine ⟨?_⟩
    rw [Measure.real, ENNReal.toReal_eq_one_iff] at h1
    exact h1
  refine ⟨Q, ⟨hQp, fun g => ?_⟩, ?_⟩
  · rw [hQ, (Lam_coe hT hPs hne g).1]
    exact_mod_cast hL g
  · rw [hQ, hLf]; exact (Lam_coe hT hPs hne f).1

lemma rep_main (hT : 0 < T) (hPs : ∀ P ∈ Ps, Good μU P) (f : Ω T →ᵇ ℝ) :
    Lam Ps μU f = ⨆ Q ∈ Qset Ps μU, ((∫ x, ext f x ∂Q : ℝ) : EReal) := by
  refine le_antisymm ?_ (iSup₂_le fun Q hQ => hQ.2 f)
  rcases Ps.eq_empty_or_nonempty with rfl | hne
  · rw [Lam_empty hT]; exact bot_le
  · obtain ⟨Q, hQ, h⟩ := exists_Q hT hPs hne f
    rw [h]
    exact le_iSup₂ (f := fun Q (_ : Q ∈ Qset Ps μU) => ((∫ x, ext f x ∂Q : ℝ) : EReal)) Q hQ

end rep

end UncertainPricing.Superrep

open UncertainPricing.Superrep
open MeasureTheory Filter Topology BoundedContinuousFunction

theorem solution (T : ℝ) (hT : 0 < T) (μU : StieltjesFunction ℝ) (hμU : IsDistFn T μU)
    (Ps : Set (Measure (Ω T))) (hPs : ∀ P ∈ Ps, IsMartingaleMeasure P ∧ HypU μU P)
    (hHol : IsHolder T μU) (f : Ω T →ᵇ ℝ) :
    Lam Ps μU f = ⨆ Q ∈ Qset Ps μU, ((∫ x, ext f x ∂Q : ℝ) : EReal) :=
  rep_main hT (fun P hP => good_of hμU.2.1 hT.le (hPs P hP)) f
