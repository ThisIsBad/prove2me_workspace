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

section grid

variable {T : ℝ} {s t : TT T}

/-- the regular grid of `[s,t]` -/
noncomputable def gr (h : s ≤ t) (N j : ℕ) : TT T :=
  ⟨(s : ℝ) + min ((j : ℝ) / N) 1 * ((t : ℝ) - s), by
    have h1 : (s : ℝ) ≤ t := h
    have h2 : 0 ≤ min ((j : ℝ) / N) 1 := le_min (by positivity) zero_le_one
    have h3 : min ((j : ℝ) / N) 1 ≤ 1 := min_le_right _ _
    have h4 := s.2.1
    have h5 := t.2.2
    constructor
    · have := mul_nonneg h2 (sub_nonneg.2 h1); linarith
    · have := mul_le_mul_of_nonneg_right h3 (sub_nonneg.2 h1); linarith⟩

lemma gr_coe (h : s ≤ t) (N j : ℕ) :
    (gr h N j : ℝ) = (s : ℝ) + min ((j : ℝ) / N) 1 * ((t : ℝ) - s) := rfl

lemma gr_mono (h : s ≤ t) (N : ℕ) : Monotone (gr h N) := by
  intro i j hij
  have h1 : (s : ℝ) ≤ t := h
  refine Subtype.coe_le_coe.1 ?_
  rw [gr_coe, gr_coe]
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  have h2 := sub_nonneg.2 h1
  gcongr

lemma gr_zero (h : s ≤ t) (N : ℕ) : gr h N 0 = s := by
  apply Subtype.ext; rw [gr_coe]; simp

lemma gr_last (h : s ≤ t) {N j : ℕ} (hN : 0 < N) (hj : N ≤ j) : gr h N j = t := by
  apply Subtype.ext; rw [gr_coe]
  have : (1 : ℝ) ≤ (j : ℝ) / N := by
    rw [le_div_iff₀ (by exact_mod_cast hN), one_mul]; exact_mod_cast hj
  rw [min_eq_right this]; ring

lemma gr_ge (h : s ≤ t) (N j : ℕ) : s ≤ gr h N j := by
  have := gr_mono h N (Nat.zero_le j); rwa [gr_zero] at this

lemma gr_le (h : s ≤ t) (N j : ℕ) : gr h N j ≤ t := by
  have h1 : (s : ℝ) ≤ t := h
  refine Subtype.coe_le_coe.1 ?_
  rw [gr_coe]
  have := mul_le_mul_of_nonneg_right (min_le_right ((j : ℝ) / N) 1) (sub_nonneg.2 h1)
  linarith

lemma gr_step (h : s ≤ t) (N j : ℕ) : dist (gr h N j) (gr h N (j + 1)) ≤ ((t : ℝ) - s) / N := by
  have h1 : (s : ℝ) ≤ t := h
  have h0 : (gr h N j : ℝ) ≤ gr h N (j + 1) := gr_mono h N (Nat.le_succ j)
  rw [Subtype.dist_eq, dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h0), gr_coe, gr_coe]
  have h2 : min (((j + 1 : ℕ) : ℝ) / N) 1 ≤ min ((j : ℝ) / N) 1 + 1 / N := by
    rcases le_total ((j : ℝ) / N) 1 with h3 | h3
    · rw [min_eq_left h3]; refine (min_le_left _ _).trans (le_of_eq ?_); push_cast; ring
    · rw [min_eq_right h3]
      exact (min_le_right _ _).trans (by have : (0:ℝ) ≤ 1 / N := by positivity
                                         linarith)
  have h4 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 h1)
  have h5 : ((t : ℝ) - s) / N = 1 / N * ((t : ℝ) - s) := by ring
  rw [h5]; linarith

lemma eventually_mod (h : s ≤ t) {f : TT T → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ x y : TT T, dist x y ≤ ((t : ℝ) - s) / N → |f x - f y| < ε := by
  have h1 := CompactSpace.uniformContinuous_of_continuous hf
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.1 h1 ε hε
  have h2 : Tendsto (fun N : ℕ => ((t : ℝ) - s) / N) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  filter_upwards [h2.eventually_lt_const hδ] with N hN x y hxy
  have := hd (lt_of_le_of_lt hxy hN)
  rwa [Real.dist_eq] at this

end grid

section moments

variable {T : ℝ} {μU : StieltjesFunction ℝ} {P : Measure (Ω T)}

lemma Good.incr_sq (hP : Good μU P) {a b c : TT T} (hab : a ≤ b) (hbc : b ≤ c) {S : Set (Ω T)}
    (hS : MeasurableSet[canonFilt T b] S) :
    ∫⁻ ω in S, ENNReal.ofReal ((B b ω - B a ω) ^ 2) ∂P ≤
      ∫⁻ ω in S, ENNReal.ofReal ((B c ω - B a ω) ^ 2) ∂P := by
  haveI := hP.prob
  have hS' : MeasurableSet S := (canonFilt T).le b S hS
  have m1 : MemLp (fun ω => B b ω - B a ω) 2 P := (hP.memLp b).sub (hP.memLp a)
  have m2 : MemLp (fun ω => B c ω - B b ω) 2 P := (hP.memLp c).sub (hP.memLp b)
  have m3 : MemLp (fun ω => B c ω - B a ω) 2 P := (hP.memLp c).sub (hP.memLp a)
  have e0 : ∀ ω, S.indicator (fun ω => B b ω - B a ω) ω * (B c ω - B b ω) =
      S.indicator (fun ω => (B b ω - B a ω) * (B c ω - B b ω)) ω := by
    intro ω; by_cases h : ω ∈ S <;> simp [h]
  have i0 : Integrable (fun ω => (B b ω - B a ω) * (B c ω - B b ω)) P := m1.integrable_mul m2
  have h1 : ∫ ω in S, (B b ω - B a ω) * (B c ω - B b ω) ∂P = 0 := by
    rw [← integral_indicator hS']
    simp_rw [← e0]
    refine hP.mart b c hbc _ (((meas_B le_rfl).sub (meas_B hab)).indicator hS) ?_
    simp_rw [e0]
    exact i0.indicator hS'
  rw [← ofReal_integral_eq_lintegral_ofReal m1.integrable_sq.integrableOn
    (Eventually.of_forall fun ω => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal m3.integrable_sq.integrableOn
    (Eventually.of_forall fun ω => sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : ∫ ω in S, (B c ω - B a ω) ^ 2 ∂P = ∫ ω in S, (B b ω - B a ω) ^ 2 ∂P +
      (2 * ∫ ω in S, (B b ω - B a ω) * (B c ω - B b ω) ∂P) +
      ∫ ω in S, (B c ω - B b ω) ^ 2 ∂P := by
    have i12 : Integrable (fun ω => (B b ω - B a ω) ^ 2 +
        2 * ((B b ω - B a ω) * (B c ω - B b ω))) (P.restrict S) :=
      m1.integrable_sq.integrableOn.add (i0.integrableOn.const_mul 2)
    rw [← integral_const_mul, ← integral_add m1.integrable_sq.integrableOn
      (i0.integrableOn.const_mul 2), ← integral_add i12 m2.integrable_sq.integrableOn]
    congr 1; funext ω; ring
  rw [h2, h1]
  have : 0 ≤ ∫ ω in S, (B c ω - B b ω) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  linarith

/-- first passage sets -/
def fp (X : ℕ → Ω T → ℝ) (c : ℝ) (j : ℕ) : Set (Ω T) :=
  {ω | (∀ l < j, |X l ω| < c) ∧ c ≤ |X j ω|}

lemma fp_disj (X : ℕ → Ω T → ℝ) (c : ℝ) : Pairwise fun i j => Disjoint (fp X c i) (fp X c j) := by
  have key : ∀ i j, i < j → Disjoint (fp X c i) (fp X c j) := by
    intro i j hij
    refine Set.disjoint_left.2 fun ω h1 h2 => ?_
    exact absurd (h2.1 i hij) (not_lt.2 h1.2)
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · exact (key j i h).symm

lemma exists_fp (X : ℕ → Ω T → ℝ) (c : ℝ) {N : ℕ} {ω : Ω T} (h : ∃ j ≤ N, c ≤ |X j ω|) :
    ∃ j ≤ N, ω ∈ fp X c j := by
  classical
  have h' : ∃ j, c ≤ |X j ω| := ⟨h.choose, h.choose_spec.2⟩
  refine ⟨Nat.find h', (Nat.find_min' h' h.choose_spec.2).trans h.choose_spec.1,
    fun l hl => ?_, Nat.find_spec h'⟩
  exact not_le.1 (Nat.find_min h' hl)

lemma fp_meas {s t : TT T} (h : s ≤ t) (N : ℕ) (c : ℝ) (j : ℕ) :
    MeasurableSet[canonFilt T (gr h N j)] (fp (fun j ω => B (gr h N j) ω - B s ω) c j) := by
  have h1 : ∀ l ≤ j, Measurable[canonFilt T (gr h N j)]
      (fun ω : Ω T => |B (gr h N l) ω - B s ω|) := fun l hl =>
    continuous_abs.measurable.comp ((meas_B (gr_mono h N hl)).sub (meas_B (gr_ge h N j)))
  have e : fp (fun j ω => B (gr h N j) ω - B s ω) c j =
      (⋂ l ∈ Finset.range j, {ω | |B (gr h N l) ω - B s ω| < c}) ∩
        {ω | c ≤ |B (gr h N j) ω - B s ω|} := by
    ext ω; simp [fp]
  rw [e]
  refine MeasurableSet.inter ?_ ?_
  · refine Finset.measurableSet_biInter _ fun l hl => ?_
    exact h1 l (Finset.mem_range.1 hl).le measurableSet_Iio
  · exact h1 j le_rfl measurableSet_Ici

/-- one step of the John–Nirenberg iteration -/
lemma Good.jn_step (hP : Good μU P) {s t : TT T} (h : s ≤ t) {N : ℕ} (hN : 0 < N) {a : ℝ}
    (ha : 0 < a) (haD : 16 * (μU t - μU s) = a ^ 2) (k : ℕ) :
    P {ω | ∃ j ≤ N, (k + 1 : ℕ) * a ≤ |B (gr h N j) ω - B s ω|} ≤
      P {ω | ∃ l < N, a / 2 ≤ |B (gr h N (l+1)) ω - B (gr h N l) ω|} +
      ENNReal.ofReal (1 / 4) * P {ω | ∃ j ≤ N, k * a ≤ |B (gr h N j) ω - B s ω|} := by
  haveI := hP.prob
  let X : ℕ → Ω T → ℝ := fun j ω => B (gr h N j) ω - B s ω
  have hXm : ∀ i j, i ≤ j → Measurable[canonFilt T (gr h N j)] (X i) := fun i j hij =>
    (meas_B (gr_mono h N hij)).sub (meas_B (gr_ge h N j))
  let Q : ℕ → ℕ → Set (Ω T) := fun i j =>
    if i ≤ j then fp X (k * a) i ∩ fp X ((k + 1 : ℕ) * a) j ∩ {ω | a / 2 ≤ |X j ω - X i ω|} else ∅
  have hQm : ∀ i j, MeasurableSet[canonFilt T (gr h N j)] (Q i j) := by
    intro i j
    by_cases hij : i ≤ j
    · simp only [Q, if_pos hij]
      refine MeasurableSet.inter (MeasurableSet.inter ?_ (fp_meas h N _ j)) ?_
      · exact canon_mono (gr_mono h N hij) _ (fp_meas h N _ i)
      · have hmm : Measurable[canonFilt T (gr h N j)] (fun ω => |X j ω - X i ω|) :=
          continuous_abs.measurable.comp ((hXm j j le_rfl).sub (hXm i j hij))
        exact hmm measurableSet_Ici
    · simp only [Q, if_neg hij]; exact @MeasurableSet.empty _ (canonFilt T (gr h N j))
  have hQm' : ∀ i j, MeasurableSet (Q i j) := fun i j => (canonFilt T).le _ _ (hQm i j)
  have hEm : ∀ i, MeasurableSet (fp X (k * a) i) := fun i => (canonFilt T).le _ _ (fp_meas h N _ i)
  have hQE : ∀ i j, Q i j ⊆ fp X (k * a) i := by
    intro i j ω hω
    by_cases hij : i ≤ j
    · simp only [Q, if_pos hij] at hω; exact hω.1.1
    · simp only [Q, if_neg hij] at hω; exact hω.elim
  have hQF : ∀ i j, Q i j ⊆ fp X ((k + 1 : ℕ) * a) j := by
    intro i j ω hω
    by_cases hij : i ≤ j
    · simp only [Q, if_pos hij] at hω; exact hω.1.2
    · simp only [Q, if_neg hij] at hω; exact hω.elim
  -- covering
  have hcov : {ω | ∃ j ≤ N, (k + 1 : ℕ) * a ≤ |X j ω|} ⊆
      {ω | ∃ l < N, a / 2 ≤ |B (gr h N (l+1)) ω - B (gr h N l) ω|} ∪
        ⋃ i ∈ Finset.range (N + 1), ⋃ j ∈ Finset.range (N + 1), Q i j := by
    intro ω hω
    by_cases hJ : ∃ l < N, a / 2 ≤ |B (gr h N (l+1)) ω - B (gr h N l) ω|
    · exact Or.inl hJ
    right
    push Not at hJ
    obtain ⟨j, hj, hjf⟩ := exists_fp X _ hω
    have hka : (k : ℝ) * a ≤ (k + 1 : ℕ) * a := by push_cast; linarith
    obtain ⟨i, hi, hif⟩ := exists_fp X (k * a) (N := j) ⟨j, le_rfl, hka.trans hjf.2⟩
    have hXi : |X i ω| < k * a + a / 2 := by
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0
        have : X 0 ω = 0 := by simp [X, gr_zero]
        rw [this, abs_zero]; positivity
      · obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
        have h1 := hif.1 l (Nat.lt_succ_self l)
        have h2 := hJ l (by omega)
        have h3 : X (l + 1) ω = X l ω + (B (gr h N (l+1)) ω - B (gr h N l) ω) := by
          simp only [X]; ring
        rw [h3]
        exact (abs_add_le _ _).trans_lt (add_lt_add h1 h2)
    have hfin : a / 2 ≤ |X j ω - X i ω| := by
      have h1 := abs_sub_abs_le_abs_sub (X j ω) (X i ω)
      have h2 := hjf.2
      push_cast at h2
      linarith
    simp only [Set.mem_iUnion, Finset.mem_range]
    refine ⟨i, by omega, j, by omega, ?_⟩
    simp only [Q, if_pos hi]
    exact ⟨⟨hif, hjf⟩, hfin⟩
  -- estimate for each i
  have hi : ∀ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), P (Q i j) ≤
      ENNReal.ofReal (1/4) * P (fp X (k * a) i) := by
    intro i hiN
    have h1 : ∀ j ∈ Finset.range (N + 1), ENNReal.ofReal (a ^ 2 / 4) * P (Q i j) ≤
        ∫⁻ ω in Q i j, ENNReal.ofReal ((B t ω - B (gr h N i) ω) ^ 2) ∂P := by
      intro j hj
      by_cases hij : i ≤ j
      · refine le_trans ?_ (hP.incr_sq (gr_mono h N hij) (gr_le h N j) (hQm i j))
        rw [← setLIntegral_const]
        refine setLIntegral_mono' (hQm' i j) fun ω hω => ENNReal.ofReal_le_ofReal ?_
        simp only [Q, if_pos hij] at hω
        have h2 : a / 2 ≤ |X j ω - X i ω| := hω.2
        have h3 : B (gr h N j) ω - B (gr h N i) ω = X j ω - X i ω := by simp only [X]; ring
        rw [h3, ← sq_abs (X j ω - X i ω)]
        calc a ^ 2 / 4 = (a / 2) ^ 2 := by ring
          _ ≤ _ := by gcongr
      · simp [Q, if_neg hij]
    have h2 : ENNReal.ofReal (a ^ 2 / 4) * ∑ j ∈ Finset.range (N + 1), P (Q i j) ≤
        ENNReal.ofReal (a ^ 2 / 4) * (ENNReal.ofReal (1/4) * P (fp X (k * a) i)) := by
      rw [Finset.mul_sum]
      calc _ ≤ ∑ j ∈ Finset.range (N + 1),
            ∫⁻ ω in Q i j, ENNReal.ofReal ((B t ω - B (gr h N i) ω) ^ 2) ∂P := Finset.sum_le_sum h1
        _ = ∫⁻ ω in ⋃ j ∈ Finset.range (N + 1), Q i j,
              ENNReal.ofReal ((B t ω - B (gr h N i) ω) ^ 2) ∂P := by
            rw [lintegral_biUnion_finset ?_ fun j _ => hQm' i j]
            intro j _ j' _ hjj'
            exact (fp_disj X _ hjj').mono (hQF i j) (hQF i j')
        _ ≤ ∫⁻ ω in fp X (k * a) i, ENNReal.ofReal ((B t ω - B (gr h N i) ω) ^ 2) ∂P :=
            lintegral_mono_set (Set.iUnion₂_subset fun j _ => hQE i j)
        _ ≤ ENNReal.ofReal (μU t - μU (gr h N i)) * P (fp X (k * a) i) := by
            have := hP.var _ _ (gr_le h N i) ((fp X (k * a) i).indicator fun _ => 1)
              (measurable_const.indicator (fp_meas h N _ i))
            rw [lintegral_indicator_const (hEm i), one_mul] at this
            refine le_trans (le_of_eq ?_) this
            rw [← lintegral_indicator (hEm i)]
            refine lintegral_congr fun ω => ?_
            by_cases hω : ω ∈ fp X (k * a) i <;> simp [hω]
        _ ≤ _ := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            gcongr
            have := dist_le μU (gr_ge h N i)
            nlinarith
    exact (ENNReal.mul_le_mul_iff_right (by simp; positivity) ENNReal.ofReal_ne_top).1 h2
  calc _ ≤ P {ω | ∃ l < N, a / 2 ≤ |B (gr h N (l+1)) ω - B (gr h N l) ω|} +
        P (⋃ i ∈ Finset.range (N + 1), ⋃ j ∈ Finset.range (N + 1), Q i j) :=
        (measure_mono hcov).trans (measure_union_le _ _)
    _ ≤ _ := by
      gcongr
      calc _ ≤ ∑ i ∈ Finset.range (N + 1), P (⋃ j ∈ Finset.range (N + 1), Q i j) :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), P (Q i j) :=
            Finset.sum_le_sum fun i _ => measure_biUnion_finset_le _ _
        _ ≤ ∑ i ∈ Finset.range (N + 1), ENNReal.ofReal (1/4) * P (fp X (k * a) i) :=
            Finset.sum_le_sum hi
        _ = ENNReal.ofReal (1/4) * P (⋃ i ∈ Finset.range (N + 1), fp X (k * a) i) := by
            rw [← Finset.mul_sum, measure_biUnion_finset
              (fun i _ j _ hij => fp_disj X _ hij) fun i _ => hEm i]
        _ ≤ _ := by
            gcongr
            refine Set.iUnion₂_subset fun i hi' ω hω => ⟨i, ?_, hω.2⟩
            have := Finset.mem_range.1 hi'; omega

lemma jump_tendsto (hP : Good μU P) {s t : TT T} (h : s ≤ t) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ => P {ω | ∃ l < N, ε ≤ |B (gr h N (l+1)) ω - B (gr h N l) ω|}) atTop
      (𝓝 0) := by
  haveI := hP.prob
  have hm : ∀ N : ℕ, MeasurableSet
      {ω : Ω T | ∃ l < N, ε ≤ |B (gr h N (l+1)) ω - B (gr h N l) ω|} := by
    intro N
    have : {ω : Ω T | ∃ l < N, ε ≤ |B (gr h N (l+1)) ω - B (gr h N l) ω|} =
        ⋃ l ∈ Finset.range N, {ω | ε ≤ |B (gr h N (l+1)) ω - B (gr h N l) ω|} := by
      ext ω; simp
    rw [this]
    refine Finset.measurableSet_biUnion _ fun l _ => measurableSet_le measurable_const ?_
    exact (((continuous_B _).sub (continuous_B _)).abs).measurable
  have h1 := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P) atTop
    (A := ∅) (As := fun N : ℕ => {ω : Ω T | ∃ l < N, ε ≤ |B (gr h N (l+1)) ω - B (gr h N l) ω|})
    MeasurableSet.empty hm (Eventually.of_forall fun ω => ?_)
  · simpa using h1
  · filter_upwards [eventually_mod h ω.1.continuous hε] with N hN
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and, not_le]
    intro l _
    have := hN (gr h N l) (gr h N (l+1)) (gr_step h N l)
    rw [abs_sub_comm] at this
    exact this

lemma Good.tail (hP : Good μU P) {s t : TT T} (h : s ≤ t) {a : ℝ}
    (ha : 0 < a) (haD : 16 * (μU t - μU s) = a ^ 2) (k : ℕ) :
    P {ω | k * a ≤ |B t ω - B s ω|} ≤ ENNReal.ofReal (1/4) ^ k := by
  haveI := hP.prob
  let J : ℕ → ℝ≥0∞ := fun N => P {ω | ∃ l < N, a / 2 ≤ |B (gr h N (l+1)) ω - B (gr h N l) ω|}
  have h1 : ∀ N : ℕ, 0 < N → ∀ k : ℕ, P {ω | ∃ j ≤ N, k * a ≤ |B (gr h N j) ω - B s ω|} ≤
      ENNReal.ofReal (1/4) ^ k + 2 * J N := by
    intro N hN k
    induction k with
    | zero => exact prob_le_one.trans (by simp)
    | succ k ih =>
      refine (hP.jn_step h hN ha haD k).trans ?_
      calc J N + ENNReal.ofReal (1/4) * _ ≤ J N + ENNReal.ofReal (1/4) *
            (ENNReal.ofReal (1/4) ^ k + 2 * J N) := by gcongr
        _ = ENNReal.ofReal (1/4) ^ (k+1) + (1 + ENNReal.ofReal (1/4) * 2) * J N := by ring
        _ ≤ _ := by
          gcongr
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (by norm_num)
  have h2 : ∀ᶠ N : ℕ in atTop, P {ω | k * a ≤ |B t ω - B s ω|} ≤
      ENNReal.ofReal (1/4) ^ k + 2 * J N := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    refine (measure_mono fun ω hω => ?_).trans (h1 N hN k)
    exact ⟨N, le_rfl, by rw [gr_last h hN le_rfl]; exact hω⟩
  have h3 : Tendsto (fun N => ENNReal.ofReal (1/4) ^ k + 2 * J N) atTop
      (𝓝 (ENNReal.ofReal (1/4) ^ k + 2 * 0)) :=
    tendsto_const_nhds.add (ENNReal.Tendsto.const_mul (jump_tendsto hP h (half_pos ha))
      (Or.inr (by simp)))
  rw [mul_zero, add_zero] at h3
  exact ge_of_tendsto h3 h2

/-- constant of the `2p`-th moment. -/
noncomputable def Cm (p : ℕ) : ℝ := 16 ^ p * ∑' k : ℕ, ((k : ℝ) + 1) ^ (2 * p) * (1/4) ^ k + 1

lemma Cm_summable (p : ℕ) : Summable fun k : ℕ => ((k : ℝ) + 1) ^ (2 * p) * (1/4 : ℝ) ^ k := by
  have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) (2 * p) (r := 1/4)
    (by norm_num)
  have h2 := (summable_nat_add_iff 1).2 h
  refine (h2.mul_left 4).congr fun k => ?_
  push_cast; rw [pow_succ]; ring

lemma Cm_pos (p : ℕ) : 0 < Cm p := by
  unfold Cm
  have : 0 ≤ ∑' k : ℕ, ((k : ℝ) + 1) ^ (2 * p) * (1/4 : ℝ) ^ k := tsum_nonneg fun k => by positivity
  positivity

lemma Good.moment (hP : Good μU P) {s t : TT T} (h : s ≤ t) (p : ℕ) :
    ∫⁻ ω, ENNReal.ofReal ((B t ω - B s ω) ^ (2 * p)) ∂P ≤
      ENNReal.ofReal (Cm p * (μU t - μU s) ^ p) := by
  haveI := hP.prob
  have hD : 0 ≤ μU t - μU s := sub_nonneg.2 (dist_le μU h)
  have hS : 0 ≤ ∑' k : ℕ, ((k : ℝ) + 1) ^ (2 * p) * (1/4 : ℝ) ^ k := tsum_nonneg fun k => by positivity
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp only [mul_zero, pow_zero, mul_one, ENNReal.ofReal_one, lintegral_const, measure_univ,
      ENNReal.one_le_ofReal]
    unfold Cm; simp only [mul_zero, pow_zero, one_mul] at *; linarith
  rcases hD.eq_or_lt with h0 | h0
  · have h1 := hP.var s t h (fun _ => 1) measurable_const
    rw [← h0] at h1 ⊢
    simp only [one_mul, ENNReal.ofReal_zero, zero_mul, nonpos_iff_eq_zero] at h1
    have hdm : Measurable fun ω : Ω T => B t ω - B s ω := (measurable_B t).sub (measurable_B s)
    have hm2 : ∀ q : ℕ, Measurable fun ω : Ω T => ENNReal.ofReal ((B t ω - B s ω) ^ q) :=
      fun q => (hdm.pow_const q).ennreal_ofReal
    rw [lintegral_eq_zero_iff (hm2 2)] at h1
    refine le_trans (le_of_eq ?_) zero_le
    rw [lintegral_eq_zero_iff (hm2 (2 * p))]
    filter_upwards [h1] with ω hω
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hω ⊢
    have : B t ω - B s ω = 0 := by nlinarith [sq_nonneg (B t ω - B s ω)]
    rw [this, zero_pow (by omega)]
  · let a : ℝ := 4 * √(μU t - μU s)
    have ha : 0 < a := by positivity
    have haD : 16 * (μU t - μU s) = a ^ 2 := by
      simp only [a]; rw [mul_pow, Real.sq_sqrt hD]; ring
    have hm : ∀ k : ℕ, MeasurableSet {ω : Ω T | k * a ≤ |B t ω - B s ω|} := fun k =>
      measurableSet_le measurable_const (((continuous_B _).sub (continuous_B _)).abs).measurable
    have h1 : ∀ ω : Ω T, ENNReal.ofReal ((B t ω - B s ω) ^ (2 * p)) ≤
        ∑' k : ℕ, {ω : Ω T | k * a ≤ |B t ω - B s ω|}.indicator
          (fun _ => ENNReal.ofReal ((((k : ℝ) + 1) * a) ^ (2 * p))) ω := by
      intro ω
      let k := ⌊|B t ω - B s ω| / a⌋₊
      have hk1 : k * a ≤ |B t ω - B s ω| := by
        rw [← le_div_iff₀ ha]; exact Nat.floor_le (by positivity)
      have hk2 : |B t ω - B s ω| ≤ ((k : ℝ) + 1) * a := by
        rw [← div_le_iff₀ ha]; exact (Nat.lt_floor_add_one _).le
      refine le_trans ?_ (ENNReal.le_tsum k)
      rw [Set.indicator_of_mem (by exact hk1)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [pow_mul, pow_mul, ← sq_abs]
      gcongr
    calc _ ≤ ∫⁻ ω, ∑' k : ℕ, {ω : Ω T | k * a ≤ |B t ω - B s ω|}.indicator
          (fun _ => ENNReal.ofReal ((((k : ℝ) + 1) * a) ^ (2 * p))) ω ∂P := lintegral_mono h1
      _ = ∑' k : ℕ, ENNReal.ofReal ((((k : ℝ) + 1) * a) ^ (2 * p)) *
            P {ω : Ω T | k * a ≤ |B t ω - B s ω|} := by
          rw [lintegral_tsum fun k => (measurable_const.indicator (hm k)).aemeasurable]
          refine tsum_congr fun k => ?_
          rw [lintegral_indicator_const (hm k)]
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (a ^ (2 * p) * (((k : ℝ) + 1) ^ (2 * p) * (1/4 : ℝ) ^ k)) := by
          refine ENNReal.tsum_le_tsum fun k => ?_
          calc _ ≤ ENNReal.ofReal ((((k : ℝ) + 1) * a) ^ (2 * p)) * ENNReal.ofReal (1/4) ^ k := by
                gcongr; exact hP.tail h ha haD k
            _ = _ := by
                rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
                congr 1; rw [mul_pow]; ring
      _ = ENNReal.ofReal (a ^ (2 * p) * ∑' k : ℕ, (((k : ℝ) + 1) ^ (2 * p) * (1/4 : ℝ) ^ k)) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
            ((Cm_summable p).mul_left _), tsum_mul_left]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [pow_mul, ← haD, mul_pow]
          unfold Cm
          have : 0 ≤ (μU t - μU s) ^ p := by positivity
          nlinarith

end moments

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

theorem solR5 (T : ℝ) (hT : 0 < T) (μU : StieltjesFunction ℝ) (hμU : IsDistFn T μU)
    (Ps : Set (Measure (Ω T))) (hPs : ∀ P ∈ Ps, IsMartingaleMeasure P ∧ HypU μU P)
    (hHol : IsHolder T μU) (f : Ω T →ᵇ ℝ) :
    Lam Ps μU f = ⨆ Q ∈ Qset Ps μU, ((∫ x, ext f x ∂Q : ℝ) : EReal) :=
  rep_main hT (fun P hP => good_of hμU.2.1 hT.le (hPs P hP)) f

namespace UncertainPricing.Superrep

open MeasureTheory Filter Topology BoundedContinuousFunction
open scoped ENNReal

section UBsec

variable {T : ℝ} {Ps : Set (Measure (Ω T))} {μU : StieltjesFunction ℝ} {ι κ : Type*}

/-- families whose moments of all orders are bounded uniformly -/
def UB (Ps : Set (Measure (Ω T))) (f : ι → Ω T → ℝ) : Prop :=
  (∀ i, ∀ P ∈ Ps, AEMeasurable (f i) P) ∧ ∀ p : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ i, ∀ P ∈ Ps,
    ∫⁻ ω, ENNReal.ofReal (f i ω ^ (2 * p)) ∂P ≤ ENNReal.ofReal K

lemma UB.comp {f : ι → Ω T → ℝ} (hf : UB Ps f) (e : κ → ι) : UB Ps (fun k => f (e k)) :=
  ⟨fun k => hf.1 (e k), fun p => by
    obtain ⟨K, h0, hK⟩ := hf.2 p; exact ⟨K, h0, fun k => hK (e k)⟩⟩

lemma UB.mono_ae {f g : ι → Ω T → ℝ} (hg : UB Ps g) (hm : ∀ i, ∀ P ∈ Ps, AEMeasurable (f i) P)
    (h : ∀ i, ∀ P ∈ Ps, ∀ᵐ ω ∂P, |f i ω| ≤ |g i ω|) : UB Ps f :=
  ⟨hm, fun p => by
    obtain ⟨K, h0, hK⟩ := hg.2 p
    refine ⟨K, h0, fun i P hP => (lintegral_mono_ae ((h i P hP).mono fun ω hω => ?_)).trans
      (hK i P hP)⟩
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← (even_two_mul p).pow_abs (f i ω), ← (even_two_mul p).pow_abs (g i ω)]
    gcongr⟩

lemma UB.mono {f g : ι → Ω T → ℝ} (hg : UB Ps g) (hm : ∀ i, ∀ P ∈ Ps, AEMeasurable (f i) P)
    (h : ∀ i ω, |f i ω| ≤ |g i ω|) : UB Ps f :=
  hg.mono_ae hm fun i _ _ => Eventually.of_forall (h i)

lemma UB.const (hPs : ∀ P ∈ Ps, Good μU P) {c : ι → ℝ} {C : ℝ} (hc : ∀ i, |c i| ≤ C) :
    UB Ps (fun i (_ : Ω T) => c i) := by
  refine ⟨fun i P _ => aemeasurable_const, fun p => ⟨|C| ^ (2 * p), by positivity,
    fun i P hP => ?_⟩⟩
  haveI := (hPs P hP).prob
  simp only [lintegral_const, measure_univ, mul_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← (even_two_mul p).pow_abs (c i)]
  try rw [← (even_two_mul p).pow_abs C]
  exact pow_le_pow_left₀ (abs_nonneg _) ((hc i).trans (le_abs_self C)) _

lemma UB.add {f g : ι → Ω T → ℝ} (hf : UB Ps f) (hg : UB Ps g) :
    UB Ps (fun i ω => f i ω + g i ω) := by
  refine ⟨fun i P hP => (hf.1 i P hP).add (hg.1 i P hP), fun p => ?_⟩
  obtain ⟨K, h0, hK⟩ := hf.2 p
  obtain ⟨K', h0', hK'⟩ := hg.2 p
  refine ⟨2 ^ (2 * p) * (K + K'), by positivity, fun i P hP => ?_⟩
  have key : ∀ ω, ENNReal.ofReal ((f i ω + g i ω) ^ (2 * p)) ≤ ENNReal.ofReal (2 ^ (2 * p)) *
      (ENNReal.ofReal (f i ω ^ (2 * p)) + ENNReal.ofReal (g i ω ^ (2 * p))) := by
    intro ω
    have e1 := (even_two_mul p).pow_nonneg (f i ω)
    have e2 := (even_two_mul p).pow_nonneg (g i ω)
    rw [← ENNReal.ofReal_add e1 e2, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← (even_two_mul p).pow_abs (f i ω + g i ω)]
    calc |f i ω + g i ω| ^ (2 * p) ≤ (|f i ω| + |g i ω|) ^ (2 * p) := by
          gcongr; exact abs_add_le _ _
      _ ≤ 2 ^ (2 * p - 1) * (|f i ω| ^ (2 * p) + |g i ω| ^ (2 * p)) :=
          add_pow_le (abs_nonneg _) (abs_nonneg _) _
      _ ≤ _ := by
          rw [(even_two_mul p).pow_abs, (even_two_mul p).pow_abs]
          gcongr
          · norm_num
          · omega
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (2 ^ (2 * p)) *
      (ENNReal.ofReal (f i ω ^ (2 * p)) + ENNReal.ofReal (g i ω ^ (2 * p))) ∂P := lintegral_mono key
    _ = ENNReal.ofReal (2 ^ (2 * p)) * (∫⁻ ω, ENNReal.ofReal (f i ω ^ (2 * p)) ∂P +
        ∫⁻ ω, ENNReal.ofReal (g i ω ^ (2 * p)) ∂P) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left' ((hf.1 i P hP).pow_const _).ennreal_ofReal]
    _ ≤ ENNReal.ofReal (2 ^ (2 * p)) * (ENNReal.ofReal K + ENNReal.ofReal K') := by
        gcongr
        · exact hK i P hP
        · exact hK' i P hP
    _ = _ := by rw [← ENNReal.ofReal_add h0 h0', ← ENNReal.ofReal_mul (by positivity)]

lemma UB.mul {f g : ι → Ω T → ℝ} (hf : UB Ps f) (hg : UB Ps g) :
    UB Ps (fun i ω => f i ω * g i ω) := by
  refine ⟨fun i P hP => (hf.1 i P hP).mul (hg.1 i P hP), fun p => ?_⟩
  obtain ⟨K, h0, hK⟩ := hf.2 (2 * p)
  obtain ⟨K', h0', hK'⟩ := hg.2 (2 * p)
  refine ⟨K + K', by positivity, fun i P hP => ?_⟩
  calc _ ≤ ∫⁻ ω, (ENNReal.ofReal (f i ω ^ (2 * (2 * p))) +
        ENNReal.ofReal (g i ω ^ (2 * (2 * p)))) ∂P := lintegral_mono fun ω => by
        have e1 := (even_two_mul (2 * p)).pow_nonneg (f i ω)
        have e2 := (even_two_mul (2 * p)).pow_nonneg (g i ω)
        dsimp only
        rw [← ENNReal.ofReal_add e1 e2]
        refine ENNReal.ofReal_le_ofReal ?_
        have e3 : f i ω ^ (2 * (2 * p)) = (f i ω ^ (2 * p)) ^ 2 := by rw [← pow_mul]; congr 1; ring
        have e4 : g i ω ^ (2 * (2 * p)) = (g i ω ^ (2 * p)) ^ 2 := by rw [← pow_mul]; congr 1; ring
        rw [mul_pow, e3, e4]
        nlinarith [sq_nonneg (f i ω ^ (2 * p) - g i ω ^ (2 * p)), sq_nonneg (f i ω ^ (2 * p)),
          sq_nonneg (g i ω ^ (2 * p))]
    _ = _ := lintegral_add_left' ((hf.1 i P hP).pow_const _).ennreal_ofReal _
    _ ≤ ENNReal.ofReal K + ENNReal.ofReal K' := add_le_add (hK i P hP) (hK' i P hP)
    _ = _ := (ENNReal.ofReal_add h0 h0').symm

lemma UB.cmul (hPs : ∀ P ∈ Ps, Good μU P) {f : ι → Ω T → ℝ} (hf : UB Ps f) (c : ℝ) :
    UB Ps (fun i ω => c * f i ω) :=
  (UB.const (ι := ι) hPs (c := fun _ => c) (C := |c|) fun _ => le_rfl).mul hf

lemma UB.neg (hPs : ∀ P ∈ Ps, Good μU P) {f : ι → Ω T → ℝ} (hf : UB Ps f) :
    UB Ps (fun i ω => - f i ω) := by simpa using hf.cmul hPs (-1)

lemma UB.sub (hPs : ∀ P ∈ Ps, Good μU P) {f g : ι → Ω T → ℝ} (hf : UB Ps f) (hg : UB Ps g) :
    UB Ps (fun i ω => f i ω - g i ω) := by simpa [sub_eq_add_neg] using hf.add (hg.neg hPs)

lemma UB.pow (hPs : ∀ P ∈ Ps, Good μU P) {f : ι → Ω T → ℝ} (hf : UB Ps f) (n : ℕ) :
    UB Ps (fun i ω => f i ω ^ n) := by
  induction n with
  | zero => simpa using UB.const (ι := ι) hPs (c := fun _ => 1) (C := 1) (by simp)
  | succ n ih => simpa [pow_succ] using ih.mul hf

lemma UB_B (hT : 0 ≤ T) (hPs : ∀ P ∈ Ps, Good μU P) : UB Ps (fun t : TT T => B t) := by
  refine ⟨fun t P _ => (measurable_B t).aemeasurable, fun p =>
    ⟨Cm p * (μU T - μU 0) ^ p, ?_, fun t P hP => ?_⟩⟩
  · have := Cm_pos p; have h := sub_nonneg.2 (μU.mono hT); positivity
  · let z : TT T := ⟨0, Set.left_mem_Icc.2 hT⟩
    have hz : z ≤ t := t.2.1
    have h1 := (hPs P hP).moment hz p
    have h2 : ∀ ω : Ω T, Superrep.B z ω = 0 := fun ω => ω.2 _
    simp_rw [h2, sub_zero] at h1
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have h3 := dist_le μU hz
    have h4 : μU t ≤ μU T := μU.mono t.2.2
    have h5 := (Cm_pos p).le
    have h6 : (z : ℝ) = 0 := rfl
    have h7 := sub_nonneg.2 h3
    rw [h6] at *
    gcongr

/-- the bound for `U · (B_b - B_a)^r`. -/
lemma UB.small (hPs : ∀ P ∈ Ps, Good μU P) {U : ι → Ω T → ℝ} (hU : UB Ps U) (r : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i, ∀ P ∈ Ps, ∀ a b : TT T, a ≤ b →
      NP P (fun ω => ‖U i ω * (B b ω - B a ω) ^ r‖ₑ) ≤ ENNReal.ofReal (K * √(μU b - μU a) ^ r) := by
  obtain ⟨k, hk0, hk⟩ := hU.2 2
  refine ⟨√(√k * √(Cm (2 * r))), by positivity, fun i P hP a b hab => ?_⟩
  have hD : 0 ≤ μU b - μU a := sub_nonneg.2 (dist_le μU hab)
  have hdm : Measurable fun ω : Ω T => B b ω - B a ω := (measurable_B b).sub (measurable_B a)
  have hhalf : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal x ^ (1 / 2 : ℝ) = ENNReal.ofReal (√x) := by
    intro x hx
    rw [ENNReal.ofReal_rpow_of_nonneg hx (by norm_num), Real.sqrt_eq_rpow]
  have hC := (Cm_pos (2 * r)).le
  have h1 : ∫⁻ ω, ‖U i ω * (B b ω - B a ω) ^ r‖ₑ ^ (2 : ℝ) ∂P ≤
      ENNReal.ofReal ((√k * √(Cm (2 * r))) * (μU b - μU a) ^ r) := by
    have e1 : ∀ ω, ‖U i ω * (B b ω - B a ω) ^ r‖ₑ ^ (2 : ℝ) =
        ((fun ω => ENNReal.ofReal (U i ω ^ 2)) * fun ω => ENNReal.ofReal ((B b ω - B a ω) ^ (2 * r))) ω := by
      intro ω
      rw [Pi.mul_apply, ← ENNReal.ofReal_mul (sq_nonneg _), Real.enorm_eq_ofReal_abs,
        ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      congr 1; rw [mul_pow, ← pow_mul, mul_comm r 2]
    simp_rw [e1]
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two
      ((hU.1 i P hP).pow_const _).ennreal_ofReal
      (hdm.pow_const _).ennreal_ofReal.aemeasurable).trans ?_
    have e2 : ∀ ω, ENNReal.ofReal (U i ω ^ 2) ^ (2 : ℝ) = ENNReal.ofReal (U i ω ^ (2 * 2)) := by
      intro ω; rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (sq_nonneg _), ← pow_mul]
    have e3 : ∀ ω : Ω T, ENNReal.ofReal ((B b ω - B a ω) ^ (2 * r)) ^ (2 : ℝ) =
        ENNReal.ofReal ((B b ω - B a ω) ^ (2 * (2 * r))) := by
      intro ω
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow ((even_two_mul r).pow_nonneg _), ← pow_mul]
      congr 2; ring
    simp_rw [e2, e3]
    calc _ ≤ ENNReal.ofReal k ^ (1 / 2 : ℝ) *
          ENNReal.ofReal (Cm (2 * r) * (μU b - μU a) ^ (2 * r)) ^ (1 / 2 : ℝ) := by
          gcongr
          · exact hk i P hP
          · exact (hPs P hP).moment hab (2 * r)
      _ = _ := by
          rw [hhalf _ hk0, hhalf _ (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.sqrt_mul hC, mul_assoc]
          congr 2
          rw [mul_comm 2 r, pow_mul, Real.sqrt_sq (by positivity)]
  unfold NP
  refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans (le_of_eq ?_)
  rw [hhalf _ (by positivity), Real.sqrt_mul (by positivity)]
  congr 2
  have e : (μU b - μU a) ^ r = (√(μU b - μU a) ^ r) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hD]
  rw [e, Real.sqrt_sq (by positivity)]

lemma UB.nbd (hPs : ∀ P ∈ Ps, Good μU P) {U : ι → Ω T → ℝ} (hU : UB Ps U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i, ∀ P ∈ Ps, NP P (fun ω => ‖U i ω‖ₑ) ≤ ENNReal.ofReal K := by
  obtain ⟨K, h0, hK⟩ := hU.small hPs 0
  by_cases hT : 0 ≤ T
  · let z : TT T := ⟨0, Set.left_mem_Icc.2 hT⟩
    refine ⟨K, h0, fun i P hP => ?_⟩
    simpa using hK i P hP z z le_rfl
  · obtain ⟨k, hk0, hk⟩ := hU.2 1
    refine ⟨√k, by positivity, fun i P hP => ?_⟩
    unfold NP
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hk0 (by norm_num)]
    refine ENNReal.rpow_le_rpow (le_trans (le_of_eq ?_) (hk i P hP)) (by norm_num)
    refine lintegral_congr fun ω => ?_
    change ‖U i ω‖ₑ ^ (2:ℝ) = ENNReal.ofReal (U i ω ^ 2)
    rw [Real.enorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

lemma NP_sum_le {P : Measure (Ω T)} (s : Finset ι) (f : ι → Ω T → ℝ≥0∞)
    (hf : ∀ i ∈ s, AEMeasurable (f i) P) :
    NP P (fun ω => ∑ i ∈ s, f i ω) ≤ ∑ i ∈ s, NP P (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [NP]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    refine (NP_add_le (hf a (Finset.mem_insert_self _ _))
      (Finset.aemeasurable_fun_sum _ fun i hi => hf i (Finset.mem_insert_of_mem hi))).trans ?_
    gcongr
    exact ih fun i hi => hf i (Finset.mem_insert_of_mem hi)

lemma NP_sum_le' {P : Measure (Ω T)} (s : Finset ι) (f : ι → Ω T → ℝ)
    (hf : ∀ i ∈ s, AEMeasurable (f i) P) :
    NP P (fun ω => ‖∑ i ∈ s, f i ω‖ₑ) ≤ ∑ i ∈ s, NP P (fun ω => ‖f i ω‖ₑ) :=
  (NP_mono fun _ => enorm_sum_le _ _).trans (NP_sum_le s _ fun i hi => (hf i hi).enorm)

lemma NP_sq {P : Measure (Ω T)} (f : Ω T → ℝ≥0∞) : NP P f ^ 2 = ∫⁻ ω, f ω ^ 2 ∂P := by
  unfold NP
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simp

/-- truncation -/
noncomputable def clip (R y : ℝ) : ℝ := max (-R) (min R y)

lemma clip_abs {R : ℝ} (hR : 0 ≤ R) (y : ℝ) : |clip R y| ≤ R := by
  unfold clip
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma clip_err {R : ℝ} (hR : 0 < R) (y : ℝ) : |clip R y - y| ≤ y ^ 2 / R := by
  have hq : 0 ≤ y ^ 2 / R := by positivity
  unfold clip
  rcases le_total y R with h1 | h1
  · rw [min_eq_right h1]
    rcases le_total (-R) y with h2 | h2
    · rw [max_eq_right h2]; simpa using hq
    · rw [max_eq_left h2, abs_of_nonneg (by linarith), le_div_iff₀ hR]; nlinarith
  · rw [min_eq_left h1, max_eq_right (by linarith), abs_sub_comm, abs_of_nonneg (by linarith),
      le_div_iff₀ hR]; nlinarith

lemma clip_cont (R : ℝ) : Continuous (clip R) := by unfold clip; fun_prop

lemma clip_abs_le {R : ℝ} (hR : 0 ≤ R) (y : ℝ) : |clip R y| ≤ |y| := by
  unfold clip
  rcases le_total y R with h1 | h1
  · rw [min_eq_right h1]
    rcases le_total (-R) y with h2 | h2
    · rw [max_eq_right h2]
    · rw [max_eq_left h2, abs_neg, abs_of_nonneg hR, abs_of_nonpos (by linarith)]; linarith
  · rw [min_eq_left h1, max_eq_right (by linarith), abs_of_nonneg hR,
      abs_of_nonneg (hR.trans h1)]; exact h1

noncomputable def clipb {f : Ω T → ℝ} (hf : Continuous f) {R : ℝ} (hR : 0 ≤ R) : Ω T →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun ω => clip R (f ω)) ((clip_cont R).comp hf) R
    fun ω => clip_abs hR _

lemma NP_mono_ae {P : Measure (Ω T)} {f g : Ω T → ℝ≥0∞} (h : ∀ᵐ ω ∂P, f ω ≤ g ω) :
    NP P f ≤ NP P g := by
  unfold NP
  refine ENNReal.rpow_le_rpow (lintegral_mono_ae (h.mono fun ω h => ?_)) (by norm_num)
  exact ENNReal.rpow_le_rpow h (by norm_num)

lemma InL.of_ub (hPs : ∀ P ∈ Ps, Good μU P) {f : Ω T → ℝ} (hc : Continuous f)
    (hu : UB Ps (fun _ : Unit => f)) : InL Ps f := by
  obtain ⟨K, h0, hK⟩ := (hu.pow hPs 2).nbd hPs
  refine ⟨fun n : ℕ => clipb hc (R := (n : ℝ) + 1) (by positivity), ?_⟩
  have h1 : ∀ n : ℕ, cap Ps (fun ω => clipb hc (R := (n : ℝ) + 1) (by positivity) ω - f ω) ≤
      ENNReal.ofReal (1 / ((n : ℝ) + 1) * K) := by
    intro n
    rw [cap_cont (f := fun ω => clipb hc (R := (n : ℝ) + 1) (by positivity) ω - f ω)
      ((clipb hc (R := (n : ℝ) + 1) (by positivity)).continuous.sub hc)]
    refine iSup₂_le fun P hP => ?_
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc _ ≤ NP P (fun ω => ENNReal.ofReal (1 / ((n : ℝ) + 1)) * ‖f ω ^ 2‖ₑ) := NP_mono fun ω => by
          rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ((clip_err hn (f ω)).trans (le_of_eq ?_))
          rw [abs_of_nonneg (sq_nonneg _)]; ring
      _ = ENNReal.ofReal (1 / ((n : ℝ) + 1)) * NP P (fun ω => ‖f ω ^ 2‖ₑ) :=
          NP_const_mul _ ENNReal.ofReal_ne_top _
      _ ≤ _ := by
          rw [ENNReal.ofReal_mul (by positivity)]
          gcongr
          exact hK () P hP
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le) h1
  have h2 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) * K) atTop (𝓝 (0 * K)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mul_const K
  have := ENNReal.tendsto_ofReal h2
  simpa using this

end UBsec

section IsIntsec

variable {T : ℝ} {Ps : Set (Measure (Ω T))} {μU : StieltjesFunction ℝ}

def Supp (a b : TT T) (l : List (Blk T)) : Prop := ∀ c ∈ l, a ≤ c.a ∧ c.b ≤ b

lemma Supp.proc_zero {a b : TT T} {l : List (Blk T)} (h : Supp a b l) {s : ℝ}
    (hs : s ∉ Set.Ioc (a : ℝ) b) (ω : Ω T) : Lproc l s ω = 0 := by
  unfold Lproc Lgen
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
  have h1 := h c hc
  have h2 : (a : ℝ) ≤ c.a := h1.1
  have h3 : (c.b : ℝ) ≤ b := h1.2
  have h4 := ind_Ioc c.hab s
  rw [Set.indicator_of_notMem fun hh => hs ⟨h2.trans_lt hh.1, hh.2.trans h3⟩] at h4
  dsimp only
  rw [← h4, mul_zero]

/-- `g = ∫ H dB`, `H` carried by `]a,b]`. -/
structure IsInt (Ps : Set (Measure (Ω T))) (μU : StieltjesFunction ℝ) (a b : TT T)
    (H : ℝ → Ω T → ℝ) (g : Ω T → ℝ) : Prop where
  meas : Measurable (fun z : ℝ × Ω T => H z.1 z.2)
  appr : ∀ ε > 0, ∃ l : List (Blk T), Supp a b l ∧
    normH Ps μU (fun s ω => Lproc l s ω - H s ω) ≤ ε ∧ cap Ps (fun ω => Lint l ω - g ω) ≤ ε

lemma IsInt.of_list {a b : TT T} {l : List (Blk T)} (h : Supp a b l) :
    IsInt Ps μU a b (Lproc l) (Lint l) :=
  ⟨Lproc_measurable l, fun ε _ => ⟨l, h, by simp [normH_zero], by simp [cap_eq, capE_zero]⟩⟩

lemma IsInt.mono {a b a' b' : TT T} {H : ℝ → Ω T → ℝ} {g : Ω T → ℝ} (h : IsInt Ps μU a b H g)
    (ha : a' ≤ a) (hb : b ≤ b') : IsInt Ps μU a' b' H g :=
  ⟨h.meas, fun ε hε => by
    obtain ⟨l, h1, h2, h3⟩ := h.appr ε hε
    exact ⟨l, fun c hc => ⟨ha.trans (h1 c hc).1, (h1 c hc).2.trans hb⟩, h2, h3⟩⟩

lemma IsInt.closure {a b : TT T} {H : ℝ → Ω T → ℝ} {g : Ω T → ℝ}
    (hm : Measurable (fun z : ℝ × Ω T => H z.1 z.2))
    (h : ∀ ε > 0, ∃ H' g', IsInt Ps μU a b H' g' ∧ normH Ps μU (fun s ω => H' s ω - H s ω) ≤ ε ∧
      cap Ps (fun ω => g' ω - g ω) ≤ ε) : IsInt Ps μU a b H g := by
  refine ⟨hm, fun ε hε => ?_⟩
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨H', g', h1, h2, h3⟩ := h _ hε2
  obtain ⟨l, l1, l2, l3⟩ := h1.appr _ hε2
  refine ⟨l, l1, (normH_tri (Lproc_measurable l) h1.meas hm).trans ?_, (cap_tri _ g' _).trans ?_⟩
  · rw [← ENNReal.add_halves ε]; exact add_le_add l2 h2
  · rw [← ENNReal.add_halves ε]; exact add_le_add l3 h3

lemma ennreal_div_aux {C ε : ℝ≥0∞} (hC : C ≠ ⊤) (hε : 0 < ε) :
    0 < ε / (C + 1) ∧ C * (ε / (C + 1)) ≤ ε := by
  have h1 : C + 1 ≠ ⊤ := by simp [hC]
  have h0 : C + 1 ≠ 0 := by simp
  refine ⟨ENNReal.div_pos hε.ne' h1, ?_⟩
  calc C * (ε / (C + 1)) ≤ (C + 1) * (ε / (C + 1)) := by gcongr; exact le_self_add
    _ = ε := ENNReal.mul_div_cancel h0 h1

lemma IsInt.add {a b : TT T} {H H' : ℝ → Ω T → ℝ} {g g' : Ω T → ℝ} (h : IsInt Ps μU a b H g)
    (h' : IsInt Ps μU a b H' g') :
    IsInt Ps μU a b (fun s ω => H s ω + H' s ω) (fun ω => g ω + g' ω) := by
  refine ⟨h.meas.add h'.meas, fun ε hε => ?_⟩
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨l, l1, l2, l3⟩ := h.appr _ hε2
  obtain ⟨l', l1', l2', l3'⟩ := h'.appr _ hε2
  refine ⟨l ++ l', fun c hc => ?_, ?_, ?_⟩
  · rcases List.mem_append.1 hc with hc | hc
    · exact l1 c hc
    · exact l1' c hc
  · have e : (fun s ω => Lproc (l ++ l') s ω - (H s ω + H' s ω)) = fun s ω =>
        (Lproc l s ω - H s ω) + (Lproc l' s ω - H' s ω) := by
      funext s ω; rw [Lproc_append]; ring
    rw [e, ← ENNReal.add_halves ε]
    exact (normH_add_le ((Lproc_measurable l).sub h.meas)
      ((Lproc_measurable l').sub h'.meas)).trans (add_le_add l2 l2')
  · have e : (fun ω => Lint (l ++ l') ω - (g ω + g' ω)) = fun ω =>
        (Lint l ω - g ω) + (Lint l' ω - g' ω) := by
      funext ω; rw [Lint_append]; ring
    rw [e, ← ENNReal.add_halves ε]
    exact (cap_add_le _ _).trans (add_le_add l3 l3')

lemma IsInt.smul {a b : TT T} {H : ℝ → Ω T → ℝ} {g : Ω T → ℝ} (h : IsInt Ps μU a b H g) (c : ℝ) :
    IsInt Ps μU a b (fun s ω => c * H s ω) (fun ω => c * g ω) := by
  refine ⟨h.meas.const_mul c, fun ε hε => ?_⟩
  obtain ⟨he, hle⟩ := ennreal_div_aux (C := ENNReal.ofReal |c|) ENNReal.ofReal_ne_top hε
  obtain ⟨l, l1, l2, l3⟩ := h.appr _ he
  refine ⟨l.map (Blk.smul c), fun x hx => ?_, ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact l1 y hy
  · have e : (fun s ω => Lproc (l.map (Blk.smul c)) s ω - c * H s ω) = fun s ω =>
        c * (Lproc l s ω - H s ω) := by funext s ω; rw [Lproc_smul]; ring
    rw [e, normH_smul]
    exact (mul_le_mul_right l2 _).trans hle
  · have e : (fun ω => Lint (l.map (Blk.smul c)) ω - c * g ω) = fun ω =>
        c * (Lint l ω - g ω) := by funext ω; rw [Lint_smul]; ring
    rw [e]
    exact (cap_const_mul_le _ _).trans ((mul_le_mul_right l3 _).trans hle)

lemma IsInt.sub {a b : TT T} {H H' : ℝ → Ω T → ℝ} {g g' : Ω T → ℝ} (h : IsInt Ps μU a b H g)
    (h' : IsInt Ps μU a b H' g') :
    IsInt Ps μU a b (fun s ω => H s ω - H' s ω) (fun ω => g ω - g' ω) := by
  have := h.add (h'.smul (-1))
  simpa [sub_eq_add_neg] using this

lemma IsInt.zero (a b : TT T) : IsInt Ps μU a b (fun _ _ => 0) (fun _ => 0) := by
  have := IsInt.of_list (Ps := Ps) (μU := μU) (a := a) (b := b) (l := []) (by simp [Supp])
  have e1 : Lproc ([] : List (Blk T)) = fun _ _ => 0 := by funext s ω; simp [Lproc, Lgen]
  have e2 : Lint ([] : List (Blk T)) = fun _ => 0 := by funext ω; simp [Lint, Lgen]
  rwa [e1, e2] at this

lemma IsInt.sum {a b : TT T} {ι : Type*} (s : Finset ι) {H : ι → ℝ → Ω T → ℝ} {g : ι → Ω T → ℝ}
    (h : ∀ i ∈ s, IsInt Ps μU a b (H i) (g i)) :
    IsInt Ps μU a b (fun u ω => ∑ i ∈ s, H i u ω) (fun ω => ∑ i ∈ s, g i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsInt.zero a b
  | insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma normH_bmul_le (Z : Ω T →ᵇ ℝ) (p : ℝ → Ω T → ℝ) :
    normH Ps μU (fun s ω => Z ω * p s ω) ≤ ENNReal.ofReal ‖Z‖ * normH Ps μU p := by
  have : ENNReal.ofReal ‖Z‖ * normH Ps μU p = normH Ps μU (fun s ω => ‖Z‖ * p s ω) := by
    rw [normH_smul, abs_of_nonneg (norm_nonneg _)]
  rw [this]
  unfold normH
  gcongr with P hP ω s
  rw [enorm_mul, enorm_mul]
  gcongr
  rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, abs_norm]
  exact ENNReal.ofReal_le_ofReal (Z.norm_coe_le_norm ω)

lemma cap_bmul_le (Z : Ω T →ᵇ ℝ) (g : Ω T → ℝ) :
    cap Ps (fun ω => Z ω * g ω) ≤ ENNReal.ofReal ‖Z‖ * cap Ps g := by
  refine le_trans (cap_mono (g := fun ω => ‖Z‖ * g ω) fun ω => ?_) ((cap_const_mul_le _ _).trans ?_)
  · rw [abs_mul, abs_mul, abs_norm]
    gcongr
    exact Z.norm_coe_le_norm ω
  · rw [abs_norm]

lemma IsInt.bmul {a b : TT T} {H : ℝ → Ω T → ℝ} {g : Ω T → ℝ} (h : IsInt Ps μU a b H g)
    (Z : Ω T →ᵇ ℝ) (hZ : Measurable[canonFilt T a] (Z : Ω T → ℝ)) :
    IsInt Ps μU a b (fun s ω => Z ω * H s ω) (fun ω => Z ω * g ω) := by
  refine ⟨(Z.continuous.measurable.comp measurable_snd).mul h.meas, fun ε hε => ?_⟩
  obtain ⟨he, hle⟩ := ennreal_div_aux (C := ENNReal.ofReal ‖Z‖) ENNReal.ofReal_ne_top hε
  obtain ⟨l, l1, l2, l3⟩ := h.appr _ he
  let F : {c // c ∈ l} → Blk T := fun c =>
    ⟨c.1.a, c.1.b, c.1.hab, Z * c.1.k, (hZ.mono (canon_mono (l1 c.1 c.2).1) le_rfl).mul c.1.meas⟩
  have key : ∀ φ ω, Lgen (l.attach.map F) φ ω = Z ω * Lgen l φ ω := by
    intro φ ω
    unfold Lgen
    rw [List.map_map, ← List.sum_map_mul_left]
    conv_rhs => rw [← List.attach_map_subtype_val l, List.map_map]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    simp [F, mul_assoc]
  refine ⟨l.attach.map F, fun x hx => ?_, ?_, ?_⟩
  · obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
    exact l1 y.1 y.2
  · have e : (fun s ω => Lproc (l.attach.map F) s ω - Z ω * H s ω) = fun s ω =>
        Z ω * (Lproc l s ω - H s ω) := by
      funext s ω; unfold Lproc; rw [key]; ring
    rw [e]
    exact (normH_bmul_le _ _).trans ((mul_le_mul_right l2 _).trans hle)
  · have e : (fun ω => Lint (l.attach.map F) ω - Z ω * g ω) = fun ω =>
        Z ω * (Lint l ω - g ω) := by funext ω; unfold Lint; rw [key]; ring
    rw [e]
    exact (cap_bmul_le _ _).trans ((mul_le_mul_right l3 _).trans hle)

lemma IsInt.cap_le (hT : 0 < T) (hPs : ∀ P ∈ Ps, Good μU P) {a b : TT T} {H : ℝ → Ω T → ℝ}
    {g : Ω T → ℝ} (h : IsInt Ps μU a b H g) : cap Ps g ≤ normH Ps μU H := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 := ENNReal.half_pos (by exact_mod_cast hε.ne')
  obtain ⟨l, l1, l2, l3⟩ := h.appr _ hε2
  calc cap Ps g ≤ cap Ps (fun ω => g ω - Lint l ω) + cap Ps (Lint l) := by
        refine le_trans (le_of_eq ?_) (cap_add_le _ _); congr 1; funext ω; ring
    _ ≤ ε / 2 + normH Ps μU (Lproc l) := by
        gcongr
        · rw [cap_comm]; exact l3
        · exact lint_cap_le hT hPs l
    _ ≤ ε / 2 + (normH Ps μU (fun s ω => Lproc l s ω - H s ω) + normH Ps μU H) := by
        gcongr
        refine le_trans (le_of_eq ?_) (normH_add_le ((Lproc_measurable l).sub h.meas) h.meas)
        congr 1; funext s ω; ring
    _ ≤ ε / 2 + (ε / 2 + normH Ps μU H) := by gcongr
    _ = normH Ps μU H + ε := by rw [← add_assoc, ENNReal.add_halves, add_comm]

lemma IsInt.inKOn (hT : 0 < T) {a b : TT T} {H : ℝ → Ω T → ℝ} {g : Ω T → ℝ}
    (h : IsInt Ps μU a b H g) : InKOn Ps μU a b g := by
  choose l l1 l2 l3 using fun n : ℕ => h.appr _ (hlf n)
  choose x x1 x2 using fun n => exists_elem' hT (l n)
  have hz : Tendsto (fun n : ℕ => (1 / 2 : ℝ≥0∞) ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by simp)
  refine ⟨x, fun n s ω hs => by rw [x1]; exact (l1 n).proc_zero hs ω, fun ε hε => ?_, ?_⟩
  · have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hz.eventually_lt_const hε2)
    refine ⟨N, fun m hm n hn => ?_⟩
    simp_rw [x1]
    refine (normH_tri (Lproc_measurable _) h.meas (Lproc_measurable _)).trans_lt ?_
    rw [← ENNReal.add_halves ε, normH_neg_sub (H)]
    exact ENNReal.add_lt_add ((l2 m).trans_lt (hN m hm)) ((l2 n).trans_lt (hN n hn))
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz (fun _ => bot_le)
      fun n => ?_
    simp_rw [x2]; exact l3 n

lemma IsInt.exists_of_approx (hT : 0 < T) (hPs : ∀ P ∈ Ps, Good μU P) {a b : TT T}
    {H : ℝ → Ω T → ℝ} (hm : Measurable (fun z : ℝ × Ω T => H z.1 z.2))
    (h : ∀ ε > 0, ∃ l : List (Blk T), Supp a b l ∧
      normH Ps μU (fun s ω => Lproc l s ω - H s ω) ≤ ε) : ∃ g, IsInt Ps μU a b H g := by
  choose l l1 l2 using fun n : ℕ => h _ (hlf n)
  have hz : Tendsto (fun n : ℕ => (1 / 2 : ℝ≥0∞) ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by simp)
  obtain ⟨g, hg⟩ := cap_complete (Ps := Ps) (fun n => Lint (l n)) (by
    intro ε hε
    have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hz.eventually_lt_const hε2)
    refine ⟨N, fun m hm' n hn => ?_⟩
    refine (((IsInt.of_list (l1 m)).sub (IsInt.of_list (l1 n))).cap_le hT hPs).trans_lt ?_
    refine (normH_tri (Lproc_measurable _) hm (Lproc_measurable _)).trans_lt ?_
    rw [← ENNReal.add_halves ε, normH_neg_sub (H)]
    exact ENNReal.add_lt_add ((l2 m).trans_lt (hN m hm')) ((l2 n).trans_lt (hN n hn)))
  refine ⟨g, hm, fun ε hε => ?_⟩
  obtain ⟨n, h1, h2⟩ := ((hz.eventually_le_const hε).and (hg.eventually_le_const hε)).exists
  exact ⟨l n, l1 n, (l2 n).trans h1, h2⟩

end IsIntsec

end UncertainPricing.Superrep

namespace UncertainPricing.Superrep

open MeasureTheory Filter Topology BoundedContinuousFunction
open scoped ENNReal

section INT

variable {T : ℝ} {Ps : Set (Measure (Ω T))} {μU : StieltjesFunction ℝ} {s t : TT T}

/-- regular integrand processes -/
structure Nice (Ps : Set (Measure (Ω T))) (μU : StieltjesFunction ℝ) (s : TT T)
    (ψ : TT T → Ω T → ℝ) : Prop where
  ub : UB Ps ψ
  cont : ∀ u, Continuous (ψ u)
  path : ∀ ω, Continuous fun u => ψ u ω
  ad : ∀ u, s ≤ u → Measurable[canonFilt T u] (ψ u)
  reg : ∃ K : ℝ, 0 ≤ K ∧ ∀ P ∈ Ps, ∀ a b : TT T, a ≤ b →
    NP P (fun ω => ‖ψ a ω - ψ b ω‖ₑ) ≤ ENNReal.ofReal (K * √(μU b - μU a))

noncomputable def Hof (hT : 0 ≤ T) (s t : TT T) (ψ : TT T → Ω T → ℝ) (u : ℝ) (ω : Ω T) : ℝ :=
  (Set.Ioc (s : ℝ) t).indicator (fun u => ψ (Set.projIcc 0 T hT u) ω) u

lemma Nice.Hof_meas {ψ : TT T → Ω T → ℝ} (hψ : Nice Ps μU s ψ) (hT : 0 ≤ T) (t : TT T) :
    Measurable (fun z : ℝ × Ω T => Hof hT s t ψ z.1 z.2) := by
  have h1 : Measurable (Function.uncurry ψ) :=
    measurable_uncurry_of_continuous_of_measurable hψ.path fun u => (hψ.cont u).measurable
  have h2 : Measurable (fun z : ℝ × Ω T => ψ (Set.projIcc 0 T hT z.1) z.2) :=
    h1.comp (((continuous_projIcc (h := hT)).measurable.comp measurable_fst).prodMk measurable_snd)
  have h3 : (fun z : ℝ × Ω T => Hof hT s t ψ z.1 z.2) =
      (Set.Ioc (s : ℝ) t ×ˢ Set.univ).indicator
        (fun z : ℝ × Ω T => ψ (Set.projIcc 0 T hT z.1) z.2) := by
    funext z
    by_cases h : z.1 ∈ Set.Ioc (s : ℝ) t
    · rw [Set.indicator_of_mem (by exact ⟨h, trivial⟩)]; simp only [Hof, Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem (by intro hh; exact h hh.1)]
      simp only [Hof, Set.indicator_of_notMem h]
  rw [h3]
  exact h2.indicator (measurableSet_Ioc.prod MeasurableSet.univ)

noncomputable def gl {ψ : TT T → Ω T → ℝ} (h : s ≤ t) (hψ : Nice Ps μU s ψ) (N : ℕ) :
    List (Blk T) :=
  List.ofFn fun j : Fin N => ⟨gr h N j, gr h N (j + 1), gr_mono h N (Nat.le_succ _),
    clipb (hψ.cont (gr h N j)) (R := ((N : ℝ) + 1) ^ 2) (by positivity),
    (clip_cont _).measurable.comp (hψ.ad _ (gr_ge h N j))⟩

lemma gl_gen {ψ : TT T → Ω T → ℝ} (h : s ≤ t) (hψ : Nice Ps μU s ψ) (N : ℕ) (φ : TT T → ℝ)
    (ω : Ω T) : Lgen (gl h hψ N) φ ω = ∑ j ∈ Finset.range N,
      clip (((N : ℝ) + 1) ^ 2) (ψ (gr h N j) ω) * (φ (gr h N (j + 1)) - φ (gr h N j)) := by
  unfold Lgen gl
  rw [List.map_ofFn, List.sum_ofFn, ← Fin.sum_univ_eq_sum_range
    (fun j => clip (((N : ℝ) + 1) ^ 2) (ψ (gr h N j) ω) * (φ (gr h N (j + 1)) - φ (gr h N j)))]
  rfl

lemma gl_supp {ψ : TT T → Ω T → ℝ} (h : s ≤ t) (hψ : Nice Ps μU s ψ) (N : ℕ) :
    Supp s t (gl h hψ N) := by
  intro c hc
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hc
  exact ⟨gr_ge h N _, gr_le h N _⟩

lemma exists_cell (h : s ≤ t) {N : ℕ} (hN : 0 < N) {u : ℝ} (hu : u ∈ Set.Ioc (s : ℝ) t) :
    ∃ j < N, u ∈ Set.Ioc (gr h N j : ℝ) (gr h N (j + 1)) := by
  classical
  have hex : ∃ k, u ≤ gr h N k := ⟨N, by rw [gr_last h hN le_rfl]; exact hu.2⟩
  have h1 := Nat.find_spec hex
  have h2 : Nat.find hex ≤ N := Nat.find_min' hex (by rw [gr_last h hN le_rfl]; exact hu.2)
  have h3 : Nat.find hex ≠ 0 := by
    intro h0; rw [h0, gr_zero] at h1; exact absurd hu.1 (not_lt.2 h1)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h3
  refine ⟨j, by omega, ?_, by rw [hj] at h1; exact h1⟩
  exact not_le.1 (Nat.find_min hex (by omega))

lemma gl_proc {ψ : TT T → Ω T → ℝ} (h : s ≤ t) (hψ : Nice Ps μU s ψ) {N : ℕ} {u : ℝ}
    {j : ℕ} (hj : j < N) (hu : u ∈ Set.Ioc (gr h N j : ℝ) (gr h N (j + 1))) (ω : Ω T) :
    Lproc (gl h hψ N) u ω = clip (((N : ℝ) + 1) ^ 2) (ψ (gr h N j) ω) := by
  unfold Lproc
  rw [gl_gen, Finset.sum_eq_single j]
  · rw [if_pos hu.2, if_neg (not_le.2 hu.1)]; ring
  · intro i _ hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have h1 : (gr h N (i+1) : ℝ) ≤ gr h N j := gr_mono h N hlt
      have h2 : (gr h N i : ℝ) ≤ gr h N (i+1) := gr_mono h N (Nat.le_succ i)
      rw [if_neg (not_le.2 (h1.trans_lt hu.1)), if_neg (not_le.2 ((h2.trans h1).trans_lt hu.1))]
      ring
    · have h1 : (gr h N (j+1) : ℝ) ≤ gr h N i := gr_mono h N hlt
      have h2 : (gr h N i : ℝ) ≤ gr h N (i+1) := gr_mono h N (Nat.le_succ i)
      rw [if_pos (hu.2.trans h1), if_pos ((hu.2.trans h1).trans h2)]
      ring
  · intro hh; exact absurd (Finset.mem_range.2 hj) hh

lemma gl_normH (hT : 0 ≤ T) (hμ : Continuous μU) (hPs : ∀ P ∈ Ps, Good μU P)
    {ψ : TT T → Ω T → ℝ} (h : s ≤ t)
    (hψ : Nice Ps μU s ψ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop,
      normH Ps μU (fun u ω => Lproc (gl h hψ N) u ω - Hof hT s t ψ u ω) ≤ ε := by
  obtain ⟨K, hK0, hK⟩ := hψ.reg
  obtain ⟨K2, hK20, hK2⟩ := (hψ.ub.pow hPs 2).nbd hPs
  obtain ⟨e, he0, heε⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal e ≤ ε := by
    refine ⟨(min ε 1).toReal, ENNReal.toReal_pos (by simp [hε.ne']) (by simp), ?_⟩
    rw [ENNReal.ofReal_toReal (by simp)]; exact min_le_left _ _
  have hD : 0 ≤ μU T - μU 0 := sub_nonneg.2 (μU.mono hT)
  let M := √(μU T - μU 0)
  let δ := e / (M + 1)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hδ : 0 < δ := by positivity
  let η := (δ / (2 * (K + 1))) ^ 2
  have hη : 0 < η := by positivity
  have hsη : K * √η ≤ δ / 2 := by
    have : √η = δ / (2 * (K + 1)) := Real.sqrt_sq (by positivity)
    rw [this, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hmc : Continuous (fun x : TT T => μU x) := hμ.comp continuous_subtype_val
  have hlim : Tendsto (fun N : ℕ => K2 * (1 / ((N : ℝ) + 1))) atTop (𝓝 (K2 * 0)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.const_mul K2
  rw [mul_zero] at hlim
  filter_upwards [eventually_mod h hmc hη, eventually_gt_atTop 0,
    hlim.eventually_le_const (half_pos hδ)] with N hN hN0 hN2
  have hR : (0 : ℝ) < ((N : ℝ) + 1) ^ 2 := by positivity
  have hR2 : K2 / ((N : ℝ) + 1) ^ 2 ≤ δ / 2 := by
    refine le_trans ?_ hN2
    rw [mul_one_div]
    gcongr
    nlinarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  refine normH_le fun P hP => ?_
  haveI := (hPs P hP).prob
  have hm : Measurable (fun z : ℝ × Ω T => Lproc (gl h hψ N) z.1 z.2 - Hof hT s t ψ z.1 z.2) :=
    (Lproc_measurable _).sub (hψ.Hof_meas hT t)
  have hcell : ∀ u : ℝ, ∫⁻ ω, ‖Lproc (gl h hψ N) u ω - Hof hT s t ψ u ω‖ₑ ^ 2 ∂P ≤
      ENNReal.ofReal δ ^ 2 := by
    intro u
    rw [← NP_sq (fun ω => ‖Lproc (gl h hψ N) u ω - Hof hT s t ψ u ω‖ₑ)]
    gcongr
    by_cases hu : u ∈ Set.Ioc (s : ℝ) t
    · obtain ⟨j, hj, hjc⟩ := exists_cell h hN0 hu
      have huT : u ∈ Set.Icc (0 : ℝ) T := ⟨s.2.1.trans hu.1.le, hu.2.trans t.2.2⟩
      let v : TT T := ⟨u, huT⟩
      have hv : Set.projIcc 0 T hT u = v := Set.projIcc_of_mem hT huT
      have hjv : gr h N j ≤ v := hjc.1.le
      have e1 : ∀ ω, Lproc (gl h hψ N) u ω - Hof hT s t ψ u ω =
          (clip (((N : ℝ) + 1) ^ 2) (ψ (gr h N j) ω) - ψ (gr h N j) ω) +
            (ψ (gr h N j) ω - ψ v ω) := by
        intro ω
        rw [gl_proc h hψ hj hjc, Hof, Set.indicator_of_mem hu, hv]; ring
      simp_rw [e1]
      calc _ ≤ NP P (fun ω => ‖clip (((N : ℝ) + 1) ^ 2) (ψ (gr h N j) ω) - ψ (gr h N j) ω‖ₑ +
              ‖ψ (gr h N j) ω - ψ v ω‖ₑ) := NP_mono fun ω => enorm_add_le _ _
        _ ≤ NP P (fun ω => ‖clip (((N : ℝ) + 1) ^ 2) (ψ (gr h N j) ω) - ψ (gr h N j) ω‖ₑ) +
              NP P (fun ω => ‖ψ (gr h N j) ω - ψ v ω‖ₑ) := by
            refine NP_add_le ?_ ?_
            · exact ((((clip_cont _).comp (hψ.cont _)).sub (hψ.cont _)).measurable.enorm).aemeasurable
            · exact (((hψ.cont _).sub (hψ.cont _)).measurable.enorm).aemeasurable
        _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := by
            refine add_le_add ?_ ?_
            · calc _ ≤ NP P (fun ω => ENNReal.ofReal (1 / ((N : ℝ) + 1) ^ 2) *
                    ‖ψ (gr h N j) ω ^ 2‖ₑ) := NP_mono fun ω => by
                    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs,
                      ← ENNReal.ofReal_mul (by positivity)]
                    refine ENNReal.ofReal_le_ofReal ((clip_err hR _).trans (le_of_eq ?_))
                    rw [abs_of_nonneg (sq_nonneg _)]; ring
                _ = ENNReal.ofReal (1 / ((N : ℝ) + 1) ^ 2) * NP P (fun ω => ‖ψ (gr h N j) ω ^ 2‖ₑ) :=
                    NP_const_mul _ ENNReal.ofReal_ne_top _
                _ ≤ ENNReal.ofReal (1 / ((N : ℝ) + 1) ^ 2) * ENNReal.ofReal K2 := by
                    gcongr; exact hK2 _ P hP
                _ ≤ _ := by
                    rw [← ENNReal.ofReal_mul (by positivity)]
                    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) hR2); ring
            · refine (hK P hP _ _ hjv).trans (ENNReal.ofReal_le_ofReal (le_trans ?_ hsη))
              gcongr
              have h5 : dist (gr h N j) v ≤ ((t : ℝ) - s) / N := by
                refine le_trans ?_ (gr_step h N j)
                rw [Subtype.dist_eq, Subtype.dist_eq, dist_comm, dist_comm (gr h N j : ℝ),
                  Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hjc.1.le),
                  abs_of_nonneg (sub_nonneg.2 (show (gr h N j : ℝ) ≤ gr h N (j+1) from
                    gr_mono h N (Nat.le_succ j)))]
                have : u ≤ gr h N (j+1) := hjc.2
                change u - _ ≤ _
                linarith
              have h6 := hN _ _ h5
              rw [abs_sub_comm] at h6
              exact (le_abs_self _).trans h6.le
        _ = ENNReal.ofReal δ := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    · have e1 : ∀ ω, Lproc (gl h hψ N) u ω - Hof hT s t ψ u ω = 0 := fun ω => by
        rw [(gl_supp h hψ N).proc_zero hu, Hof, Set.indicator_of_notMem hu, sub_zero]
      simp [e1, NP]
  unfold nH
  rw [lintegral_lintegral_swap (((hm.comp measurable_swap).enorm.pow_const 2).aemeasurable)]
  calc _ ≤ (∫⁻ _ in Set.Ioc (0:ℝ) T, ENNReal.ofReal δ ^ 2 ∂μU.measure) ^ (1 / 2 : ℝ) := by
        gcongr with u; exact hcell u
    _ = ENNReal.ofReal (δ * M) := by
        rw [setLIntegral_const, StieltjesFunction.measure_Ioc,
          ← ENNReal.ofReal_pow hδ.le, ← ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
          Real.sqrt_mul (by positivity), Real.sqrt_sq hδ.le]
    _ ≤ ENNReal.ofReal e := by
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [δ]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
    _ ≤ ε := heε

/-- Riemann sums -/
noncomputable def RS (h : s ≤ t) (ψ : TT T → Ω T → ℝ) (N : ℕ) (ω : Ω T) : ℝ :=
  ∑ j ∈ Finset.range N, ψ (gr h N j) ω * (B (gr h N (j + 1)) ω - B (gr h N j) ω)

lemma RS_cont {ψ : TT T → Ω T → ℝ} (h : s ≤ t) (hψ : ∀ u, Continuous (ψ u)) (N : ℕ) :
    Continuous (RS h ψ N) :=
  continuous_finset_sum _ fun _ _ => (hψ _).mul ((continuous_B _).sub (continuous_B _))

lemma gl_RS (hT : 0 ≤ T) (hPs : ∀ P ∈ Ps, Good μU P)
    {ψ : TT T → Ω T → ℝ} (h : s ≤ t) (hψ : Nice Ps μU s ψ) :
    Tendsto (fun N => cap Ps (fun ω => RS h ψ N ω - Lint (gl h hψ N) ω)) atTop (𝓝 0) := by
  obtain ⟨K, hK0, hK⟩ := (hψ.ub.pow hPs 2).small hPs 1
  let M := √(μU T - μU 0)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hb : ∀ N : ℕ, cap Ps (fun ω => RS h ψ N ω - Lint (gl h hψ N) ω) ≤
      ENNReal.ofReal (K * M * (1 / ((N : ℝ) + 1))) := by
    intro N
    have hR : (0 : ℝ) < ((N : ℝ) + 1) ^ 2 := by positivity
    rw [cap_cont (f := fun ω => RS h ψ N ω - Lint (gl h hψ N) ω)
      ((RS_cont h hψ.cont N).sub (Lint_continuous _))]
    refine iSup₂_le fun P hP => ?_
    have e1 : ∀ ω, RS h ψ N ω - Lint (gl h hψ N) ω = ∑ j ∈ Finset.range N,
        (ψ (gr h N j) ω - clip (((N : ℝ) + 1) ^ 2) (ψ (gr h N j) ω)) *
          (B (gr h N (j + 1)) ω - B (gr h N j) ω) := by
      intro ω
      unfold Lint RS
      rw [gl_gen, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [e1]
    refine (NP_sum_le' _ _ fun j _ => ?_).trans ?_
    · exact (((hψ.cont _).sub ((clip_cont _).comp (hψ.cont _))).mul
        ((continuous_B _).sub (continuous_B _))).measurable.aemeasurable
    calc _ ≤ ∑ j ∈ Finset.range N, ENNReal.ofReal (1 / ((N : ℝ) + 1) ^ 2 * (K * M)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          calc _ ≤ NP P (fun ω => ENNReal.ofReal (1 / ((N : ℝ) + 1) ^ 2) *
                ‖ψ (gr h N j) ω ^ 2 * (B (gr h N (j + 1)) ω - B (gr h N j) ω) ^ 1‖ₑ) :=
                NP_mono fun ω => by
                  rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs,
                    ← ENNReal.ofReal_mul (by positivity)]
                  refine ENNReal.ofReal_le_ofReal ?_
                  rw [abs_mul, abs_mul, pow_one, abs_of_nonneg (sq_nonneg (ψ _ ω)), abs_sub_comm,
                    ← mul_assoc]
                  gcongr
                  refine (clip_err hR _).trans (le_of_eq ?_); ring
            _ = ENNReal.ofReal (1 / ((N : ℝ) + 1) ^ 2) * NP P (fun ω =>
                ‖ψ (gr h N j) ω ^ 2 * (B (gr h N (j + 1)) ω - B (gr h N j) ω) ^ 1‖ₑ) :=
                NP_const_mul _ ENNReal.ofReal_ne_top _
            _ ≤ ENNReal.ofReal (1 / ((N : ℝ) + 1) ^ 2) * ENNReal.ofReal (K * M) := by
                gcongr
                refine (hK _ P hP _ _ (gr_mono h N (Nat.le_succ j))).trans
                  (ENNReal.ofReal_le_ofReal ?_)
                rw [pow_one]
                exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_le_sub
                  (μU.mono (gr h N (j+1)).2.2) (μU.mono (gr h N j).2.1))) hK0
            _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal (N * (1 / ((N : ℝ) + 1) ^ 2 * (K * M))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg N),
            ENNReal.ofReal_natCast]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (N : ℝ) * (1 / ((N : ℝ) + 1) ^ 2) ≤ 1 / ((N : ℝ) + 1) := by
            rw [mul_one_div, div_le_div_iff₀ hR (by positivity)]
            nlinarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
          have h2 : 0 ≤ K * M := by positivity
          calc _ = ((N : ℝ) * (1 / ((N : ℝ) + 1) ^ 2)) * (K * M) := by ring
            _ ≤ 1 / ((N : ℝ) + 1) * (K * M) := by gcongr
            _ = _ := by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le) hb
  have h2 : Tendsto (fun n : ℕ => K * M * (1 / ((n : ℝ) + 1))) atTop (𝓝 (K * M * 0)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _
  have := ENNReal.tendsto_ofReal h2
  simpa using this

theorem INT (hT : 0 < T) (hμ : Continuous μU) (hPs : ∀ P ∈ Ps, Good μU P)
    {ψ : TT T → Ω T → ℝ} (h : s ≤ t) (hψ : Nice Ps μU s ψ) :
    ∃ g, IsInt Ps μU s t (Hof hT.le s t ψ) g ∧
      Tendsto (fun N => cap Ps (fun ω => RS h ψ N ω - g ω)) atTop (𝓝 0) := by
  obtain ⟨g, hg⟩ := IsInt.exists_of_approx hT hPs (a := s) (b := t) (hψ.Hof_meas hT.le t)
    fun ε hε => by
      obtain ⟨N, hN⟩ := (gl_normH hT.le hμ hPs h hψ hε).exists
      exact ⟨gl h hψ N, gl_supp h hψ N, hN⟩
  refine ⟨g, hg, ?_⟩
  have h1 : Tendsto (fun N => cap Ps (fun ω => Lint (gl h hψ N) ω - g ω)) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    filter_upwards [gl_normH hT.le hμ hPs h hψ hε] with N hN
    exact (((IsInt.of_list (gl_supp h hψ N)).sub hg).cap_le hT hPs).trans hN
  have h2 := (gl_RS hT.le hPs h hψ).add h1
  rw [add_zero] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => bot_le)
    fun N => cap_tri _ _ _

lemma Lint_inL (hPs : ∀ P ∈ Ps, Good μU P) (hT : 0 ≤ T) (l : List (Blk T)) : InL Ps (Lint l) := by
  induction l with
  | nil =>
    have : Lint ([] : List (Blk T)) = fun _ => 0 := by funext ω; simp [Lint, Lgen]
    rw [this]; exact InL.const 0
  | cons c l ih =>
    have : Lint (c :: l) = fun ω => c.k ω * (B c.b ω - B c.a ω) + Lint l ω := by
      funext ω; simp [Lint, Lgen]
    rw [this]
    refine InL.add (InL.of_ub hPs (c.k.continuous.mul ((continuous_B _).sub (continuous_B _))) ?_) ih
    refine UB.mul (f := fun _ : Unit => (c.k : Ω T → ℝ)) ?_
      (((UB_B hT hPs).comp fun _ => c.b).sub hPs ((UB_B hT hPs).comp fun _ => c.a))
    refine UB.mono (UB.const (ι := Unit) hPs (c := fun _ => ‖c.k‖) (C := ‖c.k‖) (by simp))
      (fun _ P _ => c.k.continuous.measurable.aemeasurable) fun _ ω => ?_
    rw [abs_norm]; exact c.k.norm_coe_le_norm ω

lemma IsInt.inL (hPs : ∀ P ∈ Ps, Good μU P) (hT : 0 ≤ T) {a b : TT T} {H : ℝ → Ω T → ℝ}
    {g : Ω T → ℝ} (h : IsInt Ps μU a b H g) : InL Ps g := by
  refine InL.of_forall fun ε hε => ?_
  obtain ⟨l, _, _, h3⟩ := h.appr ε hε
  exact ⟨Lint l, Lint_inL hPs hT l, h3⟩

end INT

end UncertainPricing.Superrep

namespace UncertainPricing.Superrep

open MeasureTheory Filter Topology BoundedContinuousFunction
open scoped ENNReal

section alg

noncomputable def Rn : ℕ → ℝ → ℝ → ℝ
  | 0 => fun _ _ => 0
  | n + 1 => fun y Δ => (y + Δ) * Rn n y Δ + (n.choose 2 : ℝ) * y ^ (n - 2)

lemma Rn_spec (n : ℕ) (y Δ : ℝ) : (y + Δ) ^ n =
    y ^ n + n * y ^ (n - 1) * Δ + (n.choose 2 : ℝ) * y ^ (n - 2) * Δ ^ 2 + Δ ^ 3 * Rn n y Δ := by
  induction n with
  | zero => simp [Rn]
  | succ n ih =>
    rw [pow_succ, ih]
    have hc : ((n + 1).choose 2 : ℝ) = n + (n.choose 2 : ℝ) := by
      rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right]; push_cast; ring
    rw [hc]
    match n with
    | 0 => simp [Rn]
    | 1 => simp [Rn]; ring
    | k + 2 =>
      simp only [Rn, Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega,
        show k + 2 + 1 - 2 = k + 1 by omega, show k + 2 + 1 - 1 = k + 2 by omega]
      push_cast
      ring

/-- the discrete Itô inequality for `(x² + λ m)^n`, `λ = 2n-1`. -/
lemma ito_alg (n : ℕ) (hn : 1 ≤ n) (l x d m δ : ℝ) (hl : l = 2 * n - 1) (hm : 0 ≤ m) (hδ : 0 ≤ δ) :
    ((x + d) ^ 2 + l * (m - δ)) ^ n ≤ (x ^ 2 + l * m) ^ n + 2 * n * x * (x ^ 2 + l * m) ^ (n - 1) * d +
      (n * (x ^ 2 + l * m) ^ (n - 1) + 4 * x ^ 2 * ((n.choose 2 : ℝ) * (x ^ 2 + l * m) ^ (n - 2))) *
        (d ^ 2 - δ) +
      (((n.choose 2 : ℝ) * (x ^ 2 + l * m) ^ (n - 2) * (4 * x + d) +
          Rn n (x ^ 2 + l * m) (d * (2 * x + d) - l * δ) * (2 * x + d) ^ 3) * d ^ 3 +
        ((n.choose 2 : ℝ) * (x ^ 2 + l * m) ^ (n - 2) * (-(4 * x * l) - 2 * l * d) +
          Rn n (x ^ 2 + l * m) (d * (2 * x + d) - l * δ) *
            (-(3 * d * (2 * x + d) ^ 2 * l) + 3 * (2 * x + d) * l ^ 2 * δ)) * d * δ +
        ((n.choose 2 : ℝ) * (x ^ 2 + l * m) ^ (n - 2) * l ^ 2 -
          Rn n (x ^ 2 + l * m) (d * (2 * x + d) - l * δ) * l ^ 3 * δ) * δ ^ 2) := by
  have hl1 : 1 ≤ l := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hl]; linarith
  set y := x ^ 2 + l * m with hy
  have hy0 : 0 ≤ y := by positivity
  have hxy : x ^ 2 ≤ y := by rw [hy]; nlinarith
  have e : (x + d) ^ 2 + l * (m - δ) = y + (d * (2 * x + d) - l * δ) := by rw [hy]; ring
  rw [e, Rn_spec]
  have key : (n * y ^ (n - 1) + 4 * x ^ 2 * ((n.choose 2 : ℝ) * y ^ (n - 2))) ≤ l * n * y ^ (n - 1) := by
    match n, hn with
    | 1, _ => simp; rw [hl]; norm_num
    | k + 2, _ =>
      have h1 : ((k + 2).choose 2 : ℝ) * 2 = (k + 2) * (k + 1) := by
        rw [Nat.cast_choose_two]; push_cast; ring
      have h2 : 4 * x ^ 2 * (((k + 2).choose 2 : ℝ) * y ^ (k + 2 - 2)) ≤
          2 * ((k + 2) * (k + 1)) * (y * y ^ k) := by
        rw [← h1]
        simp only [Nat.add_sub_cancel]
        have h3 : 0 ≤ ((k + 2).choose 2 : ℝ) * y ^ k := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hxy h3]
      have e1 : y ^ (k + 2 - 1) = y * y ^ k := by
        rw [show k + 2 - 1 = k + 1 by omega, pow_succ]; ring
      rw [e1]
      refine (add_le_add le_rfl h2).trans (le_of_eq ?_)
      rw [hl]; push_cast; ring
  have h4 := mul_le_mul_of_nonneg_right key hδ
  set R := Rn n y (d * (2 * x + d) - l * δ)
  set c := (n.choose 2 : ℝ) * y ^ (n - 2)
  set v := y ^ (n - 1)
  nlinarith [h4]

end alg

section qv

variable {T : ℝ} {Ps : Set (Measure (Ω T))} {μU : StieltjesFunction ℝ}

lemma UB.single {ι : Type*} {f : ι → Ω T → ℝ} (h : UB Ps f) {P : Measure (Ω T)} (hP : P ∈ Ps) :
    UB {P} f :=
  ⟨fun i P' hP' => by rw [Set.mem_singleton_iff.1 hP']; exact h.1 i P hP, fun p => by
    obtain ⟨K, h0, hK⟩ := h.2 p
    exact ⟨K, h0, fun i P' hP' => by rw [Set.mem_singleton_iff.1 hP']; exact hK i P hP⟩⟩

lemma UB.memLp {ι : Type*} {f : ι → Ω T → ℝ} (h : UB Ps f) {P : Measure (Ω T)} (hP : P ∈ Ps)
    (i : ι) : MemLp (f i) 2 P := by
  refine ⟨(h.1 i P hP).aestronglyMeasurable, ?_⟩
  obtain ⟨K, h0, hK⟩ := h.2 1
  rw [eLpNorm_eq_NP, NP]
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_top_of_le_ne_top (b := ENNReal.ofReal K)
    ENNReal.ofReal_ne_top (le_trans (le_of_eq (lintegral_congr fun ω => ?_)) (hK i P hP)))
  rw [Real.enorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- the usable properties of a quadratic variation dominated by `μU`. -/
structure QV (μU : StieltjesFunction ℝ) (P : Measure (Ω T)) (A : TT T → Ω T → ℝ) : Prop where
  ad : ∀ t, Measurable[canonFilt T t] (A t)
  incr : ∀ᵐ ω ∂P, ∀ a b : TT T, a ≤ b → 0 ≤ A b ω - A a ω ∧ A b ω - A a ω ≤ μU b - μU a
  zero : ∀ h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T, ∀ᵐ ω ∂P, A ⟨0, h0⟩ ω = 0
  orth : ∀ a b : TT T, a ≤ b → ∀ Z : Ω T → ℝ, Measurable[canonFilt T a] Z →
    UB {P} (fun _ : Unit => Z) →
    ∫ ω, Z ω * ((B b ω - B a ω) ^ 2 - (A b ω - A a ω)) ∂P = 0

lemma incr_ub {P : Measure (Ω T)} {A : TT T → Ω T → ℝ}
    (had : ∀ t, Measurable[canonFilt T t] (A t))
    (hinc : ∀ᵐ ω ∂P, ∀ a b : TT T, a ≤ b → 0 ≤ A b ω - A a ω ∧ A b ω - A a ω ≤ μU b - μU a)
    (hP : Good μU P) :
    UB {P} (fun p : {p : TT T × TT T // p.1 ≤ p.2} => fun ω => A p.1.2 ω - A p.1.1 ω) := by
  have hPs : ∀ P' ∈ ({P} : Set (Measure (Ω T))), Good μU P' := fun P' h => by
    rw [Set.mem_singleton_iff.1 h]; exact hP
  refine UB.mono_ae (UB.const (ι := {p : TT T × TT T // p.1 ≤ p.2}) hPs
    (c := fun _ => μU T - μU 0) (C := |μU T - μU 0|) fun _ => le_rfl) ?_ ?_
  · intro p P' _
    exact (((had _).mono ((canonFilt T).le _) le_rfl).sub
      ((had _).mono ((canonFilt T).le _) le_rfl)).aemeasurable
  · intro p P' h
    rw [Set.mem_singleton_iff.1 h]
    filter_upwards [hinc] with ω hω
    obtain ⟨h1, h2⟩ := hω _ _ p.2
    have h3 : μU p.1.2 ≤ μU T := μU.mono p.1.2.2.2
    have h4 : μU 0 ≤ μU p.1.1 := μU.mono p.1.1.2.1
    rw [abs_of_nonneg h1, abs_of_nonneg (by linarith)]
    linarith

lemma good_single {P : Measure (Ω T)} (hP : Good μU P) :
    ∀ P' ∈ ({P} : Set (Measure (Ω T))), Good μU P' := fun P' h => by
  rw [Set.mem_singleton_iff.1 h]; exact hP

lemma exists_QV (h0 : μU 0 = 0) (hT : 0 ≤ T) {P : Measure (Ω T)}
    (hP : IsMartingaleMeasure P ∧ HypU μU P) : ∃ A, IsQuadVar P A ∧ QV μU P A := by
  have hG := good_of h0 hT hP
  obtain ⟨⟨hprob, hM⟩, A, hQ, hAμ⟩ := hP
  have hinc : ∀ᵐ ω ∂P, ∀ a b : TT T, a ≤ b → 0 ≤ A b ω - A a ω ∧ A b ω - A a ω ≤ μU b - μU a := by
    filter_upwards [hQ.2.1, hAμ] with ω h1 h2 a b hab
    exact ⟨sub_nonneg.2 (h1.2.1 hab), h2 a b hab⟩
  have had : ∀ t, Measurable[canonFilt T t] (A t) := fun t => (hQ.1 t).measurable
  refine ⟨A, hQ, had, hinc, ?_, ?_⟩
  · intro h; filter_upwards [hQ.2.1] with ω h1; exact h1.2.2 h
  · intro a b hab Z hZ hZu
    have hPs := good_single hG
    have hB := UB_B hT hPs
    have hd := (hB.comp fun _ : Unit => b).sub hPs (hB.comp fun _ => a)
    have hi1 : Integrable (fun ω => (Z ω * B a ω) * (B b ω - B a ω)) P :=
      ((hZu.mul (hB.comp fun _ => a)).memLp rfl ()).integrable_mul (hd.memLp rfl ())
    have hi2 : Integrable (fun ω => (Z ω * (B b ω - B a ω)) * (B b ω - B a ω)) P :=
      ((hZu.mul hd).memLp rfl ()).integrable_mul (hd.memLp rfl ())
    have hi3 : Integrable (fun ω => Z ω * (A b ω - A a ω)) P :=
      (hZu.memLp rfl ()).integrable_mul ((incr_ub had hinc hG).memLp rfl ⟨(a, b), hab⟩)
    have e1 := mart_orth hM hab (hZ.mul (meas_B le_rfl)) hi1
    have i2 : Integrable (fun ω => Z ω * ((B b ω ^ 2 - A b ω) - (B a ω ^ 2 - A a ω))) P := by
      refine ((hi2.sub hi3).add (hi1.const_mul 2)).congr (Eventually.of_forall fun ω => ?_)
      simp only [Pi.add_apply, Pi.sub_apply]; ring
    have e2 := mart_orth hQ.2.2 hab hZ i2
    have : (fun ω => Z ω * ((B b ω - B a ω) ^ 2 - (A b ω - A a ω))) = fun ω =>
        Z ω * ((B b ω ^ 2 - A b ω) - (B a ω ^ 2 - A a ω)) -
          2 * ((Z ω * B a ω) * (B b ω - B a ω)) := by funext ω; ring
    have e1' : ∫ ω, (Z ω * B a ω) * (B b ω - B a ω) ∂P = 0 := e1
    rw [this, integral_sub i2 (hi1.const_mul 2), e2, integral_const_mul, e1']; ring

lemma NP_eq {P : Measure (Ω T)} {f : Ω T → ℝ} (hf : MemLp f 2 P) :
    NP P (fun ω => ‖f ω‖ₑ) ^ 2 = ENNReal.ofReal (∫ ω, f ω ^ 2 ∂P) := by
  rw [NP_sq, ofReal_integral_eq_lintegral_ofReal hf.integrable_sq
    (Eventually.of_forall fun ω => sq_nonneg _)]
  refine lintegral_congr fun ω => ?_
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- `L²`-orthogonality -/
lemma orth_sum {P : Measure (Ω T)} (Y : ℕ → Ω T → ℝ) (N : ℕ) (hY : ∀ j, MemLp (Y j) 2 P)
    (ho : ∀ i j, i < j → ∫ ω, Y i ω * Y j ω ∂P = 0) :
    NP P (fun ω => ‖∑ j ∈ Finset.range N, Y j ω‖ₑ) ^ 2 =
      ∑ j ∈ Finset.range N, NP P (fun ω => ‖Y j ω‖ₑ) ^ 2 := by
  have hYY : ∀ i j, Integrable (fun ω => Y i ω * Y j ω) P := fun i j => (hY i).integrable_mul (hY j)
  rw [NP_eq (memLp_finset_sum _ fun i _ => hY i)]
  simp_rw [NP_eq (hY _)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg _]
  congr 1
  have e : (fun ω => (∑ j ∈ Finset.range N, Y j ω) ^ 2) = fun ω =>
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, Y i ω * Y j ω := by
    funext ω; rw [← Finset.sum_mul_sum, sq]
  rw [e, integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hYY i j]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finset_sum _ fun j _ => hYY i j, Finset.sum_eq_single i]
  · congr 1; funext ω; ring
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with hlt | hlt
    · rw [← ho j i hlt]; congr 1; funext ω; ring
    · exact ho i j hlt
  · intro h; exact absurd hi h

/-- the martingale part `Σ w_j (d_j² - ΔA_j)` tends to `0`. -/
lemma mart_part (hT : 0 ≤ T) (hμ : Continuous μU) {P : Measure (Ω T)} (hP : Good μU P)
    {A : TT T → Ω T → ℝ} (hA : QV μU P A) {s t : TT T} (h : s ≤ t) (w : TT T → Ω T → ℝ)
    (hw : UB {P} w) (hwm : ∀ u, s ≤ u → Measurable[canonFilt T u] (w u)) :
    Tendsto (fun N => NP P (fun ω => ‖∑ j ∈ Finset.range N, w (gr h N j) ω *
      ((B (gr h N (j+1)) ω - B (gr h N j) ω) ^ 2 - (A (gr h N (j+1)) ω - A (gr h N j) ω))‖ₑ))
      atTop (𝓝 0) := by
  have hPs := good_single hP
  haveI := hP.prob
  have hAu := incr_ub hA.ad hA.incr hP
  have hB := UB_B hT hPs
  obtain ⟨K1, hK10, hK1⟩ := hw.small hPs 2
  obtain ⟨K2, hK20, hK2⟩ := hw.nbd hPs
  let K := K1 + K2
  have hmc : Continuous (fun x : TT T => μU x) := hμ.comp continuous_subtype_val
  have hst := sub_nonneg.2 (dist_le μU h)
  let I := {p : TT T × TT T // p.1 ≤ p.2}
  have hYu : UB {P} (fun (p : I) ω => w p.1.1 ω *
      ((B p.1.2 ω - B p.1.1 ω) ^ 2 - (A p.1.2 ω - A p.1.1 ω))) :=
    (hw.comp fun p : I => p.1.1).mul ((((hB.comp fun p : I => p.1.2).sub hPs
      (hB.comp fun p : I => p.1.1)).pow hPs 2).sub hPs hAu)
  have hY1 : ∀ a b : TT T, a ≤ b → NP P (fun ω => ‖w a ω *
      ((B b ω - B a ω) ^ 2 - (A b ω - A a ω))‖ₑ) ≤ ENNReal.ofReal (K * (μU b - μU a)) := by
    intro a b hab
    have hδ := sub_nonneg.2 (dist_le μU hab)
    calc _ ≤ NP P (fun ω => ‖w a ω * (B b ω - B a ω) ^ 2‖ₑ +
          ENNReal.ofReal (μU b - μU a) * ‖w a ω‖ₑ) := by
          refine NP_mono_ae ?_
          filter_upwards [hA.incr] with ω hω
          obtain ⟨h1, h2⟩ := hω a b hab
          rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs,
            ← ENNReal.ofReal_mul hδ, ← ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_sub]
          refine (abs_sub _ _).trans ?_
          rw [abs_mul (w a ω) (A b ω - A a ω), abs_of_nonneg h1, mul_comm |w a ω|]
          gcongr
      _ ≤ NP P (fun ω => ‖w a ω * (B b ω - B a ω) ^ 2‖ₑ) +
          NP P (fun ω => ENNReal.ofReal (μU b - μU a) * ‖w a ω‖ₑ) := by
          refine NP_add_le ?_ ?_
          · exact ((hw.1 a P rfl).mul
              (((measurable_B b).sub (measurable_B a)).pow_const 2).aemeasurable).enorm
          · exact (hw.1 a P rfl).enorm.const_mul _
      _ ≤ ENNReal.ofReal (K1 * √(μU b - μU a) ^ 2) + ENNReal.ofReal (μU b - μU a) * ENNReal.ofReal K2 := by
          rw [NP_const_mul _ ENNReal.ofReal_ne_top]
          gcongr
          · exact hK1 a P rfl a b hab
          · exact hK2 a P rfl
      _ = _ := by
          rw [Real.sq_sqrt hδ, ← ENNReal.ofReal_mul hδ, ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
          congr 1; simp only [K]; ring
  -- bound of the square
  have hb : ∀ η > 0, ∀ᶠ N : ℕ in atTop, NP P (fun ω => ‖∑ j ∈ Finset.range N, w (gr h N j) ω *
      ((B (gr h N (j+1)) ω - B (gr h N j) ω) ^ 2 - (A (gr h N (j+1)) ω - A (gr h N j) ω))‖ₑ) ^ 2 ≤
      ENNReal.ofReal (K ^ 2 * η * (μU t - μU s)) := by
    intro η hη
    filter_upwards [eventually_mod h hmc hη, eventually_gt_atTop 0] with N hN hN0
    have hgm : ∀ j, gr h N j ≤ gr h N (j+1) := fun j => gr_mono h N (Nat.le_succ j)
    rw [orth_sum (fun j ω => w (gr h N j) ω *
      ((B (gr h N (j+1)) ω - B (gr h N j) ω) ^ 2 - (A (gr h N (j+1)) ω - A (gr h N j) ω))) N
      (fun j => hYu.memLp rfl ⟨(_, _), hgm j⟩) ?_]
    · calc _ ≤ ∑ j ∈ Finset.range N, ENNReal.ofReal (K ^ 2 * η * (μU (gr h N (j+1)) - μU (gr h N j))) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hδ := sub_nonneg.2 (dist_le μU (hgm j))
            calc _ ≤ ENNReal.ofReal (K * (μU (gr h N (j+1)) - μU (gr h N j))) ^ 2 := by
                  gcongr; exact hY1 _ _ (hgm j)
              _ ≤ _ := by
                  rw [← ENNReal.ofReal_pow (by positivity)]
                  refine ENNReal.ofReal_le_ofReal ?_
                  have h1 := hN _ _ (gr_step h N j)
                  rw [abs_sub_comm, abs_of_nonneg hδ] at h1
                  have h2 : 0 ≤ K ^ 2 * (μU (gr h N (j+1)) - μU (gr h N j)) := by positivity
                  nlinarith [mul_le_mul_of_nonneg_left h1.le h2]
        _ = _ := by
            rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by
              have hδ := sub_nonneg.2 (dist_le μU (hgm j)); positivity]
            rw [← Finset.mul_sum, Finset.sum_range_sub (fun j => μU (gr h N j)), gr_zero,
              gr_last h hN0 le_rfl]
    · intro i j hij
      have hle : gr h N (i+1) ≤ gr h N j := gr_mono h N hij
      have hle' : gr h N i ≤ gr h N j := gr_mono h N hij.le
      have hs : s ≤ gr h N i := gr_ge h N i
      have := hA.orth _ _ (hgm j) (fun ω => (w (gr h N i) ω *
        ((B (gr h N (i+1)) ω - B (gr h N i) ω) ^ 2 - (A (gr h N (i+1)) ω - A (gr h N i) ω))) *
          w (gr h N j) ω) ?_ ?_
      · rw [← this]; congr 1; funext ω; ring
      · refine Measurable.mul (Measurable.mul ((hwm _ hs).mono (canon_mono hle') le_rfl)
          (Measurable.sub ?_ ?_)) (hwm _ (gr_ge h N j))
        · exact (measurable_id.pow_const 2).comp ((meas_B hle).sub (meas_B hle'))
        · exact ((hA.ad _).mono (canon_mono hle) le_rfl).sub ((hA.ad _).mono (canon_mono hle') le_rfl)
      · exact (hYu.comp fun _ : Unit => ⟨(_, _), hgm i⟩).mul (hw.comp fun _ => gr h N j)
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨e, he0, heε⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal e ≤ ε := by
    refine ⟨(min ε 1).toReal, ENNReal.toReal_pos (by simp [hε.ne']) (by simp), ?_⟩
    rw [ENNReal.ofReal_toReal (by simp)]; exact min_le_left _ _
  have hK0 : 0 ≤ K := by positivity
  filter_upwards [hb (e ^ 2 / (K ^ 2 * (μU t - μU s) + 1)) (by positivity)] with N hN
  refine le_trans ?_ heε
  refine (ENNReal.pow_le_pow_left_iff (n := 2) (by norm_num)).1 (hN.trans ?_)
  rw [← ENNReal.ofReal_pow he0.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : K ^ 2 * (e ^ 2 / (K ^ 2 * (μU t - μU s) + 1)) * (μU t - μU s) =
      e ^ 2 * ((K ^ 2 * (μU t - μU s)) / (K ^ 2 * (μU t - μU s) + 1)) := by ring
  rw [h1]
  have h2 : (K ^ 2 * (μU t - μU s)) / (K ^ 2 * (μU t - μU s) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  nlinarith [sq_nonneg e]

end qv

end UncertainPricing.Superrep

namespace UncertainPricing.Superrep

open MeasureTheory Filter Topology BoundedContinuousFunction
open scoped ENNReal

section NAsec

variable {T : ℝ} {Ps : Set (Measure (Ω T))} {μU : StieltjesFunction ℝ} {s : TT T}

abbrev PI (T : ℝ) := {p : TT T × TT T // p.1 ≤ p.2}

/-- processes built from `B` and `μU` -/
structure NA (Ps : Set (Measure (Ω T))) (μU : StieltjesFunction ℝ) (s : TT T)
    (f : TT T → Ω T → ℝ) : Prop where
  ub : UB Ps f
  cont : ∀ u, Continuous (f u)
  path : ∀ ω, Continuous fun u => f u ω
  ad : ∀ u, s ≤ u → Measurable[canonFilt T u] (f u)
  inc : ∃ U V : PI T → Ω T → ℝ, UB Ps U ∧ UB Ps V ∧ ∀ (p : PI T) ω,
    f p.1.1 ω - f p.1.2 ω = U p ω * (B p.1.2 ω - B p.1.1 ω) + V p ω * (μU p.1.2 - μU p.1.1)

variable (hPs : ∀ P ∈ Ps, Good μU P)
include hPs

lemma NA.const (c : ℝ) : NA Ps μU s (fun _ _ => c) := by
  have h0 : UB Ps (fun (_ : PI T) (_ : Ω T) => (0 : ℝ)) :=
    UB.const hPs (c := fun _ => 0) (C := 0) (by simp)
  exact ⟨UB.const hPs (c := fun _ => c) (C := |c|) fun _ => le_rfl, fun _ => continuous_const,
    fun _ => continuous_const, fun _ _ => measurable_const, _, _, h0, h0, fun p ω => by simp⟩

lemma NA.X (hT : 0 ≤ T) : NA Ps μU s (fun u ω => B u ω - B s ω) := by
  refine ⟨(UB_B hT hPs).sub hPs ((UB_B hT hPs).comp fun _ => s),
    fun u => (continuous_B u).sub (continuous_B s), fun ω => ω.1.continuous.sub continuous_const,
    fun u hu => (meas_B le_rfl).sub (meas_B hu), fun _ _ => -1, fun _ _ => 0,
    UB.const hPs (c := fun _ => -1) (C := 1) (by simp),
    UB.const hPs (c := fun _ => 0) (C := 0) (by simp), fun p ω => by ring⟩

lemma NA.mu (hμ : Continuous μU) (c : ℝ) : NA Ps μU s (fun u _ => c - μU u) := by
  have hmc : Continuous (fun x : TT T => μU x) := hμ.comp continuous_subtype_val
  refine ⟨UB.const hPs (c := fun u : TT T => c - μU u) (C := |c| + (|μU 0| + |μU T|)) fun u => ?_,
    fun _ => continuous_const, fun _ => continuous_const.sub hmc, fun _ _ => measurable_const,
    fun _ _ => 0, fun _ _ => 1, UB.const hPs (c := fun _ => 0) (C := 0) (by simp),
    UB.const hPs (c := fun _ => 1) (C := 1) (by simp), fun p ω => by ring⟩
  have h1 : μU 0 ≤ μU u := μU.mono u.2.1
  have h2 : μU u ≤ μU T := μU.mono u.2.2
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (μU 0), abs_nonneg (μU T)]
  · linarith [le_abs_self (μU T), abs_nonneg (μU 0)]

omit hPs in
lemma NA.add {f g : TT T → Ω T → ℝ} (hf : NA Ps μU s f) (hg : NA Ps μU s g) :
    NA Ps μU s (fun u ω => f u ω + g u ω) := by
  obtain ⟨U, V, hU, hV, h⟩ := hf.inc
  obtain ⟨U', V', hU', hV', h'⟩ := hg.inc
  refine ⟨hf.ub.add hg.ub, fun u => (hf.cont u).add (hg.cont u),
    fun ω => (hf.path ω).add (hg.path ω), fun u hu => (hf.ad u hu).add (hg.ad u hu),
    _, _, hU.add hU', hV.add hV', fun p ω => ?_⟩
  linear_combination h p ω + h' p ω

omit hPs in
lemma NA.mul {f g : TT T → Ω T → ℝ} (hf : NA Ps μU s f) (hg : NA Ps μU s g) :
    NA Ps μU s (fun u ω => f u ω * g u ω) := by
  obtain ⟨U, V, hU, hV, h⟩ := hf.inc
  obtain ⟨U', V', hU', hV', h'⟩ := hg.inc
  refine ⟨hf.ub.mul hg.ub, fun u => (hf.cont u).mul (hg.cont u),
    fun ω => (hf.path ω).mul (hg.path ω), fun u hu => (hf.ad u hu).mul (hg.ad u hu),
    _, _, (hU.mul (hg.ub.comp fun p : PI T => p.1.1)).add ((hf.ub.comp fun p : PI T => p.1.2).mul hU'),
    (hV.mul (hg.ub.comp fun p : PI T => p.1.1)).add ((hf.ub.comp fun p : PI T => p.1.2).mul hV'),
    fun p ω => ?_⟩
  linear_combination g p.1.1 ω * h p ω + f p.1.2 ω * h' p ω

lemma NA.pow {f : TT T → Ω T → ℝ} (hf : NA Ps μU s f) (n : ℕ) :
    NA Ps μU s (fun u ω => f u ω ^ n) := by
  induction n with
  | zero => simpa using NA.const hPs 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

lemma NA.nice (hT : 0 ≤ T) {f : TT T → Ω T → ℝ} (hf : NA Ps μU s f) : Nice Ps μU s f := by
  refine ⟨hf.ub, hf.cont, hf.path, hf.ad, ?_⟩
  obtain ⟨U, V, hU, hV, h⟩ := hf.inc
  obtain ⟨K, hK0, hK⟩ := hU.small hPs 1
  obtain ⟨K', hK0', hK'⟩ := hV.nbd hPs
  have hD := sub_nonneg.2 (μU.mono hT)
  refine ⟨K + K' * √(μU T - μU 0), by positivity, fun P hP a b hab => ?_⟩
  have hδ := sub_nonneg.2 (dist_le μU hab)
  have h1 : μU b ≤ μU T := μU.mono b.2.2
  have h2 : μU 0 ≤ μU a := μU.mono a.2.1
  let p : PI T := ⟨(a, b), hab⟩
  calc NP P (fun ω => ‖f a ω - f b ω‖ₑ) ≤ NP P (fun ω => ‖U p ω * (B b ω - B a ω) ^ 1‖ₑ +
        ENNReal.ofReal (μU b - μU a) * ‖V p ω‖ₑ) := NP_mono fun ω => by
        have := h p ω
        simp only [p] at this
        rw [this, pow_one]
        refine (enorm_add_le _ _).trans (le_of_eq ?_)
        rw [enorm_mul (V _ ω), mul_comm ‖V _ ω‖ₑ, Real.enorm_of_nonneg hδ]
    _ ≤ NP P (fun ω => ‖U p ω * (B b ω - B a ω) ^ 1‖ₑ) +
        NP P (fun ω => ENNReal.ofReal (μU b - μU a) * ‖V p ω‖ₑ) := by
        refine NP_add_le ?_ ?_
        · exact ((hU.1 p P hP).mul
            (((measurable_B b).sub (measurable_B a)).pow_const 1).aemeasurable).enorm
        · exact (hV.1 p P hP).enorm.const_mul _
    _ ≤ ENNReal.ofReal (K * √(μU b - μU a) ^ 1) + ENNReal.ofReal (μU b - μU a) * ENNReal.ofReal K' := by
        rw [NP_const_mul _ ENNReal.ofReal_ne_top]
        gcongr
        · exact hK p P hP a b hab
        · exact hK' p P hP
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul hδ, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [pow_one]
        have h3 : √(μU b - μU a) ≤ √(μU T - μU 0) := Real.sqrt_le_sqrt (by linarith)
        have h4 := Real.mul_self_sqrt hδ
        have h5 := Real.sqrt_nonneg (μU b - μU a)
        have h6 : (μU b - μU a) ≤ √(μU T - μU 0) * √(μU b - μU a) := by
          calc μU b - μU a = √(μU b - μU a) * √(μU b - μU a) := h4.symm
            _ ≤ _ := mul_le_mul_of_nonneg_right h3 h5
        nlinarith [mul_le_mul_of_nonneg_right h6 hK0']

omit hPs in
lemma err_part (hT : 0 ≤ T) (hμ : Continuous μU) {P : Measure (Ω T)} (hP : Good μU P)
    {t : TT T} (h : s ≤ t) {U1 U2 U3 : PI T → Ω T → ℝ} (h1 : UB {P} U1) (h2 : UB {P} U2)
    (h3 : UB {P} U3) :
    Tendsto (fun N => NP P (fun ω => ‖∑ j ∈ Finset.range N,
      (U1 ⟨(gr h N j, gr h N (j+1)), gr_mono h N (Nat.le_succ j)⟩ ω *
          (B (gr h N (j+1)) ω - B (gr h N j) ω) ^ 3 +
        U2 ⟨(gr h N j, gr h N (j+1)), gr_mono h N (Nat.le_succ j)⟩ ω *
          (B (gr h N (j+1)) ω - B (gr h N j) ω) * (μU (gr h N (j+1)) - μU (gr h N j)) +
        U3 ⟨(gr h N j, gr h N (j+1)), gr_mono h N (Nat.le_succ j)⟩ ω *
          (μU (gr h N (j+1)) - μU (gr h N j)) ^ 2)‖ₑ)) atTop (𝓝 0) := by
  have hPs := good_single hP
  obtain ⟨K1, k1, hK1⟩ := h1.small hPs 3
  obtain ⟨K2, k2, hK2⟩ := h2.small hPs 1
  obtain ⟨K3, k3, hK3⟩ := h3.nbd hPs
  have hD := sub_nonneg.2 (μU.mono hT)
  let D := √(μU T - μU 0)
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  let K := K1 + K2 + K3 * D
  have hK : 0 ≤ K := by positivity
  have hmc : Continuous (fun x : TT T => μU x) := hμ.comp continuous_subtype_val
  have hst := sub_nonneg.2 (dist_le μU h)
  have hY : ∀ p : PI T, NP P (fun ω => ‖U1 p ω * (B p.1.2 ω - B p.1.1 ω) ^ 3 +
      U2 p ω * (B p.1.2 ω - B p.1.1 ω) * (μU p.1.2 - μU p.1.1) +
      U3 p ω * (μU p.1.2 - μU p.1.1) ^ 2‖ₑ) ≤
      ENNReal.ofReal (K * √(μU p.1.2 - μU p.1.1) * (μU p.1.2 - μU p.1.1)) := by
    intro p
    have hδ := sub_nonneg.2 (dist_le μU p.2)
    set δ := μU p.1.2 - μU p.1.1
    have hmB : Measurable fun ω : Ω T => B p.1.2 ω - B p.1.1 ω :=
      (measurable_B _).sub (measurable_B _)
    have m1 : AEMeasurable (fun ω => ‖U1 p ω * (B p.1.2 ω - B p.1.1 ω) ^ 3‖ₑ) P :=
      ((h1.1 p P rfl).mul (hmB.pow_const 3).aemeasurable).enorm
    have m2 : AEMeasurable (fun ω => ENNReal.ofReal δ * ‖U2 p ω * (B p.1.2 ω - B p.1.1 ω) ^ 1‖ₑ) P :=
      ((h2.1 p P rfl).mul (hmB.pow_const 1).aemeasurable).enorm.const_mul _
    have m3 : AEMeasurable (fun ω => ENNReal.ofReal (δ ^ 2) * ‖U3 p ω‖ₑ) P :=
      (h3.1 p P rfl).enorm.const_mul _
    calc _ ≤ NP P (fun ω => (‖U1 p ω * (B p.1.2 ω - B p.1.1 ω) ^ 3‖ₑ +
          ENNReal.ofReal δ * ‖U2 p ω * (B p.1.2 ω - B p.1.1 ω) ^ 1‖ₑ) +
          ENNReal.ofReal (δ ^ 2) * ‖U3 p ω‖ₑ) := NP_mono fun ω => by
          refine (enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans
            (add_le_add le_rfl (le_of_eq ?_))) (le_of_eq ?_))
          · rw [enorm_mul _ δ, mul_comm _ ‖δ‖ₑ, Real.enorm_of_nonneg hδ, pow_one]
          · rw [enorm_mul _ (δ ^ 2), mul_comm _ ‖δ ^ 2‖ₑ, Real.enorm_of_nonneg (sq_nonneg δ)]
      _ ≤ (NP P (fun ω => ‖U1 p ω * (B p.1.2 ω - B p.1.1 ω) ^ 3‖ₑ) +
          NP P (fun ω => ENNReal.ofReal δ * ‖U2 p ω * (B p.1.2 ω - B p.1.1 ω) ^ 1‖ₑ)) +
          NP P (fun ω => ENNReal.ofReal (δ ^ 2) * ‖U3 p ω‖ₑ) :=
          (NP_add_le (m1.add m2) m3).trans (add_le_add (NP_add_le m1 m2) le_rfl)
      _ ≤ (ENNReal.ofReal (K1 * √δ ^ 3) + ENNReal.ofReal δ * ENNReal.ofReal (K2 * √δ ^ 1)) +
          ENNReal.ofReal (δ ^ 2) * ENNReal.ofReal K3 := by
          rw [NP_const_mul _ ENNReal.ofReal_ne_top, NP_const_mul _ ENNReal.ofReal_ne_top]
          gcongr
          · exact hK1 p P rfl _ _ p.2
          · exact hK2 p P rfl _ _ p.2
          · exact hK3 p P rfl
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul hδ, ← ENNReal.ofReal_mul (sq_nonneg _),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have e1 := Real.mul_self_sqrt hδ
          have e2 : √δ ≤ D := Real.sqrt_le_sqrt (by
            have h1 : μU p.1.2 ≤ μU T := μU.mono p.1.2.2.2
            have h2 : μU 0 ≤ μU p.1.1 := μU.mono p.1.1.2.1
            linarith)
          set r := √δ
          have hr : 0 ≤ r := Real.sqrt_nonneg _
          have e3 : r ^ 3 = r * δ := by rw [← e1]; ring
          have e4 : δ ^ 2 ≤ D * r * δ := by
            have : δ ^ 2 = r * r * δ := by rw [e1]; ring
            rw [this]; gcongr
          rw [e3, pow_one]
          have := mul_le_mul_of_nonneg_right e4 k3
          simp only [K]
          nlinarith
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨e, he0, heε⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal e ≤ ε := by
    refine ⟨(min ε 1).toReal, ENNReal.toReal_pos (by simp [hε.ne']) (by simp), ?_⟩
    rw [ENNReal.ofReal_toReal (by simp)]; exact min_le_left _ _
  let η := e / (K * (μU t - μU s) + 1)
  have hη : 0 < η := by positivity
  filter_upwards [eventually_mod h hmc (show 0 < η ^ 2 by positivity), eventually_gt_atTop 0]
    with N hN hN0
  have hgm : ∀ j, gr h N j ≤ gr h N (j+1) := fun j => gr_mono h N (Nat.le_succ j)
  refine le_trans ?_ heε
  refine (NP_sum_le' _ _ fun j _ => ?_).trans ?_
  · have hmB : Measurable fun ω : Ω T => B (gr h N (j+1)) ω - B (gr h N j) ω :=
      (measurable_B _).sub (measurable_B _)
    exact (((h1.1 _ P rfl).mul (hmB.pow_const 3).aemeasurable).add
      (((h2.1 _ P rfl).mul hmB.aemeasurable).mul_const _)).add ((h3.1 _ P rfl).mul_const _)
  calc _ ≤ ∑ j ∈ Finset.range N, ENNReal.ofReal (K * η * (μU (gr h N (j+1)) - μU (gr h N j))) := by
        refine Finset.sum_le_sum fun j _ => (hY ⟨(_, _), hgm j⟩).trans
          (ENNReal.ofReal_le_ofReal ?_)
        have hδ := sub_nonneg.2 (dist_le μU (hgm j))
        have h1 := hN _ _ (gr_step h N j)
        rw [abs_sub_comm, abs_of_nonneg hδ] at h1
        have h2 : √(μU (gr h N (j+1)) - μU (gr h N j)) ≤ η := by
          rw [Real.sqrt_le_left hη.le]; exact h1.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) hδ
    _ = ENNReal.ofReal (K * η * (μU t - μU s)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by
          have hδ := sub_nonneg.2 (dist_le μU (hgm j)); positivity]
        rw [← Finset.mul_sum, Finset.sum_range_sub (fun j => μU (gr h N j)), gr_zero,
          gr_last h hN0 le_rfl]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e1 : K * η * (μU t - μU s) = e * (K * (μU t - μU s)) / (K * (μU t - μU s) + 1) := by
          simp only [η]; ring
        rw [e1, div_le_iff₀ (by positivity)]
        nlinarith

end NAsec

end UncertainPricing.Superrep

namespace UncertainPricing.Superrep

open MeasureTheory Filter Topology BoundedContinuousFunction
open scoped ENNReal

section ito

variable {T : ℝ} {Ps : Set (Measure (Ω T))} {μU : StieltjesFunction ℝ}

lemma UB.Rn {ι : Type*} (hPs : ∀ P ∈ Ps, Good μU P) {y Δ : ι → Ω T → ℝ} (hy : UB Ps y)
    (hΔ : UB Ps Δ) (n : ℕ) : UB Ps (fun i ω => Rn n (y i ω) (Δ i ω)) := by
  induction n with
  | zero => simpa [Superrep.Rn] using UB.const (ι := ι) hPs (c := fun _ => 0) (C := 0) (by simp)
  | succ n ih =>
    simpa only [Superrep.Rn] using ((hy.add hΔ).mul ih).add ((hy.pow hPs (n - 2)).cmul hPs _)

lemma ae_of_NP_zero {P : Measure (Ω T)} {f : Ω T → ℝ} (hf : AEStronglyMeasurable f P)
    (h : NP P (fun ω => ‖f ω‖ₑ) = 0) : ∀ᵐ ω ∂P, f ω = 0 := by
  unfold NP at h
  rw [ENNReal.rpow_eq_zero_iff] at h
  have h1 : ∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℝ) ∂P = 0 := by
    rcases h with h | h
    · exact h.1
    · norm_num at h
  rw [lintegral_eq_zero_iff' (hf.enorm.pow_const _)] at h1
  filter_upwards [h1] with ω hω
  simpa using hω

/-- the integrand -/
noncomputable def psiN (n : ℕ) (μU : StieltjesFunction ℝ) (s t : TT T) (u : TT T) (ω : Ω T) : ℝ :=
  2 * n * (B u ω - B s ω) * ((B u ω - B s ω) ^ 2 + (2 * n - 1) * (μU t - μU u)) ^ (n - 1)

lemma yN_NA (hT : 0 ≤ T) (hμ : Continuous μU) (hPs : ∀ P ∈ Ps, Good μU P) (n : ℕ) (s t : TT T) :
    NA Ps μU s (fun u ω => (B u ω - B s ω) ^ 2 + (2 * (n : ℝ) - 1) * (μU t - μU u)) :=
  ((NA.X hPs hT).pow hPs 2).add ((NA.const hPs (2 * (n : ℝ) - 1)).mul (NA.mu hPs hμ (μU t)))

lemma psiN_NA (hT : 0 ≤ T) (hμ : Continuous μU) (hPs : ∀ P ∈ Ps, Good μU P) (n : ℕ) (s t : TT T) :
    NA Ps μU s (psiN n μU s t) :=
  ((NA.const hPs (2 * (n : ℝ))).mul (NA.X hPs hT)).mul ((yN_NA hT hμ hPs n s t).pow hPs (n - 1))

theorem ITO (hT : 0 < T) (hμ : Continuous μU) (hPs : ∀ P ∈ Ps, Good μU P)
    (hQV : ∀ P ∈ Ps, ∃ A, QV μU P A) {n : ℕ} (hn : 1 ≤ n) {s t : TT T} (h : s ≤ t) :
    ∃ g, IsInt Ps μU s t (Hof hT.le s t (psiN n μU s t)) g ∧
      Tendsto (fun N => cap Ps (fun ω => RS h (psiN n μU s t) N ω - g ω)) atTop (𝓝 0) ∧
      QS Ps (fun ω => (B t ω - B s ω) ^ (2 * n) ≤ g ω + ((2 * n - 1) * (μU t - μU s)) ^ n) := by
  obtain ⟨g, hg, hlim⟩ := INT hT hμ hPs h ((psiN_NA hT.le hμ hPs n s t).nice hPs hT.le)
  refine ⟨g, hg, hlim, ?_⟩
  have hgL := hg.inL hPs hT.le
  have hBub := UB_B hT.le hPs
  have hξL : InL Ps (fun ω => (B t ω - B s ω) ^ (2 * n)) :=
    InL.of_ub hPs (((continuous_B t).sub (continuous_B s)).pow _)
      (((hBub.comp fun _ : Unit => t).sub hPs (hBub.comp fun _ => s)).pow hPs _)
  refine InL.qs_le hξL (hgL.add (InL.const _)) fun P hP => ?_
  obtain ⟨A, hA⟩ := hQV P hP
  have hPG := hPs P hP
  haveI := hPG.prob
  have hP1 := good_single hPG
  have hB1 := UB_B hT.le hP1
  set l : ℝ := 2 * n - 1 with hl
  have hl1 : 1 ≤ l := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hl]; linarith
  -- the coefficients
  let x : PI T → Ω T → ℝ := fun p ω => B p.1.1 ω - B s ω
  let d : PI T → Ω T → ℝ := fun p ω => B p.1.2 ω - B p.1.1 ω
  let δ : PI T → ℝ := fun p => μU p.1.2 - μU p.1.1
  let y : PI T → Ω T → ℝ := fun p ω => (B p.1.1 ω - B s ω) ^ 2 + l * (μU t - μU p.1.1)
  have hx : UB {P} x := (hB1.comp fun p : PI T => p.1.1).sub hP1 (hB1.comp fun _ => s)
  have hd : UB {P} d := (hB1.comp fun p : PI T => p.1.2).sub hP1 (hB1.comp fun p : PI T => p.1.1)
  have hδ : UB {P} (fun p (_ : Ω T) => δ p) := by
    refine UB.const hP1 (c := δ) (C := μU T - μU 0) fun p => ?_
    have h1 : μU p.1.2 ≤ μU T := μU.mono p.1.2.2.2
    have h2 : μU 0 ≤ μU p.1.1 := μU.mono p.1.1.2.1
    rw [abs_of_nonneg (sub_nonneg.2 (dist_le μU p.2))]; linarith
  have hy : UB {P} y := (yN_NA hT.le hμ hP1 n s t).ub.comp fun p : PI T => p.1.1
  have hc : UB {P} (fun p ω => (n.choose 2 : ℝ) * y p ω ^ (n - 2)) := (hy.pow hP1 _).cmul hP1 _
  have he : UB {P} (fun p ω => 2 * x p ω + d p ω) := (hx.cmul hP1 2).add hd
  have hΔ : UB {P} (fun p ω => d p ω * (2 * x p ω + d p ω) - l * δ p) :=
    (hd.mul he).sub hP1 (hδ.cmul hP1 l)
  have hR : UB {P} (fun p ω => Rn n (y p ω) (d p ω * (2 * x p ω + d p ω) - l * δ p)) :=
    hy.Rn hP1 hΔ n
  have hU1 : UB {P} (fun p ω => (n.choose 2 : ℝ) * y p ω ^ (n - 2) * (4 * x p ω + d p ω) +
      Rn n (y p ω) (d p ω * (2 * x p ω + d p ω) - l * δ p) * (2 * x p ω + d p ω) ^ 3) :=
    (hc.mul ((hx.cmul hP1 4).add hd)).add (hR.mul (he.pow hP1 3))
  have hU2 : UB {P} (fun p ω => (n.choose 2 : ℝ) * y p ω ^ (n - 2) *
      (-(4 * x p ω * l) - 2 * l * d p ω) +
      Rn n (y p ω) (d p ω * (2 * x p ω + d p ω) - l * δ p) *
        (-(3 * d p ω * (2 * x p ω + d p ω) ^ 2 * l) + 3 * (2 * x p ω + d p ω) * l ^ 2 * δ p)) := by
    have hL : UB {P} (fun (_ : PI T) (_ : Ω T) => l) :=
      UB.const hP1 (c := fun _ => l) (C := |l|) fun _ => le_rfl
    refine (hc.mul ((((hx.cmul hP1 4).mul hL).neg hP1).sub hP1 (hd.cmul hP1 (2 * l)))).add
      (hR.mul (((((hd.cmul hP1 3).mul (he.pow hP1 2)).mul hL).neg hP1).add
        (((he.cmul hP1 3).mul (hL.pow hP1 2)).mul hδ)))
  have hU3 : UB {P} (fun p ω => (n.choose 2 : ℝ) * y p ω ^ (n - 2) * l ^ 2 -
      Rn n (y p ω) (d p ω * (2 * x p ω + d p ω) - l * δ p) * l ^ 3 * δ p) := by
    have hL : UB {P} (fun (_ : PI T) (_ : Ω T) => l) :=
      UB.const hP1 (c := fun _ => l) (C := |l|) fun _ => le_rfl
    exact (hc.mul (hL.pow hP1 2)).sub hP1 ((hR.mul (hL.pow hP1 3)).mul hδ)
  let w : TT T → Ω T → ℝ := fun u ω =>
    n * ((B u ω - B s ω) ^ 2 + l * (μU t - μU u)) ^ (n - 1) +
      4 * (B u ω - B s ω) ^ 2 *
        ((n.choose 2 : ℝ) * ((B u ω - B s ω) ^ 2 + l * (μU t - μU u)) ^ (n - 2))
  have hwNA : NA {P} μU s w :=
    ((NA.const hP1 (n : ℝ)).mul ((yN_NA hT.le hμ hP1 n s t).pow hP1 (n - 1))).add
      (((NA.const hP1 4).mul ((NA.X hP1 hT.le).pow hP1 2)).mul
        ((NA.const hP1 (n.choose 2 : ℝ)).mul ((yN_NA hT.le hμ hP1 n s t).pow hP1 (n - 2))))
  have lim1 := mart_part hT.le hμ hPG hA h w hwNA.ub hwNA.ad
  have lim2 := err_part hT.le hμ hPG h hU1 hU2 hU3
  have lim0 : Tendsto (fun N => NP P (fun ω => ‖RS h (psiN n μU s t) N ω - g ω‖ₑ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) fun N => by
      dsimp only
      rw [cap_eq]; exact (NP_le_nE hP _).trans (nE_le_capE _)
  have hgm : ∀ N j, gr h N j ≤ gr h N (j+1) := fun N j => gr_mono h N (Nat.le_succ j)
  have hξm : AEStronglyMeasurable (fun ω => (B t ω - B s ω) ^ (2 * n) -
      (g ω + (l * (μU t - μU s)) ^ n)) P :=
    (hξL.sub (hgL.add (InL.const _))).aesm fun A hA => hA.null hP
  have hgP : AEMeasurable g P := (hgL.aesm fun A hA => hA.null hP).aemeasurable
  -- pathwise inequality
  have hpath : ∀ N : ℕ, 0 < N → ∀ᵐ ω ∂P, (B t ω - B s ω) ^ (2 * n) ≤ (l * (μU t - μU s)) ^ n +
      (RS h (psiN n μU s t) N ω + ∑ j ∈ Finset.range N, w (gr h N j) ω *
        ((B (gr h N (j+1)) ω - B (gr h N j) ω) ^ 2 - (A (gr h N (j+1)) ω - A (gr h N j) ω)) +
      ∑ j ∈ Finset.range N,
        ((fun p ω => (n.choose 2 : ℝ) * y p ω ^ (n - 2) * (4 * x p ω + d p ω) +
            Rn n (y p ω) (d p ω * (2 * x p ω + d p ω) - l * δ p) * (2 * x p ω + d p ω) ^ 3)
              ⟨(gr h N j, gr h N (j+1)), gr_mono h N (Nat.le_succ j)⟩ ω *
          (B (gr h N (j+1)) ω - B (gr h N j) ω) ^ 3 +
        (fun p ω => (n.choose 2 : ℝ) * y p ω ^ (n - 2) *
          (-(4 * x p ω * l) - 2 * l * d p ω) +
            Rn n (y p ω) (d p ω * (2 * x p ω + d p ω) - l * δ p) *
            (-(3 * d p ω * (2 * x p ω + d p ω) ^ 2 * l) + 3 * (2 * x p ω + d p ω) * l ^ 2 * δ p))
              ⟨(gr h N j, gr h N (j+1)), gr_mono h N (Nat.le_succ j)⟩ ω *
          (B (gr h N (j+1)) ω - B (gr h N j) ω) * (μU (gr h N (j+1)) - μU (gr h N j)) +
        (fun p ω => (n.choose 2 : ℝ) * y p ω ^ (n - 2) * l ^ 2 -
            Rn n (y p ω) (d p ω * (2 * x p ω + d p ω) - l * δ p) * l ^ 3 * δ p)
              ⟨(gr h N j, gr h N (j+1)), gr_mono h N (Nat.le_succ j)⟩ ω *
          (μU (gr h N (j+1)) - μU (gr h N j)) ^ 2)) := by
    intro N hN
    filter_upwards [hA.incr] with ω hω
    let F : ℕ → ℝ := fun j => ((B (gr h N j) ω - B s ω) ^ 2 + l * (μU t - μU (gr h N j))) ^ n
    have hF0 : F 0 = (l * (μU t - μU s)) ^ n := by simp only [F, gr_zero]; ring_nf
    have hFN : F N = (B t ω - B s ω) ^ (2 * n) := by
      simp only [F, gr_last h hN le_rfl]; rw [pow_mul]; ring_nf
    rw [← hF0, ← hFN, ← sub_le_iff_le_add', ← Finset.sum_range_sub F, RS, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hδj := sub_nonneg.2 (dist_le μU (hgm N j))
    have hmj : 0 ≤ μU t - μU (gr h N j) := sub_nonneg.2 (dist_le μU (gr_le h N j))
    have h1 := ito_alg n hn l (B (gr h N j) ω - B s ω) (B (gr h N (j+1)) ω - B (gr h N j) ω)
      (μU t - μU (gr h N j)) (μU (gr h N (j+1)) - μU (gr h N j)) hl hmj hδj
    have e1 : ((B (gr h N j) ω - B s ω + (B (gr h N (j+1)) ω - B (gr h N j) ω)) ^ 2 +
        l * (μU t - μU (gr h N j) - (μU (gr h N (j+1)) - μU (gr h N j)))) ^ n = F (j+1) := by
      simp only [F]; congr 1; ring
    rw [e1] at h1
    have hw0 : 0 ≤ w (gr h N j) ω := by
      have : 0 ≤ (B (gr h N j) ω - B s ω) ^ 2 + l * (μU t - μU (gr h N j)) := by positivity
      simp only [w]; positivity
    have h2 : w (gr h N j) ω * ((B (gr h N (j+1)) ω - B (gr h N j) ω) ^ 2 -
        (μU (gr h N (j+1)) - μU (gr h N j))) ≤ w (gr h N j) ω *
        ((B (gr h N (j+1)) ω - B (gr h N j) ω) ^ 2 - (A (gr h N (j+1)) ω - A (gr h N j) ω)) := by
      refine mul_le_mul_of_nonneg_left ?_ hw0
      linarith [(hω _ _ (hgm N j)).2]
    have h3 : psiN n μU s t (gr h N j) ω = 2 * n * (B (gr h N j) ω - B s ω) *
        ((B (gr h N j) ω - B s ω) ^ 2 + l * (μU t - μU (gr h N j))) ^ (n - 1) := rfl
    simp only [x, d, δ, y]
    simp only [w] at h2 ⊢
    rw [h3]
    linarith [h1, h2]
  -- conclusion
  have hzero : NP P (fun ω => ‖max ((B t ω - B s ω) ^ (2 * n) -
      (g ω + (l * (μU t - μU s)) ^ n)) 0‖ₑ) = 0 := by
    have hsum := (lim0.add lim1).add lim2
    simp only [add_zero] at hsum
    refine le_antisymm (ge_of_tendsto hsum ?_) bot_le
    filter_upwards [eventually_gt_atTop 0] with N hN
    refine le_trans (NP_mono_ae ?_) (le_trans (NP_add_le (f := fun ω => ‖RS h (psiN n μU s t) N ω - g ω‖ₑ +
      ‖∑ j ∈ Finset.range N, w (gr h N j) ω *
        ((B (gr h N (j+1)) ω - B (gr h N j) ω) ^ 2 - (A (gr h N (j+1)) ω - A (gr h N j) ω))‖ₑ) ?_ ?_)
      (add_le_add (NP_add_le ?_ ?_) le_rfl))
    · filter_upwards [hpath N hN] with ω hω
      rw [Real.enorm_of_nonneg (le_max_right _ _)]
      simp only [Real.enorm_eq_ofReal_abs]
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
        ← ENNReal.ofReal_add (by positivity) (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal (max_le ?_ (by positivity))
      refine le_trans ?_ (add_le_add (add_le_add (le_abs_self _) (le_abs_self _)) (le_abs_self _))
      linarith [hω]
    · refine ((RS_cont h (psiN_NA hT.le hμ hP1 n s t).cont N).measurable.aemeasurable.sub
        hgP).enorm.add (g := fun ω => ‖∑ j ∈ Finset.range N, w (gr h N j) ω *
        ((B (gr h N (j+1)) ω - B (gr h N j) ω) ^ 2 - (A (gr h N (j+1)) ω - A (gr h N j) ω))‖ₑ) ?_
      · refine (Finset.aemeasurable_fun_sum _ fun j _ => ?_).enorm
        exact (hwNA.cont _).measurable.aemeasurable.mul
          (((((measurable_B _).sub (measurable_B _)).pow_const 2).aemeasurable).sub
            (((hA.ad _).mono ((canonFilt T).le _) le_rfl).sub
              ((hA.ad _).mono ((canonFilt T).le _) le_rfl)).aemeasurable)
    · refine (Finset.aemeasurable_fun_sum _ fun j _ => ?_).enorm
      have hmB : Measurable fun ω : Ω T => B (gr h N (j+1)) ω - B (gr h N j) ω :=
        (measurable_B _).sub (measurable_B _)
      exact (((hU1.1 _ P rfl).mul (hmB.pow_const 3).aemeasurable).add
        (((hU2.1 _ P rfl).mul hmB.aemeasurable).mul_const _)).add ((hU3.1 _ P rfl).mul_const _)
    · exact ((RS_cont h (psiN_NA hT.le hμ hP1 n s t).cont N).measurable.aemeasurable.sub hgP).enorm
    · refine (Finset.aemeasurable_fun_sum _ fun j _ => ?_).enorm
      exact (hwNA.cont _).measurable.aemeasurable.mul
        (((((measurable_B _).sub (measurable_B _)).pow_const 2).aemeasurable).sub
          (((hA.ad _).mono ((canonFilt T).le _) le_rfl).sub
            ((hA.ad _).mono ((canonFilt T).le _) le_rfl)).aemeasurable)
  filter_upwards [ae_of_NP_zero (hξm.sup aestronglyMeasurable_const) hzero] with ω hω
  have := max_eq_right_iff.1 hω
  linarith

end ito

end UncertainPricing.Superrep

namespace UncertainPricing.Superrep

open MeasureTheory Filter Topology BoundedContinuousFunction
open scoped ENNReal

section uniq

variable {T : ℝ} {Ps : Set (Measure (Ω T))} {μU : StieltjesFunction ℝ}

lemma phi_ineq (y h : ℝ) :
    √(1 + (y + h) ^ 2) ≤ √(1 + y ^ 2) + y / √(1 + y ^ 2) * h + min (h ^ 2) (2 * |h|) := by
  set r := √(1 + y ^ 2) with hr
  set q := √(1 + (y + h) ^ 2) with hq
  have hr2 : r ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hq2 : q ^ 2 = 1 + (y + h) ^ 2 := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hr1 : 1 ≤ r := by nlinarith [sq_nonneg y]
  have hrp : 0 < r := by linarith
  have hyr : |y| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  have e1 : y / r * h * r = y * h := by field_simp
  rw [← sub_le_iff_le_add', le_min_iff]
  constructor
  · have h1 : (q - (r + y / r * h)) * r ≤ h ^ 2 * r := by
      have : (q - (r + y / r * h)) * r = q * r - r ^ 2 - y * h := by rw [← e1]; ring
      rw [this]
      nlinarith [sq_nonneg (q - r), sq_nonneg h]
    exact le_of_mul_le_mul_right h1 hrp
  · have h1 : q ≤ r + |h| := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [hq2]
      have h2 : y * h ≤ r * |h| := by
        calc y * h ≤ |y * h| := le_abs_self _
          _ = |y| * |h| := abs_mul _ _
          _ ≤ _ := by gcongr
      have h3 := sq_abs h
      nlinarith
    have h2 : -|h| ≤ y / r * h := by
      have : |y / r * h| ≤ |h| := by
        rw [abs_mul, abs_div, abs_of_pos hrp]
        have : |y| / r ≤ 1 := by rw [div_le_one hrp]; exact hyr
        nlinarith [abs_nonneg h]
      exact (abs_le.1 this).1
    linarith

lemma QV_unique (hT : 0 ≤ T) {P : Measure (Ω T)} (hP : Good μU P) {A A' : TT T → Ω T → ℝ}
    (hA : IsQuadVar P A) (hA' : IsQuadVar P A') (t : TT T) : ∀ᵐ ω ∂P, A' t ω = A t ω := by
  haveI := hP.prob
  have hz0 := Set.left_mem_Icc.2 hT
  let z : TT T := ⟨0, hz0⟩
  have hzt : z ≤ t := t.2.1
  let N : TT T → Ω T → ℝ := (fun t ω => B t ω ^ 2 - A t ω) - (fun t ω => B t ω ^ 2 - A' t ω)
  have hN : Martingale N (canonFilt T) P := hA.2.2.sub hA'.2.2
  have hNe : ∀ u ω, N u ω = A' u ω - A u ω := fun u ω => by simp [N]
  have hiA : ∀ {A : TT T → Ω T → ℝ}, IsQuadVar P A → ∀ u, Integrable (A u) P := by
    intro A hA u
    refine ((hP.memLp u).integrable_sq.sub (hA.2.2.integrable u)).congr
      (Eventually.of_forall fun ω => ?_)
    simp
  have hV : Integrable (fun ω => A' t ω + A t ω) P := (hiA hA' t).add (hiA hA t)
  let h : ℕ → ℕ → Ω T → ℝ := fun M j ω => N (gr hzt M (j+1)) ω - N (gr hzt M j) ω
  let Z : ℕ → ℕ → Ω T → ℝ := fun M j ω => N (gr hzt M j) ω / √(1 + N (gr hzt M j) ω ^ 2)
  let f : ℕ → Ω T → ℝ := fun M ω => ∑ j ∈ Finset.range M, min (h M j ω ^ 2) (2 * |h M j ω|)
  have hNad : ∀ u, Measurable[canonFilt T u] (N u) := fun u => (hN.1 u).measurable
  have hNm : ∀ u, Measurable (N u) := fun u => (hNad u).mono ((canonFilt T).le u) le_rfl
  have hhm : ∀ M j, Measurable (h M j) := fun M j => (hNm _).sub (hNm _)
  have hfm : ∀ M, Measurable (f M) := fun M => Finset.measurable_sum _ fun j _ =>
    ((hhm M j).pow_const 2).min ((continuous_abs.measurable.comp (hhm M j)).const_mul 2)
  have hf0 : ∀ M ω, 0 ≤ f M ω := fun M ω => Finset.sum_nonneg fun j _ =>
    le_min (sq_nonneg _) (by positivity)
  -- pathwise facts
  have hvar : ∀ᵐ ω ∂P, ∀ M : ℕ, 0 < M → ∑ j ∈ Finset.range M, |h M j ω| ≤ A' t ω + A t ω := by
    filter_upwards [hA.2.1, hA'.2.1] with ω h1 h2 M hM
    have hs : ∀ j, |h M j ω| ≤ (A' (gr hzt M (j+1)) ω - A' (gr hzt M j) ω) +
        (A (gr hzt M (j+1)) ω - A (gr hzt M j) ω) := by
      intro j
      have m1 := h1.2.1 (gr_mono hzt M (Nat.le_succ j))
      have m2 := h2.2.1 (gr_mono hzt M (Nat.le_succ j))
      dsimp only at m1 m2
      simp only [h, hNe]
      rw [abs_le]; constructor <;> linarith
    refine (Finset.sum_le_sum fun j _ => hs j).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_range_sub (fun j => A' (gr hzt M j) ω),
      Finset.sum_range_sub (fun j => A (gr hzt M j) ω), gr_last hzt hM le_rfl, gr_zero]
    have z1 : A z ω = 0 := h1.2.2 hz0
    have z2 : A' z ω = 0 := h2.2.2 hz0
    rw [z1, z2]; simp
  have hfb : ∀ M, ∀ᵐ ω ∂P, ‖f M ω‖ ≤ 2 * (A' t ω + A t ω) := by
    intro M
    filter_upwards [hvar, hA.2.1, hA'.2.1] with ω h1 h2 h3
    rw [Real.norm_of_nonneg (hf0 M ω)]
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp only [f, Finset.range_zero, Finset.sum_empty]
      have z1 : A z ω = 0 := h2.2.2 hz0
      have z2 : A' z ω = 0 := h3.2.2 hz0
      have m1 := h2.2.1 hzt
      have m2 := h3.2.1 hzt
      dsimp only at m1 m2
      rw [z1] at m1; rw [z2] at m2; linarith
    · calc f M ω ≤ ∑ j ∈ Finset.range M, 2 * |h M j ω| :=
            Finset.sum_le_sum fun j _ => min_le_right _ _
        _ ≤ _ := by rw [← Finset.mul_sum]; linarith [h1 M hM]
  have hflim : ∀ᵐ ω ∂P, Tendsto (fun M => f M ω) atTop (𝓝 0) := by
    filter_upwards [hvar, hA.2.1, hA'.2.1] with ω h1 h2 h3
    have hV0 : 0 ≤ A' t ω + A t ω :=
      (Finset.sum_nonneg fun j _ => abs_nonneg _).trans (h1 1 one_pos)
    have hcN : Continuous fun u => N u ω := by simp_rw [hNe]; exact h3.1.sub h2.1
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hη : 0 < ε / (A' t ω + A t ω + 1) := by positivity
    obtain ⟨M0, hM0⟩ := eventually_atTop.1 (eventually_mod hzt hcN hη)
    refine ⟨max M0 1, fun M hM => ?_⟩
    have hM1 : 0 < M := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hM)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf0 M ω)]
    calc f M ω ≤ ∑ j ∈ Finset.range M, ε / (A' t ω + A t ω + 1) * |h M j ω| := by
          refine Finset.sum_le_sum fun j _ => (min_le_left _ _).trans ?_
          have := hM0 M ((le_max_left _ _).trans hM) _ _ (gr_step hzt M j)
          rw [abs_sub_comm] at this
          rw [← sq_abs, sq]
          exact mul_le_mul_of_nonneg_right this.le (abs_nonneg _)
      _ ≤ ε / (A' t ω + A t ω + 1) * (A' t ω + A t ω) := by
          rw [← Finset.mul_sum]; gcongr; exact h1 M hM1
      _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  have hfi : ∀ M, Integrable (f M) P := fun M =>
    (hV.const_mul 2).mono' (hfm M).aestronglyMeasurable (hfb M)
  have hlim : Tendsto (fun M => ∫ ω, f M ω ∂P) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (fun ω => 2 * (A' t ω + A t ω))
      (fun M => (hfm M).aestronglyMeasurable) (hV.const_mul 2) hfb hflim
    simpa using this
  have hsq1 : ∀ x : ℝ, 1 ≤ √(1 + x ^ 2) := fun x => by
    rw [Real.one_le_sqrt]; nlinarith [sq_nonneg x]
  have hφi : Integrable (fun ω => √(1 + N t ω ^ 2)) P := by
    refine ((integrable_const (1:ℝ)).add (hN.integrable t).abs).mono'
      ((((hNm t).pow_const 2).const_add 1).sqrt).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_iff.2 ⟨by simp only [Pi.add_apply]; positivity, ?_⟩
    simp only [Pi.add_apply]
    nlinarith [sq_abs (N t ω), abs_nonneg (N t ω)]
  have hZb : ∀ M j ω, ‖Z M j ω‖ ≤ 1 := by
    intro M j ω
    simp only [Z]
    rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      div_le_one (lt_of_lt_of_le one_pos (hsq1 _)), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have hZm : ∀ M j, Measurable[canonFilt T (gr hzt M j)] (Z M j) := by
    intro M j
    have hc : Continuous fun x : ℝ => x / √(1 + x ^ 2) := by
      refine continuous_id.div (by fun_prop) fun x => ?_
      exact (lt_of_lt_of_le one_pos (hsq1 x)).ne'
    exact hc.measurable.comp (hNad _)
  have hZi : ∀ M j, Integrable (fun ω => Z M j ω * h M j ω) P := fun M j =>
    ((hN.integrable _).sub (hN.integrable _)).bdd_mul (c := 1)
      ((hZm M j).mono ((canonFilt T).le _) le_rfl).aestronglyMeasurable
      (Eventually.of_forall (hZb M j))
  have hZ0 : ∀ M j, ∫ ω, Z M j ω * h M j ω ∂P = 0 := fun M j =>
    mart_orth hN (gr_mono hzt M (Nat.le_succ j)) (hZm M j) (hZi M j)
  have hmain : ∀ M : ℕ, 0 < M → ∫ ω, √(1 + N t ω ^ 2) ∂P ≤ 1 + ∫ ω, f M ω ∂P := by
    intro M hM
    have hSi : Integrable (fun ω => ∑ j ∈ Finset.range M, Z M j ω * h M j ω) P :=
      integrable_finset_sum _ fun j _ => hZi M j
    have h1 : ∀ᵐ ω ∂P, √(1 + N t ω ^ 2) ≤
        1 + (∑ j ∈ Finset.range M, Z M j ω * h M j ω + f M ω) := by
      filter_upwards [hA.2.1, hA'.2.1] with ω h1 h2
      have z1 : A z ω = 0 := h1.2.2 hz0
      have z2 : A' z ω = 0 := h2.2.2 hz0
      have hs := Finset.sum_range_sub (fun j => √(1 + N (gr hzt M j) ω ^ 2)) M
      rw [gr_last hzt hM le_rfl, gr_zero, hNe z, z1, z2] at hs
      simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        Real.sqrt_one] at hs
      rw [← sub_le_iff_le_add', ← hs, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have := phi_ineq (N (gr hzt M j) ω) (h M j ω)
      have e : N (gr hzt M j) ω + h M j ω = N (gr hzt M (j+1)) ω := by simp only [h]; ring
      rw [e] at this
      simp only [Z]; linarith
    have hi2 : Integrable (fun ω => ∑ j ∈ Finset.range M, Z M j ω * h M j ω + f M ω) P :=
      hSi.add (hfi M)
    refine (integral_mono_ae hφi ((integrable_const 1).add hi2) h1).trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const 1) hi2, integral_add hSi (hfi M),
      integral_finset_sum _ fun j _ => hZi M j, Finset.sum_eq_zero fun j _ => hZ0 M j]
    simp
  have hle : ∫ ω, √(1 + N t ω ^ 2) ∂P ≤ 1 := by
    have h2 := hlim.const_add 1
    rw [add_zero] at h2
    exact ge_of_tendsto h2 ((eventually_gt_atTop 0).mono hmain)
  have hi3 : Integrable (fun ω => √(1 + N t ω ^ 2) - 1) P := hφi.sub (integrable_const 1)
  have hz : ∫ ω, (√(1 + N t ω ^ 2) - 1) ∂P = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun ω => sub_nonneg.2 (hsq1 _))
    rw [integral_sub hφi (integrable_const 1)]; simpa using hle
  rw [integral_eq_zero_iff_of_nonneg (fun ω => sub_nonneg.2 (hsq1 _)) hi3] at hz
  filter_upwards [hz] with ω hω
  have h1 : √(1 + N t ω ^ 2) = 1 := by simpa [sub_eq_zero] using hω
  rw [Real.sqrt_eq_one] at h1
  have h2 : N t ω = 0 := by
    have : N t ω ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  rw [hNe] at h2; linarith

end uniq

section cell

variable {T : ℝ} {Ps : Set (Measure (Ω T))} {μU : StieltjesFunction ℝ}

lemma RS_one {s t : TT T} (h : s ≤ t) {N : ℕ} (hN : 0 < N) (ω : Ω T) :
    RS h (psiN 1 μU s t) N ω = (B t ω - B s ω) ^ 2 -
      ∑ j ∈ Finset.range N, (B (gr h N (j+1)) ω - B (gr h N j) ω) ^ 2 := by
  have hs := Finset.sum_range_sub (fun j => (B (gr h N j) ω - B s ω) ^ 2) N
  rw [gr_last h hN le_rfl, gr_zero] at hs
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hs
  rw [← hs, RS, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [psiN, Nat.sub_self, pow_zero, Nat.cast_one]
  ring

lemma InL.exists_meas {f : Ω T → ℝ} (hf : InL Ps f) :
    ∃ f' : Ω T → ℝ, Measurable f' ∧ QS Ps (fun ω => f ω = f' ω) := by
  obtain ⟨φ, _, hφ⟩ := hf.exists_ae
  let C : Set (Ω T) := {ω | ∃ x, Tendsto (fun n => φ n ω) atTop (𝓝 x)}
  have hC : MeasurableSet C := measurableSet_exists_tendsto fun n => (φ n).continuous.measurable
  classical
  let f' : Ω T → ℝ := fun ω => if h : ω ∈ C then h.choose else 0
  have hlim : ∀ ω, Tendsto (fun n => C.indicator (φ n) ω) atTop (𝓝 (f' ω)) := by
    intro ω
    by_cases h : ω ∈ C
    · simp only [Set.indicator_of_mem h, f', dif_pos h]; exact h.choose_spec
    · simp only [Set.indicator_of_notMem h, f', dif_neg h]; exact tendsto_const_nhds
  refine ⟨f', measurable_of_tendsto_metrizable
    (fun n => (φ n).continuous.measurable.indicator hC) (tendsto_pi_nhds.2 hlim), ?_⟩
  refine hφ.mono fun ω hω => ?_
  have h : ω ∈ C := ⟨_, hω⟩
  have := hlim ω
  simp only [Set.indicator_of_mem h] at this
  exact tendsto_nhds_unique hω this

lemma cap_congr_qs {f g : Ω T → ℝ} (h : QS Ps (fun ω => f ω = g ω)) : cap Ps f = cap Ps g := by
  rw [cap_eq, cap_eq]
  exact le_antisymm (capE_le_of_qs (h.mono fun ω h => by rw [h]))
    (capE_le_of_qs (h.mono fun ω h => by rw [h]))

lemma IsInt.congr_qs {a b : TT T} {H : ℝ → Ω T → ℝ} {g g' : Ω T → ℝ} (h : IsInt Ps μU a b H g)
    (hg : QS Ps (fun ω => g ω = g' ω)) : IsInt Ps μU a b H g' :=
  ⟨h.meas, fun ε hε => by
    obtain ⟨l, h1, h2, h3⟩ := h.appr ε hε
    refine ⟨l, h1, h2, ?_⟩
    rwa [← cap_congr_qs (f := fun ω => Lint l ω - g ω) (hg.mono fun ω h => by rw [h])]⟩

/-- the compensated square on `[s,t]` -/
theorem CELL (hT : 0 < T) (hμ : Continuous μU) (hPs : ∀ P ∈ Ps, Good μU P)
    (hQV : ∀ P ∈ Ps, ∃ A, QV μU P A) {s t : TT T} (h : s ≤ t) :
    ∃ g, Measurable g ∧ IsInt Ps μU s t (Hof hT.le s t (psiN 1 μU s t)) g ∧
      Tendsto (fun N => cap Ps (fun ω => RS h (psiN 1 μU s t) N ω - g ω)) atTop (𝓝 0) ∧
      (∀ P ∈ Ps, ∀ A, QV μU P A → ∀ᵐ ω ∂P, (B t ω - B s ω) ^ 2 - g ω = A t ω - A s ω) ∧
      QS Ps (fun ω => 0 ≤ (B t ω - B s ω) ^ 2 - g ω ∧ (B t ω - B s ω) ^ 2 - g ω ≤ μU t - μU s) := by
  obtain ⟨g0, hg0, hlim0, _⟩ := ITO hT hμ hPs hQV le_rfl h
  obtain ⟨g, hgm, hgq⟩ := (hg0.inL hPs hT.le).exists_meas
  have hg := hg0.congr_qs hgq
  have hlim : Tendsto (fun N => cap Ps (fun ω => RS h (psiN 1 μU s t) N ω - g ω)) atTop (𝓝 0) := by
    refine hlim0.congr fun N => cap_congr_qs (hgq.mono fun ω h => by rw [h])
  have hBub := UB_B hT.le hPs
  have hL : InL Ps (fun ω => (B t ω - B s ω) ^ 2 - g ω) :=
    (InL.of_ub hPs (((continuous_B t).sub (continuous_B s)).pow _)
      (((hBub.comp fun _ : Unit => t).sub hPs (hBub.comp fun _ => s)).pow hPs _)).sub
      (hg.inL hPs hT.le)
  have hA : ∀ P ∈ Ps, ∀ A, QV μU P A →
      ∀ᵐ ω ∂P, (B t ω - B s ω) ^ 2 - g ω = A t ω - A s ω := by
    intro P hP A hA
    have hPG := hPs P hP
    have hP1 := good_single hPG
    have lim1 := mart_part hT.le hμ hPG hA h (fun _ _ => 1) (NA.const (μU := μU) (s := s) hP1 1).ub
      fun u _ => measurable_const
    have lim0 : Tendsto (fun N => NP P (fun ω => ‖RS h (psiN 1 μU s t) N ω - g ω‖ₑ)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) fun N => by
        dsimp only
        rw [cap_eq]; exact (NP_le_nE hP _).trans (nE_le_capE _)
    have hAm : ∀ u, Measurable (A u) := fun u => (hA.ad u).mono ((canonFilt T).le _) le_rfl
    have hz : NP P (fun ω => ‖(B t ω - B s ω) ^ 2 - g ω - (A t ω - A s ω)‖ₑ) = 0 := by
      have hsum := lim0.add lim1
      rw [add_zero] at hsum
      refine le_antisymm (ge_of_tendsto hsum ?_) bot_le
      filter_upwards [eventually_gt_atTop 0] with N hN
      refine le_trans (NP_mono fun ω => ?_) (NP_add_le ?_ ?_)
      · refine le_trans (le_of_eq ?_) (enorm_add_le _ _)
        congr 1
        rw [RS_one h hN]
        have e1 := Finset.sum_range_sub (fun j => A (gr h N j) ω) N
        rw [gr_last h hN le_rfl, gr_zero] at e1
        simp_rw [one_mul]
        rw [Finset.sum_sub_distrib, e1]; ring
      · exact ((RS_cont h (psiN_NA hT.le hμ hP1 1 s t).cont N).measurable.sub hgm).enorm.aemeasurable
      · refine (Finset.measurable_sum _ fun j _ => ?_).enorm.aemeasurable
        exact ((((measurable_B _).sub (measurable_B _)).pow_const 2).sub
          ((hAm _).sub (hAm _))).const_mul 1
    have hm : Measurable (fun ω => (B t ω - B s ω) ^ 2 - g ω - (A t ω - A s ω)) :=
      ((((measurable_B t).sub (measurable_B s)).pow_const 2).sub hgm).sub ((hAm _).sub (hAm _))
    filter_upwards [ae_of_NP_zero hm.aestronglyMeasurable hz] with ω hω
    linarith
  refine ⟨g, hgm, hg, hlim, hA, ?_⟩
  refine QS.and (InL.qs_le (InL.const 0) hL fun P hP => ?_)
    (InL.qs_le hL (InL.const _) fun P hP => ?_)
  · obtain ⟨A, hAq⟩ := hQV P hP
    filter_upwards [hA P hP A hAq, hAq.incr] with ω h1 h2
    rw [h1]; exact (h2 s t h).1
  · obtain ⟨A, hAq⟩ := hQV P hP
    filter_upwards [hA P hP A hAq, hAq.incr] with ω h1 h2
    rw [h1]; exact (h2 s t h).2

end cell

end UncertainPricing.Superrep

namespace UncertainPricing.Superrep

open MeasureTheory Filter Topology BoundedContinuousFunction
open scoped ENNReal

section umul

variable {T : ℝ} {Ps : Set (Measure (Ω T))} {μU : StieltjesFunction ℝ}

lemma nH_le_of_sup (hT : 0 ≤ T) {P : Measure (Ω T)} [IsProbabilityMeasure P] {H : ℝ → Ω T → ℝ}
    (hm : Measurable (fun z : ℝ × Ω T => H z.1 z.2)) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ u, NP P (fun ω => ‖H u ω‖ₑ) ≤ ENNReal.ofReal δ) :
    nH P μU H ≤ ENNReal.ofReal (δ * √(μU T - μU 0)) := by
  have hD : 0 ≤ μU T - μU 0 := sub_nonneg.2 (μU.mono hT)
  unfold nH
  rw [lintegral_lintegral_swap (((hm.comp measurable_swap).enorm.pow_const 2).aemeasurable)]
  calc _ ≤ (∫⁻ _ in Set.Ioc (0:ℝ) T, ENNReal.ofReal δ ^ 2 ∂μU.measure) ^ (1 / 2 : ℝ) := by
        gcongr with u
        rw [← NP_sq (fun ω => ‖H u ω‖ₑ)]
        gcongr; exact h u
    _ = _ := by
        rw [setLIntegral_const, StieltjesFunction.measure_Ioc,
          ← ENNReal.ofReal_pow hδ, ← ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
          Real.sqrt_mul (by positivity), Real.sqrt_sq hδ]

lemma clip_lip (R x y : ℝ) : |clip R x - clip R y| ≤ |x - y| := by
  unfold clip
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  exact (abs_min_sub_min_le_max _ _ _ _).trans (by simp)

lemma NP_prod_small {P : Measure (Ω T)} {x E W : Ω T → ℝ} (hx : AEMeasurable x P)
    (hE : AEMeasurable E P) (hW : AEMeasurable W P) {R : ℝ} (hR : 0 < R) {η K1 K2 : ℝ}
    (hη : 0 ≤ η) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (h1 : NP P (fun ω => ‖x ω - E ω‖ₑ) ≤ ENNReal.ofReal η)
    (h2 : NP P (fun ω => ‖W ω ^ 2‖ₑ) ≤ ENNReal.ofReal K1)
    (h3 : NP P (fun ω => ‖E ω ^ 2 * W ω‖ₑ) ≤ ENNReal.ofReal K2) :
    NP P (fun ω => ‖(clip R (x ω) - E ω) * W ω‖ₑ) ≤ ENNReal.ofReal (√(2 * R * η * K1) + K2 / R) := by
  have hc : Measurable (clip R) := (clip_cont R).measurable
  have hcx : AEMeasurable (fun ω => clip R (x ω)) P := hc.comp_aemeasurable hx
  have hcE : AEMeasurable (fun ω => clip R (E ω)) P := hc.comp_aemeasurable hE
  have e1 : ∀ ω, (clip R (x ω) - E ω) * W ω =
      (clip R (x ω) - clip R (E ω)) * W ω + (clip R (E ω) - E ω) * W ω := fun ω => by ring
  simp_rw [e1]
  rw [ENNReal.ofReal_add (Real.sqrt_nonneg _) (by positivity)]
  refine ((NP_mono fun ω => enorm_add_le _ _).trans (NP_add_le ((hcx.sub hcE).mul hW).enorm
    ((hcE.sub hE).mul hW).enorm)).trans (add_le_add ?_ ?_)
  · have h4 : ∫⁻ ω, ‖(clip R (x ω) - clip R (E ω)) * W ω‖ₑ ^ (2:ℝ) ∂P ≤
        ENNReal.ofReal (2 * R * η * K1) := by
      calc _ ≤ ∫⁻ ω, ENNReal.ofReal (2 * R) * (((fun ω => ‖x ω - E ω‖ₑ) * fun ω => ‖W ω ^ 2‖ₑ) ω) ∂P := by
            refine lintegral_mono fun ω => ?_
            rw [Pi.mul_apply, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs,
              Real.enorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _),
              ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [abs_mul, mul_pow, sq_abs (W ω), abs_of_nonneg (sq_nonneg (W ω)), ← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have a1 := clip_lip R (x ω) (E ω)
            have a2 : |clip R (x ω) - clip R (E ω)| ≤ 2 * R := by
              have b1 := abs_le.1 (clip_abs hR.le (x ω))
              have b2 := abs_le.1 (clip_abs hR.le (E ω))
              rw [abs_le]; constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
            rw [sq]; exact mul_le_mul a2 a1 (abs_nonneg _) (by positivity)
        _ = ENNReal.ofReal (2 * R) * ∫⁻ ω, ((fun ω => ‖x ω - E ω‖ₑ) * fun ω => ‖W ω ^ 2‖ₑ) ω ∂P :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (2 * R) * (NP P (fun ω => ‖x ω - E ω‖ₑ) * NP P (fun ω => ‖W ω ^ 2‖ₑ)) := by
            gcongr
            exact ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two
              (hx.sub hE).enorm (hW.pow_const 2).enorm
        _ ≤ ENNReal.ofReal (2 * R) * (ENNReal.ofReal η * ENNReal.ofReal K1) := by gcongr
        _ = _ := by
            rw [← ENNReal.ofReal_mul hη, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    unfold NP
    refine (ENNReal.rpow_le_rpow h4 (by norm_num)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.sqrt_eq_rpow]
  · calc _ ≤ NP P (fun ω => ENNReal.ofReal (1 / R) * ‖E ω ^ 2 * W ω‖ₑ) := NP_mono fun ω => by
          rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          change |(clip R (E ω) - E ω) * W ω| ≤ _
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (E ω)), ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ((clip_err hR _).trans (le_of_eq (by ring))) (abs_nonneg _)
      _ = ENNReal.ofReal (1 / R) * NP P (fun ω => ‖E ω ^ 2 * W ω‖ₑ) :=
          NP_const_mul _ ENNReal.ofReal_ne_top _
      _ ≤ ENNReal.ofReal (1 / R) * ENNReal.ofReal K2 := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

lemma clip_tendsto {y : ℕ → ℝ} {a : ℝ} (h : Tendsto y atTop (𝓝 a)) :
    Tendsto (fun m : ℕ => clip ((m : ℝ) + 1) (y m)) atTop (𝓝 a) := by
  have h1 : Tendsto (fun m : ℕ => y m ^ 2 * (1 / ((m : ℝ) + 1))) atTop (𝓝 (a ^ 2 * 0)) :=
    (h.pow 2).mul tendsto_one_div_add_atTop_nhds_zero_nat
  rw [mul_zero] at h1
  have h2 : Tendsto (fun m : ℕ => clip ((m : ℝ) + 1) (y m) - y m) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun m => ?_) h1
    rw [Real.norm_eq_abs]
    exact (clip_err (by positivity) _).trans (le_of_eq (by ring))
  simpa using h2.add h

/-- multiplication of a stochastic integral by an unbounded past-measurable factor -/
theorem UMUL (hT : 0 < T) (hPs : ∀ P ∈ Ps, Good μU P) {a b : TT T}
    {H : ℝ → Ω T → ℝ} {g : Ω T → ℝ} (hg : IsInt Ps μU a b H g) (hH : UB Ps H)
    {E : Ω T → ℝ} (hEm : Measurable E) (hE : UB Ps (fun _ : Unit => E)) {x : ℕ → Ω T → ℝ}
    (hxc : ∀ n, Continuous (x n)) (hxm : ∀ n, Measurable[canonFilt T a] (x n))
    (hx : Tendsto (fun n => cap Ps (fun ω => x n ω - E ω)) atTop (𝓝 0)) :
    InKOn Ps μU a b (fun ω => E ω * g ω) := by
  obtain ⟨k, hk, hkq⟩ := cap_subseq hx
  have hx' := hx.comp hk.tendsto_atTop
  obtain ⟨K1, hK1, h1⟩ := (hH.pow hPs 2).nbd hPs
  obtain ⟨K2, hK2, h2⟩ := (((hE.comp fun _ : ℝ => ()).pow hPs 2).mul hH).nbd hPs
  let η : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1) ^ 3
  have hη : ∀ m, 0 < η m := fun m => by positivity
  have hex : ∀ m, ∃ n ≥ m, cap Ps (fun ω => x (k n) ω - E ω) ≤ ENNReal.ofReal (η m) := fun m => by
    obtain ⟨n, h, h'⟩ := ((hx'.eventually_le_const (ENNReal.ofReal_pos.2 (hη m))).and
      (eventually_ge_atTop m)).exists
    exact ⟨n, h', h⟩
  choose n hn hnη using hex
  have hR : ∀ m : ℕ, (0:ℝ) < (m : ℝ) + 1 := fun m => by positivity
  let Z : ℕ → Ω T →ᵇ ℝ := fun m => clipb (hxc (k (n m))) (hR m).le
  have hZ : ∀ m ω, Z m ω = clip ((m : ℝ) + 1) (x (k (n m)) ω) := fun m ω => rfl
  have hZm : ∀ m, Measurable[canonFilt T a] (Z m : Ω T → ℝ) := fun m =>
    (clip_cont _).measurable.comp (hxm _)
  have hZlim : QS Ps (fun ω => Tendsto (fun m => Z m ω) atTop (𝓝 (E ω))) := by
    refine hkq.mono fun ω h => ?_
    simp_rw [hZ]
    exact clip_tendsto (h.comp (tendsto_atTop_mono hn tendsto_id))
  have hHm : Measurable (fun z : ℝ × Ω T => E z.2 * H z.1 z.2) :=
    (hEm.comp measurable_snd).mul hg.meas
  let M := √(μU T - μU 0)
  let c : ℕ → ℝ := fun m => (√(2 * ((m : ℝ) + 1) * η m * K1) + K2 / ((m : ℝ) + 1)) * M
  have hc : Tendsto (fun m => ENNReal.ofReal (c m)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have t0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have t1 : Tendsto (fun m : ℕ => 2 * K1 * (1 / ((m : ℝ) + 1)) ^ 2) atTop (𝓝 (2 * K1 * 0 ^ 2)) :=
      (t0.pow 2).const_mul _
    have t2 := ((Real.continuous_sqrt.tendsto _).comp t1).add (t0.const_mul K2)
    have t3 := t2.mul_const M
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.sqrt_zero,
      add_zero, zero_mul] at t3
    refine t3.congr fun m => ?_
    simp only [c, η, Function.comp]
    congr 2
    · congr 1; field_simp
    · ring
  have hnorm : ∀ m, normH Ps μU (fun s ω => Z m ω * H s ω - E ω * H s ω) ≤ ENNReal.ofReal (c m) := by
    intro m
    refine normH_le fun P hP => ?_
    haveI := (hPs P hP).prob
    refine nH_le_of_sup hT.le ?_ (by have := hR m; positivity) fun u => ?_
    · exact (((Z m).continuous.measurable.comp measurable_snd).mul hg.meas).sub hHm
    · have := NP_prod_small (P := P) (x := x (k (n m))) (E := E) (W := H u) (R := (m : ℝ) + 1)
        (hxc _).measurable.aemeasurable hEm.aemeasurable (hH.1 u P hP) (hR m) (hη m).le hK1 hK2
        (by refine le_trans ?_ (hnη m)
            rw [cap_eq]; exact (NP_le_nE hP _).trans (nE_le_capE _))
        (h1 u P hP) (h2 u P hP)
      refine le_trans (le_of_eq ?_) this
      congr 1; funext ω; rw [hZ]; congr 1; ring
  have hint : ∀ m, IsInt Ps μU a b (fun s ω => Z m ω * H s ω) (fun ω => Z m ω * g ω) :=
    fun m => hg.bmul (Z m) (hZm m)
  obtain ⟨g', hg'⟩ := IsInt.exists_of_approx hT hPs (a := a) (b := b) hHm fun ε hε => by
    obtain ⟨m, hm⟩ := (hc.eventually_le_const (ENNReal.half_pos hε.ne')).exists
    obtain ⟨l, hl1, hl2, _⟩ := (hint m).appr (ε / 2) (ENNReal.half_pos hε.ne')
    refine ⟨l, hl1, (normH_tri (q := fun s ω => Z m ω * H s ω) (r := fun s ω => E ω * H s ω) (Lproc_measurable l)
      (hint m).meas hHm).trans ?_⟩
    calc _ ≤ ε / 2 + ε / 2 := add_le_add hl2 ((hnorm m).trans hm)
      _ = ε := ENNReal.add_halves ε
  have hcap : Tendsto (fun m => cap Ps (fun ω => Z m ω * g ω - g' ω)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ => bot_le) fun m =>
      (((hint m).sub hg').cap_le hT hPs).trans (hnorm m)
  obtain ⟨r, hr, hrq⟩ := cap_subseq hcap
  have heq : QS Ps (fun ω => g' ω = E ω * g ω) := by
    refine (hrq.and hZlim).mono fun ω h => ?_
    exact tendsto_nhds_unique h.1 ((h.2.comp hr.tendsto_atTop).mul_const (g ω))
  exact (hg'.congr_qs heq).inKOn hT

lemma InKOn.congr_qs {a b : ℝ} {g g' : Ω T → ℝ} (h : InKOn Ps μU a b g)
    (hg : QS Ps (fun ω => g ω = g' ω)) : InKOn Ps μU a b g' := by
  obtain ⟨x, h1, h2, h3⟩ := h
  refine ⟨x, h1, h2, h3.congr fun n => cap_congr_qs (hg.mono fun ω h => by rw [h])⟩

lemma InKOn.sum (hT : 0 < T) {a b : ℝ} {ι : Type*} (s : Finset ι) {g : ι → Ω T → ℝ}
    (h : ∀ i ∈ s, InKOn Ps μU a b (g i)) : InKOn Ps μU a b (fun ω => ∑ i ∈ s, g i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using InKOn.zero hT a b
  | insert c s hc ih =>
    simp_rw [Finset.sum_insert hc]
    have := InKOn.lin hT 1 (h c (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    simpa using this

lemma QS.finset {ι : Type*} (s : Finset ι) {p : ι → Ω T → Prop} (h : ∀ i ∈ s, QS Ps (p i)) :
    QS Ps (fun ω => ∀ i ∈ s, p i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact QS.of_forall fun ω i hi => absurd hi (Finset.notMem_empty _)
  | insert c s hc ih =>
    refine ((h c (Finset.mem_insert_self _ _)).and
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).mono fun ω h i hi => ?_
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact h.1
    · exact h.2 i hi

lemma RS_meas {s t : TT T} (h : s ≤ t) {ψ : TT T → Ω T → ℝ}
    (hψ : ∀ u, s ≤ u → Measurable[canonFilt T u] (ψ u)) (N : ℕ) :
    Measurable[canonFilt T t] (RS h ψ N) := by
  unfold RS
  exact Finset.measurable_fun_sum _ fun j _ =>
    ((hψ _ (gr_ge h N j)).mono (canon_mono (gr_le h N j)) le_rfl).mul
      ((meas_B (gr_le h N _)).sub (meas_B (gr_le h N _)))

lemma sq_sum_expand (f : ℕ → ℝ) (n : ℕ) : (∑ i ∈ Finset.range n, f i) ^ 2 =
    ∑ i ∈ Finset.range n, f i ^ 2 + 2 * ∑ i ∈ Finset.range n, (∑ j ∈ Finset.range i, f j) * f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, add_sq, ih]; ring

lemma InL.sum {ι : Type*} (s : Finset ι) {f : ι → Ω T → ℝ} (h : ∀ i ∈ s, InL Ps (f i)) :
    InL Ps (fun ω => ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using InL.const (Ps := Ps) 0
  | insert c s hc ih =>
    simp_rw [Finset.sum_insert hc]
    exact (h c (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma UB.fsum (hPs : ∀ P ∈ Ps, Good μU P) {ι κ : Type*} (s : Finset ι) {f : ι → κ → Ω T → ℝ}
    (h : ∀ i ∈ s, UB Ps (f i)) : UB Ps (fun k ω => ∑ i ∈ s, f i k ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using UB.const (Ps := Ps) hPs (ι := κ) (c := fun _ => 0) (C := 0) (by simp)
  | insert c s hc ih =>
    simp_rw [Finset.sum_insert hc]
    exact (h c (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- one grid: explicit bound for the superhedging price of the squared error -/
theorem GRID (hT : 0 < T) (hμ : Continuous μU) (hPs : ∀ P ∈ Ps, Good μU P)
    (hQV : ∀ P ∈ Ps, ∃ A, QV μU P A) {z t : TT T} (hz : (z : ℝ) = 0) (h : z ≤ t)
    {q : Ω T → ℝ} (hq : InL Ps q)
    (hqA : ∀ P ∈ Ps, ∃ A, QV μU P A ∧ q =ᵐ[P] A t) {n : ℕ} (hn : 0 < n) :
    Lam Ps μU (fun ω => ((∑ i ∈ Finset.range n, (B (gr h n (i+1)) ω - B (gr h n i) ω) ^ 2) -
      q ω) ^ 2) ≤ ((10 * ∑ i ∈ Finset.range n, (μU (gr h n (i+1)) - μU (gr h n i)) ^ 2 : ℝ) : EReal) := by
  have hle : ∀ i, gr h n i ≤ gr h n (i+1) := fun i => gr_mono h n (Nat.le_succ i)
  have hC := fun i => CELL hT hμ hPs hQV (hle i)
  choose g hgm hgI hgl hgA hgq using hC
  have hI := fun i => ITO hT hμ hPs hQV (n := 2) (by norm_num) (hle i)
  choose e heI _ heq using hI
  have hBub := UB_B hT.le hPs
  let d : ℕ → Ω T → ℝ := fun i ω => B (gr h n (i+1)) ω - B (gr h n i) ω
  have hdu : ∀ i, UB Ps (fun _ : Unit => d i) := fun i =>
    (hBub.comp fun _ : Unit => gr h n (i+1)).sub hPs (hBub.comp fun _ => gr h n i)
  have hdc : ∀ i, Continuous (d i) := fun i => (continuous_B _).sub (continuous_B _)
  have hgL : ∀ i, InL Ps (g i) := fun i => (hgI i).inL hPs hT.le
  have hgu : ∀ i, UB Ps (fun _ : Unit => g i) := by
    intro i
    refine (((hdu i).pow hPs 2).add (UB.const hPs (ι := Unit)
      (c := fun _ => μU (gr h n (i+1)) - μU (gr h n i)) (fun _ => le_rfl))).mono_ae
        (fun _ P _ => (hgm i).aemeasurable) fun _ P hP => ?_
    filter_upwards [(hgq i).ae hP] with ω h1
    have h2 : 0 ≤ d i ω ^ 2 := sq_nonneg _
    have h3 : 0 ≤ μU (gr h n (i+1)) - μU (gr h n i) := h1.1.trans h1.2
    rw [abs_of_nonneg (by positivity : 0 ≤ d i ω ^ 2 + (μU (gr h n (i+1)) - μU (gr h n i))), abs_le]
    simp only [d] at h2 ⊢
    constructor <;> linarith [h1.1, h1.2]
  -- `S - q = ∑ g`
  have hS : QS Ps (fun ω => (∑ i ∈ Finset.range n, d i ω ^ 2) - q ω = ∑ i ∈ Finset.range n, g i ω) := by
    refine InL.qs_eq (InL.sub (InL.sum _ fun i _ => ?_) hq) (InL.sum _ fun i _ => hgL i)
      fun P hP => ?_
    · exact InL.of_ub hPs ((hdc i).pow 2) ((hdu i).pow hPs 2)
    · obtain ⟨A, hA, hqa⟩ := hqA P hP
      have hz0 : (0:ℝ) ∈ Set.Icc (0:ℝ) T := Set.left_mem_Icc.2 hT.le
      have hzz : z = ⟨0, hz0⟩ := Subtype.ext hz
      filter_upwards [ae_all_iff.2 fun i => hgA i P hP A hA, hqa, hA.zero hz0] with ω h1 h2 h3
      have h4 := Finset.sum_range_sub (fun i => A (gr h n i) ω) n
      have h3' : A z ω = 0 := by rw [hzz]; exact h3
      rw [gr_last h hn le_rfl, gr_zero, h3', sub_zero] at h4
      rw [h2, ← h4, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := h1 i
      simp only [d]; linarith
  -- cross terms
  have hcross : ∀ i, InK Ps μU (fun ω => (∑ j ∈ Finset.range i, g j ω) * g i ω) := by
    intro i
    have hψ := (psiN_NA hT.le hμ hPs 1 (gr h n i) (gr h n (i+1)))
    refine InKOn.mono (UMUL hT hPs (hgI i) ?_ (E := fun ω => ∑ j ∈ Finset.range i, g j ω)
      (Finset.measurable_fun_sum _ fun j _ => hgm j) ?_
      (x := fun N ω => ∑ j ∈ Finset.range i, RS (hle j) (psiN 1 μU (gr h n j) (gr h n (j+1))) N ω)
      ?_ ?_ ?_) (gr h n i).2.1 (gr h n (i+1)).2.2
    · refine (hψ.ub.comp fun u : ℝ => Set.projIcc 0 T hT.le u).mono
        (fun u P _ => ?_) fun u ω => ?_
      · exact ((hψ.nice hPs hT.le).Hof_meas hT.le _ |>.comp measurable_prodMk_left).aemeasurable
      · unfold Hof
        by_cases hu : u ∈ Set.Ioc (gr h n i : ℝ) (gr h n (i+1))
        · rw [Set.indicator_of_mem hu]
        · rw [Set.indicator_of_notMem hu, abs_zero]; exact abs_nonneg _
    · exact UB.fsum hPs _ fun j _ => hgu j
    · exact fun N => continuous_finset_sum _ fun j _ =>
        RS_cont _ (psiN_NA hT.le hμ hPs 1 _ _).cont N
    · refine fun N => Finset.measurable_fun_sum _ fun j hj => ?_
      exact (RS_meas (hle j) (psiN_NA hT.le hμ hPs 1 _ _).ad N).mono
        (canon_mono (gr_mono h n (Nat.succ_le_of_lt (Finset.mem_range.1 hj)))) le_rfl
    · have h1 : Tendsto (fun N => ∑ j ∈ Finset.range i, cap Ps (fun ω =>
          RS (hle j) (psiN 1 μU (gr h n j) (gr h n (j+1))) N ω - g j ω)) atTop (𝓝 0) := by
        have := tendsto_finset_sum (Finset.range i) fun j _ => hgl j
        simpa using this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le)
        fun N => ?_
      simp_rw [← Finset.sum_sub_distrib]
      clear h1
      induction Finset.range i using Finset.induction_on with
      | empty => simp [cap_eq, capE_zero]
      | insert c s hc ih =>
        simp_rw [Finset.sum_insert hc]
        exact (cap_add_le _ _).trans (by gcongr)
  have hK : InK Ps μU (fun ω => 2 * ∑ i ∈ Finset.range n, (∑ j ∈ Finset.range i, g j ω) * g i ω +
      ∑ i ∈ Finset.range n, e i ω) :=
    InKOn.lin hT 2 (InKOn.sum hT _ fun i _ => hcross i) (InKOn.sum hT _ fun i _ =>
      ((heI i).inKOn hT).mono (gr h n i).2.1 (gr h n (i+1)).2.2)
  refine Lam_le hK ?_
  refine ((hS.and (QS.finset (Finset.range n) fun i _ => hgq i)).and
    (QS.finset (Finset.range n) fun i _ => heq i)).mono fun ω h1 => ?_
  obtain ⟨⟨h1, h2⟩, h3⟩ := h1
  change (_ - q ω = _) at h1
  simp only [d] at h1
  rw [h1, sq_sum_expand]
  have h4 : ∑ i ∈ Finset.range n, g i ω ^ 2 ≤ ∑ i ∈ Finset.range n,
      (e i ω + 10 * (μU (gr h n (i+1)) - μU (gr h n i)) ^ 2) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have a1 := h2 i hi
    have a2 := h3 i hi
    norm_num at a2
    set D := B (gr h n (i+1)) ω - B (gr h n i) ω
    set δ := μU (gr h n (i+1)) - μU (gr h n i)
    have a3 : D ^ 4 = D ^ 2 * D ^ 2 := by ring
    nlinarith [a1.1, a1.2, sq_nonneg D, mul_nonneg (sq_nonneg D) a1.1,
      mul_nonneg a1.1 (sub_nonneg.2 a1.2)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h4
  linarith

end umul

end UncertainPricing.Superrep

namespace UncertainPricing.Superrep

open MeasureTheory Filter Topology BoundedContinuousFunction
open scoped ENNReal

section generic

variable {α : Type*} [mα : MeasurableSpace α] {Q : Measure α} [IsProbabilityMeasure Q]

lemma L2_of {h : α → ℝ} (hm : AEMeasurable h Q) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∫⁻ x, ENNReal.ofReal (h x ^ 2) ∂Q ≤ ENNReal.ofReal C) :
    MemLp h 2 Q ∧ Integrable (fun x => h x ^ 2) Q ∧ ∫ x, h x ^ 2 ∂Q ≤ C := by
  have hi : Integrable (fun x => h x ^ 2) Q := by
    refine ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => sq_nonneg _)]
    exact hb.trans_lt ENNReal.ofReal_lt_top
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hi, hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => sq_nonneg _)] at hb
  exact (ENNReal.ofReal_le_ofReal_iff hC).1 hb

lemma clip_int_err {h : α → ℝ} (hm : AEMeasurable h Q) {C M : ℝ} (hC : 0 ≤ C) (hM : 0 < M)
    (hb : ∫⁻ x, ENNReal.ofReal (h x ^ 2) ∂Q ≤ ENNReal.ofReal C) :
    |∫ x, clip M (h x) ∂Q - ∫ x, h x ∂Q| ≤ C / M := by
  obtain ⟨h1, h2, h3⟩ := L2_of hm hC hb
  have hi := h1.integrable (by norm_num)
  have hc : Integrable (fun x => clip M (h x)) Q :=
    Integrable.of_bound ((clip_cont M).measurable.comp_aemeasurable hm).aestronglyMeasurable M
      (Eventually.of_forall fun x => clip_abs hM.le _)
  rw [← integral_sub hc hi, ← Real.norm_eq_abs]
  calc _ ≤ ∫ x, h x ^ 2 / M ∂Q := norm_integral_le_of_norm_le (h2.div_const M)
        (Eventually.of_forall fun x => clip_err hM _)
    _ = (∫ x, h x ^ 2 ∂Q) / M := integral_div _ _
    _ ≤ _ := by gcongr

lemma conv_sq {f : ℕ → α → ℝ} {g : α → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n, AEMeasurable (f n) Q) (hg : AEMeasurable g Q)
    (hlim : ∀ᵐ x ∂Q, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hb : ∀ n, ∫⁻ x, ENNReal.ofReal (f n x ^ 2) ∂Q ≤ ENNReal.ofReal C) :
    ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂Q ≤ ENNReal.ofReal C ∧
      Tendsto (fun n => ∫ x, f n x ∂Q) atTop (𝓝 (∫ x, g x ∂Q)) := by
  have h1 : ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂Q ≤ ENNReal.ofReal C := by
    calc _ = ∫⁻ x, liminf (fun n => ENNReal.ofReal (f n x ^ 2)) atTop ∂Q :=
          lintegral_congr_ae (hlim.mono fun x h =>
            ((ENNReal.tendsto_ofReal (h.pow 2)).liminf_eq).symm)
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (f n x ^ 2) ∂Q) atTop :=
          lintegral_liminf_le' fun n => ((hf n).pow_const 2).ennreal_ofReal
      _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal C) atTop :=
          liminf_le_liminf (Eventually.of_forall hb)
      _ = _ := liminf_const _
  refine ⟨h1, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hM : 0 < 4 * (C + 1) / ε := by positivity
  set M := 4 * (C + 1) / ε with hMd
  have hCM : C / M < ε / 4 := by
    rw [div_lt_iff₀ hM, hMd]; field_simp; linarith
  have h2 : Tendsto (fun n => ∫ x, clip M (f n x) ∂Q) atTop (𝓝 (∫ x, clip M (g x) ∂Q)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun n => ((clip_cont M).measurable.comp_aemeasurable (hf n)).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun x => clip_abs hM.le _)
      (hlim.mono fun x h => ((clip_cont M).tendsto _).comp h)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h2 (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have a1 := hN n hn
  have a2 := clip_int_err (hf n) hC hM (hb n)
  have a3 := clip_int_err hg hC hM h1
  rw [Real.dist_eq] at a1 ⊢
  rw [abs_lt] at a1 ⊢
  rw [abs_le] at a2 a3
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

/-- finite dimensional criterion for vanishing of set integrals over the past -/
theorem crit {V : Type*} [TopologicalSpace V] [TopologicalSpace.MetrizableSpace V]
    [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V] {I : Type*} {Y : I → α → V}
    (hY : ∀ i, Measurable (Y i)) {W : α → ℝ} (hW : Integrable W Q)
    (h : ∀ (F : Finset I) (G : (F → V) →ᵇ ℝ), ∫ x, G (fun i => Y i x) * W x ∂Q = 0)
    {S : Set α} (hS : MeasurableSet[⨆ i, MeasurableSpace.comap (Y i) inferInstance] S) :
    ∫ x in S, W x ∂Q = 0 := by
  obtain ⟨W', hW'm, hWW'⟩ : ∃ W', Measurable W' ∧ W =ᵐ[Q] W' :=
    ⟨hW.1.aemeasurable.mk W, hW.1.aemeasurable.measurable_mk, hW.1.aemeasurable.ae_eq_mk⟩
  have hW'i : Integrable W' Q := hW.congr hWW'
  rw [integral_congr_ae (ae_restrict_of_ae hWW')]
  have h' : ∀ (F : Finset I) (G : (F → V) →ᵇ ℝ), ∫ x, G (fun i => Y i x) * W' x ∂Q = 0 := by
    intro F G; rw [← h F G]
    exact integral_congr_ae (hWW'.mono fun x hx => by simp only [hx])
  let Φ : α → I → V := fun x i => Y i x
  have hΦ : Measurable Φ := measurable_pi_iff.2 hY
  have key : ∀ (W'' : α → ℝ), Measurable W'' → Integrable W'' Q →
      IsFiniteMeasure (Q.withDensity fun x => ENNReal.ofReal (W'' x)) := by
    intro W'' _ hi
    refine isFiniteMeasure_withDensity ?_
    exact ((lintegral_mono fun x => Real.ofReal_le_enorm _).trans_lt hi.2).ne
  haveI f1 := key W' hW'm hW'i
  haveI f2 := key (fun x => -W' x) hW'm.neg hW'i.neg
  have heq : (Q.withDensity fun x => ENNReal.ofReal (W' x)).map Φ =
      (Q.withDensity fun x => ENNReal.ofReal (-W' x)).map Φ := by
    refine IsProjectiveLimit.unique (P := fun F => ((Q.withDensity fun x =>
      ENNReal.ofReal (-W' x)).map Φ).map F.restrict) (fun F => ?_) (fun F => rfl)
    letI : MetricSpace V := TopologicalSpace.metrizableSpaceMetric V
    have hr : Measurable (F.restrict (π := fun _ : I => V)) := Finset.measurable_restrict F
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun G => ?_
    have hG : Measurable G := G.continuous.measurable
    have hnm : Measurable fun x => -W' x := hW'm.neg
    beta_reduce
    rw [Measure.map_map hr hΦ, Measure.map_map hr hΦ,
      integral_map (hr.comp hΦ).aemeasurable hG.aestronglyMeasurable,
      integral_map (hr.comp hΦ).aemeasurable hG.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hW'm.ennreal_ofReal
        (Eventually.of_forall fun x => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul hnm.ennreal_ofReal
        (Eventually.of_forall fun x => ENNReal.ofReal_lt_top), ← sub_eq_zero, ← integral_sub]
    · rw [← h' F G]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [smul_eq_mul, ENNReal.toReal_ofReal', Pi.neg_apply]
      have e1 : max (W' x) 0 - max (-W' x) 0 = W' x := by
        rcases le_total (W' x) 0 with h | h
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      rw [← sub_mul, e1, mul_comm]; rfl
    all_goals
      refine Integrable.mul_bdd (c := ‖G‖) ?_ (hG.comp (hr.comp hΦ)).aestronglyMeasurable
        (Eventually.of_forall fun x => G.norm_coe_le_norm _)
    · simpa only [ENNReal.toReal_ofReal'] using hW'i.pos_part
    · simpa only [ENNReal.toReal_ofReal'] using hW'i.neg_part
  have hS' : ∃ S', MeasurableSet S' ∧ Φ ⁻¹' S' = S := by
    have : (⨆ i, MeasurableSpace.comap (Y i) inferInstance) = MeasurableSpace.comap Φ inferInstance := by
      change _ = MeasurableSpace.comap Φ (⨆ i, MeasurableSpace.comap (fun b => b i) inferInstance)
      rw [MeasurableSpace.comap_iSup]
      refine iSup_congr fun i => ?_
      rw [MeasurableSpace.comap_comp]; rfl
    rw [this] at hS
    exact hS
  obtain ⟨S', hS'm, rfl⟩ := hS'
  have h2 := congrArg (fun m : Measure (I → V) => m S') heq
  simp only [Measure.map_apply hΦ hS'm] at h2
  rw [withDensity_apply _ (hΦ hS'm), withDensity_apply _ (hΦ hS'm)] at h2
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hW'i.integrableOn, h2, sub_self]

lemma mart_of_set {J : Type*} [Preorder J] {F : Filtration J mα} {f : J → α → ℝ}
    (had : ∀ t, Measurable[F t] (f t)) (hi : ∀ t, Integrable (f t) Q)
    (h : ∀ s t, s ≤ t → ∀ S, MeasurableSet[F s] S → ∫ x in S, (f t x - f s x) ∂Q = 0) :
    Martingale f F Q := by
  refine ⟨fun t => (had t).stronglyMeasurable, fun s t hst => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hi t)
    (fun S _ _ => (hi s).integrableOn) (fun S hS _ => ?_)
    (had s).stronglyMeasurable.aestronglyMeasurable).symm
  have := h s t hst S hS
  rw [integral_sub (hi t).integrableOn (hi s).integrableOn] at this
  linarith

end generic

end UncertainPricing.Superrep

namespace UncertainPricing.Superrep

open MeasureTheory Filter Topology BoundedContinuousFunction
open scoped ENNReal

section transfer

variable {T : ℝ}

lemma ext_local {G H : C(Ωt T, ℝ)} {V : Set (Ωt T)} (hV : IsOpen V)
    (h : ∀ ω : Ω T, stoneCechUnit ω ∈ V → G (stoneCechUnit ω) = H (stoneCechUnit ω))
    {x : Ωt T} (hx : x ∈ V) : G x = H x := by
  have h1 : x ∈ closure (V ∩ Set.range (stoneCechUnit : Ω T → Ωt T)) :=
    (denseRange_stoneCechUnit (α := Ω T)).open_subset_closure_inter hV hx
  have h2 : closure (V ∩ Set.range (stoneCechUnit : Ω T → Ωt T)) ⊆ {x | G x = H x} := by
    refine closure_minimal ?_ (isClosed_eq G.continuous H.continuous)
    rintro _ ⟨h3, ω, rfl⟩
    exact h ω h3
  exact h2 h1

/-- the truncated coordinate -/
noncomputable def cB (R : ℕ) (t : TT T) : Ω T →ᵇ ℝ :=
  clipb (continuous_B t) (R := (R : ℝ)) (Nat.cast_nonneg R)

lemma cB_apply (R : ℕ) (t : TT T) (ω : Ω T) : cB R t ω = clip R (B t ω) := rfl

lemma clip_eq_of_lt {R y : ℝ} (h : |clip R y| < R) : clip R y = y := by
  unfold clip at *
  rw [abs_lt] at h
  rcases le_total y R with h1 | h1
  · rw [min_eq_right h1] at *
    rcases le_total (-R) y with h2 | h2
    · rw [max_eq_right h2]
    · rw [max_eq_left h2] at h; exact absurd h.1 (lt_irrefl _)
  · rw [min_eq_left h1] at *
    rcases le_total (-R) R with h2 | h2
    · rw [max_eq_right h2] at h; exact absurd h.2 (lt_irrefl _)
    · rw [max_eq_left h2] at h; exact absurd h.1 (lt_irrefl _)

/-- `x` is a finite point for `t` -/
def Fin' (t : TT T) (x : Ωt T) : Prop := ∃ R : ℕ, |ext (cB R t) x| < R

lemma extNN_eq (f : C(Ω T, ℝ)) {R : ℕ} {g : Ω T →ᵇ ℝ} (hg : ∀ ω, |g ω| < R → g ω = f ω) {x : Ωt T}
    (hx : |ext g x| < R) : extNN f x = ENNReal.ofReal (max (ext g x) 0) := by
  have hV : IsOpen {y : Ωt T | |ext g y| < R} :=
    isOpen_lt ((ext g).continuous.abs) continuous_const
  have h1 : ∀ n : ℕ, ext (truncPos f n) x = min (max (ext g x) 0) n := by
    intro n
    refine ext_local (G := ext (truncPos f n))
      (H := ⟨fun y => min (max (ext g y) 0) n,
        ((ext g).continuous.max continuous_const).min continuous_const⟩) hV (fun ω hω => ?_) hx
    simp only [Set.mem_setOf_eq, ext_unit] at hω
    simp only [ContinuousMap.coe_mk, ext_unit]
    rw [hg ω hω]; rfl
  unfold extNN
  simp_rw [h1]
  refine le_antisymm (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
  obtain ⟨n, hn⟩ := exists_nat_ge (max (ext g x) 0)
  refine le_iSup_of_le n ?_
  rw [min_eq_left hn]

lemma Btilde_eq {t : TT T} {R : ℕ} {x : Ωt T} (hx : |ext (cB R t) x| < R) :
    Btilde t x = ((ext (cB R t) x : ℝ) : EReal) := by
  have e1 : ext (-(cB R t)) x = -ext (cB R t) x := by
    have := ext_unique (-(cB R t)) (-ext (cB R t)) (fun ω => by simp [ext_unit])
    rw [this]; rfl
  have h1 : extNN (Bc t) x = ENNReal.ofReal (max (ext (cB R t) x) 0) :=
    extNN_eq (Bc t) (fun ω h => clip_eq_of_lt h) hx
  have h2 : extNN (-Bc t) x = ENNReal.ofReal (max (-ext (cB R t) x) 0) := by
    rw [← e1]
    refine extNN_eq (-Bc t) (g := -(cB R t)) (fun ω h => ?_) (by rwa [e1, abs_neg])
    have h3 : |cB R t ω| < R := by simpa using h
    have : cB R t ω = B t ω := clip_eq_of_lt h3
    change -(cB R t ω) = -(B t ω)
    rw [this]
  unfold Btilde extE
  rw [h1, h2, if_neg ENNReal.ofReal_ne_top, if_neg ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (le_max_right _ _), ENNReal.toReal_ofReal (le_max_right _ _)]
  congr 1
  rcases le_total (ext (cB R t) x) 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

/-- the finite version of the extended coordinate -/
noncomputable def bt (t : TT T) (x : Ωt T) : ℝ := (Btilde t x).toReal

lemma measurable_bt (t : TT T) : Measurable (bt t : Ωt T → ℝ) := (measurable_Btilde t).ereal_toReal

lemma Fin'.coe {t : TT T} {x : Ωt T} (h : Fin' t x) : Btilde t x = ((bt t x : ℝ) : EReal) := by
  obtain ⟨R, hR⟩ := h
  rw [bt, Btilde_eq hR, EReal.toReal_coe]

lemma ext_cyl {ι : Type*} [Finite ι] (ts : ι → TT T) {F : (ι → ℝ) → ℝ} (hF : Continuous F)
    {f : Ω T →ᵇ ℝ} (hf : ∀ ω, f ω = F fun i => B (ts i) ω) {x : Ωt T} (hx : ∀ i, Fin' (ts i) x) :
    ext f x = F fun i => bt (ts i) x := by
  choose R hR using hx
  have h1 : (fun i => bt (ts i) x) = fun i => ext (cB (R i) (ts i)) x := by
    funext i; rw [bt, Btilde_eq (hR i), EReal.toReal_coe]
  rw [h1]
  refine ext_local (V := ⋂ i, {y | |ext (cB (R i) (ts i)) y| < R i}) (G := ext f)
    (H := ⟨fun y => F fun i => ext (cB (R i) (ts i)) y,
      hF.comp (continuous_pi fun i => (ext (cB (R i) (ts i))).continuous)⟩)
    (isOpen_iInter_of_finite fun i => isOpen_lt ((ext _).continuous.abs) continuous_const)
    (fun ω hω => ?_) (Set.mem_iInter.2 hR)
  simp only [Set.mem_iInter, Set.mem_setOf_eq, ext_unit] at hω
  simp only [ContinuousMap.coe_mk, ext_unit]
  rw [hf]
  congr 1; funext i
  exact (clip_eq_of_lt (hω i)).symm

variable {Ps : Set (Measure (Ω T))} {μU : StieltjesFunction ℝ} {Q : Measure (Ωt T)}

lemma Q_le (hQ : Q ∈ Qset Ps μU) {g : Ω T →ᵇ ℝ} {a : ℝ} (h : Lam Ps μU g ≤ a) :
    ∫ x, ext g x ∂Q ≤ a := by exact_mod_cast (hQ.2 g).trans h

lemma Q_nonempty (hT : 0 < T) (hQ : Q ∈ Qset Ps μU) : Ps.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  subst h
  have := hQ.2 0
  rw [Lam_empty hT, le_bot_iff] at this
  exact EReal.coe_ne_bot _ this

lemma ext_int [IsProbabilityMeasure Q] (g : Ω T →ᵇ ℝ) : Integrable (ext g) Q :=
  Integrable.of_bound (ext g).continuous.measurable.aestronglyMeasurable ‖ext g‖
    (Eventually.of_forall fun x => (ext g).norm_coe_le_norm x)

lemma Lam_mom (hT : 0 < T) (hμ : Continuous μU) (hPs : ∀ P ∈ Ps, Good μU P)
    (hQV : ∀ P ∈ Ps, ∃ A, QV μU P A) {n : ℕ} (hn : 1 ≤ n) {s t : TT T} (h : s ≤ t) :
    Lam Ps μU (fun ω => (B t ω - B s ω) ^ (2 * n)) ≤
      ((((2 * n - 1) * (μU t - μU s)) ^ n : ℝ) : EReal) := by
  obtain ⟨g, hg, _, hq⟩ := ITO hT hμ hPs hQV hn h
  exact Lam_le ((hg.inKOn hT).mono s.2.1 t.2.2) (hq.mono fun ω h => by linarith)

lemma B_zero {z : TT T} (hz : (z : ℝ) = 0) (ω : Ω T) : B z ω = 0 := by
  have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) T := ⟨le_rfl, by linarith [z.2.2]⟩
  have : z = ⟨0, h0⟩ := Subtype.ext hz
  rw [this]; exact ω.2 h0

lemma Lam_sq (hT : 0 < T) (hμ : Continuous μU) (hPs : ∀ P ∈ Ps, Good μU P)
    (hQV : ∀ P ∈ Ps, ∃ A, QV μU P A) (t : TT T) :
    Lam Ps μU (fun ω => B t ω ^ 2) ≤ ((μU t - μU 0 : ℝ) : EReal) := by
  let z : TT T := ⟨0, Set.left_mem_Icc.2 hT.le⟩
  have := Lam_mom hT hμ hPs hQV (n := 1) le_rfl (show z ≤ t from t.2.1)
  refine le_trans (Lam_mono (QS.of_forall fun ω => ?_)) (this.trans (le_of_eq ?_))
  · rw [B_zero (z := z) rfl]; simp
  · congr 1; norm_num [z]

lemma ae_fin (hT : 0 < T) (hμ : Continuous μU) (hPs : ∀ P ∈ Ps, Good μU P)
    (hQV : ∀ P ∈ Ps, ∃ A, QV μU P A) (hQ : Q ∈ Qset Ps μU) (t : TT T) : ∀ᵐ x ∂Q, Fin' t x := by
  haveI := hQ.1
  set K := μU t - μU 0
  have h1 : ∀ R : ℕ, (R : ℝ) ^ 2 * Q.real {x | ¬ Fin' t x} ≤ K := by
    intro R
    let g : Ω T →ᵇ ℝ := cB R t * cB R t
    have e1 : ∀ x, ext g x = ext (cB R t) x ^ 2 := by
      intro x
      have := ext_unique g (ext (cB R t) * ext (cB R t)) (fun ω => by simp [ext_unit, g])
      rw [this, ContinuousMap.mul_apply, sq]
    have h2 : Lam Ps μU g ≤ K := by
      refine (Lam_mono (QS.of_forall fun ω => ?_)).trans (Lam_sq hT hμ hPs hQV t)
      change cB R t ω * cB R t ω ≤ _
      rw [← sq, cB_apply]
      exact sq_le_sq.2 (clip_abs_le (Nat.cast_nonneg R) _)
    have h3 := Q_le hQ h2
    have h4 := mul_meas_ge_le_integral_of_nonneg (μ := Q) (f := ext g)
      (Eventually.of_forall fun x => by rw [e1]; positivity) (ext_int g) ((R : ℝ) ^ 2)
    refine le_trans ?_ (h4.trans h3)
    refine mul_le_mul_of_nonneg_left (measureReal_mono fun x hx => ?_) (by positivity)
    have h5 : (R : ℝ) ≤ |ext (cB R t) x| := not_lt.1 fun h => hx ⟨R, h⟩
    rw [Set.mem_setOf_eq, e1, ← sq_abs (ext (cB R t) x)]
    gcongr
  have h2 : Q.real {x | ¬ Fin' t x} = 0 := by
    by_contra h
    have h3 : 0 < Q.real {x | ¬ Fin' t x} := lt_of_le_of_ne measureReal_nonneg (Ne.symm h)
    obtain ⟨R, hR⟩ := exists_nat_gt (K / Q.real {x | ¬ Fin' t x} + 1)
    have h4 := h1 R
    have h5 : K / Q.real {x | ¬ Fin' t x} < R := by linarith
    rw [div_lt_iff₀ h3] at h5
    have hK : 0 ≤ K := sub_nonneg.2 (μU.mono t.2.1)
    have h6 : 1 ≤ (R : ℝ) := by
      have : 0 ≤ K / Q.real {x | ¬ Fin' t x} := by positivity
      linarith
    nlinarith
  rw [ae_iff]
  exact (measureReal_eq_zero_iff).1 h2

/-- transfer of superhedging bounds for nonnegative cylinder functions -/
lemma TRF (hT : 0 < T) (hμ : Continuous μU) (hPs : ∀ P ∈ Ps, Good μU P)
    (hQV : ∀ P ∈ Ps, ∃ A, QV μU P A) (hQ : Q ∈ Qset Ps μU) {ι : Type*} [Finite ι]
    (ts : ι → TT T) {F : (ι → ℝ) → ℝ} (hF : Continuous F) (h0 : ∀ v, 0 ≤ F v) {a : ℝ}
    (ha : Lam Ps μU (fun ω => F fun i => B (ts i) ω) ≤ a) :
    ∫⁻ x, ENNReal.ofReal (F fun i => bt (ts i) x) ∂Q ≤ ENNReal.ofReal a := by
  haveI := hQ.1
  have hBc : Continuous fun ω : Ω T => fun i => B (ts i) ω := continuous_pi fun i => continuous_B _
  let f : ℕ → Ω T →ᵇ ℝ := fun n => clipb (hF.comp hBc) (R := (n : ℝ)) (Nat.cast_nonneg n)
  have hfin : ∀ᵐ x ∂Q, ∀ i, Fin' (ts i) x := ae_all_iff.2 fun i => ae_fin hT hμ hPs hQV hQ (ts i)
  have hbm : Measurable fun x : Ωt T => F fun i => bt (ts i) x :=
    hF.measurable.comp (measurable_pi_iff.2 fun i => measurable_bt _)
  have hcl : ∀ (n : ℕ) (y : ℝ), 0 ≤ y → clip n y = min (n : ℝ) y := fun n y hy => by
    unfold clip; rw [max_eq_right]
    exact (neg_nonpos.2 (Nat.cast_nonneg n)).trans (le_min (Nat.cast_nonneg n) hy)
  have h1 : ∀ n : ℕ, ∫⁻ x, ENNReal.ofReal (clip n (F fun i => bt (ts i) x)) ∂Q ≤
      ENNReal.ofReal a := by
    intro n
    have h2 : Lam Ps μU (f n) ≤ a := by
      refine (Lam_mono (QS.of_forall fun ω => ?_)).trans ha
      change clip n (F _) ≤ F _
      rw [hcl _ _ (h0 _)]; exact min_le_right _ _
    have h3 := Q_le hQ h2
    have h4 : (fun x => ext (f n) x) =ᵐ[Q] fun x => clip n (F fun i => bt (ts i) x) := by
      filter_upwards [hfin] with x hx
      exact ext_cyl ts ((clip_cont n).comp hF) (fun ω => rfl) hx
    rw [← ofReal_integral_eq_lintegral_ofReal ((ext_int (f n)).congr h4)
      (Eventually.of_forall fun x => by
        simp only [Pi.zero_apply]; rw [hcl _ _ (h0 _)]; exact le_min (Nat.cast_nonneg n) (h0 _)),
      ← integral_congr_ae h4]
    exact ENNReal.ofReal_le_ofReal h3
  calc _ = ∫⁻ x, liminf (fun n : ℕ => ENNReal.ofReal (clip n (F fun i => bt (ts i) x))) atTop ∂Q := by
        refine lintegral_congr fun x => ?_
        refine (Tendsto.liminf_eq ?_).symm
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop ⌈F fun i => bt (ts i) x⌉₊] with n hn
        rw [hcl _ _ (h0 _), min_eq_right ((Nat.le_ceil _).trans (by exact_mod_cast hn))]
    _ ≤ liminf (fun n : ℕ => ∫⁻ x, ENNReal.ofReal (clip n (F fun i => bt (ts i) x)) ∂Q) atTop :=
        lintegral_liminf_le fun n => ((clip_cont _).measurable.comp hbm).ennreal_ofReal
    _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal a) atTop :=
        liminf_le_liminf (Eventually.of_forall h1)
    _ = _ := liminf_const _

/-- transfer for signed cylinder functions -/
lemma TRS (hT : 0 < T) (hμ : Continuous μU) (hPs : ∀ P ∈ Ps, Good μU P)
    (hQV : ∀ P ∈ Ps, ∃ A, QV μU P A) (hQ : Q ∈ Qset Ps μU) {ι : Type*} [Finite ι]
    (ts : ι → TT T) {F : (ι → ℝ) → ℝ} (hF : Continuous F) {a C : ℝ}
    (ha : Lam Ps μU (fun ω => F fun i => B (ts i) ω) ≤ a)
    (hC : Lam Ps μU (fun ω => (F fun i => B (ts i) ω) ^ 2) ≤ C) :
    MemLp (fun x => F fun i => bt (ts i) x) 2 Q ∧ ∫ x, F (fun i => bt (ts i) x) ∂Q ≤ a := by
  haveI := hQ.1
  have hBc : Continuous fun ω : Ω T => fun i => B (ts i) ω := continuous_pi fun i => continuous_B _
  have hbm : Measurable fun x : Ωt T => F fun i => bt (ts i) x :=
    hF.measurable.comp (measurable_pi_iff.2 fun i => measurable_bt _)
  have hfin : ∀ᵐ x ∂Q, ∀ i, Fin' (ts i) x := ae_all_iff.2 fun i => ae_fin hT hμ hPs hQV hQ (ts i)
  have h2 := TRF hT hμ hPs hQV hQ ts (F := fun v => F v ^ 2) (hF.pow 2) (fun v => sq_nonneg _) hC
  have hC' : ∫⁻ x, ENNReal.ofReal ((F fun i => bt (ts i) x) ^ 2) ∂Q ≤ ENNReal.ofReal (max C 0) :=
    h2.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hC0 : Lam Ps μU (fun ω => (F fun i => B (ts i) ω) ^ 2) ≤ (max C 0 : ℝ) :=
    hC.trans (by exact_mod_cast le_max_left _ _)
  refine ⟨(L2_of hbm.aemeasurable (le_max_right _ _) hC').1, ?_⟩
  have key : ∀ M : ℕ, ∫ x, F (fun i => bt (ts i) x) ∂Q ≤ a + 2 * max C 0 * (1 / ((M : ℝ) + 1)) := by
    intro M
    have hM : (0:ℝ) < (M : ℝ) + 1 := by positivity
    let f : Ω T →ᵇ ℝ := clipb (hF.comp hBc) hM.le
    have h4 : (fun x => ext f x) =ᵐ[Q] fun x => clip ((M:ℝ)+1) (F fun i => bt (ts i) x) := by
      filter_upwards [hfin] with x hx
      exact ext_cyl ts ((clip_cont _).comp hF) (fun ω => rfl) hx
    have h5 : Lam Ps μU f ≤ ((a + 1 / ((M : ℝ) + 1) * max C 0 : ℝ) : EReal) := by
      refine (Lam_mono (QS.of_forall fun ω => ?_)).trans
        (Lam_add_le hT ha (Lam_smul_le hT (by positivity) hC0))
      have := (abs_le.1 (clip_err hM (F fun i => B (ts i) ω))).2
      change clip _ (F _) ≤ _
      have e : 1 / ((M : ℝ) + 1) * (F fun i => B (ts i) ω) ^ 2 =
        (F fun i => B (ts i) ω) ^ 2 / ((M : ℝ) + 1) := by ring
      linarith
    have h6 := Q_le hQ h5
    rw [integral_congr_ae h4] at h6
    have h7 := (abs_le.1 (clip_int_err hbm.aemeasurable (le_max_right C 0) hM hC')).1
    have e : 1 / ((M : ℝ) + 1) * max C 0 = max C 0 / ((M : ℝ) + 1) := by ring
    have e' : 2 * max C 0 * (1 / ((M : ℝ) + 1)) = 2 * (max C 0 / ((M : ℝ) + 1)) := by ring
    linarith
  have hl : Tendsto (fun M : ℕ => a + 2 * max C 0 * (1 / ((M : ℝ) + 1))) atTop
      (𝓝 (a + 2 * max C 0 * 0)) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _).const_add _
  rw [mul_zero, add_zero] at hl
  exact ge_of_tendsto' hl key

/-- moments under `Q` -/
lemma Q_mom (hT : 0 < T) (hμ : Continuous μU) (hPs : ∀ P ∈ Ps, Good μU P)
    (hQV : ∀ P ∈ Ps, ∃ A, QV μU P A) (hQ : Q ∈ Qset Ps μU) {n : ℕ} (hn : 1 ≤ n) {s t : TT T}
    (h : s ≤ t) : ∫⁻ x, ENNReal.ofReal ((bt t x - bt s x) ^ (2 * n)) ∂Q ≤
      ENNReal.ofReal (((2 * n - 1) * (μU t - μU s)) ^ n) :=
  TRF hT hμ hPs hQV hQ (ι := Bool) (fun b => if b then t else s)
    (F := fun v => (v true - v false) ^ (2 * n)) (by fun_prop)
    (fun v => (even_two_mul n).pow_nonneg _) (by simpa using Lam_mom hT hμ hPs hQV hn h)

lemma block_inK (hT : 0 < T) {s t : TT T} (h : s ≤ t) (Z : Ω T →ᵇ ℝ)
    (hZ : Measurable[canonFilt T s] (Z : Ω T → ℝ)) :
    InK Ps μU (fun ω => Z ω * (B t ω - B s ω)) := by
  have h1 : IsInt Ps μU s t _ _ := IsInt.of_list (l := [⟨s, t, h, Z, hZ⟩])
    (by intro c hc; rw [List.mem_singleton] at hc; subst hc; exact ⟨le_rfl, le_rfl⟩)
  have h2 := (h1.inKOn hT).mono s.2.1 t.2.2
  have e : Lint [(⟨s, t, h, Z, hZ⟩ : Blk T)] = fun ω => Z ω * (B t ω - B s ω) := by
    funext ω; simp [Lint, Lgen]
  rwa [e] at h2

lemma cyl_meas {ι : Type*} [Finite ι] {s : TT T} (ts : ι → TT T) (hts : ∀ i, ts i ≤ s)
    {G : (ι → ℝ) → ℝ} (hG : Continuous G) :
    Measurable[canonFilt T s] (fun ω : Ω T => G fun i => B (ts i) ω) := by
  letI : MeasurableSpace (Ω T) := canonFilt T s
  exact hG.measurable.comp (measurable_pi_iff.2 fun i => meas_B (hts i))

/-- the martingale test under `Q` -/
lemma Q_test (hT : 0 < T) (hμ : Continuous μU) (hPs : ∀ P ∈ Ps, Good μU P)
    (hQV : ∀ P ∈ Ps, ∃ A, QV μU P A) (hQ : Q ∈ Qset Ps μU) {ι : Type*} [Finite ι] {s t : TT T}
    (h : s ≤ t) (ts : ι → TT T) (hts : ∀ i, ts i ≤ s) (G : (ι → ℝ) →ᵇ ℝ) :
    ∫ x, G (fun i => bt (ts i) x) * (bt t x - bt s x) ∂Q = 0 := by
  have key : ∀ G : (ι → ℝ) →ᵇ ℝ, ∫ x, G (fun i => bt (ts i) x) * (bt t x - bt s x) ∂Q ≤ 0 := by
    intro G
    have hBc : Continuous fun ω : Ω T => fun i => B (ts i) ω := continuous_pi fun i => continuous_B _
    let Z : Ω T →ᵇ ℝ := G.compContinuous ⟨_, hBc⟩
    have hZ : Measurable[canonFilt T s] (Z : Ω T → ℝ) := cyl_meas ts hts G.continuous
    have h1 : Lam Ps μU (fun ω => Z ω * (B t ω - B s ω)) ≤ ((0 : ℝ) : EReal) :=
      Lam_le (block_inK hT h Z hZ) (QS.of_forall fun ω => by rw [zero_add])
    have h2 : Lam Ps μU (fun ω => (Z ω * (B t ω - B s ω)) ^ 2) ≤
        ((‖G‖ ^ 2 * ((2 * (1:ℕ) - 1) * (μU t - μU s)) ^ 1 : ℝ) : EReal) := by
      refine (Lam_mono (QS.of_forall fun ω => ?_)).trans
        (Lam_smul_le hT (sq_nonneg ‖G‖) (Lam_mom hT hμ hPs hQV le_rfl h))
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs (Z ω)]
      gcongr
      exact G.norm_coe_le_norm _
    exact (TRS hT hμ hPs hQV hQ (ι := ι ⊕ Bool) (Sum.elim ts fun b => if b then t else s)
      (F := fun v => G (fun i => v (Sum.inl i)) * (v (Sum.inr true) - v (Sum.inr false)))
      ((G.continuous.comp (by fun_prop)).mul (by fun_prop)) h1 h2).2
  refine le_antisymm (key G) ?_
  have := key (-G)
  simp only [BoundedContinuousFunction.coe_neg, Pi.neg_apply, neg_mul, integral_neg] at this
  linarith

lemma bt_L2 (hT : 0 < T) (hμ : Continuous μU) (hPs : ∀ P ∈ Ps, Good μU P)
    (hQV : ∀ P ∈ Ps, ∃ A, QV μU P A) (hQ : Q ∈ Qset Ps μU) (t : TT T) :
    ∫⁻ x, ENNReal.ofReal (bt t x ^ 2) ∂Q ≤ ENNReal.ofReal (μU t - μU 0) :=
  TRF hT hμ hPs hQV hQ (ι := Unit) (fun _ => t) (F := fun v => v () ^ 2) (by fun_prop)
    (fun v => sq_nonneg _) (Lam_sq hT hμ hPs hQV t)

/-- first two claims of the proposition -/
lemma Q_mart (hT : 0 < T) (hμ : Continuous μU) (hPs : ∀ P ∈ Ps, Good μU P)
    (hQV : ∀ P ∈ Ps, ∃ A, QV μU P A) (hQ : Q ∈ Qset Ps μU) :
    Martingale (fun t x => (Btilde t x).toReal) (tildeFilt T) Q := by
  haveI := hQ.1
  have hint : ∀ t, Integrable (bt t) Q := fun t =>
    (L2_of (measurable_bt t).aemeasurable (sub_nonneg.2 (μU.mono t.2.1))
      (bt_L2 hT hμ hPs hQV hQ t)).1.integrable (by norm_num)
  refine mart_of_set (fun t => ?_) hint fun s t hst S hS => ?_
  · refine measurable_ereal_toReal.comp ?_
    exact measurable_iff_comap_le.2 (le_iSup₂_of_le t le_rfl le_rfl)
  · refine crit (V := EReal) (I := {u : TT T // u ≤ s}) (Y := fun u => Btilde u.1)
      (fun u => measurable_Btilde _) ((hint t).sub (hint s)) (fun F G => ?_) ?_
    · have hc : Continuous fun v : F → ℝ => (fun i => (v i : EReal) : F → EReal) :=
        continuous_pi fun i => continuous_coe_real_ereal.comp (continuous_apply i)
      rw [← Q_test hT hμ hPs hQV hQ hst (ι := F) (fun i => i.1.1) (fun i => i.1.2)
        (G.compContinuous ⟨_, hc⟩)]
      refine integral_congr_ae ?_
      have hfin : ∀ᵐ x ∂Q, ∀ i : F, Fin' i.1.1 x :=
        ae_all_iff.2 fun i => ae_fin hT hμ hPs hQV hQ _
      filter_upwards [hfin] with x hx
      simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, Pi.sub_apply]
      congr 2
      funext i; exact (hx i).coe
    · have : (⨆ u : {u : TT T // u ≤ s}, MeasurableSpace.comap (Btilde u.1 : Ωt T → EReal)
          inferInstance) = tildeFilt T s := by rw [iSup_subtype]; rfl
      rw [this]; exact hS

end transfer

end UncertainPricing.Superrep

namespace UncertainPricing.Superrep

open MeasureTheory Filter Topology BoundedContinuousFunction
open scoped ENNReal

section schauder

variable {T : ℝ}

noncomputable def ramp (y : ℝ) : ℝ := max 0 (min 1 y)

lemma ramp_cont : Continuous ramp := by unfold ramp; fun_prop

lemma ramp_zero {y : ℝ} (h : y ≤ 0) : ramp y = 0 := by
  unfold ramp; exact max_eq_left ((min_le_right _ _).trans h)

lemma ramp_one {y : ℝ} (h : 1 ≤ y) : ramp y = 1 := by
  unfold ramp; rw [min_eq_left h]; exact max_eq_right zero_le_one

lemma ramp_mid {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : ramp y = y := by
  unfold ramp; rw [min_eq_right h1, max_eq_right h0]

lemma ramp_lip (x y : ℝ) : |ramp x - ramp y| ≤ |x - y| := by
  unfold ramp
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  exact (abs_min_sub_min_le_max _ _ _ _).trans (by simp)

lemma ramp_two (z : ℝ) : ramp (2 * z) + ramp (2 * z - 1) = 2 * ramp z := by
  rcases le_total z 0 with h | h
  · rw [ramp_zero (by linarith), ramp_zero (by linarith), ramp_zero h]; ring
  rcases le_total 1 z with h1 | h1
  · rw [ramp_one (by linarith), ramp_one (by linarith), ramp_one h1]; ring
  rcases le_total z (1/2) with h2 | h2
  · rw [ramp_mid (by linarith) (by linarith), ramp_zero (by linarith), ramp_mid h h1]; ring
  · rw [ramp_one (by linarith), ramp_mid (by linarith) (by linarith), ramp_mid h h1]; ring

lemma ramp_tent (z : ℝ) : 0 ≤ ramp z - ramp (2 * z - 1) ∧ ramp z - ramp (2 * z - 1) ≤ 1 / 2 ∧
    (z ≤ 0 ∨ 1 ≤ z → ramp z - ramp (2 * z - 1) = 0) := by
  rcases le_total z 0 with h | h
  · rw [ramp_zero (y := 2 * z - 1) (by linarith), ramp_zero h]; norm_num
  rcases le_total 1 z with h1 | h1
  · rw [ramp_one (y := 2 * z - 1) (by linarith), ramp_one h1]; norm_num
  rcases le_total z (1/2) with h2 | h2
  · rw [ramp_zero (y := 2 * z - 1) (by linarith), ramp_mid h h1]
    refine ⟨by linarith, by linarith, ?_⟩
    rintro (h3 | h3) <;> linarith
  · rw [ramp_mid (y := 2 * z - 1) (by linarith) (by linarith), ramp_mid h h1]
    refine ⟨by linarith, by linarith, ?_⟩
    rintro (h3 | h3) <;> linarith

/-- dyadic points -/
noncomputable def dp (hT : 0 ≤ T) (n k : ℕ) : TT T := Set.projIcc 0 T hT (k * T / 2 ^ n)

lemma dp_coe (hT : 0 ≤ T) {n k : ℕ} (hk : k ≤ 2 ^ n) : (dp hT n k : ℝ) = k * T / 2 ^ n := by
  have h2 : (0:ℝ) < 2 ^ n := by positivity
  have hk' : (k:ℝ) ≤ 2 ^ n := by exact_mod_cast hk
  unfold dp
  rw [Set.projIcc_of_mem hT ⟨by positivity, by rw [div_le_iff₀ h2]; nlinarith⟩]

lemma dp_succ (hT : 0 ≤ T) (n k : ℕ) : dp hT (n + 1) (2 * k) = dp hT n k := by
  unfold dp; congr 1; push_cast; rw [pow_succ]; field_simp

lemma dp_mono (hT : 0 ≤ T) (n : ℕ) : Monotone (dp hT n) := fun a b h => by
  unfold dp
  refine Set.monotone_projIcc hT ?_
  have : (a:ℝ) ≤ b := by exact_mod_cast h
  gcongr

lemma dp_zero (hT : 0 ≤ T) (n : ℕ) : (dp hT n 0 : ℝ) = 0 := by
  rw [dp_coe hT (Nat.zero_le _)]; simp

lemma dp_add (hT : 0 ≤ T) (n m k : ℕ) : dp hT (n + m) (2 ^ m * k) = dp hT n k := by
  induction m with
  | zero => simp
  | succ m ih => rw [← ih, ← dp_succ hT (n + m), ← add_assoc]; congr 1; ring

noncomputable def rmp (T : ℝ) (n k : ℕ) : C(TT T, ℝ) :=
  ⟨fun t => ramp (2 ^ n * (t : ℝ) / T - k), ramp_cont.comp (by fun_prop)⟩

/-- piecewise linear path with values `w k - w 0` at the `k`-th dyadic point -/
noncomputable def Sch (T : ℝ) (n : ℕ) (w : ℕ → ℝ) : Ω T :=
  ⟨∑ k ∈ Finset.range (2 ^ n), (w (k + 1) - w k) • rmp T n k, fun h => by
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply,
      smul_eq_mul, rmp, ContinuousMap.coe_mk]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [ramp_zero (by simp), mul_zero]⟩

lemma Sch_apply (n : ℕ) (w : ℕ → ℝ) (t : TT T) : B t (Sch T n w) =
    ∑ k ∈ Finset.range (2 ^ n), (w (k + 1) - w k) * ramp (2 ^ n * (t : ℝ) / T - k) := by
  unfold B Sch
  simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply,
      smul_eq_mul, rmp, ContinuousMap.coe_mk]

lemma Sch_cont (n : ℕ) : Continuous (Sch T n) := by
  refine Continuous.subtype_mk (continuous_finset_sum _ fun k _ => ?_) _
  exact ((continuous_apply (k+1)).sub (continuous_apply k)).smul continuous_const

lemma Sch_dp (hT : 0 < T) (n : ℕ) (w : ℕ → ℝ) {j : ℕ} (hj : j ≤ 2 ^ n) :
    B (dp hT.le n j) (Sch T n w) = w j - w 0 := by
  rw [Sch_apply, dp_coe hT.le hj, ← Finset.sum_range_sub w j]
  have e : (2:ℝ) ^ n * ((j:ℝ) * T / 2 ^ n) / T = j := by field_simp
  rw [e, ← Finset.sum_subset (Finset.range_subset_range.2 hj)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have : (k:ℝ) + 1 ≤ j := by exact_mod_cast Finset.mem_range.1 hk
    rw [ramp_one (by linarith), mul_one]
  · intro k _ hk
    have : (j:ℝ) ≤ k := by exact_mod_cast not_lt.1 fun h => hk (Finset.mem_range.2 h)
    rw [ramp_zero (by linarith), mul_zero]

lemma sum_range_two (f : ℕ → ℝ) (N : ℕ) : ∑ k ∈ Finset.range (2 * N), f k =
    ∑ k ∈ Finset.range N, (f (2 * k) + f (2 * k + 1)) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ← ih, mul_add, mul_one, Finset.sum_range_succ,
      Finset.sum_range_succ]; ring

lemma Sch_step (n : ℕ) (w : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ k < 2 ^ (n+1), |w (k + 1) - w k| ≤ c) (t : TT T) :
    |B t (Sch T (n+1) w) - B t (Sch T n fun k => w (2 * k))| ≤ c := by
  rw [Sch_apply, Sch_apply, show 2 ^ (n+1) = 2 * 2 ^ n by ring, sum_range_two,
    ← Finset.sum_sub_distrib]
  set y : ℝ := 2 ^ n * (t : ℝ) / T with hy
  have e : ∀ k : ℕ, ((w (2 * k + 1) - w (2 * k)) * ramp (2 ^ (n+1) * (t:ℝ) / T - (2 * k : ℕ)) +
      (w (2 * k + 1 + 1) - w (2 * k + 1)) * ramp (2 ^ (n+1) * (t:ℝ) / T - (2 * k + 1 : ℕ))) -
      (w (2 * (k + 1)) - w (2 * k)) * ramp (y - k) =
      ((w (2 * k + 1) - w (2 * k)) - (w (2 * k + 1 + 1) - w (2 * k + 1))) *
        (ramp (y - k) - ramp (2 * (y - k) - 1)) := by
    intro k
    have e1 : (2:ℝ) ^ (n+1) * (t:ℝ) / T - (2 * k : ℕ) = 2 * (y - k) := by
      rw [hy, pow_succ]; push_cast; ring
    have e2 : (2:ℝ) ^ (n+1) * (t:ℝ) / T - (2 * k + 1 : ℕ) = 2 * (y - k) - 1 := by
      rw [hy, pow_succ]; push_cast; ring
    rw [e1, e2, show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
    linear_combination (w (2 * k + 1) - w (2 * k)) * ramp_two (y - k)
  simp_rw [e]
  have hb : ∀ k ∈ Finset.range (2 ^ n), |((w (2 * k + 1) - w (2 * k)) -
      (w (2 * k + 1 + 1) - w (2 * k + 1))) * (ramp (y - k) - ramp (2 * (y - k) - 1))| ≤
      if k = ⌊y⌋₊ then c else 0 := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    obtain ⟨t1, t2, t3⟩ := ramp_tent (y - k)
    split_ifs with hky
    · rw [abs_mul, abs_of_nonneg t1]
      have a1 := h (2 * k) (by rw [pow_succ]; omega)
      have a2 := h (2 * k + 1) (by rw [pow_succ]; omega)
      have a3 := (abs_sub (w (2 * k + 1) - w (2 * k)) (w (2 * k + 1 + 1) - w (2 * k + 1)))
      nlinarith [abs_nonneg ((w (2 * k + 1) - w (2 * k)) - (w (2 * k + 1 + 1) - w (2 * k + 1)))]
    · rw [t3, mul_zero, abs_zero]
      by_contra hcon
      push Not at hcon
      refine hky (Eq.symm ((Nat.floor_eq_iff ?_).2 ⟨by linarith [hcon.1], by linarith [hcon.2]⟩))
      have : (0:ℝ) ≤ k := Nat.cast_nonneg k
      linarith [hcon.1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hb).trans ?_)
  rw [Finset.sum_ite_eq']
  split_ifs
  · exact le_rfl
  · exact hc

/-- interpolation of a function on `[0,T]` -/
noncomputable def Ip (hT : 0 ≤ T) (n : ℕ) (v : TT T → ℝ) : Ω T := Sch T n fun k => v (dp hT n k)

/-- the dyadic increments -/
noncomputable def di (hT : 0 ≤ T) (v : TT T → ℝ) (m k : ℕ) : ℝ :=
  v (dp hT m (k + 1)) - v (dp hT m k)

lemma dist_le_of {ω ω' : Ω T} {c : ℝ} (hc : 0 ≤ c) (h : ∀ t, |B t ω - B t ω'| ≤ c) :
    dist ω ω' ≤ c := by
  change dist ω.1 ω'.1 ≤ c
  rw [ContinuousMap.dist_le hc]
  intro t; rw [Real.dist_eq]; exact h t

lemma le_dist (ω ω' : Ω T) (t : TT T) : |B t ω - B t ω'| ≤ dist ω ω' := by
  change _ ≤ dist ω.1 ω'.1
  rw [← Real.dist_eq]; exact ContinuousMap.dist_apply_le_dist t

lemma Ip_step (hT : 0 ≤ T) (n : ℕ) (v : TT T → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ k < 2 ^ (n+1), |di hT v (n+1) k| ≤ c) : dist (Ip hT n v) (Ip hT (n+1) v) ≤ c := by
  rw [dist_comm]
  refine dist_le_of hc fun t => ?_
  have := Sch_step (T := T) n (fun k => v (dp hT (n+1) k)) hc h t
  simp_rw [dp_succ] at this
  exact this

lemma Ip_dp (hT : 0 < T) (n m : ℕ) (v : TT T → ℝ) {j : ℕ} (hj : j ≤ 2 ^ n) :
    B (dp hT.le n j) (Ip hT.le (n + m) v) = v (dp hT.le n j) - v (dp hT.le 0 0) := by
  have h1 : 2 ^ m * j ≤ 2 ^ (n + m) := by rw [pow_add, mul_comm]; gcongr
  rw [← dp_add hT.le n m j, Ip, Sch_dp hT _ _ h1]
  congr 2
  exact Subtype.ext (by rw [dp_zero, dp_zero])

/-- dyadic approximation of a time -/
noncomputable def da (hT : 0 ≤ T) (t : TT T) (n : ℕ) : TT T := dp hT n ⌊2 ^ n * (t : ℝ) / T⌋₊

lemma da_facts (hT : 0 < T) (t : TT T) (n : ℕ) : ⌊2 ^ n * (t : ℝ) / T⌋₊ ≤ 2 ^ n ∧
    da hT.le t n ≤ t ∧ (t : ℝ) - da hT.le t n ≤ T / 2 ^ n := by
  have h2 : (0:ℝ) < 2 ^ n := by positivity
  have hy : 0 ≤ 2 ^ n * (t : ℝ) / T := by have := t.2.1; positivity
  have h1 : ⌊2 ^ n * (t : ℝ) / T⌋₊ ≤ 2 ^ n := by
    have : 2 ^ n * (t : ℝ) / T ≤ (2 ^ n : ℕ) := by
      rw [div_le_iff₀ hT]; push_cast; have := t.2.2; gcongr
    exact Nat.floor_le_of_le this
  have a1 := Nat.floor_le hy
  have a2 := Nat.lt_floor_add_one (2 ^ n * (t : ℝ) / T)
  have e : (t:ℝ) = (2 ^ n * (t : ℝ) / T) * T / 2 ^ n := by field_simp
  refine ⟨h1, ?_, ?_⟩
  · change (da hT.le t n : ℝ) ≤ t
    rw [da, dp_coe hT.le h1, e]
    gcongr
    rwa [← e]
  · rw [da, dp_coe hT.le h1]
    nth_rewrite 1 [e]
    rw [← sub_div, ← sub_mul]
    gcongr
    nlinarith

lemma da_tendsto (hT : 0 < T) (t : TT T) : Tendsto (da hT.le t) atTop (𝓝 t) := by
  rw [tendsto_subtype_rng]
  have h1 : Tendsto (fun n : ℕ => (t:ℝ) - T * (1/2) ^ n) atTop (𝓝 ((t:ℝ) - T * 0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul T).const_sub _
  rw [mul_zero, sub_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n => ?_)
    fun n => (da_facts hT t n).2.1
  have := (da_facts hT t n).2.2
  have e : T * (1/2 : ℝ) ^ n = T / 2 ^ n := by rw [one_div, inv_pow]; ring
  dsimp only; rw [e]; linarith

instance : CompleteSpace (Ω T) := by
  have : IsClosed {ω : C(TT T, ℝ) | ∀ h : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T, ω ⟨0, h⟩ = 0} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun h => isClosed_eq (continuous_eval_const _) continuous_const
  exact this.completeSpace_coe

lemma Ip_conv (hT : 0 < T) {v : TT T → ℝ} {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) {N : ℕ}
    (h : ∀ m ≥ N, ∀ k < 2 ^ m, |di hT.le v m k| ≤ θ ^ m) :
    ∃ ω : Ω T, Tendsto (fun n => Ip hT.le n v) atTop (𝓝 ω) := by
  refine cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist ?_)
  have hs : Summable fun n : ℕ => θ ^ (n + 1) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one h0.le h1)
  refine Summable.of_norm_bounded_eventually_nat hs ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.norm_of_nonneg dist_nonneg]
  exact Ip_step hT.le n v (by positivity) (h (n+1) (by omega))

/-- limits of interpolations take the right values at dyadic points -/
lemma Ip_lim_dp (hT : 0 < T) {v : TT T → ℝ} {ω : Ω T}
    (h : Tendsto (fun n => Ip hT.le n v) atTop (𝓝 ω)) (n : ℕ) {j : ℕ} (hj : j ≤ 2 ^ n) :
    B (dp hT.le n j) ω = v (dp hT.le n j) - v (dp hT.le 0 0) := by
  have h1 : Tendsto (fun m => B (dp hT.le n j) (Ip hT.le (m + n) v)) atTop
      (𝓝 (B (dp hT.le n j) ω)) :=
    ((continuous_B _).tendsto _).comp (h.comp (tendsto_add_atTop_nat n))
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun m => ?_)
  rw [add_comm m n, Ip_dp hT n m v hj]

end schauder

section kolm

variable {T : ℝ} {α : Type*} [MeasurableSpace α] {Q : Measure α} [IsProbabilityMeasure Q]

lemma exists_theta {p : ℕ} (hp : 1 ≤ p) : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ θ ^ (2 * p) = 1 / 2 := by
  have h2 : 2 * p ≠ 0 := by omega
  refine ⟨(1/2 : ℝ) ^ (((2 * p : ℕ) : ℝ)⁻¹), by positivity, ?_, ?_⟩
  · exact Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  · exact Real.rpow_inv_natCast_pow (by norm_num) h2

/-- dyadic increments are eventually small -/
lemma ae_small (hT : 0 < T) {b : TT T → α → ℝ} (hb : ∀ t, Measurable (b t)) {p : ℕ}
    {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ^ (2 * p) = 1 / 2) {C : ℝ} (hC : 0 ≤ C)
    (hmom : ∀ s t : TT T, s ≤ t → ∫⁻ x, ENNReal.ofReal ((b t x - b s x) ^ (2 * p)) ∂Q ≤
      ENNReal.ofReal (C * ((t : ℝ) - s) ^ 3)) :
    ∀ᵐ x ∂Q, ∃ N, ∀ m ≥ N, ∀ k < 2 ^ m, |di hT.le (fun t => b t x) m k| ≤ θ ^ m := by
  let A : ℕ → Set α := fun m => {x | ∃ k < 2 ^ m, θ ^ m < |di hT.le (fun t => b t x) m k|}
  have h1 : ∀ m, Q (A m) ≤ ENNReal.ofReal (C * T ^ 3 * (1/2) ^ m) := by
    intro m
    have hθm : 0 < θ ^ m := by positivity
    have hsub : A m ⊆ ⋃ k ∈ Finset.range (2 ^ m), {x | ENNReal.ofReal ((1/2) ^ m) ≤
        ENNReal.ofReal ((b (dp hT.le m (k+1)) x - b (dp hT.le m k) x) ^ (2 * p))} := by
      rintro x ⟨k, hk, hx⟩
      simp only [Set.mem_iUnion, Finset.mem_range]
      refine ⟨k, hk, ENNReal.ofReal_le_ofReal ?_⟩
      rw [← hθ, ← pow_mul, mul_comm, pow_mul, ← (even_two_mul p).pow_abs
        (b (dp hT.le m (k+1)) x - b (dp hT.le m k) x)]
      exact pow_le_pow_left₀ hθm.le hx.le _
    calc Q (A m) ≤ ∑ k ∈ Finset.range (2 ^ m), Q {x | ENNReal.ofReal ((1/2) ^ m) ≤
        ENNReal.ofReal ((b (dp hT.le m (k+1)) x - b (dp hT.le m k) x) ^ (2 * p))} :=
          (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
      _ ≤ ∑ k ∈ Finset.range (2 ^ m), ENNReal.ofReal (C * T ^ 3 * (1/4) ^ m) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk' := Finset.mem_range.1 hk
          have hpos : (0:ℝ) < (1/2) ^ m := by positivity
          refine (meas_ge_le_lintegral_div (((hb _).sub (hb _)).pow_const _).ennreal_ofReal.aemeasurable
            (ENNReal.ofReal_pos.2 hpos).ne' ENNReal.ofReal_ne_top).trans ?_
          refine (ENNReal.div_le_div_right (hmom _ _ (dp_mono hT.le m (Nat.le_succ k))) _).trans ?_
          rw [← ENNReal.ofReal_div_of_pos hpos]
          refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          rw [dp_coe hT.le hk', dp_coe hT.le hk'.le]
          have e1 : ((k + 1 : ℕ) : ℝ) * T / 2 ^ m - k * T / 2 ^ m = T * (1/2) ^ m := by
            push_cast; rw [one_div, inv_pow]; ring
          rw [e1, mul_pow, show (1/4 : ℝ) = (1/2) * (1/2) by norm_num, mul_pow]
          field_simp
      _ = _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          push_cast
          rw [show (1/4 : ℝ) = (1/2) * (1/2) by norm_num, mul_pow]
          have : (2:ℝ) ^ m * (1/2) ^ m = 1 := by rw [← mul_pow]; norm_num
          linear_combination (C * T ^ 3 * (1/2) ^ m) * this
  have h2 : ∑' m, Q (A m) ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (∑' m : ℕ, C * T ^ 3 * (1/2) ^ m))
      ENNReal.ofReal_ne_top ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)]
    exact ENNReal.tsum_le_tsum h1
  filter_upwards [ae_eventually_notMem h2] with x hx
  obtain ⟨N, hN⟩ := eventually_atTop.1 hx
  refine ⟨N, fun m hm k hk => not_lt.1 fun h => hN m hm ⟨k, hk, h⟩⟩

lemma measurable_Ip (hT : 0 ≤ T) {b : TT T → α → ℝ} (hb : ∀ t, Measurable (b t)) (n : ℕ) :
    Measurable fun x => Ip hT n (fun t => b t x) :=
  (Sch_cont n).measurable.comp (measurable_pi_iff.2 fun k => hb _)

/-- Kolmogorov's continuity criterion -/
theorem KOL (hT : 0 < T) {b : TT T → α → ℝ} (hb : ∀ t, Measurable (b t)) {p : ℕ} (hp : 1 ≤ p)
    {C : ℝ} (hC : 0 ≤ C)
    (hmom : ∀ s t : TT T, s ≤ t → ∫⁻ x, ENNReal.ofReal ((b t x - b s x) ^ (2 * p)) ∂Q ≤
      ENNReal.ofReal (C * ((t : ℝ) - s) ^ 3)) (h0 : ∀ᵐ x ∂Q, b (dp hT.le 0 0) x = 0) :
    ∃ X : α → Ω T, (∀ t, Measurable fun x => B t (X x)) ∧ ∀ t, ∀ᵐ x ∂Q, B t (X x) = b t x := by
  classical
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := exists_theta hp
  let G : Set α := {x | ∃ N, ∀ m ≥ N, ∀ k < 2 ^ m, |di hT.le (fun t => b t x) m k| ≤ θ ^ m}
  have hGm : MeasurableSet G := by
    have : G = ⋃ N, ⋂ m, ⋂ (_ : m ≥ N), ⋂ k, ⋂ (_ : k < 2 ^ m),
        {x | |di hT.le (fun t => b t x) m k| ≤ θ ^ m} := by ext x; simp [G]
    rw [this]
    refine MeasurableSet.iUnion fun N => MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_le (continuous_abs.measurable.comp ((hb _).sub (hb _))) measurable_const
  have hGae : ∀ᵐ x ∂Q, x ∈ G := ae_small hT hb hθ0 hθ hC hmom
  have hex : ∀ x ∈ G, ∃ ω : Ω T, Tendsto (fun n => Ip hT.le n fun t => b t x) atTop (𝓝 ω) :=
    fun x ⟨N, hN⟩ => Ip_conv hT hθ0 hθ1 hN
  let X : α → Ω T := fun x => if h : x ∈ G then (hex x h).choose else Sch T 0 fun _ => 0
  have hX : ∀ x ∈ G, Tendsto (fun n => Ip hT.le n fun t => b t x) atTop (𝓝 (X x)) := by
    intro x hx; simp only [X, dif_pos hx]; exact (hex x hx).choose_spec
  have hXm : ∀ t, Measurable fun x => B t (X x) := by
    intro t
    refine measurable_of_tendsto_metrizable (f := fun n => G.indicator fun x =>
      B t (Ip hT.le n fun t => b t x)) (fun n =>
        ((measurable_B t).comp (measurable_Ip hT.le hb n)).indicator hGm)
      (tendsto_pi_nhds.2 fun x => ?_)
    by_cases hx : x ∈ G
    · simp only [Set.indicator_of_mem hx]
      exact ((continuous_B t).tendsto _).comp (hX x hx)
    · simp only [Set.indicator_of_notMem hx, X, dif_neg hx, Sch_apply]
      simp
  refine ⟨X, hXm, fun t => ?_⟩
  let u := da hT.le t
  have hu := da_facts hT t
  have h1 : ∀ᵐ x ∂Q, ∀ n, B (u n) (X x) = b (u n) x := by
    filter_upwards [hGae, h0] with x hx h0 n
    rw [show u n = dp hT.le n _ from rfl, Ip_lim_dp hT (hX x hx) n (hu n).1, h0, sub_zero]
  have h2 : ∫⁻ x, ENNReal.ofReal ((b t x - B t (X x)) ^ (2 * p)) ∂Q ≤ 0 := by
    calc _ = ∫⁻ x, liminf (fun n => ENNReal.ofReal ((b t x - b (u n) x) ^ (2 * p))) atTop ∂Q := by
          refine lintegral_congr_ae ?_
          filter_upwards [h1] with x hx
          refine (Tendsto.liminf_eq (ENNReal.tendsto_ofReal ?_)).symm
          have h3 : Tendsto (fun n => B (u n) (X x)) atTop (𝓝 (B t (X x))) :=
            ((X x).1.continuous.tendsto t).comp (da_tendsto hT t)
          simp_rw [hx] at h3
          exact (h3.const_sub _).pow _
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal ((b t x - b (u n) x) ^ (2 * p)) ∂Q) atTop :=
          lintegral_liminf_le fun n => (((hb _).sub (hb _)).pow_const _).ennreal_ofReal
      _ ≤ liminf (fun n => ENNReal.ofReal (C * ((t:ℝ) - u n) ^ 3)) atTop :=
          liminf_le_liminf (Eventually.of_forall fun n => hmom _ _ (hu n).2.1)
      _ = 0 := by
          refine Tendsto.liminf_eq ?_
          have h3 : Tendsto (fun n => (u n : ℝ)) atTop (𝓝 t) :=
            (continuous_subtype_val.tendsto _).comp (da_tendsto hT t)
          have h4 := ((h3.const_sub (t:ℝ)).pow 3).const_mul C
          rw [sub_self, zero_pow (by norm_num), mul_zero] at h4
          simpa using ENNReal.tendsto_ofReal h4
  have h3 := (lintegral_eq_zero_iff
    (((hb t).sub (hXm t)).pow_const (2 * p)).ennreal_ofReal).1 (le_antisymm h2 bot_le)
  filter_upwards [h3] with x hx
  have h4 : (b t x - B t (X x)) ^ (2 * p) ≤ 0 := ENNReal.ofReal_eq_zero.1 hx
  have h5 : (b t x - B t (X x)) ^ (2 * p) = 0 := le_antisymm h4 ((even_two_mul p).pow_nonneg _)
  have h6 := (pow_eq_zero_iff (by omega)).1 h5
  linarith

end kolm

section p52

variable {T : ℝ} {Ps : Set (Measure (Ω T))} {μU : StieltjesFunction ℝ} {Q : Measure (Ωt T)}

/-- from Hölder continuity: a high power is dominated by a cube -/
lemma holder_cube (hT : 0 < T) (hHol : IsHolder T μU) : ∃ p : ℕ, 1 ≤ p ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ s t : TT T, s ≤ t → (μU t - μU s) ^ p ≤ C * ((t:ℝ) - s) ^ 3 := by
  obtain ⟨K, a, hK, ha, h⟩ := hHol
  obtain ⟨p, hp⟩ := exists_nat_gt (3 / a)
  have hp3 : 3 < p * a := by rwa [div_lt_iff₀ ha] at hp
  have hp1 : 1 ≤ p := by
    have : 0 < 3 / a := by positivity
    exact_mod_cast (this.trans hp)
  refine ⟨p, hp1, K ^ p * T ^ (p * a - 3), by positivity, fun s t hst => ?_⟩
  have hst' : (s:ℝ) ≤ t := hst
  have h1 := h s t s.2.1 hst t.2.2
  have h0 : 0 ≤ (t:ℝ) - s := sub_nonneg.2 hst
  rw [abs_of_nonneg h0] at h1
  rcases h0.eq_or_lt with h2 | h2
  · have : s = t := Subtype.ext (by linarith)
    subst this; simp [show p ≠ 0 by omega]
  calc (μU t - μU s) ^ p ≤ (K * ((t:ℝ) - s) ^ a) ^ p := by
        gcongr; exact sub_nonneg.2 (μU.mono hst)
    _ = K ^ p * (((t:ℝ) - s) ^ (p * a - 3) * ((t:ℝ) - s) ^ 3) := by
        rw [mul_pow, ← Real.rpow_natCast (((t:ℝ) - s) ^ a), ← Real.rpow_mul h0,
          ← Real.rpow_natCast ((t:ℝ) - s) 3, ← Real.rpow_add h2]
        congr 2; push_cast; ring
    _ ≤ K ^ p * (T ^ (p * a - 3) * ((t:ℝ) - s) ^ 3) := by
        have h5 : (t:ℝ) - s ≤ T := by linarith [t.2.2, s.2.1]
        have h6 : 0 ≤ p * a - 3 := by linarith
        gcongr
    _ = _ := by ring

theorem P52 (hT : 0 < T) (hμ : Continuous μU) (hPs : ∀ P ∈ Ps, Good μU P)
    (hQV : ∀ P ∈ Ps, ∃ A, QV μU P A) (hHol : IsHolder T μU) (hQ : Q ∈ Qset Ps μU) :
    ∃ X : TT T → Ωt T → ℝ, IsContModif Q X := by
  haveI := hQ.1
  obtain ⟨p, hp, C, hC, hh⟩ := holder_cube hT hHol
  have hb0 : ∀ᵐ x ∂Q, bt (dp hT.le 0 0) x = 0 := by
    have h1 := TRF hT hμ hPs hQV hQ (ι := Unit) (fun _ => dp hT.le 0 0) (F := fun v => v () ^ 2)
      (by fun_prop) (fun v => sq_nonneg _) (a := 0) (by
        refine (Lam_mono (QS.of_forall fun ω => ?_)).trans (Lam_const_le hT 0)
        rw [B_zero (dp_zero hT.le 0)]; simp)
    rw [ENNReal.ofReal_zero] at h1
    have h2 := (lintegral_eq_zero_iff ((measurable_bt _).pow_const 2).ennreal_ofReal).1
      (le_antisymm h1 bot_le)
    filter_upwards [h2] with x hx
    have h4 : (bt (dp hT.le 0 0) x) ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.1 hx
    exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h4 (sq_nonneg _))
  obtain ⟨X, hXm, hX⟩ := KOL (Q := Q) hT (b := bt) measurable_bt hp
    (C := (2 * p - 1) ^ p * C) (by
      have : (1:ℝ) ≤ p := by exact_mod_cast hp
      have : (0:ℝ) ≤ 2 * p - 1 := by linarith
      positivity) (fun s t hst => by
      refine (Q_mom hT hμ hPs hQV hQ hp hst).trans (ENNReal.ofReal_le_ofReal ?_)
      have : (1:ℝ) ≤ p := by exact_mod_cast hp
      have h2 : (0:ℝ) ≤ 2 * p - 1 := by linarith
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hh s t hst) (by positivity)) hb0
  refine ⟨fun t x => B t (X x), hXm, fun x => (X x).1.continuous, fun x h0 => (X x).2 h0,
    fun t => ?_⟩
  filter_upwards [hX t, ae_fin hT hμ hPs hQV hQ t] with x h1 h2
  rw [h1, h2.coe]

end p52

end UncertainPricing.Superrep

namespace UncertainPricing.Superrep

open MeasureTheory Filter Topology BoundedContinuousFunction
open scoped ENNReal

section interp

variable {T : ℝ}

lemma Sch_da (hT : 0 < T) (n : ℕ) (w : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ k < 2 ^ n, |w (k + 1) - w k| ≤ c) (t : TT T) :
    |B t (Sch T n w) - B (da hT.le t n) (Sch T n w)| ≤ c := by
  obtain ⟨hj, _, _⟩ := da_facts hT t n
  rw [Sch_apply, Sch_apply, ← Finset.sum_sub_distrib, da, dp_coe hT.le hj]
  set y : ℝ := 2 ^ n * (t : ℝ) / T with hy
  have hy0 : 0 ≤ y := by have := t.2.1; positivity
  set j := ⌊y⌋₊
  have e : (2:ℝ) ^ n * ((j:ℝ) * T / 2 ^ n) / T = j := by field_simp
  rw [e]
  have a1 := Nat.floor_le hy0
  have a2 := Nat.lt_floor_add_one y
  have hb : ∀ k ∈ Finset.range (2 ^ n), |(w (k + 1) - w k) * ramp (y - k) -
      (w (k + 1) - w k) * ramp (j - k)| ≤ if k = j then c else 0 := by
    intro k hk
    split_ifs with hkj
    · rw [hkj, sub_self, ramp_zero le_rfl, mul_zero, sub_zero, abs_mul,
        ramp_mid (by linarith) (by linarith), abs_of_nonneg (by linarith : 0 ≤ y - (j:ℝ))]
      have := h j (hkj ▸ Finset.mem_range.1 hk)
      have a3 := abs_nonneg (w (j+1) - w j)
      change (j:ℝ) ≤ y at a1
      change y < (j:ℝ) + 1 at a2
      nlinarith
    · rcases lt_or_gt_of_ne hkj with h1 | h1
      · have h2 : (k:ℝ) + 1 ≤ j := by exact_mod_cast h1
        rw [ramp_one (by linarith), ramp_one (by linarith), sub_self, abs_zero]
      · have h2 : (j:ℝ) + 1 ≤ k := by exact_mod_cast h1
        rw [ramp_zero (by linarith), ramp_zero (by linarith), sub_self, abs_zero]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hb).trans ?_)
  rw [Finset.sum_ite_eq']
  split_ifs
  · exact le_rfl
  · exact hc

/-- interpolation of a path -/
noncomputable def Iw (hT : 0 ≤ T) (n : ℕ) (ω : Ω T) : Ω T := Ip hT n fun t => B t ω

lemma Iw_da (hT : 0 < T) (n : ℕ) (ω : Ω T) (t : TT T) :
    B (da hT.le t n) (Iw hT.le n ω) = B (da hT.le t n) ω := by
  have := Ip_dp hT n 0 (fun t => B t ω) (da_facts hT t n).1
  rw [add_zero, B_zero (dp_zero hT.le 0), sub_zero] at this
  exact this

lemma Iw_err (hT : 0 < T) (n : ℕ) (ω : Ω T) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x y : TT T, dist x y ≤ T / 2 ^ n → |B x ω - B y ω| ≤ c) : dist (Iw hT.le n ω) ω ≤ 2 * c := by
  refine dist_le_of (by positivity) fun t => ?_
  have h1 : |B t (Iw hT.le n ω) - B (da hT.le t n) (Iw hT.le n ω)| ≤ c := by
    refine Sch_da hT n _ hc (fun k hk => h _ _ ?_) t
    rw [Subtype.dist_eq, Real.dist_eq, dp_coe hT.le hk, dp_coe hT.le hk.le]
    refine le_of_eq ?_
    have : ((k + 1 : ℕ) : ℝ) * T / 2 ^ n - k * T / 2 ^ n = T / 2 ^ n := by push_cast; ring
    rw [this, abs_of_nonneg (by positivity)]
  rw [Iw_da hT] at h1
  have h2 : |B (da hT.le t n) ω - B t ω| ≤ c := by
    refine h _ _ ?_
    obtain ⟨_, a1, a2⟩ := da_facts hT t n
    rw [dist_comm, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (show _ ≤ (t:ℝ) from a1))]
    exact a2
  calc _ = |(B t (Iw hT.le n ω) - B (da hT.le t n) ω) + (B (da hT.le t n) ω - B t ω)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

lemma Iw_tendsto (hT : 0 < T) (ω : Ω T) : Tendsto (fun n => Iw hT.le n ω) atTop (𝓝 ω) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous ω.1.continuous) (ε / 4) (by positivity)
  have h1 : Tendsto (fun n : ℕ => T * (1/2:ℝ) ^ n) atTop (𝓝 (T * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul T
  rw [mul_zero] at h1
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.eventually_lt_const hδ)
  refine ⟨N, fun n hn => ?_⟩
  have h2 := hN n hn
  have e : T * (1/2 : ℝ) ^ n = T / 2 ^ n := by rw [one_div, inv_pow]; ring
  rw [e] at h2
  have := Iw_err hT n ω (c := ε / 4) (by positivity) fun x y hxy => by
    have := h (hxy.trans_lt h2)
    rw [Real.dist_eq] at this; exact this.le
  linarith

lemma measurable_path (hT : 0 < T) {α : Type*} [MeasurableSpace α] {X : α → Ω T}
    (h : ∀ t, Measurable fun x => B t (X x)) : Measurable X :=
  measurable_of_tendsto_metrizable (f := fun n x => Iw hT.le n (X x))
    (fun n => measurable_Ip hT.le h n) (tendsto_pi_nhds.2 fun x => Iw_tendsto hT (X x))

lemma Iw_cont (hT : 0 ≤ T) (n : ℕ) : Continuous (Iw (T := T) hT n) :=
  (Sch_cont n).comp (continuous_pi fun k => continuous_B _)

/-- compact sets of paths with controlled dyadic increments -/
def KK (hT : 0 ≤ T) (θ A : ℝ) : Set (Ω T) :=
  {ω | ∀ m, ∀ k < 2 ^ m, |di hT (fun t => B t ω) m k| ≤ A * θ ^ m}

lemma KK_dist (hT : 0 < T) {θ A : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hA : 0 ≤ A) {ω : Ω T}
    (h : ω ∈ KK hT.le θ A) (n : ℕ) : dist (Iw hT.le n ω) ω ≤ A * θ / (1 - θ) * θ ^ n := by
  have hu : ∀ n, dist (Iw hT.le n ω) (Iw hT.le (n+1) ω) ≤ (A * θ) * θ ^ n := fun n => by
    refine (Ip_step hT.le n _ (c := A * θ ^ (n+1)) (by positivity) (h (n+1))).trans (le_of_eq ?_)
    rw [pow_succ]; ring
  refine (dist_le_of_le_geometric_of_tendsto θ (A * θ) h1 hu (Iw_tendsto hT ω) n).trans
    (le_of_eq (by ring))

lemma KK_tb (hT : 0 < T) {θ A : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hA : 0 ≤ A) :
    TotallyBounded (KK hT.le θ A) := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  set c := A * θ / (1 - θ)
  have hc : 0 ≤ c := div_nonneg (by positivity) (by linarith)
  have hl : Tendsto (fun n : ℕ => c * θ ^ n) atTop (𝓝 (c * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).const_mul c
  rw [mul_zero] at hl
  obtain ⟨n, hn⟩ := (hl.eventually_lt_const (half_pos hε)).exists
  let W : Set (ℕ → ℝ) := Set.univ.pi fun _ => Set.Icc (-(A + c)) (A + c)
  have hW : IsCompact W := isCompact_univ_pi fun _ => isCompact_Icc
  have hB : ∀ ω ∈ KK hT.le θ A, ∀ t, |B t ω| ≤ A + c := by
    intro ω hω t
    have a1 := KK_dist hT h0 h1 hA hω 0
    rw [pow_zero, mul_one] at a1
    have a2 := le_dist (Iw hT.le 0 ω) ω t
    have a3 : |B t (Iw hT.le 0 ω)| ≤ A := by
      have b1 := hω 0 0 (by norm_num)
      rw [pow_zero, mul_one] at b1
      rw [Iw, Ip, Sch_apply]
      simp only [pow_zero, Finset.range_one, Finset.sum_singleton]
      rw [abs_mul]
      have b2 : |ramp (1 * (t:ℝ) / T - (0:ℕ))| ≤ 1 := by
        unfold ramp
        rw [abs_of_nonneg (le_max_left _ _)]
        exact max_le zero_le_one (min_le_left _ _)
      unfold di at b1
      calc _ ≤ A * 1 := mul_le_mul b1 b2 (abs_nonneg _) hA
        _ = A := mul_one A
    have := abs_sub_abs_le_abs_sub (B t ω) (B t (Iw hT.le 0 ω))
    rw [abs_sub_comm (B t ω)] at this
    linarith
  obtain ⟨F, hF, hcov⟩ := Metric.totallyBounded_iff.1 (hW.image (Sch_cont (T := T) n)).totallyBounded
    (ε / 2) (half_pos hε)
  refine ⟨F, hF, fun ω hω => ?_⟩
  have h2 : Iw hT.le n ω ∈ Sch T n '' W :=
    ⟨_, fun k _ => abs_le.1 (hB ω hω _), rfl⟩
  obtain ⟨y, hy, hyd⟩ := Set.mem_iUnion₂.1 (hcov h2)
  refine Set.mem_iUnion₂.2 ⟨y, hy, ?_⟩
  rw [Metric.mem_ball] at hyd ⊢
  have h3 := KK_dist hT h0 h1 hA hω n
  calc dist ω y ≤ dist ω (Iw hT.le n ω) + dist (Iw hT.le n ω) y := dist_triangle _ _ _
    _ < ε := by rw [dist_comm]; linarith

lemma KK_unif (hT : 0 < T) {θ A : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hA : 0 ≤ A) (f : Ω T →ᵇ ℝ)
    {ε : ℝ} (hε : 0 < ε) : ∃ N, ∀ n ≥ N, ∀ ω ∈ KK hT.le θ A, |f (Iw hT.le n ω) - f ω| ≤ ε := by
  have hC : IsCompact (closure (KK hT.le θ A)) :=
    (KK_tb hT h0 h1 hA).closure.isCompact_of_isClosed isClosed_closure
  have h2 := hC.uniformContinuousAt_of_continuousAt f (fun a _ => f.continuous.continuousAt)
    (Metric.dist_mem_uniformity hε)
  obtain ⟨δ, hδ, h3⟩ := Metric.mem_uniformity_dist.1 h2
  set c := A * θ / (1 - θ)
  have hl : Tendsto (fun n : ℕ => c * θ ^ n) atTop (𝓝 (c * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).const_mul c
  rw [mul_zero] at hl
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hl.eventually_lt_const hδ)
  refine ⟨N, fun n hn ω hω => ?_⟩
  have h4 : dist ω (Iw hT.le n ω) < δ := by
    rw [dist_comm]; exact (KK_dist hT h0 h1 hA hω n).trans_lt (hN n hn)
  have h5 := h3 h4 (subset_closure hω)
  change dist (f ω) (f (Iw hT.le n ω)) < ε at h5
  rw [dist_comm, Real.dist_eq] at h5
  exact h5.le

end interp

section hedge

variable {T : ℝ} {Ps : Set (Measure (Ω T))} {μU : StieltjesFunction ℝ}

lemma psiN_norm (hT : 0 < T) (hμ : Continuous μU) (hPs : ∀ P ∈ Ps, Good μU P) {p : ℕ} (hp : 1 ≤ p) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ s t : TT T, s ≤ t →
      normH Ps μU (Hof hT.le s t (psiN p μU s t)) ≤ ENNReal.ofReal (c * (μU t - μU s) ^ p) := by
  set l : ℝ := 2 * p - 1 with hl
  have hl0 : 0 ≤ l := by have : (1:ℝ) ≤ p := by exact_mod_cast hp
                         linarith
  let q := 2 * (p - 1)
  let D : ℝ := 4 * p ^ 2 * 2 ^ (q - 1)
  let K : ℝ := D * (Cm (q + 1) + Cm 1 * l ^ q)
  have hD : 0 ≤ D := by positivity
  have hK : 0 ≤ K := by have := (Cm_pos (q+1)).le; have := (Cm_pos 1).le; positivity
  refine ⟨√K, Real.sqrt_nonneg _, fun s t hst => normH_le fun P hP => ?_⟩
  haveI := (hPs P hP).prob
  have hδ : 0 ≤ μU t - μU s := sub_nonneg.2 (μU.mono hst)
  set δ := μU t - μU s
  have hpt : ∀ u : TT T, s ≤ u → u ≤ t → ∀ ω, (psiN p μU s t u ω) ^ 2 ≤
      D * (B u ω - B s ω) ^ (2 * (q + 1)) + D * (l * δ) ^ q * (B u ω - B s ω) ^ (2 * 1) := by
    intro u hsu hut ω
    set X := B u ω - B s ω
    have hm : 0 ≤ μU t - μU u := sub_nonneg.2 (μU.mono hut)
    have hm2 : μU t - μU u ≤ δ := sub_le_sub_left (μU.mono hsu) _
    have e1 : (psiN p μU s t u ω) ^ 2 = 4 * p ^ 2 * X ^ 2 * (X ^ 2 + l * (μU t - μU u)) ^ q := by
      unfold psiN
      rw [mul_pow, ← pow_mul, mul_comm (p-1) 2]
      ring
    rw [e1]
    have h1 : (X ^ 2 + l * (μU t - μU u)) ^ q ≤ 2 ^ (q - 1) * ((X ^ 2) ^ q + (l * δ) ^ q) :=
      calc _ ≤ (X ^ 2 + l * δ) ^ q := by gcongr
        _ ≤ _ := add_pow_le (sq_nonneg _) (by positivity) q
    calc _ ≤ 4 * p ^ 2 * X ^ 2 * (2 ^ (q - 1) * ((X ^ 2) ^ q + (l * δ) ^ q)) := by gcongr
      _ = _ := by simp only [D]; rw [← pow_mul]; ring
  have hcell : ∀ u : ℝ, ∫⁻ ω, ‖Hof hT.le s t (psiN p μU s t) u ω‖ₑ ^ 2 ∂P ≤
      (Set.Ioc (s:ℝ) t).indicator (fun _ => ENNReal.ofReal (K * δ ^ (q + 1))) u := by
    intro u
    by_cases hu : u ∈ Set.Ioc (s:ℝ) t
    · rw [Set.indicator_of_mem hu]
      have huT : u ∈ Set.Icc (0 : ℝ) T := ⟨s.2.1.trans hu.1.le, hu.2.trans t.2.2⟩
      let v : TT T := ⟨u, huT⟩
      have hv : Set.projIcc 0 T hT.le u = v := Set.projIcc_of_mem hT.le huT
      have hsv : s ≤ v := hu.1.le
      have hvt : v ≤ t := hu.2
      have hsm : ∀ r : ℕ, ∫⁻ ω, ENNReal.ofReal ((B v ω - B s ω) ^ (2 * r)) ∂P ≤
          ENNReal.ofReal (Cm r * δ ^ r) := fun r =>
        ((hPs P hP).moment hsv r).trans (ENNReal.ofReal_le_ofReal (by
          have := (Cm_pos r).le
          have h2 : 0 ≤ μU v - μU s := sub_nonneg.2 (μU.mono hsv)
          have h3 : μU v - μU s ≤ δ := sub_le_sub_right (μU.mono hvt) _
          gcongr))
      have hdm : ∀ r : ℕ, Measurable fun ω : Ω T => ENNReal.ofReal ((B v ω - B s ω) ^ r) := fun r =>
        (((measurable_B v).sub (measurable_B s)).pow_const r).ennreal_ofReal
      have hC1 := (Cm_pos 1).le
      have hCq := (Cm_pos (q+1)).le
      calc _ ≤ ∫⁻ ω, (ENNReal.ofReal D * ENNReal.ofReal ((B v ω - B s ω) ^ (2 * (q + 1))) +
              ENNReal.ofReal (D * (l * δ) ^ q) * ENNReal.ofReal ((B v ω - B s ω) ^ (2 * 1))) ∂P := by
            refine lintegral_mono fun ω => ?_
            rw [Hof, Set.indicator_of_mem hu, hv, Real.enorm_eq_ofReal_abs,
              ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, ← ENNReal.ofReal_mul hD,
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add
                (mul_nonneg hD ((even_two_mul _).pow_nonneg _))
                (mul_nonneg (by positivity) ((even_two_mul _).pow_nonneg _))]
            exact ENNReal.ofReal_le_ofReal (hpt v hsv hvt ω)
        _ = ENNReal.ofReal D * ∫⁻ ω, ENNReal.ofReal ((B v ω - B s ω) ^ (2 * (q + 1))) ∂P +
              ENNReal.ofReal (D * (l * δ) ^ q) * ∫⁻ ω, ENNReal.ofReal ((B v ω - B s ω) ^ (2 * 1)) ∂P := by
            rw [lintegral_add_left ((hdm _).const_mul _), lintegral_const_mul _ (hdm _),
              lintegral_const_mul _ (hdm _)]
        _ ≤ ENNReal.ofReal D * ENNReal.ofReal (Cm (q+1) * δ ^ (q+1)) +
              ENNReal.ofReal (D * (l * δ) ^ q) * ENNReal.ofReal (Cm 1 * δ ^ 1) := by
            gcongr
            · exact hsm _
            · exact hsm _
        _ = _ := by
            rw [← ENNReal.ofReal_mul hD, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            simp only [K]; rw [mul_pow, pow_succ δ q]; ring
    · simp [Hof, Set.indicator_of_notMem hu]
  have hm := ((psiN_NA hT.le hμ hPs p s t).nice hPs hT.le).Hof_meas hT.le t
  unfold nH
  rw [lintegral_lintegral_swap (((hm.comp measurable_swap).enorm.pow_const 2).aemeasurable)]
  calc _ ≤ (∫⁻ u, (Set.Ioc (s:ℝ) t).indicator (fun _ => ENNReal.ofReal (K * δ ^ (q + 1))) u
          ∂μU.measure) ^ (1 / 2 : ℝ) := by
        refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        exact (lintegral_mono hcell).trans (setLIntegral_le_lintegral _ _)
    _ = _ := by
        rw [lintegral_indicator_const measurableSet_Ioc, StieltjesFunction.measure_Ioc,
          ← ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow]
        congr 1
        have : K * δ ^ (q + 1) * δ = K * (δ ^ p) ^ 2 := by
          rw [← pow_mul, mul_assoc, ← pow_succ]
          congr 2; simp only [q]; omega
        rw [this, Real.sqrt_mul hK, Real.sqrt_sq (by positivity)]

lemma normH_sum_le {ι : Type*} (s : Finset ι) {H : ι → ℝ → Ω T → ℝ}
    (hm : ∀ i ∈ s, Measurable (fun z : ℝ × Ω T => H i z.1 z.2)) :
    normH Ps μU (fun u ω => ∑ i ∈ s, H i u ω) ≤ ∑ i ∈ s, normH Ps μU (H i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [normH_zero]
  | insert c s hc ih =>
    simp_rw [Finset.sum_insert hc]
    refine (normH_add_le (hm c (Finset.mem_insert_self _ _)) (Finset.measurable_fun_sum _
      fun i hi => hm i (Finset.mem_insert_of_mem hi))).trans ?_
    gcongr
    exact ih fun i hi => hm i (Finset.mem_insert_of_mem hi)

/-- countable sums of stochastic integrals -/
theorem SER (hT : 0 < T) (hPs : ∀ P ∈ Ps, Good μU P) {a b : TT T} {H : ℕ → ℝ → Ω T → ℝ}
    {g : ℕ → Ω T → ℝ} (h : ∀ m, IsInt Ps μU a b (H m) (g m)) {r : ℕ → ℝ} (hr0 : ∀ m, 0 ≤ r m)
    (hr : Summable r) (hn : ∀ m, normH Ps μU (H m) ≤ ENNReal.ofReal (r m)) :
    ∃ G, InK Ps μU G ∧ ∃ κ : ℕ → ℕ, StrictMono κ ∧
      QS Ps (fun ω => Tendsto (fun n => ∑ m ∈ Finset.range (κ n), g m ω) atTop (𝓝 (G ω))) := by
  let HS : ℕ → ℝ → Ω T → ℝ := fun N u ω => ∑ m ∈ Finset.range N, H m u ω
  let GS : ℕ → Ω T → ℝ := fun N ω => ∑ m ∈ Finset.range N, g m ω
  let tl : ℕ → ℝ≥0∞ := fun N => ENNReal.ofReal (∑' i, r (i + N))
  have htl : Tendsto tl atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (tendsto_sum_nat_add r)
    rwa [ENNReal.ofReal_zero] at this
  have hHS : ∀ N, Measurable (fun z : ℝ × Ω T => HS N z.1 z.2) := fun N =>
    Finset.measurable_fun_sum _ fun i _ => (h i).meas
  have hdiff : ∀ N M, N ≤ M → normH Ps μU (fun u ω => HS M u ω - HS N u ω) ≤ tl N ∧
      cap Ps (fun ω => GS M ω - GS N ω) ≤ tl N := by
    intro N M hNM
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hNM
    have e1 : (fun u ω => HS (N + j) u ω - HS N u ω) =
        fun u ω => ∑ i ∈ Finset.range j, H (N + i) u ω := by
      funext u ω; simp only [HS]; rw [Finset.sum_range_add]; ring
    have e2 : (fun ω => GS (N + j) ω - GS N ω) = fun ω => ∑ i ∈ Finset.range j, g (N + i) ω := by
      funext ω; simp only [GS]; rw [Finset.sum_range_add]; ring
    rw [e1, e2]
    have h1 : normH Ps μU (fun u ω => ∑ i ∈ Finset.range j, H (N + i) u ω) ≤ tl N := by
      refine (normH_sum_le _ fun i _ => (h _).meas).trans ?_
      refine (Finset.sum_le_sum fun i _ => hn (N + i)).trans ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hr0 _]
      refine ENNReal.ofReal_le_ofReal ?_
      have hs : Summable fun i => r (i + N) := (summable_nat_add_iff N).2 hr
      simp_rw [add_comm N]
      exact hs.sum_le_tsum _ fun i _ => hr0 _
    exact ⟨h1, ((IsInt.sum _ fun i _ => h (N + i)).cap_le hT hPs).trans h1⟩
  have hpow : Tendsto (fun N : ℕ => (1/2 : ℝ≥0∞) ^ N) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  obtain ⟨G, hG⟩ := cap_complete (Ps := Ps) GS fun ε hε => by
    obtain ⟨N, hN⟩ := (htl.eventually_lt_const (ENNReal.half_pos hε.ne')).exists
    refine ⟨N, fun m hm n hn => (cap_tri _ (GS N) _).trans_lt ?_⟩
    rw [cap_comm (GS N)]
    calc _ ≤ tl N + tl N := add_le_add (hdiff N m hm).2 (hdiff N n hn).2
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hN hN
      _ = ε := ENNReal.add_halves ε
  have hex : ∀ N, ∃ x : ElemIntegrand T,
      normH Ps μU (fun u ω => x.proc u ω - HS N u ω) ≤ (1/2) ^ N ∧
      cap Ps (fun ω => x.integral ω - GS N ω) ≤ (1/2) ^ N ∧
      Measurable (fun z : ℝ × Ω T => x.proc z.1 z.2) ∧ ∀ u ω, u ∉ Set.Ioc 0 T → x.proc u ω = 0 := by
    intro N
    obtain ⟨l, h1, h2, h3⟩ := (IsInt.sum (Finset.range N) fun i _ => h i).appr ((1/2) ^ N) (hlf N)
    obtain ⟨x, hx1, hx2⟩ := exists_elem' hT l
    refine ⟨x, ?_, ?_, ?_, fun u ω hu => ?_⟩
    · simp_rw [hx1]; exact h2
    · simp_rw [hx2]; exact h3
    · simp_rw [hx1]; exact Lproc_measurable l
    · rw [hx1]; exact h1.proc_zero (fun h => hu ⟨a.2.1.trans_lt h.1, h.2.trans b.2.2⟩) ω
  choose x hx1 hx2 hx3 hx4 using hex
  refine ⟨G, ⟨x, fun n u ω hu => hx4 n u ω hu, fun ε hε => ?_, ?_⟩, ?_⟩
  · have h0 : Tendsto (fun N : ℕ => (1/2 : ℝ≥0∞) ^ N + tl N) atTop (𝓝 0) := by
      simpa using hpow.add htl
    obtain ⟨N, hN⟩ := (h0.eventually_lt_const (ENNReal.half_pos hε.ne')).exists
    have h1 : ∀ m ≥ N, normH Ps μU (fun u ω => (x m).proc u ω - HS N u ω) < ε / 2 := by
      intro m hm
      refine lt_of_le_of_lt ((normH_tri (hx3 m) (hHS m) (hHS N)).trans (add_le_add
        ((hx1 m).trans (pow_le_pow_of_le_one bot_le ?_ hm)) (hdiff N m hm).1)) hN
      norm_num
    refine ⟨N, fun m hm n hn => ?_⟩
    refine lt_of_le_of_lt (normH_tri (hx3 m) (hHS N) (hx3 n)) ?_
    rw [normH_neg_sub (HS N)]
    calc _ < ε / 2 + ε / 2 := ENNReal.add_lt_add (h1 m hm) (h1 n hn)
      _ = ε := ENNReal.add_halves ε
  · have h0 := hpow.add hG
    rw [add_zero] at h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => bot_le)
      fun N => (cap_tri _ (GS N) _).trans (add_le_add (hx2 N) le_rfl)
  · obtain ⟨κ, h1, h2⟩ := cap_subseq hG
    exact ⟨κ, h1, h2⟩

/-- a superhedge of the weighted sum of all dyadic increments -/
theorem HEDGE (hT : 0 < T) (hμ : Continuous μU) (hPs : ∀ P ∈ Ps, Good μU P)
    (hQV : ∀ P ∈ Ps, ∃ A, QV μU P A) (hHol : IsHolder T μU) :
    ∃ p : ℕ, 1 ≤ p ∧ ∃ a : ℝ, ∃ G, InK Ps μU G ∧ QS Ps (fun ω => ∀ M : ℕ,
      ∑ m ∈ Finset.range M, ∑ k ∈ Finset.range (2 ^ m),
        2 ^ m * di hT.le (fun t => B t ω) m k ^ (2 * p) ≤ a + G ω) := by
  obtain ⟨p, hp, C, hC, hh⟩ := holder_cube hT hHol
  obtain ⟨c, hc, hcn⟩ := psiN_norm hT hμ hPs hp
  have hle : ∀ m k, dp hT.le m k ≤ dp hT.le m (k+1) := fun m k => dp_mono hT.le m (Nat.le_succ k)
  have hI := fun m k => ITO hT hμ hPs hQV hp (hle m k)
  choose g hgI _ hgq using hI
  let z : TT T := ⟨0, Set.left_mem_Icc.2 hT.le⟩
  let e : TT T := ⟨T, Set.right_mem_Icc.2 hT.le⟩
  have hz : ∀ t : TT T, z ≤ t := fun t => t.2.1
  have he : ∀ t : TT T, t ≤ e := fun t => t.2.2
  let l : ℝ := 2 * p - 1
  have hl : 0 ≤ l := by have : (1:ℝ) ≤ p := by exact_mod_cast hp
                        simp only [l]; linarith
  have hinc : ∀ m, ∀ k < 2 ^ m, (μU (dp hT.le m (k+1)) - μU (dp hT.le m k)) ^ p ≤
      C * T ^ 3 * ((1/2) ^ m) ^ 3 := by
    intro m k hk
    refine (hh _ _ (hle m k)).trans (le_of_eq ?_)
    rw [dp_coe hT.le hk, dp_coe hT.le hk.le]
    have e1 : ((k + 1 : ℕ) : ℝ) * T / 2 ^ m - k * T / 2 ^ m = T * (1/2) ^ m := by
      push_cast; rw [one_div, inv_pow]; ring
    rw [e1, mul_pow]; ring
  have h22 : ∀ m : ℕ, (2:ℝ) ^ m * (1/2) ^ m = 1 := fun m => by rw [← mul_pow]; norm_num
  have hm0 : ∀ m k, 0 ≤ μU (dp hT.le m (k+1)) - μU (dp hT.le m k) := fun m k =>
    sub_nonneg.2 (μU.mono (hle m k))
  have hgg : ∀ m, IsInt Ps μU z e (fun u ω => ∑ k ∈ Finset.range (2 ^ m),
      2 ^ m * Hof hT.le _ _ (psiN p μU (dp hT.le m k) (dp hT.le m (k+1))) u ω)
      (fun ω => ∑ k ∈ Finset.range (2 ^ m), 2 ^ m * g m k ω) := fun m =>
    IsInt.sum _ fun k _ => ((hgI m k).smul _).mono (hz _) (he _)
  obtain ⟨G, hG, κ, hκ, hlim⟩ := SER hT hPs hgg (r := fun m => c * C * T ^ 3 * (1/2) ^ m)
    (fun m => by positivity)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _) (fun m => by
      refine (normH_sum_le _ fun k _ => ((hgI m k).smul _).meas).trans ?_
      calc _ ≤ ∑ k ∈ Finset.range (2 ^ m), ENNReal.ofReal (2 ^ m * (c * (C * T ^ 3 * ((1/2) ^ m) ^ 3))) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [normH_smul, abs_of_nonneg (by positivity), ENNReal.ofReal_mul (by positivity)]
            gcongr
            refine (hcn _ _ (hle m k)).trans (ENNReal.ofReal_le_ofReal ?_)
            gcongr
            exact hinc m k (Finset.mem_range.1 hk)
        _ = _ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; push_cast
            linear_combination (c * C * T ^ 3 * (1/2) ^ m) * (2 ^ m * (1/2) ^ m + 1) * h22 m)
  let a : ℕ → ℝ := fun m => l ^ p * C * T ^ 3 * (1/2) ^ m
  have ha0 : ∀ m, 0 ≤ a m := fun m => by positivity
  have has : Summable a := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine ⟨p, hp, ∑' m, a m, G, hG, ?_⟩
  refine (hlim.and (QS.all fun m => QS.all fun k => hgq m k)).mono fun ω h M => ?_
  obtain ⟨h1, h2⟩ := h
  have h3 : ∀ m, ∑ k ∈ Finset.range (2 ^ m), 2 ^ m * di hT.le (fun t => B t ω) m k ^ (2 * p) ≤
      ∑ k ∈ Finset.range (2 ^ m), 2 ^ m * g m k ω + a m := by
    intro m
    have h4 : ∀ k ∈ Finset.range (2 ^ m), 2 ^ m * di hT.le (fun t => B t ω) m k ^ (2 * p) ≤
        2 ^ m * g m k ω + 2 ^ m * (l ^ p * (C * T ^ 3 * ((1/2) ^ m) ^ 3)) := by
      intro k hk
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ((h2 m k).trans ?_) (by positivity)
      rw [mul_pow]
      gcongr
      exact hinc m k (Finset.mem_range.1 hk)
    refine (Finset.sum_le_sum h4).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    congr 1; simp only [a]; push_cast
    linear_combination (l ^ p * C * T ^ 3 * (1/2) ^ m) * (2 ^ m * (1/2) ^ m + 1) * h22 m
  have h5 : ∀ m, 0 ≤ ∑ k ∈ Finset.range (2 ^ m), 2 ^ m * di hT.le (fun t => B t ω) m k ^ (2 * p) :=
    fun m => Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) ((even_two_mul p).pow_nonneg _)
  refine ge_of_tendsto (h1.const_add _) ?_
  filter_upwards [hκ.tendsto_atTop.eventually_ge_atTop M] with n hn
  calc _ ≤ ∑ m ∈ Finset.range (κ n), ∑ k ∈ Finset.range (2 ^ m),
          2 ^ m * di hT.le (fun t => B t ω) m k ^ (2 * p) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hn) fun m _ _ => h5 m
    _ ≤ ∑ m ∈ Finset.range (κ n), (∑ k ∈ Finset.range (2 ^ m), 2 ^ m * g m k ω + a m) :=
        Finset.sum_le_sum fun m _ => h3 m
    _ ≤ _ := by
        rw [Finset.sum_add_distrib, add_comm]
        gcongr
        exact has.sum_le_tsum _ fun i _ => ha0 i

/-- interpolation error of an arbitrary bounded continuous claim -/
theorem APPROX (hT : 0 < T) (hμ : Continuous μU) (hPs : ∀ P ∈ Ps, Good μU P)
    (hQV : ∀ P ∈ Ps, ∃ A, QV μU P A) (hHol : IsHolder T μU) (f : Ω T →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, Lam Ps μU (fun ω => |f (Iw hT.le n ω) - f ω|) ≤ ε := by
  obtain ⟨p, hp, a, G, hG, hq⟩ := HEDGE hT hμ hPs hQV hHol
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := exists_theta hp
  let F := ‖f‖
  have hF : 0 ≤ F := norm_nonneg _
  let A : ℝ := 4 * F * |a| / ε + 1
  have hA : 1 ≤ A := by simp only [A]; have : 0 ≤ 4 * F * |a| / ε := by positivity
                        linarith
  have hA0 : 0 < A := by linarith
  obtain ⟨N, hN⟩ := KK_unif hT hθ0 hθ1 hA0.le f (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have hK : InK Ps μU (fun ω => 2 * F / A * G ω) := by
    have := InKOn.lin hT (2 * F / A) hG (InKOn.zero hT 0 T)
    change InKOn Ps μU 0 T _
    simpa using this
  have hb : ε / 2 + 2 * F / A * a ≤ ε := by
    have h1 : 2 * F / A * a ≤ ε / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hA0]
      have h2 : ε / 2 * A = 2 * F * |a| + ε / 2 := by simp only [A]; field_simp; ring
      rw [h2]
      have := mul_le_mul_of_nonneg_left (le_abs_self a) (by positivity : 0 ≤ 2 * F)
      linarith
    linarith
  refine (Lam_le (a := ε / 2 + 2 * F / A * a) hK (hq.mono fun ω h => ?_)).trans (by exact_mod_cast hb)
  have h0 : 0 ≤ a + G ω := by simpa using h 0
  have e : ε / 2 + 2 * F / A * a + 2 * F / A * G ω = ε / 2 + 2 * F * ((a + G ω) / A) := by ring
  rw [e]
  by_cases hc : a + G ω ≤ A
  · have hm : ω ∈ KK hT.le θ A := by
      intro m k hk
      have h1 := (h (m+1)).trans hc
      have hnn : ∀ m' k', (0:ℝ) ≤ 2 ^ m' * di hT.le (fun t => B t ω) m' k' ^ (2 * p) := fun m' k' =>
        mul_nonneg (by positivity) ((even_two_mul p).pow_nonneg _)
      have h2 : 2 ^ m * di hT.le (fun t => B t ω) m k ^ (2 * p) ≤ A := by
        refine le_trans ?_ h1
        refine le_trans ?_ (Finset.single_le_sum (f := fun m' => ∑ k ∈ Finset.range (2 ^ m'),
          2 ^ m' * di hT.le (fun t => B t ω) m' k ^ (2 * p))
          (fun m' _ => Finset.sum_nonneg fun k' _ => hnn m' k')
          (Finset.mem_range.2 (Nat.lt_succ_self m)))
        exact Finset.single_le_sum (f := fun k => 2 ^ m * di hT.le (fun t => B t ω) m k ^ (2 * p))
          (fun k' _ => hnn m k') (Finset.mem_range.2 hk)
      have h3 : |di hT.le (fun t => B t ω) m k| ^ (2 * p) ≤ (A * θ ^ m) ^ (2 * p) := by
        have e9 : (A * θ ^ m) ^ (2 * p) = A ^ (2 * p) * (1/2) ^ m := by
          rw [mul_pow, ← pow_mul, mul_comm m, pow_mul θ, hθ]
        rw [(even_two_mul p).pow_abs, e9]
        have h4 : di hT.le (fun t => B t ω) m k ^ (2 * p) ≤ A * (1/2) ^ m := by
          have h22 : (2:ℝ) ^ m * (1/2) ^ m = 1 := by rw [← mul_pow]; norm_num
          have := mul_le_mul_of_nonneg_right h2 (by positivity : (0:ℝ) ≤ (1/2) ^ m)
          calc _ = 2 ^ m * di hT.le (fun t => B t ω) m k ^ (2 * p) * (1/2) ^ m := by
                linear_combination -(di hT.le (fun t => B t ω) m k ^ (2 * p)) * h22
            _ ≤ _ := this
        refine h4.trans ?_
        gcongr
        exact le_self_pow₀ hA (by omega)
      exact le_of_pow_le_pow_left₀ (by omega) (by positivity) h3
    have := hN n hn ω hm
    have h5 : 0 ≤ 2 * F * ((a + G ω) / A) := by positivity
    linarith
  · have h1 : 1 ≤ (a + G ω) / A := by rw [le_div_iff₀ hA0]; linarith [not_le.1 hc]
    have h2 : |f (Iw hT.le n ω) - f ω| ≤ 2 * F := by
      have a1 := f.norm_coe_le_norm (Iw hT.le n ω)
      have a2 := f.norm_coe_le_norm ω
      rw [Real.norm_eq_abs] at a1 a2
      exact (abs_sub _ _).trans (by linarith)
    have h3 : 2 * F * 1 ≤ 2 * F * ((a + G ω) / A) := by gcongr
    linarith

/-- extension of a finite vector by zero -/
noncomputable def Wx (N : ℕ) (v : Fin N → ℝ) (k : ℕ) : ℝ := if h : k < N then v ⟨k, h⟩ else 0

lemma Wx_cont (N : ℕ) : Continuous (Wx N) := continuous_pi fun k => by
  by_cases h : k < N
  · simp only [Wx, dif_pos h]; exact continuous_apply _
  · simp only [Wx, dif_neg h]; exact continuous_const

lemma Iw_eq (hT : 0 ≤ T) (n : ℕ) (ω : Ω T) (v : Fin (2 ^ n + 1) → ℝ)
    (h : ∀ k : Fin (2 ^ n + 1), v k = B (dp hT n k) ω) :
    Iw hT n ω = Sch T n (Wx (2 ^ n + 1) v) := by
  unfold Iw Ip
  refine Subtype.ext ?_
  simp only [Sch]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  have a1 : Wx (2 ^ n + 1) v k = B (dp hT n k) ω := by
    rw [Wx, dif_pos (show k < 2 ^ n + 1 by omega)]; exact h _
  have a2 : Wx (2 ^ n + 1) v (k+1) = B (dp hT n (k+1)) ω := by
    rw [Wx, dif_pos (show k + 1 < 2 ^ n + 1 by omega)]; exact h _
  rw [a1, a2]

/-- every bounded continuous claim belongs to `Γ` -/
theorem ALL (hT : 0 < T) (hμ : Continuous μU) (hPs : ∀ P ∈ Ps, Good μU P)
    (hQV : ∀ P ∈ Ps, ∃ A, QV μU P A) (hHol : IsHolder T μU) (f : Ω T →ᵇ ℝ) : InGamma Ps μU f := by
  intro Q hQ X hX
  haveI := hQ.1
  have hpm : Measurable (pathOf hX) := measurable_path hT fun t => hX.meas t
  have hB : ∀ t x, B t (pathOf hX x) = X t x := fun t x => rfl
  unfold lawOf
  rw [integral_map hpm.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  let fn : ℕ → Ω T →ᵇ ℝ := fun n => f.compContinuous ⟨Iw hT.le n, Iw_cont hT.le n⟩
  have hfn : ∀ n ω, fn n ω = f (Iw hT.le n ω) := fun n ω => rfl
  have h1 : ∀ n, ∫ x, ext (fn n) x ∂Q = ∫ x, f (Iw hT.le n (pathOf hX x)) ∂Q := by
    intro n
    refine integral_congr_ae ?_
    have hfin : ∀ᵐ x ∂Q, ∀ k : Fin (2 ^ n + 1), Fin' (dp hT.le n k) x :=
      ae_all_iff.2 fun k => ae_fin hT hμ hPs hQV hQ _
    have hae : ∀ᵐ x ∂Q, ∀ k : Fin (2 ^ n + 1), (X (dp hT.le n k) x : EReal) = Btilde (dp hT.le n k) x :=
      ae_all_iff.2 fun k => hX.ae_eq _
    filter_upwards [hfin, hae] with x h2 h3
    have h4 : ext (fn n) x = f (Sch T n (Wx (2 ^ n + 1) fun k => bt (dp hT.le n k) x)) :=
      ext_cyl (ι := Fin (2 ^ n + 1)) (fun k => dp hT.le n k)
        (F := fun v => f (Sch T n (Wx (2 ^ n + 1) v)))
        (f.continuous.comp ((Sch_cont n).comp (Wx_cont _))) (f := fn n)
        (fun ω => by rw [hfn, Iw_eq hT.le n ω (fun k => B (dp hT.le n k) ω) fun k => rfl]) h2
    have h5 : ∀ k : Fin (2 ^ n + 1), bt (dp hT.le n k) x = B (dp hT.le n k) (pathOf hX x) := by
      intro k
      rw [hB, bt, ← h3 k, EReal.toReal_coe]
    rw [h4, Iw_eq hT.le n (pathOf hX x) _ h5]
  have h2 : Tendsto (fun n => ∫ x, f (Iw hT.le n (pathOf hX x)) ∂Q) atTop
      (𝓝 (∫ x, f (pathOf hX x) ∂Q)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun n => (f.continuous.measurable.comp ((Iw_cont hT.le n).measurable.comp hpm)).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun x => f.norm_coe_le_norm _)
      (Eventually.of_forall fun x => (f.continuous.tendsto _).comp (Iw_tendsto hT _))
  have h3 : Tendsto (fun n => ∫ x, ext (fn n) x ∂Q) atTop (𝓝 (∫ x, ext f x ∂Q)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := APPROX hT hμ hPs hQV hHol f (half_pos hε)
    refine ⟨N, fun n hn => ?_⟩
    have h4 : ∀ g : Ω T →ᵇ ℝ, (∀ ω, g ω ≤ |f (Iw hT.le n ω) - f ω|) → ∫ x, ext g x ∂Q ≤ ε / 2 :=
      fun g hg => Q_le hQ ((Lam_mono (QS.of_forall hg)).trans (hN n hn))
    have e1 : ext (fn n - f) = ext (fn n) - ext f := ext_unique _ _ fun ω => by simp [ext_unit]
    have e2 : ext (f - fn n) = ext f - ext (fn n) := ext_unique _ _ fun ω => by simp [ext_unit]
    have h5 := h4 (fn n - f) fun ω => by
      simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply, hfn]; exact le_abs_self _
    have h6 := h4 (f - fn n) fun ω => by
      simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply, hfn]
      rw [abs_sub_comm]; exact le_abs_self _
    rw [e1] at h5
    rw [e2] at h6
    simp only [ContinuousMap.sub_apply] at h5 h6
    rw [integral_sub (ext_int _) (ext_int _)] at h5 h6
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  simp_rw [h1] at h3
  exact tendsto_nhds_unique h3 h2

end hedge

end UncertainPricing.Superrep

namespace UncertainPricing.Superrep

open MeasureTheory Filter Topology BoundedContinuousFunction
open scoped ENNReal

section cyl

variable {T : ℝ}

lemma bmul_int {P : Measure (Ω T)} (k : Ω T →ᵇ ℝ) {f : Ω T → ℝ} (hf : Integrable f P) :
    Integrable (fun ω => k ω * f ω) P :=
  hf.bdd_mul (c := ‖k‖) k.continuous.aestronglyMeasurable
    (Eventually.of_forall k.norm_coe_le_norm)

/-- continuous (possibly unbounded) cylinder functions -/
def Cyl (f : Ω T → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (ts : ι → TT T) (F : (ι → ℝ) → ℝ), Continuous F ∧
    ∀ ω, f ω = F fun i => B (ts i) ω

lemma Cyl.B (t : TT T) : Cyl (UncertainPricing.Superrep.B t : Ω T → ℝ) :=
  ⟨Unit, inferInstance, fun _ => t, fun v => v (), by fun_prop, fun _ => rfl⟩

lemma Cyl.map2 {f g : Ω T → ℝ} (hf : Cyl f) (hg : Cyl g) {Φ : ℝ → ℝ → ℝ}
    (hΦ : Continuous fun p : ℝ × ℝ => Φ p.1 p.2) : Cyl fun ω => Φ (f ω) (g ω) := by
  obtain ⟨ι, _, ts, F, hF, h⟩ := hf
  obtain ⟨κ, _, us, G, hG, h'⟩ := hg
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim ts us,
    fun v => Φ (F fun i => v (Sum.inl i)) (G fun i => v (Sum.inr i)), ?_, fun ω => ?_⟩
  · exact hΦ.comp ((hF.comp (by fun_prop)).prodMk (hG.comp (by fun_prop)))
  · change Φ (f ω) (g ω) = _
    rw [h, h']; rfl

lemma Cyl.map {f : Ω T → ℝ} (hf : Cyl f) {φ : ℝ → ℝ} (hφ : Continuous φ) : Cyl fun ω => φ (f ω) :=
  hf.map2 hf (Φ := fun x _ => φ x) (by fun_prop)

lemma Cyl.sum (f : ℕ → Ω T → ℝ) (hf : ∀ i, Cyl (f i)) (n : ℕ) :
    Cyl fun ω => ∑ i ∈ Finset.range (n + 1), f i ω := by
  induction n with
  | zero => simpa using hf 0
  | succ n ih =>
    simp_rw [Finset.sum_range_succ _ (n + 1)]
    exact ih.map2 (hf _) (Φ := fun x y => x + y) (by fun_prop)

lemma Cyl.cont {f : Ω T → ℝ} (hf : Cyl f) : Continuous f := by
  obtain ⟨ι, _, ts, F, hF, h⟩ := hf
  have : f = fun ω => F fun i => UncertainPricing.Superrep.B (ts i) ω := funext h
  rw [this]
  exact hF.comp (continuous_pi fun i => continuous_B _)

variable {Ps : Set (Measure (Ω T))} {μU : StieltjesFunction ℝ} {Q : Measure (Ωt T)}

lemma pathOf_meas (hT : 0 < T) {X : TT T → Ωt T → ℝ} (hX : IsContModif Q X) :
    Measurable (pathOf hX) := measurable_path hT fun t => hX.meas t

lemma law_ae {X : TT T → Ωt T → ℝ} (hX : IsContModif Q X) {ι : Type*} [Finite ι]
    (ts : ι → TT T) (F : (ι → ℝ) → ℝ) :
    ∀ᵐ x ∂Q, F (fun i => B (ts i) (pathOf hX x)) = F fun i => bt (ts i) x := by
  have hae : ∀ᵐ x ∂Q, ∀ i, (X (ts i) x : EReal) = Btilde (ts i) x :=
    ae_all_iff.2 fun i => hX.ae_eq _
  filter_upwards [hae] with x h
  congr 1; funext i
  change X (ts i) x = _
  rw [bt, ← h i, EReal.toReal_coe]

lemma law_TRF (hT : 0 < T) (hμ : Continuous μU) (hPs : ∀ P ∈ Ps, Good μU P)
    (hQV : ∀ P ∈ Ps, ∃ A, QV μU P A) (hQ : Q ∈ Qset Ps μU) {X : TT T → Ωt T → ℝ}
    (hX : IsContModif Q X) {f : Ω T → ℝ} (hf : Cyl f) (h0 : ∀ ω, 0 ≤ f ω) {a : ℝ}
    (ha : Lam Ps μU f ≤ a) : ∫⁻ ω, ENNReal.ofReal (f ω) ∂(lawOf Q hX) ≤ ENNReal.ofReal a := by
  have hc := hf.cont
  obtain ⟨ι, _, ts, F, hF, h⟩ := hf
  have hB : Lam Ps μU (fun ω => max (F fun i => B (ts i) ω) 0) ≤ a :=
    (Lam_mono (QS.of_forall fun ω => by rw [← h]; exact (max_eq_left (h0 ω)).le)).trans ha
  have h1 := TRF hT hμ hPs hQV hQ ts (F := fun v => max (F v) 0) (hF.max continuous_const)
    (fun v => le_max_right _ _) hB
  unfold lawOf
  rw [lintegral_map hc.measurable.ennreal_ofReal (pathOf_meas hT hX)]
  refine le_trans (lintegral_mono_ae ?_) h1
  filter_upwards [law_ae hX ts F] with x hx
  rw [h, hx]
  exact ENNReal.ofReal_le_ofReal (le_max_left _ _)

lemma law_TRS (hT : 0 < T) (hμ : Continuous μU) (hPs : ∀ P ∈ Ps, Good μU P)
    (hQV : ∀ P ∈ Ps, ∃ A, QV μU P A) (hQ : Q ∈ Qset Ps μU) {X : TT T → Ωt T → ℝ}
    (hX : IsContModif Q X) {f : Ω T → ℝ} (hf : Cyl f) {a C : ℝ} (ha : Lam Ps μU f ≤ a)
    (hC : Lam Ps μU (fun ω => f ω ^ 2) ≤ C) :
    ∫ ω, f ω ∂(lawOf Q hX) ≤ a := by
  have hc := hf.cont
  obtain ⟨ι, _, ts, F, hF, h⟩ := hf
  have hfe : f = fun ω => F fun i => B (ts i) ω := funext h
  subst hfe
  have h1 := (TRS hT hμ hPs hQV hQ ts hF ha hC).2
  unfold lawOf
  rw [integral_map (pathOf_meas hT hX).aemeasurable hc.measurable.aestronglyMeasurable]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) h1
  exact law_ae hX ts F

lemma law_test (hT : 0 < T) (hμ : Continuous μU) (hPs : ∀ P ∈ Ps, Good μU P)
    (hQV : ∀ P ∈ Ps, ∃ A, QV μU P A) (hQ : Q ∈ Qset Ps μU) {X : TT T → Ωt T → ℝ}
    (hX : IsContModif Q X) {ι : Type*} [Finite ι] {s t : TT T}
    (h : s ≤ t) (ts : ι → TT T) (hts : ∀ i, ts i ≤ s) (G : (ι → ℝ) →ᵇ ℝ) :
    ∫ ω, G (fun i => B (ts i) ω) * (B t ω - B s ω) ∂(lawOf Q hX) = 0 := by
  have hBc : Continuous fun ω : Ω T => fun i => B (ts i) ω := continuous_pi fun i => continuous_B _
  have hcc : Continuous fun ω : Ω T => G (fun i => B (ts i) ω) * (B t ω - B s ω) :=
    (G.continuous.comp hBc).mul ((continuous_B t).sub (continuous_B s))
  unfold lawOf
  rw [integral_map (pathOf_meas hT hX).aemeasurable hcc.measurable.aestronglyMeasurable,
    ← Q_test hT hμ hPs hQV hQ h ts hts G]
  refine integral_congr_ae ?_
  filter_upwards [law_ae hX ts G, law_ae hX (fun b : Bool => if b then t else s)
    (fun v => v true - v false)] with x h1 h2
  simp only [if_true, Bool.false_eq_true, if_false] at h2
  rw [h1, h2]

lemma canon_iSup (s : TT T) : (⨆ u : {u : TT T // u ≤ s}, MeasurableSpace.comap
    (B u.1 : Ω T → ℝ) inferInstance) = canonFilt T s := by rw [iSup_subtype]; rfl

theorem law_mart (hT : 0 < T) (hμ : Continuous μU) (hPs : ∀ P ∈ Ps, Good μU P)
    (hQV : ∀ P ∈ Ps, ∃ A, QV μU P A) (hQ : Q ∈ Qset Ps μU) {X : TT T → Ωt T → ℝ}
    (hX : IsContModif Q X) : IsMartingaleMeasure (lawOf Q hX) ∧
      ∀ t, MemLp (B t) 2 (lawOf Q hX) := by
  haveI := hQ.1
  haveI hprob : IsProbabilityMeasure (lawOf Q hX) :=
    Measure.isProbabilityMeasure_map (pathOf_meas hT hX).aemeasurable
  have hL : ∀ t, MemLp (B t) 2 (lawOf Q hX) := fun t =>
    (L2_of (measurable_B t).aemeasurable (sub_nonneg.2 (μU.mono t.2.1)) (law_TRF hT hμ hPs hQV hQ hX
      ((Cyl.B t).map (φ := fun x => x ^ 2) (by fun_prop)) (fun ω => sq_nonneg _)
      (Lam_sq hT hμ hPs hQV t))).1
  have hint : ∀ t, Integrable (B t) (lawOf Q hX) := fun t => (hL t).integrable (by norm_num)
  refine ⟨⟨hprob, mart_of_set (fun t => meas_B le_rfl) hint fun s t hst S hS => ?_⟩, hL⟩
  refine crit (V := ℝ) (I := {u : TT T // u ≤ s}) (Y := fun u => B u.1)
    (fun u => measurable_B _) ((hint t).sub (hint s)) (fun F G => ?_) (by rw [canon_iSup]; exact hS)
  exact law_test hT hμ hPs hQV hQ hX hst (ι := F) (fun i => i.1.1) (fun i => i.1.2) G

end cyl

section pack

variable {T : ℝ} {Ps : Set (Measure (Ω T))} {μU : StieltjesFunction ℝ}

/-- the initial time -/
def z0 (hT : 0 ≤ T) : TT T := ⟨0, Set.left_mem_Icc.2 hT⟩

lemma z0_le (hT : 0 ≤ T) (t : TT T) : z0 hT ≤ t := t.2.1

/-- discrete quadratic variation -/
noncomputable def SN (hT : 0 ≤ T) (n : ℕ) (t : TT T) (ω : Ω T) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), (B (gr (z0_le hT t) (n+1) (i+1)) ω - B (gr (z0_le hT t) (n+1) i) ω) ^ 2

lemma SN_cyl (hT : 0 ≤ T) (n : ℕ) (t : TT T) : Cyl (SN hT n t) :=
  Cyl.sum _ (fun i => (Cyl.B _).map2 (Cyl.B _) (Φ := fun x y => (x - y) ^ 2) (by fun_prop)) n

lemma SN_meas (hT : 0 ≤ T) (n : ℕ) (t : TT T) : Measurable[canonFilt T t] (SN hT n t) := by
  unfold SN
  exact Finset.measurable_fun_sum _ fun j _ =>
    ((meas_B (gr_le (z0_le hT t) _ _)).sub (meas_B (gr_le (z0_le hT t) _ _))).pow_const 2

lemma grid_lim (hμ : Continuous μU) {z t : TT T} (h : z ≤ t) : Tendsto (fun n : ℕ =>
    10 * ∑ i ∈ Finset.range n, (μU (gr h n (i+1)) - μU (gr h n i)) ^ 2) atTop (𝓝 0) := by
  have hmc : Continuous (fun x : TT T => μU x) := hμ.comp continuous_subtype_val
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hD : 0 ≤ μU t - μU z := sub_nonneg.2 (μU.mono h)
  have hη : 0 < ε / (10 * (μU t - μU z + 1)) := by positivity
  obtain ⟨M, hM⟩ := eventually_atTop.1 (eventually_mod h hmc hη)
  refine ⟨max M 1, fun n hn => ?_⟩
  have hn1 : 0 < n := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have h1 : ∑ i ∈ Finset.range n, (μU (gr h n (i+1)) - μU (gr h n i)) ^ 2 ≤
      ∑ i ∈ Finset.range n, ε / (10 * (μU t - μU z + 1)) * (μU (gr h n (i+1)) - μU (gr h n i)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h2 := hM n ((le_max_left _ _).trans hn) _ _ (gr_step h n i)
    rw [abs_sub_comm] at h2
    have h3 : 0 ≤ μU (gr h n (i+1)) - μU (gr h n i) :=
      sub_nonneg.2 (μU.mono (gr_mono h n (Nat.le_succ i)))
    rw [sq]; exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans h2.le) h3
  rw [← Finset.mul_sum, Finset.sum_range_sub (fun i => μU (gr h n i)), gr_last h hn1 le_rfl,
    gr_zero] at h1
  calc _ ≤ 10 * (ε / (10 * (μU t - μU z + 1)) * (μU t - μU z)) := by gcongr
    _ = ε * ((μU t - μU z) / (μU t - μU z + 1)) := by field_simp
    _ < ε * 1 := by
        gcongr; rw [div_lt_one (by positivity)]; linarith
    _ = ε := mul_one ε

/-- the quasi-sure quadratic variation -/
theorem PACK (hT : 0 < T) (hμ : Continuous μU) (hPs : ∀ P ∈ Ps, Good μU P)
    (hQV : ∀ P ∈ Ps, ∃ A, QV μU P A) {μL : ℝ → ℝ}
    (hL : ∀ P ∈ Ps, ∃ A, QV μU P A ∧ ∀ s t : TT T, s ≤ t → ∀ᵐ ω ∂P, μL t - μL s ≤ A t ω - A s ω) :
    ∃ q : TT T → Ω T → ℝ,
      (∀ s t, s ≤ t → QS Ps fun ω => 0 ≤ q t ω - q s ω ∧ μL t - μL s ≤ q t ω - q s ω ∧
        q t ω - q s ω ≤ μU t - μU s) ∧
      (∀ t, QS Ps fun ω => 0 ≤ q t ω ∧ q t ω ≤ μU t - μU 0) ∧
      (∀ t, ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧ (∀ n, 0 ≤ a n) ∧
        ∀ n, Lam Ps μU (fun ω => (SN hT.le n t ω - q t ω) ^ 2) ≤ a n) ∧
      ∀ s t, s ≤ t → ∀ Z : Ω T →ᵇ ℝ, Measurable[canonFilt T s] (Z : Ω T → ℝ) →
        InK Ps μU fun ω => Z ω * ((B t ω ^ 2 - q t ω) - (B s ω ^ 2 - q s ω)) := by
  have hC := fun t => CELL hT hμ hPs hQV (z0_le hT.le t)
  choose g hgm hgI hgl hgA hgq using hC
  have hBub := UB_B hT.le hPs
  have hgL : ∀ t, InL Ps (g t) := fun t => (hgI t).inL hPs hT.le
  have hB0 : ∀ ω : Ω T, B (z0 hT.le) ω = 0 := fun ω => B_zero rfl ω
  let q : TT T → Ω T → ℝ := fun t ω => B t ω ^ 2 - g t ω
  have hB2 : ∀ t : TT T, InL Ps (fun ω => B t ω ^ 2) := fun t =>
    InL.of_ub hPs ((continuous_B t).pow 2) ((hBub.comp fun _ : Unit => t).pow hPs 2)
  have hqL : ∀ t, InL Ps (q t) := fun t => (hB2 t).sub (hgL t)
  have hqA : ∀ P ∈ Ps, ∀ A, QV μU P A → ∀ t, ∀ᵐ ω ∂P, q t ω = A t ω := by
    intro P hP A hA t
    filter_upwards [hgA t P hP A hA, hA.zero (Set.left_mem_Icc.2 hT.le)] with ω h1 h2
    rw [hB0, sub_zero] at h1
    have h2' : A (z0 hT.le) ω = 0 := h2
    simp only [q]; rw [h1, h2', sub_zero]
  refine ⟨q, fun s t hst => ?_, fun t => ?_, fun t => ?_, fun s t hst Z hZ => ?_⟩
  · have hd := (hqL t).sub (hqL s)
    refine QS.and (InL.qs_le (InL.const 0) hd fun P hP => ?_)
      (QS.and (InL.qs_le (InL.const _) hd fun P hP => ?_) (InL.qs_le hd (InL.const _) fun P hP => ?_))
    all_goals
      obtain ⟨A, hA, hAL⟩ := hL P hP
      filter_upwards [hqA P hP A hA t, hqA P hP A hA s, hAL s t hst, hA.incr] with ω h1 h2 h3 h4
      rw [h1, h2]
    · exact (h4 s t hst).1
    · exact h3
    · exact (h4 s t hst).2
  · have := hgq t
    refine this.mono fun ω h => ?_
    rw [hB0, sub_zero] at h
    exact h
  · have hlim := (tendsto_add_atTop_iff_nat 1).2 (grid_lim hμ (z0_le hT.le t))
    refine ⟨_, hlim, fun n => by positivity, fun n => ?_⟩
    exact GRID hT hμ hPs hQV (z := z0 hT.le) rfl (z0_le hT.le t) (hqL t)
      (fun P hP => by obtain ⟨A, hA⟩ := hQV P hP; exact ⟨A, hA, hqA P hP A hA t⟩) (Nat.succ_pos n)
  · obtain ⟨k, hkm, hkI, _, hkA, _⟩ := CELL hT hμ hPs hQV hst
    have h1 : InK Ps μU (fun ω => Z ω * k ω) := ((hkI.bmul Z hZ).inKOn hT).mono s.2.1 t.2.2
    have hZu : UB Ps (fun _ : Unit => (Z : Ω T → ℝ)) :=
      (UB.const hPs (ι := Unit) (c := fun _ => ‖Z‖) (C := ‖Z‖) (fun _ => by simp)).mono
        (fun _ P _ => Z.continuous.measurable.aemeasurable) fun _ ω => by
          rw [abs_of_nonneg (norm_nonneg Z)]; exact Z.norm_coe_le_norm ω
    let c : Blk T := ⟨s, t, hst, BoundedContinuousFunction.const _ 1, measurable_const⟩
    have hI1 : IsInt Ps μU s t (Lproc [c]) (Lint [c]) :=
      IsInt.of_list (by intro x hx; rw [List.mem_singleton] at hx; subst hx; exact ⟨le_rfl, le_rfl⟩)
    have hLi : ∀ ω, Lint [c] ω = B t ω - B s ω := fun ω => by simp [Lint, Lgen, c]
    have hLp : ∀ u ω, |Lproc [c] u ω| ≤ |(1:ℝ)| := fun u ω => by
      simp only [Lproc, Lgen, c, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        BoundedContinuousFunction.const_apply, one_mul]
      split_ifs <;> norm_num
    have hEm : Measurable[canonFilt T s] (fun ω => Z ω * (2 * B s ω)) :=
      hZ.mul ((meas_B le_rfl).const_mul 2)
    have hEc : Continuous (fun ω => Z ω * (2 * B s ω)) :=
      Z.continuous.mul ((continuous_B s).const_mul 2)
    have h2 := UMUL hT hPs hI1
      ((UB.const hPs (ι := ℝ) (c := fun _ => 1) (C := 1) (fun _ => by simp)).mono
        (fun u P _ => ((Lproc_measurable [c]).comp measurable_prodMk_left).aemeasurable) hLp)
      hEc.measurable (hZu.mul ((hBub.comp fun _ => s).cmul hPs 2))
      (x := fun _ ω => Z ω * (2 * B s ω)) (fun _ => hEc) (fun _ => hEm) (by simp [cap_eq, capE_zero])
    have h3 : InK Ps μU (fun ω => Z ω * (2 * B s ω) * Lint [c] ω) := h2.mono s.2.1 t.2.2
    have h4 := InKOn.lin hT 1 h1 h3
    refine h4.congr_qs ?_
    have h5 : QS Ps (fun ω => k ω + 2 * (B s ω * (B t ω - B s ω)) = g t ω - g s ω) := by
      refine InL.qs_eq ((hkI.inL hPs hT.le).add (InL.const_mul (InL.of_ub hPs
        ((continuous_B s).mul ((continuous_B t).sub (continuous_B s)))
        ((hBub.comp fun _ : Unit => s).mul ((hBub.comp fun _ => t).sub hPs (hBub.comp fun _ => s)))) 2))
        ((hgL t).sub (hgL s)) fun P hP => ?_
      obtain ⟨A, hA⟩ := hQV P hP
      filter_upwards [hkA P hP A hA, hgA t P hP A hA, hgA s P hP A hA] with ω a1 a2 a3
      rw [hB0, sub_zero] at a2 a3
      linear_combination a2 - a3 - a1
    refine h5.mono fun ω h => ?_
    rw [hLi]; simp only [q]
    linear_combination Z ω * h

end pack

section law

variable {T : ℝ}

/-- limits in `L²(P)` of adapted continuous functions, with an exactly adapted version -/
lemma LIMQ {P : Measure (Ω T)} {t : TT T} {f : ℕ → Ω T → ℝ} (hc : ∀ n, Continuous (f n))
    (hm : ∀ n, Measurable[canonFilt T t] (f n)) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (h : ∀ m n, ∫⁻ ω, ENNReal.ofReal ((f m ω - f n ω) ^ 2) ∂P ≤ ENNReal.ofReal (2 * a m + 2 * a n)) :
    ∃ g, Measurable[canonFilt T t] g ∧ Tendsto (fun n => cap {P} fun ω => f n ω - g ω) atTop (𝓝 0) := by
  have hNP : ∀ m n, cap {P} (fun ω => f m ω - f n ω) ≤ ENNReal.ofReal (2 * a m + 2 * a n) ^ (1/2 : ℝ) := by
    intro m n
    rw [cap_cont (f := fun ω => f m ω - f n ω) ((hc m).sub (hc n))]
    refine iSup₂_le fun P' hP' => ?_
    rw [Set.mem_singleton_iff.1 hP']
    unfold NP
    refine ENNReal.rpow_le_rpow (le_trans (le_of_eq (lintegral_congr fun ω => ?_)) (h m n)) (by norm_num)
    change ‖f m ω - f n ω‖ₑ ^ (2:ℝ) = _
    rw [Real.enorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  obtain ⟨g0, hg0⟩ := cap_complete (Ps := {P}) f fun ε hε => by
    obtain ⟨e, he, heε⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal e < ε := by
      obtain ⟨r, hr, hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
      exact ⟨r, by simpa using hr, by simpa using hr'⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ha.eventually_lt_const (show 0 < e ^ 2 / 4 by positivity))
    refine ⟨N, fun m hm n hn => ((hNP m n).trans ?_).trans_lt heε⟩
    calc _ ≤ ENNReal.ofReal (e ^ 2) ^ (1/2 : ℝ) := by
          gcongr; linarith [hN m hm, hN n hn]
      _ = _ := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
            Real.sqrt_sq he.le]
  obtain ⟨κ, hκ, hκq⟩ := cap_subseq hg0
  classical
  let C : Set (Ω T) := {ω | ∃ x, Tendsto (fun n => f (κ n) ω) atTop (𝓝 x)}
  have hC : MeasurableSet[canonFilt T t] C := by
    letI : MeasurableSpace (Ω T) := canonFilt T t
    exact measurableSet_exists_tendsto fun n => hm (κ n)
  let g : Ω T → ℝ := fun ω => if h : ω ∈ C then h.choose else 0
  have hlim : ∀ ω, Tendsto (fun n => C.indicator (f (κ n)) ω) atTop (𝓝 (g ω)) := by
    intro ω
    by_cases h : ω ∈ C
    · simp only [Set.indicator_of_mem h, g, dif_pos h]; exact h.choose_spec
    · simp only [Set.indicator_of_notMem h, g, dif_neg h]; exact tendsto_const_nhds
  refine ⟨g, ?_, ?_⟩
  · exact @measurable_of_tendsto_metrizable _ _ (canonFilt T t) _ _ _ _ _ _
      (fun n => (hm (κ n)).indicator hC) (tendsto_pi_nhds.2 hlim)
  · have hgg : QS {P} (fun ω => g0 ω = g ω) := by
      refine hκq.mono fun ω hω => ?_
      have h : ω ∈ C := ⟨_, hω⟩
      have := hlim ω
      simp only [Set.indicator_of_mem h] at this
      exact tendsto_nhds_unique hω this
    exact hg0.congr fun n => cap_congr_qs (hgg.mono fun ω h => by rw [h])

/-- Fatou for closed constraints -/
lemma FAT {P : Measure (Ω T)} {f : ℕ → Ω T → ℝ} {g : Ω T → ℝ} (hc : ∀ n, Measurable (f n))
    (hg : Measurable g) (h : Tendsto (fun n => cap {P} fun ω => f n ω - g ω) atTop (𝓝 0))
    {φ : ℝ → ℝ} (hφ : Continuous φ) (h0 : ∀ y, 0 ≤ φ y) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hb : ∀ n, ∫⁻ ω, ENNReal.ofReal (φ (f n ω)) ∂P ≤ ENNReal.ofReal (a n)) :
    ∀ᵐ ω ∂P, φ (g ω) = 0 := by
  obtain ⟨κ, hκ, hκq⟩ := cap_subseq h
  have h1 : ∫⁻ ω, ENNReal.ofReal (φ (g ω)) ∂P ≤ 0 := by
    calc _ = ∫⁻ ω, liminf (fun n => ENNReal.ofReal (φ (f (κ n) ω))) atTop ∂P := by
          refine lintegral_congr_ae ((hκq.ae (Set.mem_singleton P)).mono fun ω hω => ?_)
          exact (Tendsto.liminf_eq (ENNReal.tendsto_ofReal ((hφ.tendsto _).comp hω))).symm
      _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (φ (f (κ n) ω)) ∂P) atTop :=
          lintegral_liminf_le fun n => (hφ.measurable.comp (hc _)).ennreal_ofReal
      _ ≤ liminf (fun n => ENNReal.ofReal (a (κ n))) atTop :=
          liminf_le_liminf (Eventually.of_forall fun n => hb _)
      _ = 0 := by
          refine Tendsto.liminf_eq ?_
          simpa using ENNReal.tendsto_ofReal (ha.comp hκ.tendsto_atTop)
  have h2 := (lintegral_eq_zero_iff (hφ.measurable.comp hg).ennreal_ofReal).1 (le_antisymm h1 bot_le)
  filter_upwards [h2] with ω hω
  exact le_antisymm (ENNReal.ofReal_eq_zero.1 hω) (h0 _)

variable {Ps : Set (Measure (Ω T))} {μU : StieltjesFunction ℝ} {Q : Measure (Ωt T)}

/-- pointwise-in-time quadratic variation of the law -/
theorem LAWQ (hT : 0 < T) (hμ : Continuous μU) (hPs : ∀ P ∈ Ps, Good μU P)
    (hQV : ∀ P ∈ Ps, ∃ A, QV μU P A) {μL : ℝ → ℝ}
    (hL : ∀ P ∈ Ps, ∃ A, QV μU P A ∧ ∀ s t : TT T, s ≤ t → ∀ᵐ ω ∂P, μL t - μL s ≤ A t ω - A s ω)
    (hQ : Q ∈ Qset Ps μU) {X : TT T → Ωt T → ℝ} (hX : IsContModif Q X) :
    ∃ A : TT T → Ω T → ℝ, (∀ t, Measurable[canonFilt T t] (A t)) ∧
      (∀ s t, s ≤ t → ∀ᵐ ω ∂(lawOf Q hX), 0 ≤ A t ω - A s ω ∧ μL t - μL s ≤ A t ω - A s ω ∧
        A t ω - A s ω ≤ μU t - μU s) ∧
      (∀ᵐ ω ∂(lawOf Q hX), A (z0 hT.le) ω = 0) ∧ (∀ t, MemLp (A t) 2 (lawOf Q hX)) ∧
      ∀ s t, s ≤ t → ∀ S, MeasurableSet[canonFilt T s] S →
        ∫ ω in S, ((B t ω ^ 2 - A t ω) - (B s ω ^ 2 - A s ω)) ∂(lawOf Q hX) = 0 := by
  obtain ⟨q, hq1, hq2, hq3, hq4⟩ := PACK hT hμ hPs hQV hL
  choose a ha ha0 hab using hq3
  obtain ⟨⟨hprob, hmart⟩, hBL⟩ := law_mart hT hμ hPs hQV hQ hX
  haveI := hprob
  set P := lawOf Q hX with hPdef
  have hSc := fun n t => (SN_cyl hT.le n t)
  -- differences of superhedged squares
  have h2sq : ∀ {f1 f2 : Ω T → ℝ} {x y : ℝ}, Lam Ps μU (fun ω => f1 ω ^ 2) ≤ x →
      Lam Ps μU (fun ω => f2 ω ^ 2) ≤ y → ∀ {h : Ω T → ℝ}, QS Ps (fun ω => h ω ≤ (|f1 ω| + |f2 ω|) ^ 2) →
      Lam Ps μU h ≤ ((2 * x + 2 * y : ℝ) : EReal) := by
    intro f1 f2 x y h1 h2 h hh
    refine (Lam_mono (hh.mono fun ω h => ?_)).trans (Lam_add_le hT
      (Lam_smul_le hT (c := 2) (by norm_num) h1) (Lam_smul_le hT (c := 2) (by norm_num) h2))
    have := sq_abs (f1 ω); have := sq_abs (f2 ω)
    nlinarith [sq_nonneg (|f1 ω| - |f2 ω|)]
  have hcau : ∀ t m n, ∫⁻ ω, ENNReal.ofReal ((SN hT.le m t ω - SN hT.le n t ω) ^ 2) ∂P ≤
      ENNReal.ofReal (2 * a t m + 2 * a t n) := by
    intro t m n
    refine law_TRF hT hμ hPs hQV hQ hX ((hSc m t).map2 (hSc n t) (Φ := fun x y => (x - y) ^ 2)
      (by fun_prop)) (fun ω => sq_nonneg _) (h2sq (hab t m) (hab t n) (QS.of_forall fun ω => ?_))
    rw [← sq_abs]
    gcongr
    calc _ = |(SN hT.le m t ω - q t ω) - (SN hT.le n t ω - q t ω)| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  have hlimE := fun t => LIMQ (P := P) (t := t) (fun n => (hSc n t).cont)
    (fun n => SN_meas hT.le n t) (ha t) (hcau t)
  choose A hAm hAl using hlimE
  have hAm' : ∀ t, Measurable (A t) := fun t => (hAm t).mono ((canonFilt T).le t) le_rfl
  have hdl : ∀ s t, Tendsto (fun n => cap {P} fun ω => (SN hT.le n t ω - SN hT.le n s ω) -
      (A t ω - A s ω)) atTop (𝓝 0) := by
    intro s t
    have h1 := (hAl t).add (hAl s)
    rw [add_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le) fun n => ?_
    refine le_trans (le_of_eq ?_) (cap_sub_le _ _)
    congr 1; funext ω; ring
  have hcons : ∀ s t (φ : ℝ → ℝ), Continuous φ → (∀ y, 0 ≤ φ y) →
      (∀ y d : ℝ, φ d = 0 → φ y ≤ (y - d) ^ 2) → QS Ps (fun ω => φ (q t ω - q s ω) = 0) →
      ∀ᵐ ω ∂P, φ (A t ω - A s ω) = 0 := by
    intro s t φ hφ h0 hφ2 hqs
    have h1 : Tendsto (fun n => 2 * a t n + 2 * a s n) atTop (𝓝 0) := by
      simpa using ((ha t).const_mul 2).add ((ha s).const_mul 2)
    refine FAT (fun n => ((hSc n t).cont.sub (hSc n s).cont).measurable) ((hAm' t).sub (hAm' s))
      (hdl s t) hφ h0 h1 fun n => ?_
    refine law_TRF hT hμ hPs hQV hQ hX ((hSc n t).map2 (hSc n s) (Φ := fun x y => φ (x - y))
      (by fun_prop)) (fun ω => h0 _) (h2sq (hab t n) (hab s n) (hqs.mono fun ω h => ?_))
    refine (hφ2 _ _ h).trans ?_
    rw [← sq_abs]
    gcongr
    calc _ = |(SN hT.le n t ω - q t ω) - (SN hT.le n s ω - q s ω)| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  have hlow : ∀ s t (c : ℝ), QS Ps (fun ω => c ≤ q t ω - q s ω) → ∀ᵐ ω ∂P, c ≤ A t ω - A s ω := by
    intro s t c h
    have := hcons s t (fun y => max (c - y) 0 ^ 2) (by fun_prop) (fun y => sq_nonneg _)
      (fun y d hd => ?_) (h.mono fun ω h => by rw [max_eq_right (by linarith)]; norm_num)
    · filter_upwards [this] with ω hω
      have h1 := (pow_eq_zero_iff two_ne_zero).1 hω
      have h2 := le_max_left (c - (A t ω - A s ω)) 0
      rw [h1] at h2; linarith
    · have h1 := (pow_eq_zero_iff two_ne_zero).1 hd
      have h2 := le_max_left (c - d) 0
      rw [h1] at h2
      rcases le_total (c - y) 0 with h3 | h3
      · rw [max_eq_right h3]
        exact (by norm_num : (0:ℝ) ^ 2 = 0).le.trans (sq_nonneg _)
      · rw [max_eq_left h3]; nlinarith
  have hupp : ∀ s t (c : ℝ), QS Ps (fun ω => q t ω - q s ω ≤ c) → ∀ᵐ ω ∂P, A t ω - A s ω ≤ c := by
    intro s t c h
    have := hcons s t (fun y => max (y - c) 0 ^ 2) (by fun_prop) (fun y => sq_nonneg _)
      (fun y d hd => ?_) (h.mono fun ω h => by rw [max_eq_right (by linarith)]; norm_num)
    · filter_upwards [this] with ω hω
      have h1 := (pow_eq_zero_iff two_ne_zero).1 hω
      have h2 := le_max_left ((A t ω - A s ω) - c) 0
      rw [h1] at h2; linarith
    · have h1 := (pow_eq_zero_iff two_ne_zero).1 hd
      have h2 := le_max_left (d - c) 0
      rw [h1] at h2
      rcases le_total (y - c) 0 with h3 | h3
      · rw [max_eq_right h3]
        exact (by norm_num : (0:ℝ) ^ 2 = 0).le.trans (sq_nonneg _)
      · rw [max_eq_left h3]; nlinarith
  -- at the initial time all discrete sums vanish
  have hSz : ∀ n ω, SN hT.le n (z0 hT.le) ω = 0 := by
    intro n ω
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ∀ j, gr (z0_le hT.le (z0 hT.le)) (n+1) j = z0 hT.le := fun j =>
      le_antisymm (gr_le _ _ _) (gr_ge _ _ _)
    rw [this, this]; ring
  have hz : ∀ᵐ ω ∂P, A (z0 hT.le) ω = 0 := by
    have := FAT (P := P) (φ := fun y => y ^ 2) (a := fun _ => 0)
      (fun n => ((hSc n (z0 hT.le)).cont).measurable) (hAm' _) (hAl _) (by fun_prop)
      (fun y => sq_nonneg _) tendsto_const_nhds (fun n => by simp [hSz])
    exact this.mono fun ω h => (pow_eq_zero_iff two_ne_zero).1 h
  -- second moments
  have hS2 : ∀ t n, Lam Ps μU (fun ω => SN hT.le n t ω ^ 2) ≤
      ((2 * a t n + 2 * (μU t - μU 0) ^ 2 : ℝ) : EReal) := by
    intro t n
    refine h2sq (f2 := fun _ => μU t - μU 0) (hab t n) (Lam_const_le hT _) ((hq2 t).mono fun ω h => ?_)
    rw [← sq_abs (SN hT.le n t ω)]
    have h3 : 0 ≤ μU t - μU 0 := h.1.trans h.2
    rw [abs_of_nonneg h3]
    gcongr
    calc _ = |(SN hT.le n t ω - q t ω) + q t ω| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by rw [abs_of_nonneg h.1]; linarith [h.2])
  have hAL : ∀ t, MemLp (A t) 2 P := by
    intro t
    refine (memLp_of_cap (Ps := {P}) (fun n => (hSc n t).cont) (hAl t) (Set.mem_singleton P)
      fun n => ?_).1
    have h1 : 0 ≤ 2 * a t n + 2 * (μU t - μU 0) ^ 2 := by have := ha0 t n; positivity
    exact (L2_of (hSc n t).cont.measurable.aemeasurable h1 (law_TRF hT hμ hPs hQV hQ hX
      ((hSc n t).map (φ := fun x => x ^ 2) (by fun_prop)) (fun ω => sq_nonneg _) (hS2 t n))).1
  refine ⟨A, hAm, fun s t hst => ?_, hz, hAL, fun s t hst S hS => ?_⟩
  · have h := hq1 s t hst
    filter_upwards [hlow s t 0 (h.mono fun ω h => h.1), hlow s t _ (h.mono fun ω h => h.2.1),
      hupp s t _ (h.mono fun ω h => h.2.2)] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  · -- martingale property
    have hB2i : ∀ t, Integrable (fun ω => B t ω ^ 2) P := fun t => (hBL t).integrable_sq
    have hAi : ∀ t, Integrable (A t) P := fun t => (hAL t).integrable (by norm_num)
    have hWi : Integrable (fun ω => (B t ω ^ 2 - A t ω) - (B s ω ^ 2 - A s ω)) P :=
      ((hB2i t).sub (hAi t)).sub ((hB2i s).sub (hAi s))
    have key : ∀ (F : Finset {u : TT T // u ≤ s}) (G : (F → ℝ) →ᵇ ℝ),
        ∫ ω, G (fun i => B i.1.1 ω) * ((B t ω ^ 2 - A t ω) - (B s ω ^ 2 - A s ω)) ∂P ≤ 0 := by
      intro F G
      have hBc : Continuous fun ω : Ω T => fun i : F => B i.1.1 ω :=
        continuous_pi fun i => continuous_B _
      let Z : Ω T →ᵇ ℝ := G.compContinuous ⟨_, hBc⟩
      have hZ : Measurable[canonFilt T s] (Z : Ω T → ℝ) :=
        cyl_meas (fun i : F => i.1.1) (fun i => i.1.2) G.continuous
      have hZc : Cyl (Z : Ω T → ℝ) :=
        ⟨F, inferInstance, fun i => i.1.1, G, G.continuous, fun ω => rfl⟩
      have hZb : ∀ ω, |Z ω| ≤ ‖Z‖ := fun ω => Z.norm_coe_le_norm ω
      let W : ℕ → Ω T → ℝ := fun n ω =>
        Z ω * ((B t ω ^ 2 - B s ω ^ 2) - (SN hT.le n t ω - SN hT.le n s ω))
      have hWc : ∀ n, Cyl (W n) := fun n => hZc.map2 (((Cyl.B t).map2 (Cyl.B s)
        (Φ := fun x y => x ^ 2 - y ^ 2) (by fun_prop)).map2 ((hSc n t).map2 (hSc n s)
          (Φ := fun x y => x - y) (by fun_prop)) (Φ := fun x y => x - y) (by fun_prop))
          (Φ := fun x y => x * y) (by fun_prop)
      have hB4 : ∀ u : TT T, Lam Ps μU (fun ω => (B u ω ^ 2) ^ 2) ≤
          (((2 * (2:ℕ) - 1) * (μU u - μU (z0 hT.le))) ^ 2 : ℝ) := by
        intro u
        refine le_trans (Lam_mono (QS.of_forall fun ω => ?_))
          (Lam_mom hT hμ hPs hQV (n := 2) (by norm_num) (z0_le hT.le u))
        rw [B_zero (z := z0 hT.le) rfl, sub_zero, ← pow_mul]
      have hW2 : ∀ n, ∃ C : ℝ, Lam Ps μU (fun ω => W n ω ^ 2) ≤ C := by
        intro n
        have e1 := h2sq (hB4 t) (hB4 s) (h := fun ω => (B t ω ^ 2 - B s ω ^ 2) ^ 2)
          (QS.of_forall fun ω => by rw [← sq_abs]; gcongr; exact abs_sub _ _)
        have e2 := h2sq (hS2 t n) (hS2 s n) (h := fun ω => (SN hT.le n t ω - SN hT.le n s ω) ^ 2)
          (QS.of_forall fun ω => by rw [← sq_abs]; gcongr; exact abs_sub _ _)
        have e3 := h2sq e1 e2 (h := fun ω => ((B t ω ^ 2 - B s ω ^ 2) -
          (SN hT.le n t ω - SN hT.le n s ω)) ^ 2)
          (QS.of_forall fun ω => by rw [← sq_abs]; gcongr; exact abs_sub _ _)
        refine ⟨_, (Lam_mono (QS.of_forall fun ω => ?_)).trans
          (Lam_smul_le hT (sq_nonneg ‖Z‖) e3)⟩
        simp only [W]
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [← sq_abs (Z ω)]; gcongr; exact hZb ω
      have hW1 : ∀ η : ℝ, 0 < η → ∀ n, ∫ ω, W n ω ∂P ≤
          ‖Z‖ * (2 * η) + ‖Z‖ / η * (a t n + a s n) := by
        intro η hη n
        obtain ⟨C, hC⟩ := hW2 n
        have hsmall : Lam Ps μU (fun ω => ‖Z‖ * (2 * η) + ‖Z‖ / η *
            ((SN hT.le n t ω - q t ω) ^ 2 + (SN hT.le n s ω - q s ω) ^ 2)) ≤
            ((‖Z‖ * (2 * η) + ‖Z‖ / η * (a t n + a s n) : ℝ) : EReal) :=
          Lam_add_le hT (Lam_const_le hT _) (Lam_smul_le hT (by positivity)
            (Lam_add_le hT (hab t n) (hab s n)))
        have h0 : Lam Ps μU (fun ω => Z ω * ((B t ω ^ 2 - q t ω) - (B s ω ^ 2 - q s ω))) ≤
            ((0:ℝ) : EReal) := Lam_le (hq4 s t hst Z hZ) (QS.of_forall fun ω => by rw [zero_add])
        have h1 : Lam Ps μU (W n) ≤ ((0 + (‖Z‖ * (2 * η) + ‖Z‖ / η * (a t n + a s n)) : ℝ) : EReal) := by
          refine (Lam_mono (QS.of_forall fun ω => ?_)).trans (Lam_add_le hT h0 hsmall)
          have habs : ∀ y : ℝ, |y| ≤ η + y ^ 2 / η := by
            intro y
            rw [← sq_abs y]
            rcases le_total |y| η with h | h
            · have : 0 ≤ |y| ^ 2 / η := by positivity
              linarith
            · have : |y| ≤ |y| ^ 2 / η := by rw [le_div_iff₀ hη, sq]; gcongr
              linarith
          set x1 := SN hT.le n t ω - q t ω
          set x2 := SN hT.le n s ω - q s ω
          have e : W n ω = Z ω * ((B t ω ^ 2 - q t ω) - (B s ω ^ 2 - q s ω)) + Z ω * (x2 - x1) := by
            simp only [W, x1, x2]; ring
          rw [e]
          gcongr
          calc Z ω * (x2 - x1) ≤ |Z ω * (x2 - x1)| := le_abs_self _
            _ = |Z ω| * |x2 - x1| := abs_mul _ _
            _ ≤ ‖Z‖ * ((η + x2 ^ 2 / η) + (η + x1 ^ 2 / η)) :=
                mul_le_mul (hZb ω) ((abs_sub _ _).trans (add_le_add (habs _) (habs _)))
                  (abs_nonneg _) (norm_nonneg _)
            _ = _ := by ring
        rw [zero_add] at h1
        exact law_TRS hT hμ hPs hQV hQ hX (hWc n) h1 hC
      have hWl : Tendsto (fun n => ∫ ω, W n ω ∂P) atTop
          (𝓝 (∫ ω, Z ω * ((B t ω ^ 2 - A t ω) - (B s ω ^ 2 - A s ω)) ∂P)) := by
        have hD := fun n => (hSc n t).cont.sub (hSc n s).cont
        have hDL : ∀ n, MemLp (fun ω => Z ω * (SN hT.le n t ω - SN hT.le n s ω)) 2 P := by
          intro n
          obtain ⟨C, hC⟩ : ∃ C : ℝ, Lam Ps μU (fun ω =>
              (Z ω * (SN hT.le n t ω - SN hT.le n s ω)) ^ 2) ≤ C := by
            have e2 := h2sq (hS2 t n) (hS2 s n) (h := fun ω => (SN hT.le n t ω - SN hT.le n s ω) ^ 2)
              (QS.of_forall fun ω => by rw [← sq_abs]; gcongr; exact abs_sub _ _)
            refine ⟨_, (Lam_mono (QS.of_forall fun ω => ?_)).trans
              (Lam_smul_le hT (sq_nonneg ‖Z‖) e2)⟩
            rw [mul_pow]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            rw [← sq_abs (Z ω)]; gcongr; exact hZb ω
          have hC' : Lam Ps μU (fun ω => (Z ω * (SN hT.le n t ω - SN hT.le n s ω)) ^ 2) ≤
            (max C 0 : ℝ) := hC.trans (by exact_mod_cast le_max_left _ _)
          exact (L2_of (Z.continuous.mul (hD n)).measurable.aemeasurable (le_max_right C 0)
            (law_TRF hT hμ hPs hQV hQ hX (hZc.map2 ((hSc n t).map2 (hSc n s)
              (Φ := fun x y => x - y) (by fun_prop)) (Φ := fun x y => (x * y) ^ 2) (by fun_prop))
              (fun ω => sq_nonneg _) hC')).1
        have hcapZ : Tendsto (fun n => cap {P} fun ω => Z ω * (SN hT.le n t ω - SN hT.le n s ω) -
            Z ω * (A t ω - A s ω)) atTop (𝓝 0) := by
          have h1 := ENNReal.Tendsto.const_mul (hdl s t) (Or.inr (ENNReal.ofReal_ne_top (r := ‖Z‖)))
          rw [mul_zero] at h1
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le)
            fun n => ?_
          simp_rw [← mul_sub]
          exact cap_bmul_le Z _
        obtain ⟨m1, m2⟩ := memLp_of_cap (Ps := {P}) (fun n => Z.continuous.mul (hD n)) hcapZ
          (Set.mem_singleton P) hDL
        have m3 := mean_of_L2 m2 hDL m1
        have hZB : Integrable (fun ω => Z ω * (B t ω ^ 2 - B s ω ^ 2)) P :=
          bmul_int Z ((hB2i t).sub (hB2i s))
        have e1 : ∀ n, ∫ ω, W n ω ∂P = ∫ ω, Z ω * (B t ω ^ 2 - B s ω ^ 2) ∂P -
            ∫ ω, Z ω * (SN hT.le n t ω - SN hT.le n s ω) ∂P := fun n => by
          rw [← integral_sub hZB ((hDL n).integrable (by norm_num))]
          congr 1; funext ω; simp only [W]; ring
        have e2 : ∫ ω, Z ω * ((B t ω ^ 2 - A t ω) - (B s ω ^ 2 - A s ω)) ∂P =
            ∫ ω, Z ω * (B t ω ^ 2 - B s ω ^ 2) ∂P - ∫ ω, Z ω * (A t ω - A s ω) ∂P := by
          rw [← integral_sub hZB (m1.integrable (by norm_num))]
          congr 1; funext ω; ring
        simp_rw [e1]; rw [e2]
        exact m3.const_sub _
      have hη : ∀ η : ℝ, 0 < η →
          ∫ ω, Z ω * ((B t ω ^ 2 - A t ω) - (B s ω ^ 2 - A s ω)) ∂P ≤ ‖Z‖ * (2 * η) := by
        intro η hη
        have h1 : Tendsto (fun n => ‖Z‖ * (2 * η) + ‖Z‖ / η * (a t n + a s n)) atTop
            (𝓝 (‖Z‖ * (2 * η) + ‖Z‖ / η * (0 + 0))) :=
          (((ha t).add (ha s)).const_mul _).const_add _
        rw [add_zero, mul_zero, add_zero] at h1
        exact le_of_tendsto_of_tendsto' hWl h1 (hW1 η hη)
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have := hη (ε / (2 * (‖Z‖ + 1))) (by positivity)
      refine this.trans ?_
      rw [zero_add]
      have e : ‖Z‖ * (2 * (ε / (2 * (‖Z‖ + 1)))) = ε * (‖Z‖ / (‖Z‖ + 1)) := by field_simp
      rw [e]
      have : ‖Z‖ / (‖Z‖ + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      nlinarith
    refine crit (V := ℝ) (I := {u : TT T // u ≤ s}) (Y := fun u => B u.1)
      (fun u => measurable_B _) hWi (fun F G => le_antisymm (key F G) ?_)
      (by rw [canon_iSup]; exact hS)
    have := key F (-G)
    simp only [BoundedContinuousFunction.coe_neg, Pi.neg_apply, neg_mul, integral_neg] at this
    linarith

/-- regularisation in time of a pointwise quadratic variation -/
theorem REG (hT : 0 < T) {P : Measure (Ω T)} [IsProbabilityMeasure P]
    (hBL : ∀ t, MemLp (B t) 2 P) {μL : StieltjesFunction ℝ} (hμL : Continuous μL) (hμ : Continuous μU)
    {A : TT T → Ω T → ℝ} (hAm : ∀ t, Measurable[canonFilt T t] (A t))
    (hinc : ∀ s t, s ≤ t → ∀ᵐ ω ∂P, 0 ≤ A t ω - A s ω ∧ μL t - μL s ≤ A t ω - A s ω ∧
        A t ω - A s ω ≤ μU t - μU s)
    (hz : ∀ᵐ ω ∂P, A (z0 hT.le) ω = 0) (hAL : ∀ t, MemLp (A t) 2 P)
    (hM : ∀ s t, s ≤ t → ∀ S, MeasurableSet[canonFilt T s] S →
        ∫ ω in S, ((B t ω ^ 2 - A t ω) - (B s ω ^ 2 - A s ω)) ∂P = 0) : HypLU μL μU P := by
  classical
  obtain ⟨D0, hD0c, hD0d⟩ := TopologicalSpace.exists_countable_dense (TT T)
  let D : Set (TT T) := insert (z0 hT.le) D0
  have hDc : D.Countable := hD0c.insert _
  have hDd : Dense D := hD0d.mono (Set.subset_insert _ _)
  have hzD : z0 hT.le ∈ D := Set.mem_insert _ _
  haveI : Countable D := hDc.to_subtype
  let K : ℝ := μU T - μU 0
  have hK : 0 ≤ K := sub_nonneg.2 (μU.mono hT.le)
  let V : TT T → D → Ω T → ℝ := fun t r ω => if r.1 ≤ t then max 0 (min K (A r.1 ω)) else 0
  have hVb : ∀ t r ω, 0 ≤ V t r ω ∧ V t r ω ≤ K := by
    intro t r ω; simp only [V]
    split_ifs
    · exact ⟨le_max_left _ _, max_le hK (min_le_left _ _)⟩
    · exact ⟨le_rfl, hK⟩
  have hbd : ∀ t ω, BddAbove (Set.range fun r => V t r ω) := fun t ω =>
    ⟨K, by rintro _ ⟨r, rfl⟩; exact (hVb t r ω).2⟩
  haveI : Nonempty D := ⟨⟨_, hzD⟩⟩
  let A' : TT T → Ω T → ℝ := fun t ω => ⨆ r, V t r ω
  have hA'm : ∀ t, Measurable[canonFilt T t] (A' t) := by
    intro t
    refine @Measurable.iSup _ _ _ _ _ (canonFilt T t) _ _ _ _ _ _ fun r => ?_
    by_cases h : r.1 ≤ t
    · simp only [V, if_pos h]
      exact measurable_const.max (measurable_const.min ((hAm r.1).mono (canon_mono h) le_rfl))
    · simp only [V, if_neg h]; exact measurable_const
  have hmcU : Continuous fun x : TT T => μU x := hμ.comp continuous_subtype_val
  have hmcL : Continuous fun x : TT T => μL x := hμL.comp continuous_subtype_val
  have hgood : ∀ᵐ ω ∂P, A (z0 hT.le) ω = 0 ∧ ∀ r s : D, r.1 ≤ s.1 → 0 ≤ A s.1 ω - A r.1 ω ∧
      μL s.1 - μL r.1 ≤ A s.1 ω - A r.1 ω ∧ A s.1 ω - A r.1 ω ≤ μU s.1 - μU r.1 := by
    refine hz.and (ae_all_iff.2 fun r => ae_all_iff.2 fun s => ?_)
    by_cases h : r.1 ≤ s.1
    · filter_upwards [hinc _ _ h] with ω hω _; exact hω
    · exact Eventually.of_forall fun ω h' => absurd h' h
  -- approximation from the left by points of `D`
  have hleft : ∀ t : TT T, z0 hT.le < t → ∀ U ∈ 𝓝 t, ∃ r ∈ D, r ≤ t ∧ r ∈ U := by
    intro t ht U hU
    obtain ⟨l, hl, hlU⟩ := exists_Ioc_subset_of_mem_nhds hU ⟨_, ht⟩
    have hne : (Set.Ioo l t).Nonempty := by
      refine ⟨⟨((l:ℝ) + t) / 2, ?_, ?_⟩, ?_, ?_⟩
      · have := l.2.1; have := t.2.1; positivity
      · linarith [l.2.2, t.2.2]
      · change (l:ℝ) < _; have : (l:ℝ) < t := hl; simp only; linarith
      · change _ < (t:ℝ); have : (l:ℝ) < t := hl; simp only; linarith
    obtain ⟨r, hr, hrD⟩ := hDd.inter_open_nonempty _ isOpen_Ioo hne
    exact ⟨r, hrD, hr.2.le, hlU ⟨hr.1, hr.2.le⟩⟩
  have hpath : ∀ᵐ ω ∂P, (∀ r : D, 0 ≤ A r.1 ω ∧ A r.1 ω ≤ K) ∧ A' (z0 hT.le) ω = 0 ∧
      ∀ s t : TT T, s ≤ t → 0 ≤ A' t ω - A' s ω ∧ μL t - μL s ≤ A' t ω - A' s ω ∧
        A' t ω - A' s ω ≤ μU t - μU s := by
    filter_upwards [hgood] with ω hω
    obtain ⟨h0, hω⟩ := hω
    have hAK : ∀ r : D, 0 ≤ A r.1 ω ∧ A r.1 ω ≤ K := by
      intro r
      have h1 := hω ⟨_, hzD⟩ r (z0_le hT.le r.1)
      rw [h0, sub_zero] at h1
      refine ⟨h1.1, h1.2.2.trans ?_⟩
      exact sub_le_sub_right (μU.mono r.1.2.2) _
    have hVe : ∀ t (r : D), r.1 ≤ t → V t r ω = A r.1 ω := by
      intro t r h
      simp only [V, if_pos h]
      rw [min_eq_right (hAK r).2, max_eq_right (hAK r).1]
    have hle : ∀ t (r : D), r.1 ≤ t → A r.1 ω ≤ A' t ω := fun t r h => by
      rw [← hVe t r h]; exact le_ciSup (hbd t ω) r
    have hA'0 : ∀ t, 0 ≤ A' t ω := fun t => by
      have := hle t ⟨_, hzD⟩ (z0_le hT.le t); rwa [h0] at this
    have hsup : ∀ t c, 0 ≤ c → (∀ r : D, r.1 ≤ t → A r.1 ω ≤ c) → A' t ω ≤ c := by
      intro t c hc h
      refine ciSup_le fun r => ?_
      by_cases hr : r.1 ≤ t
      · rw [hVe t r hr]; exact h r hr
      · simp only [V, if_neg hr]; exact hc
    refine ⟨hAK, ?_, ?_⟩
    · refine le_antisymm (hsup _ 0 le_rfl fun r hr => ?_) (hA'0 _)
      have : r.1 = z0 hT.le := le_antisymm hr (z0_le hT.le _)
      rw [this, h0]
    · intro s t hst
      have m1 : A' s ω ≤ A' t ω := hsup s _ (hA'0 t) fun r hr => hle t r (hr.trans hst)
      refine ⟨sub_nonneg.2 m1, ?_, ?_⟩
      · rcases hst.eq_or_lt with rfl | hlt
        · simp
        · refine le_of_forall_pos_le_add fun ε hε => ?_
          have hU : {x : TT T | s < x} ∩ {x : TT T | μL t - ε < μL x} ∈ 𝓝 t :=
            Filter.inter_mem (isOpen_Ioi.mem_nhds hlt)
              ((isOpen_lt continuous_const hmcL).mem_nhds (by simp only [Set.mem_setOf_eq]; linarith))
          obtain ⟨r, hrD, hrt, hrs, hrL⟩ := hleft t (lt_of_le_of_lt (z0_le hT.le s) hlt) _ hU
          simp only [Set.mem_setOf_eq] at hrs hrL
          have hAr := hle t ⟨r, hrD⟩ hrt
          have h3 : A' s ω ≤ A r ω - μL r + μL s := by
            refine hsup s _ ?_ fun r' hr' => ?_
            · have h4 := (hω ⟨_, hzD⟩ ⟨r, hrD⟩ (z0_le hT.le r)).2.1
              simp only [h0] at h4
              have h5 : μL (z0 hT.le) ≤ μL s := μL.mono (z0_le hT.le s)
              linarith
            · have h4 := (hω r' ⟨r, hrD⟩ (hr'.trans (le_of_lt hrs))).2.1
              have h5 : μL r'.1 ≤ μL s := μL.mono hr'
              simp only at h4
              linarith
          simp only at hAr
          linarith
      · refine le_of_forall_pos_le_add fun ε hε => ?_
        have h7 : 0 ≤ μU t - μU s := sub_nonneg.2 (μU.mono hst)
        have h8 : A' t ω ≤ A' s ω + (μU t - μU s) + ε := by
          refine hsup t _ (by have := hA'0 s; positivity) fun r hrt => ?_
          by_cases hrs : r.1 ≤ s
          · have := hle s r hrs; linarith
          · obtain ⟨r1, hr1D, hr1s, hr1U⟩ : ∃ r1 ∈ D, r1 ≤ s ∧ μU s - ε < μU r1 := by
              rcases (z0_le hT.le s).eq_or_lt with hs0 | hs0
              · exact ⟨_, hzD, z0_le hT.le s, by rw [hs0]; linarith⟩
              · exact hleft s hs0 {x : TT T | μU s - ε < μU x}
                  ((isOpen_lt continuous_const hmcU).mem_nhds
                    (by simp only [Set.mem_setOf_eq]; linarith))
            have h4 := (hω ⟨r1, hr1D⟩ r (hr1s.trans (le_of_not_ge hrs))).2.2
            have h5 := hle s ⟨r1, hr1D⟩ hr1s
            have h6 : μU r.1 ≤ μU t := μU.mono hrt
            simp only at h4 h5
            linarith
        linarith
  have hAA : ∀ t, ∀ᵐ ω ∂P, A' t ω = A t ω := by
    intro t
    have h1 : ∀ᵐ ω ∂P, ∀ r : D, r.1 ≤ t → 0 ≤ A t ω - A r.1 ω ∧ A t ω - A r.1 ω ≤ μU t - μU r.1 := by
      refine ae_all_iff.2 fun r => ?_
      by_cases h : r.1 ≤ t
      · filter_upwards [hinc _ _ h] with ω hω _; exact ⟨hω.1, hω.2.2⟩
      · exact Eventually.of_forall fun ω h' => absurd h' h
    filter_upwards [h1, hpath, hz] with ω h2 h3 h0
    obtain ⟨hAK, -, -⟩ := h3
    have hVe : ∀ (r : D), r.1 ≤ t → V t r ω = A r.1 ω := by
      intro r h
      simp only [V, if_pos h]
      rw [min_eq_right (hAK r).2, max_eq_right (hAK r).1]
    refine le_antisymm (ciSup_le fun r => ?_) (le_of_forall_pos_le_add fun ε hε => ?_)
    · by_cases hr : r.1 ≤ t
      · rw [hVe r hr]; linarith [(h2 r hr).1]
      · simp only [V, if_neg hr]
        have := (h2 ⟨_, hzD⟩ (z0_le hT.le t)).1
        simp only [h0] at this
        linarith
    · obtain ⟨r, hrD, hrt, hrU⟩ : ∃ r ∈ D, r ≤ t ∧ μU t - ε < μU r := by
        rcases (z0_le hT.le t).eq_or_lt with hs0 | hs0
        · exact ⟨_, hzD, z0_le hT.le t, by rw [hs0]; linarith⟩
        · exact hleft t hs0 {x : TT T | μU t - ε < μU x}
            ((isOpen_lt continuous_const hmcU).mem_nhds
              (by simp only [Set.mem_setOf_eq]; linarith))
      have h4 := (h2 ⟨r, hrD⟩ hrt).2
      have h5 : A r ω ≤ A' t ω := by
        rw [← hVe ⟨r, hrD⟩ hrt]; exact le_ciSup (hbd t ω) ⟨r, hrD⟩
      simp only at h4
      linarith
  have hWi : ∀ t, Integrable (fun ω => B t ω ^ 2 - A' t ω) P := fun t =>
    ((hBL t).integrable_sq.sub ((hAL t).integrable (by norm_num))).congr
      ((hAA t).mono fun ω h => by simp only [Pi.sub_apply]; rw [h])
  refine ⟨A', ⟨fun t => (hA'm t).stronglyMeasurable, ?_, mart_of_set (fun t => ?_) hWi
    fun s t hst S hS => ?_⟩, ?_⟩
  · filter_upwards [hpath] with ω hω
    obtain ⟨-, h0, hi⟩ := hω
    refine ⟨?_, fun s t hst => sub_nonneg.1 (hi s t hst).1, fun h => h0⟩
    rw [continuous_iff_continuousAt]
    intro t0
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have h1 : Tendsto (fun t : TT T => |μU t - μU t0|) (𝓝 t0) (𝓝 0) := by
      have := ((hmcU.tendsto t0).sub_const (μU t0)).abs
      simpa using this
    refine squeeze_zero (fun t => dist_nonneg) (fun t => ?_) h1
    rw [Real.dist_eq]
    rcases le_total t0 t with h | h
    · have := hi t0 t h
      rw [abs_of_nonneg this.1, abs_of_nonneg (this.1.trans this.2.2)]
      exact this.2.2
    · have := hi t t0 h
      rw [abs_sub_comm, abs_sub_comm (μU t), abs_of_nonneg this.1,
        abs_of_nonneg (this.1.trans this.2.2)]
      exact this.2.2
  · exact ((meas_B le_rfl).pow_const 2).sub (hA'm t)
  · rw [← hM s t hst S hS]
    refine setIntegral_congr_ae ((canonFilt T).le s S hS) ?_
    filter_upwards [hAA t, hAA s] with ω h1 h2 _
    rw [h1, h2]
  · filter_upwards [hpath] with ω hω s t hst
    exact ⟨(hω.2.2 s t hst).2.1, (hω.2.2 s t hst).2.2⟩

/-- the law of the continuous modification has quadratic variation between the bounds -/
theorem P53 (hT : 0 < T) {μL : StieltjesFunction ℝ} (hμL : Continuous μL) (hμ : Continuous μU)
    (h0 : μU 0 = 0) (hPs : ∀ P ∈ Ps, IsMartingaleMeasure P ∧ HypLU μL μU P)
    (hQ : Q ∈ Qset Ps μU) {X : TT T → Ωt T → ℝ} (hX : IsContModif Q X) :
    IsMartingaleMeasure (lawOf Q hX) ∧ HypLU μL μU (lawOf Q hX) := by
  have hPs' : ∀ P ∈ Ps, IsMartingaleMeasure P ∧ HypU μU P := fun P hP => by
    obtain ⟨h1, A, h2, h3⟩ := hPs P hP
    exact ⟨h1, A, h2, h3.mono fun ω h s t hst => (h s t hst).2⟩
  have hG : ∀ P ∈ Ps, Good μU P := fun P hP => good_of h0 hT.le (hPs' P hP)
  have hQV := fun P (hP : P ∈ Ps) => exists_QV h0 hT.le (hPs' P hP)
  have hQV' : ∀ P ∈ Ps, ∃ A, QV μU P A := fun P hP => (hQV P hP).imp fun _ h => h.2
  have hL : ∀ P ∈ Ps, ∃ A, QV μU P A ∧ ∀ s t : TT T, s ≤ t →
      ∀ᵐ ω ∂P, μL t - μL s ≤ A t ω - A s ω := by
    intro P hP
    obtain ⟨A, h1, h2⟩ := hQV P hP
    obtain ⟨_, A', h3, h4⟩ := hPs P hP
    refine ⟨A, h2, fun s t hst => ?_⟩
    filter_upwards [QV_unique hT.le (hG P hP) h1 h3 s, QV_unique hT.le (hG P hP) h1 h3 t, h4]
      with ω a1 a2 a3
    rw [← a1, ← a2]; exact (a3 s t hst).1
  obtain ⟨m1, m2⟩ := law_mart hT hμ hG hQV' hQ hX
  haveI := m1.1
  obtain ⟨A, a1, a2, a3, a4, a5⟩ := LAWQ hT hμ hG hQV' hL hQ hX
  exact ⟨m1, REG hT m2 hμL hμ a1 a2 a3 a4 a5⟩

/-- the main theorem, for all bounded continuous claims -/
theorem MAIN (hT : 0 < T) {μL : StieltjesFunction ℝ} (hμL : Continuous μL) (hμ : Continuous μU)
    (h0 : μU 0 = 0) (hPs : ∀ P ∈ Ps, IsMartingaleMeasure P ∧ HypLU μL μU P)
    (hHol : IsHolder T μU) :
    ∃ P'' : Set (Measure (Ω T)), (∀ P ∈ P'', IsMartingaleMeasure P ∧ HypLU μL μU P) ∧
      ∀ f : Ω T →ᵇ ℝ, Lam Ps μU f = supE P'' f := by
  have hPs' : ∀ P ∈ Ps, IsMartingaleMeasure P ∧ HypU μU P := fun P hP => by
    obtain ⟨h1, A, h2, h3⟩ := hPs P hP
    exact ⟨h1, A, h2, h3.mono fun ω h s t hst => (h s t hst).2⟩
  have hG : ∀ P ∈ Ps, Good μU P := fun P hP => good_of h0 hT.le (hPs' P hP)
  have hQV' : ∀ P ∈ Ps, ∃ A, QV μU P A := fun P hP =>
    (exists_QV h0 hT.le (hPs' P hP)).imp fun _ h => h.2
  refine ⟨{P | ∃ Q ∈ Qset Ps μU, ∃ (X : TT T → Ωt T → ℝ) (hX : IsContModif Q X), P = lawOf Q hX},
    ?_, fun f => ?_⟩
  · rintro _ ⟨Q, hQ, X, hX, rfl⟩
    exact P53 hT hμL hμ h0 hPs hQ hX
  · refine le_antisymm ?_ (iSup₂_le ?_)
    · rcases Ps.eq_empty_or_nonempty with rfl | hne
      · rw [Lam_empty hT]; exact bot_le
      · obtain ⟨Q, hQ, hf⟩ := exists_Q hT hG hne f
        obtain ⟨X, hX⟩ := P52 hT hμ hG hQV' hHol hQ
        rw [hf, ALL hT hμ hG hQV' hHol f Q hQ X hX]
        exact le_iSup₂ (f := fun P (_ : P ∈ {P | ∃ Q ∈ Qset Ps μU, ∃ (X : TT T → Ωt T → ℝ)
          (hX : IsContModif Q X), P = lawOf Q hX}) => ((∫ ω, f ω ∂P : ℝ) : EReal))
          (lawOf Q hX) ⟨Q, hQ, X, hX, rfl⟩
    · rintro _ ⟨Q, hQ, X, hX, rfl⟩
      rw [← ALL hT hμ hG hQV' hHol f Q hQ X hX]
      exact hQ.2 f

end law

end UncertainPricing.Superrep

open UncertainPricing.Superrep
open MeasureTheory Filter Topology BoundedContinuousFunction

theorem solution (T : ℝ) (hT : 0 < T) (μL μU : StieltjesFunction ℝ) (hμL : IsDistFn T μL)
    (hμU : IsDistFn T μU) (Ps : Set (Measure (Ω T)))
    (hPs : ∀ P ∈ Ps, IsMartingaleMeasure P ∧ HypLU μL μU P)
    (hHol : IsHolder T μU) :
    ∃ P'' : Set (Measure (Ω T)), (∀ P ∈ P'', IsMartingaleMeasure P ∧ HypLU μL μU P) ∧
      ∀ f : Ω T →ᵇ ℝ, InClaimFamilies f → Lam Ps μU f = supE P'' f := by
  obtain ⟨P'', h1, h2⟩ := MAIN hT hμL.1 hμU.1 hμU.2.1 hPs hHol
  exact ⟨P'', h1, fun f _ => h2 f⟩
