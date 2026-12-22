import Mathlib
import Definitions.Def_UncertainPricing_Superrep_Setting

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

open UncertainPricing.Superrep
open MeasureTheory Filter Topology BoundedContinuousFunction

theorem solution (T : ℝ) (hT : 0 < T) (μU : StieltjesFunction ℝ) (hμU : IsDistFn T μU)
    (Ps : Set (Measure (Ω T))) (hPs : ∀ P ∈ Ps, IsMartingaleMeasure P ∧ HypU μU P)
    (hPne : Ps.Nonempty) (hHol : IsHolder T μU) (t : Set.Icc (0 : ℝ) T)
    (q : Ω T → ℝ) (hq : InL Ps q) (hqA : ∀ P ∈ Ps, ∀ A, IsQuadVar P A → q =ᵐ[P] A t) :
    Tendsto (fun n : ℕ => Lam Ps μU (fun ω =>
      ((∑ i ∈ Finset.range n,
        (evalR ω ((i + 1 : ℕ) * (t : ℝ) / n) - evalR ω ((i : ℕ) * (t : ℝ) / n)) ^ 2) - q ω) ^ 2))
      atTop (𝓝 0) := by
  have hz0 := Set.left_mem_Icc.2 hT.le
  let z : Set.Icc (0:ℝ) T := ⟨0, hz0⟩
  have h : z ≤ t := t.2.1
  have hG : ∀ P ∈ Ps, Good μU P := fun P hP => good_of hμU.2.1 hT.le (hPs P hP)
  have hQ := fun P (hP : P ∈ Ps) => exists_QV hμU.2.1 hT.le (hPs P hP)
  have hev : ∀ (n i : ℕ), 0 < n → i ≤ n → ∀ ω : Ω T,
      evalR ω ((i : ℕ) * (t : ℝ) / n) = B (gr h n i) ω := by
    intro n i hn hi ω
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hi' : (i:ℝ) ≤ n := by exact_mod_cast hi
    have e1 : (gr h n i : ℝ) = (i : ℕ) * (t : ℝ) / n := by
      rw [gr_coe, min_eq_left (by rw [div_le_one hn']; exact hi')]
      simp only [z]; ring
    unfold evalR B
    rw [dif_pos (by rw [← e1]; exact (gr h n i).2)]
    congr 1; exact Subtype.ext e1.symm
  have hbd : ∀ n : ℕ, 0 < n → Lam Ps μU (fun ω =>
      ((∑ i ∈ Finset.range n,
        (evalR ω ((i + 1 : ℕ) * (t : ℝ) / n) - evalR ω ((i : ℕ) * (t : ℝ) / n)) ^ 2) - q ω) ^ 2) ≤
      ((10 * ∑ i ∈ Finset.range n, (μU (gr h n (i+1)) - μU (gr h n i)) ^ 2 : ℝ) : EReal) := by
    intro n hn
    refine le_trans (le_of_eq ?_) (GRID hT hμU.1 hG (fun P hP => (hQ P hP).imp fun _ h => h.2)
      rfl h hq (fun P hP => ?_) hn)
    · congr 1; funext ω
      congr 2
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.1 hi
      rw [hev n (i+1) hn this ω, hev n i hn this.le ω]
    · obtain ⟨A, h1, h2⟩ := hQ P hP
      exact ⟨A, h2, hqA P hP A h1⟩
  have hlim : Tendsto (fun n : ℕ =>
      10 * ∑ i ∈ Finset.range n, (μU (gr h n (i+1)) - μU (gr h n i)) ^ 2) atTop (𝓝 0) := by
    have hmc : Continuous (fun x : Set.Icc (0:ℝ) T => μU x) := hμU.1.comp continuous_subtype_val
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
  have hlim2 : Tendsto (fun n : ℕ =>
      ((10 * ∑ i ∈ Finset.range n, (μU (gr h n (i+1)) - μU (gr h n i)) ^ 2 : ℝ) : EReal))
      atTop (𝓝 0) := by
    have := (continuous_coe_real_ereal.tendsto 0).comp hlim
    rw [EReal.coe_zero] at this
    exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim2
    (Eventually.of_forall fun n => ?_) ((eventually_gt_atTop 0).mono hbd)
  have := le_Lam_of_le hG hPne (c := 0) (f := fun ω =>
      ((∑ i ∈ Finset.range n,
        (evalR ω ((i + 1 : ℕ) * (t : ℝ) / n) - evalR ω ((i : ℕ) * (t : ℝ) / n)) ^ 2) - q ω) ^ 2)
      (QS.of_forall fun ω => sq_nonneg _)
  simpa using this
