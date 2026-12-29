import Mathlib
import Definitions.Def_Peng1990_SMP_Stochastic
import Definitions.Def_MultiperiodRisk_Bellman_EssInf
import Definitions.Def_ReflectedBSDE_StoppingControl_Setting
import Definitions.Def_ReflectedBSDE_StoppingControl_Control

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace ReflectedBSDE.StoppingControl.CmpCex

universe u

noncomputable def P0 : Measure PUnit.{u+1} := Measure.dirac PUnit.unit

instance : IsProbabilityMeasure (P0.{u}) := by unfold P0; infer_instance

def B0 : ℝ≥0 → PUnit.{u+1} → Fin 0 → ℝ := fun _ _ => 0

lemma hB0 : Peng1990.SMP.IsStdBrownian P0.{u} B0.{u} :=
  ⟨fun _ => measurable_const, fun j => j.elim0, iIndepFun.of_subsingleton⟩

lemma prog_det (𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace PUnit.{u+1}))
    (g : ℝ≥0 → ℝ) (hg : Measurable g) :
    IsStronglyProgressive 𝓕 (fun t (_ : PUnit.{u+1}) => g t) := fun i => by
  have h1 : Measurable[Subtype.instMeasurableSpace.prod (𝓕 i)]
      (fun p : Set.Iic i × PUnit.{u+1} => (p.1 : ℝ≥0)) :=
    measurable_subtype_coe.comp (@measurable_fst _ _ _ (𝓕 i))
  exact (hg.comp h1).stronglyMeasurable

lemma ae_P0 {p : PUnit.{u+1} → Prop} (h : ∀ᵐ ω ∂P0.{u}, p ω) : p PUnit.unit := by
  obtain ⟨ω, hω⟩ := h.exists
  exact hω

lemma stj_zero (F : ℝ → ℝ) (hF : Monotone F) (hc : ∀ x, F x = 0) :
    hF.stieltjesFunction.measure = 0 := by
  have h0 : ∀ x, hF.stieltjesFunction x = 0 := by
    intro x
    rw [Monotone.stieltjesFunction_eq]
    have hF0 : F = fun _ => (0 : ℝ) := funext hc
    subst hF0
    exact rightLim_eq_of_tendsto tendsto_const_nhds
  have hfun : (⇑hF.stieltjesFunction) = fun _ => (0 : ℝ) := funext h0
  have hb : Tendsto (⇑hF.stieltjesFunction) atBot (𝓝 0) := by
    rw [hfun]; exact tendsto_const_nhds
  have ht : Tendsto (⇑hF.stieltjesFunction) atTop (𝓝 0) := by
    rw [hfun]; exact tendsto_const_nhds
  rw [← Measure.measure_univ_eq_zero, StieltjesFunction.measure_univ _ hb ht]
  simp

lemma skor (F : ℝ → ℝ) (hF : Monotone F) (hc : ∀ x, F x = 0) (g : ℝ → ℝ≥0∞) (s : Set ℝ) :
    ∫⁻ x in s, g x ∂hF.stieltjesFunction.measure = 0 := by
  rw [stj_zero F hF hc]
  simp

def f0 : ℝ≥0 → PUnit.{u+1} → ℝ → (Fin 0 → ℝ) → ℝ := fun _ _ _ _ => 0

noncomputable def f1 : ℝ≥0 → PUnit.{u+1} → ℝ → (Fin 0 → ℝ) → ℝ :=
  fun t _ y _ => if y = (t : ℝ) - 1 then -1 else 0

def S0 : ℝ≥0 → PUnit.{u+1} → ℝ := fun _ _ => -2

def Y0 : ℝ≥0 → PUnit.{u+1} → ℝ := fun _ _ => 0

def Y1 : ℝ≥0 → PUnit.{u+1} → ℝ := fun t _ => (t : ℝ) - 1

def Z0 : ℝ≥0 → PUnit.{u+1} → Fin 0 → ℝ := fun _ _ => 0

def K0 : ℝ≥0 → PUnit.{u+1} → ℝ := fun _ _ => 0

def xi0 : PUnit.{u+1} → ℝ := fun _ => 0

lemma S0_sq : ∫⁻ ω, (⨆ t ∈ Set.Iic (1 : ℝ≥0), ENNReal.ofReal (max (S0.{u} t ω) 0) ^ 2) ∂P0.{u}
    < ⊤ := by
  have : ∀ t ω, max (S0.{u} t ω) 0 = 0 := fun t ω => by simp only [S0]; norm_num
  simp [this]

lemma data0 : StandingData (augFiltration hB0.{u}) P0 1 xi0 f0 S0 where
  terminal := ⟨stronglyMeasurable_const, memLp_const 0⟩
  coeff_mem := fun y z => ⟨isStronglyProgressive_const _ (0 : ℝ), by simp [f0]⟩
  obstacle_cont := fun _ => continuousOn_const
  obstacle_prog := isStronglyProgressive_const _ (-2 : ℝ)
  obstacle_sq := S0_sq
  obstacle_le_terminal := ae_of_all _ fun _ => by norm_num [S0, xi0]

lemma f1_meas (y : ℝ) : Measurable fun t : ℝ≥0 => if y = (t : ℝ) - 1 then (-1 : ℝ) else 0 :=
  Measurable.ite (isClosed_eq continuous_const (NNReal.continuous_coe.sub continuous_const)).measurableSet
    measurable_const measurable_const

lemma f1_bound (t : ℝ≥0) (ω : PUnit.{u+1}) (y : ℝ) (z : Fin 0 → ℝ) : ‖f1 t ω y z‖ₑ ^ 2 ≤ 1 := by
  simp only [f1]
  split_ifs <;> simp

lemma data1 : StandingData (augFiltration hB0.{u}) P0 1 xi0 f1 S0 where
  terminal := ⟨stronglyMeasurable_const, memLp_const 0⟩
  coeff_mem := fun y z => by
    refine ⟨prog_det _ _ (f1_meas y), ?_⟩
    unfold P0
    rw [lintegral_dirac]
    calc ∫⁻ s in Set.Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ), ‖f1 s.toNNReal PUnit.unit y z‖ₑ ^ 2
        ≤ ∫⁻ s in Set.Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ), 1 := lintegral_mono fun s => f1_bound _ _ _ _
      _ < ⊤ := by simp
  obstacle_cont := fun _ => continuousOn_const
  obstacle_prog := isStronglyProgressive_const _ (-2 : ℝ)
  obstacle_sq := S0_sq
  obstacle_le_terminal := ae_of_all _ fun _ => by norm_num [S0, xi0]

lemma lip0 : IsLipschitzCoeff P0.{u} 1 f0 1 :=
  ⟨one_pos, ae_of_all _ fun _ _ _ y y' z z' => by
    simp only [f0, sub_self, abs_zero, one_mul]
    unfold eucNorm; positivity⟩

lemma hf01 : ∀ (y : ℝ) (z : Fin 0 → ℝ), ∀ᵐ ω ∂P0.{u},
    ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ))),
      f0 s.toNNReal ω y z ≤ f1 s.toNNReal ω y z := by
  intro y z
  refine ae_of_all _ fun ω => ?_
  have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ y + 1 := by
    rw [ae_iff]
    simp
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne] with s hs hs'
  have hs0 : (s.toNNReal : ℝ) = s := Real.coe_toNNReal _ hs.1
  simp only [f0, f1, hs0]
  rw [if_neg]
  intro h
  apply hs'
  linarith

lemma sol0 : IsRBSDESolution (augFiltration hB0.{u}) P0 1 B0 xi0 f0 S0 Y0 Z0 K0 where
  progY := isStronglyProgressive_const _ (0 : ℝ)
  progZ := isStronglyProgressive_const _ (0 : Fin 0 → ℝ)
  progK := isStronglyProgressive_const _ (0 : ℝ)
  Z_mem := ⟨isStronglyProgressive_const _ (0 : Fin 0 → ℝ), by simp [Z0]⟩
  Y_mem := ⟨isStronglyProgressive_const _ (0 : ℝ), by simp [Y0]⟩
  K_mem := memLp_const 0
  Y_cont := fun _ => continuousOn_const
  eqn := ⟨fun j => j.elim0, fun j => j.elim0, fun t _ => ae_of_all _ fun ω =>
    ⟨by simp [f0], by simp [Y0, xi0, f0, K0]⟩⟩
  above := ae_of_all _ fun _ _ _ => by norm_num [S0, Y0]
  K_mono := fun _ _ _ _ => le_rfl
  K_cont := fun _ => continuous_const
  K_zero := fun _ => rfl
  skorokhod := ae_of_all _ fun ω => skor (pathExt K0 1 ω) _ (fun _ => rfl) _ _

lemma Y1_meas : Measurable fun t : ℝ≥0 => (t : ℝ) - 1 :=
  (NNReal.continuous_coe.sub continuous_const).measurable

lemma Y1_key (ω : PUnit.{u+1}) :
    (fun s : ℝ => f1 s.toNNReal ω (Y1 s.toNNReal ω) (Z0 s.toNNReal ω)) = fun _ => (-1 : ℝ) := by
  funext s
  simp [f1, Y1]

lemma sol1 : IsRBSDESolution (augFiltration hB0.{u}) P0 1 B0 xi0 f1 S0 Y1 Z0 K0 where
  progY := prog_det _ _ Y1_meas
  progZ := isStronglyProgressive_const _ (0 : Fin 0 → ℝ)
  progK := isStronglyProgressive_const _ (0 : ℝ)
  Z_mem := ⟨isStronglyProgressive_const _ (0 : Fin 0 → ℝ), by simp [Z0]⟩
  Y_mem := by
    refine ⟨prog_det _ _ Y1_meas, ?_⟩
    unfold P0
    rw [lintegral_dirac]
    refine lt_of_le_of_lt (iSup₂_le fun t ht => ?_) ENNReal.one_lt_top
    have h1 : (t : ℝ) ≤ 1 := by exact_mod_cast (Set.mem_Iic.mp ht)
    have h0 : (0 : ℝ) ≤ t := t.2
    have hab : |(t : ℝ) - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    simp only [Y1]
    rw [Real.enorm_eq_ofReal_abs]
    calc ENNReal.ofReal |(t : ℝ) - 1| ^ 2 ≤ (ENNReal.ofReal 1) ^ 2 := by gcongr
      _ = 1 := by simp
  K_mem := memLp_const 0
  Y_cont := fun _ => (NNReal.continuous_coe.sub continuous_const).continuousOn
  eqn := ⟨fun j => j.elim0, fun j => j.elim0, fun t ht => ae_of_all _ fun ω => by
    rw [Y1_key ω]
    refine ⟨continuous_const.integrableOn_Icc, ?_⟩
    have ht' : (t : ℝ) ≤ 1 := by exact_mod_cast ht
    rw [setIntegral_const, measureReal_def, Real.volume_Icc, NNReal.coe_one,
      ENNReal.toReal_ofReal (by linarith)]
    simp [Y1, xi0, K0]⟩
  above := ae_of_all _ fun _ t _ => by
    simp only [S0, Y1]
    linarith [t.2]
  K_mono := fun _ _ _ _ => le_rfl
  K_cont := fun _ => continuous_const
  K_zero := fun _ => rfl
  skorokhod := ae_of_all _ fun ω => skor (pathExt K0 1 ω) _ (fun _ => rfl) _ _

theorem not_comparison : ¬ (∀ {Ω : Type u} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} (hB : Peng1990.SMP.IsStdBrownian P B)
    (T : ℝ≥0) (ξ ξ' : Ω → ℝ) (f f' : ℝ≥0 → Ω → ℝ → (Fin d → ℝ) → ℝ) (S S' : ℝ≥0 → Ω → ℝ)
    (hdata : StandingData (augFiltration hB) P T ξ f S)
    (hdata' : StandingData (augFiltration hB) P T ξ' f' S')
    (hLip : (∃ K : ℝ, IsLipschitzCoeff P T f K) ∨ (∃ K : ℝ, IsLipschitzCoeff P T f' K))
    (hξ : ∀ᵐ ω ∂P, ξ ω ≤ ξ' ω)
    (hf : ∀ (y : ℝ) (z : Fin d → ℝ), ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      f s.toNNReal ω y z ≤ f' s.toNNReal ω y z)
    (hS : ∀ᵐ ω ∂P, ∀ t ≤ T, S t ω ≤ S' t ω)
    (Y : ℝ≥0 → Ω → ℝ) (Z : ℝ≥0 → Ω → Fin d → ℝ) (K : ℝ≥0 → Ω → ℝ)
    (hsol : IsRBSDESolution (augFiltration hB) P T B ξ f S Y Z K)
    (Y' : ℝ≥0 → Ω → ℝ) (Z' : ℝ≥0 → Ω → Fin d → ℝ) (K' : ℝ≥0 → Ω → ℝ)
    (hsol' : IsRBSDESolution (augFiltration hB) P T B ξ' f' S' Y' Z' K'),
    ∀ᵐ ω ∂P, ∀ t ≤ T, Y t ω ≤ Y' t ω) := by
  intro h
  have H := ae_P0 (h hB0.{u} 1 xi0 xi0 f0 f1 S0 S0 data0 data1 (Or.inl ⟨1, lip0⟩)
    (ae_of_all _ fun _ => le_rfl) hf01 (ae_of_all _ fun _ _ _ => le_rfl)
    Y0 Z0 K0 sol0 Y1 Z0 K0 sol1) 0 zero_le_one
  norm_num [Y0, Y1] at H

end ReflectedBSDE.StoppingControl.CmpCex

open ReflectedBSDE.StoppingControl

theorem solution : ¬ (∀ {Ω : Type} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} (hB : Peng1990.SMP.IsStdBrownian P B)
    (T : ℝ≥0) (ξ ξ' : Ω → ℝ) (f f' : ℝ≥0 → Ω → ℝ → (Fin d → ℝ) → ℝ) (S S' : ℝ≥0 → Ω → ℝ)
    (hdata : StandingData (augFiltration hB) P T ξ f S)
    (hdata' : StandingData (augFiltration hB) P T ξ' f' S')
    (hLip : (∃ K : ℝ, IsLipschitzCoeff P T f K) ∨ (∃ K : ℝ, IsLipschitzCoeff P T f' K))
    (hξ : ∀ᵐ ω ∂P, ξ ω ≤ ξ' ω)
    (hf : ∀ (y : ℝ) (z : Fin d → ℝ), ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      f s.toNNReal ω y z ≤ f' s.toNNReal ω y z)
    (hS : ∀ᵐ ω ∂P, ∀ t ≤ T, S t ω ≤ S' t ω)
    (Y : ℝ≥0 → Ω → ℝ) (Z : ℝ≥0 → Ω → Fin d → ℝ) (K : ℝ≥0 → Ω → ℝ)
    (hsol : IsRBSDESolution (augFiltration hB) P T B ξ f S Y Z K)
    (Y' : ℝ≥0 → Ω → ℝ) (Z' : ℝ≥0 → Ω → Fin d → ℝ) (K' : ℝ≥0 → Ω → ℝ)
    (hsol' : IsRBSDESolution (augFiltration hB) P T B ξ' f' S' Y' Z' K'),
    ∀ᵐ ω ∂P, ∀ t ≤ T, Y t ω ≤ Y' t ω) :=
  CmpCex.not_comparison.{0}
