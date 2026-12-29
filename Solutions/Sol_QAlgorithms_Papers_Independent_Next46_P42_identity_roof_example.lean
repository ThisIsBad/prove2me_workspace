import Definitions.Def_QAlgorithms_Papers_Independent_Next46_P42

noncomputable section

section SecA
open Filter MeasureTheory Topology
open scoped ENNReal NNReal
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33
open QAlgorithms.Papers.Independent.Frontier18.P07
  (GeneralizedEnsemble HasAverage HasFiniteSupport pureStates extendedEntropyNats
    extendedRelativeEntropyNats relativeIntegral finiteEnsembleCapacity stateChi)

namespace Ha11A

variable {I : Type}

lemma coeff_norm_le {X : Matrix I I ℂ} (e : NuclearExpansion X) (a b : I) :
    ‖X a b‖ ≤ ∑' n, ‖e.left n‖ * ‖e.right n‖ := by
  have hle : ∀ n, ‖e.left n a * star (e.right n b)‖ ≤ ‖e.left n‖ * ‖e.right n‖ := by
    intro n
    rw [norm_mul, norm_star]
    exact mul_le_mul (lp.norm_apply_le_norm (by norm_num) _ _)
      (lp.norm_apply_le_norm (by norm_num) _ _) (norm_nonneg _) (norm_nonneg _)
  have hs : Summable (fun n => ‖e.left n a * star (e.right n b)‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hle e.summable
  rw [e.coefficients a b]
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hle e.summable)

lemma coeff_le_traceSize (X : Matrix I I ℂ) (a b : I) :
    ENNReal.ofReal ‖X a b‖ ≤ traceSize X :=
  le_iInf fun e => ENNReal.ofReal_le_ofReal (coeff_norm_le e a b)

lemma hsum_elim {g h : ℕ → ℂ} {a b : ℂ} (hg : HasSum g a) (hh : HasSum h b) :
    HasSum (Sum.elim g h) (a + b) := HasSum.sum (f := Sum.elim g h) hg hh

lemma hsum_elimR {g h : ℕ → ℝ} {a b : ℝ} (hg : HasSum g a) (hh : HasSum h b) :
    HasSum (Sum.elim g h) (a + b) := HasSum.sum (f := Sum.elim g h) hg hh

def zeroExp (I : Type) : NuclearExpansion (0 : Matrix I I ℂ) where
  left := fun _ => 0
  right := fun _ => 0
  summable := by simp
  coefficients := by intro i j; simp

lemma traceSize_zero : traceSize (0 : Matrix I I ℂ) = 0 :=
  le_antisymm ((iInf_le _ (zeroExp I)).trans (by simp [zeroExp])) bot_le

def addExp {X Y : Matrix I I ℂ} (eX : NuclearExpansion X) (eY : NuclearExpansion Y) :
    NuclearExpansion (X + Y) where
  left := fun k => Sum.elim eX.left eY.left (Equiv.natSumNatEquivNat.symm k)
  right := fun k => Sum.elim eX.right eY.right (Equiv.natSumNatEquivNat.symm k)
  summable := by
    have h : Summable (Sum.elim (fun n => ‖eX.left n‖ * ‖eX.right n‖)
        (fun n => ‖eY.left n‖ * ‖eY.right n‖)) :=
      (hsum_elimR eX.summable.hasSum eY.summable.hasSum).summable
    have h2 := (Equiv.natSumNatEquivNat.symm.summable_iff).2 h
    refine h2.congr fun k => ?_
    simp only [Function.comp_apply]
    cases Equiv.natSumNatEquivNat.symm k <;> rfl
  coefficients := by
    intro i j
    have hX := (eX.coefficients i j)
    have hY := (eY.coefficients i j)
    have sX : Summable (fun n => eX.left n i * star (eX.right n j)) := by
      refine Summable.of_norm_bounded eX.summable fun n => ?_
      rw [norm_mul, norm_star]
      exact mul_le_mul (lp.norm_apply_le_norm (by norm_num) _ _)
        (lp.norm_apply_le_norm (by norm_num) _ _) (norm_nonneg _) (norm_nonneg _)
    have sY : Summable (fun n => eY.left n i * star (eY.right n j)) := by
      refine Summable.of_norm_bounded eY.summable fun n => ?_
      rw [norm_mul, norm_star]
      exact mul_le_mul (lp.norm_apply_le_norm (by norm_num) _ _)
        (lp.norm_apply_le_norm (by norm_num) _ _) (norm_nonneg _) (norm_nonneg _)
    have h := hsum_elim sX.hasSum sY.hasSum
    have h2 := (Equiv.natSumNatEquivNat.symm.hasSum_iff).2 h
    rw [Matrix.add_apply, hX, hY]
    refine (h2.congr_fun ?_).tsum_eq.symm
    intro k
    simp only [Function.comp_apply]
    cases Equiv.natSumNatEquivNat.symm k <;> rfl

lemma traceSize_add_le (X Y : Matrix I I ℂ) : traceSize (X + Y) ≤ traceSize X + traceSize Y := by
  refine ENNReal.le_iInf_add_iInf fun eX eY => ?_
  refine (iInf_le _ (addExp eX eY)).trans ?_
  rw [← ENNReal.ofReal_add (tsum_nonneg fun _ => by positivity)
    (tsum_nonneg fun _ => by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_eq
  have h := (hsum_elimR eX.summable.hasSum eY.summable.hasSum)
  have h2 := (Equiv.natSumNatEquivNat.symm.hasSum_iff).2 h
  refine (h2.congr_fun ?_).tsum_eq
  intro k
  simp only [Function.comp_apply, addExp]
  cases Equiv.natSumNatEquivNat.symm k <;> rfl


lemma state_ext {σ τ : State I} (h : σ.coefficients = τ.coefficients) : σ = τ := by
  cases σ; cases τ; cases h; rfl

lemma isOpen_ball (ρ : State I) (ε : ℝ) (hε : 0 < ε) :
    IsOpen {σ : State I | traceSize (σ.coefficients - ρ.coefficients) < ENNReal.ofReal ε} :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨ρ, ε, hε, rfl⟩

lemma mem_ball_self (ρ : State I) (ε : ℝ) (hε : 0 < ε) :
    ρ ∈ {σ : State I | traceSize (σ.coefficients - ρ.coefficients) < ENNReal.ofReal ε} := by
  simp [traceSize_zero, hε]

lemma continuous_coeff (a b : I) : Continuous (fun σ : State I => σ.coefficients a b) := by
  rw [continuous_iff_continuousAt]
  intro τ
  rw [Metric.continuousAt_iff']
  intro ε hε
  filter_upwards [(isOpen_ball τ ε hε).mem_nhds (mem_ball_self τ ε hε)] with σ hσ
  have h1 := coeff_le_traceSize (σ.coefficients - τ.coefficients) a b
  have h2 := lt_of_le_of_lt h1 hσ
  rw [dist_eq_norm]
  have h3 := (ENNReal.ofReal_lt_ofReal_iff hε).1 h2
  simpa using h3

instance stateT1 : T1Space (State I) := by
  rw [t1Space_iff_exists_open]
  intro σ τ hne
  have hc : σ.coefficients ≠ τ.coefficients := fun h => hne (state_ext h)
  obtain ⟨a, b, hab⟩ : ∃ a b, σ.coefficients a b ≠ τ.coefficients a b := by
    by_contra hcon
    push_neg at hcon
    exact hc (funext fun a => funext fun b => hcon a b)
  refine ⟨(fun x : State I => x.coefficients a b) ⁻¹' {z | z ≠ τ.coefficients a b},
    (continuous_coeff a b).isOpen_preimage _ isOpen_ne, hab, by simp⟩

example : MeasurableSingletonClass (State I) := inferInstance

end Ha11A
end SecA

section SecB
open Filter MeasureTheory Topology
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33
open QAlgorithms.Papers.Independent.Frontier18.P07
  (GeneralizedEnsemble pureStates extendedEntropyNats)

attribute [local instance] Classical.propDecidable Classical.decEq

namespace Ha11B
open Ha11A

instance instCFCRealHilbert (I : Type) :
    ContinuousFunctionalCalculus ℝ (Hilbert I →L[ℂ] Hilbert I) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

instance instIsoCFCRealHilbert (I : Type) :
    IsometricContinuousFunctionalCalculus ℝ (Hilbert I →L[ℂ] Hilbert I) IsSelfAdjoint :=
  IsSelfAdjoint.instIsometricContinuousFunctionalCalculus

variable {I : Type}

abbrev e1 (a : I) : Hilbert I := lp.single 2 a (1 : ℂ)

lemma coord_eq_inner (x : Hilbert I) (i : I) : x i = ⟪e1 i, x⟫_ℂ := by
  rw [lp.inner_single_left, RCLike.inner_apply]
  simp

lemma inner_e1_right (x : Hilbert I) (i : I) : ⟪x, e1 i⟫_ℂ = conj (x i) := by
  rw [lp.inner_single_right, RCLike.inner_apply]
  simp

def r1 (l r : Hilbert I) : Hilbert I →L[ℂ] Hilbert I := (innerSL ℂ r).smulRight l

lemma r1_apply (l r u : Hilbert I) : r1 l r u = ⟪r, u⟫_ℂ • l := rfl

lemma norm_r1_le (l r : Hilbert I) : ‖r1 l r‖ ≤ ‖l‖ * ‖r‖ := by
  rw [r1, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, mul_comm]

section Op
variable {X : Matrix I I ℂ} (e : NuclearExpansion X)

lemma summable_r1 : Summable (fun n => r1 (e.left n) (e.right n)) :=
  Summable.of_norm_bounded e.summable (fun n => norm_r1_le _ _)

def opOf : Hilbert I →L[ℂ] Hilbert I := ∑' n, r1 (e.left n) (e.right n)

lemma summable_apply (u : Hilbert I) :
    Summable (fun n => ⟪e.right n, u⟫_ℂ • e.left n) := by
  have := (ContinuousLinearMap.apply ℂ (Hilbert I) u).summable (summable_r1 e)
  simpa [r1_apply] using this

lemma opOf_apply (u : Hilbert I) : opOf e u = ∑' n, ⟪e.right n, u⟫_ℂ • e.left n := by
  have := (ContinuousLinearMap.apply ℂ (Hilbert I) u).map_tsum (summable_r1 e)
  simpa [opOf, r1_apply] using this

lemma opOf_coeff (a b : I) : ⟪e1 a, opOf e (e1 b)⟫_ℂ = X a b := by
  rw [opOf_apply, ← innerSL_apply_apply, (innerSL ℂ (e1 a)).map_tsum (summable_apply e (e1 b)),
    e.coefficients a b]
  refine tsum_congr fun n => ?_
  rw [innerSL_apply_apply, inner_smul_right, inner_e1_right, ← coord_eq_inner]
  simp [mul_comm]

end Op


section Pos
variable {X : Matrix I I ℂ} (e : NuclearExpansion X)

lemma single_eq_smul (a : I) (c : ℂ) : lp.single 2 a c = c • e1 a := by
  rw [← lp.single_smul]; simp

lemma inner_partial (u : Hilbert I) (s : Finset I) :
    ⟪∑ a ∈ s, lp.single 2 a (u a), opOf e (∑ b ∈ s, lp.single 2 b (u b))⟫_ℂ =
      ∑ a ∈ s, ∑ b ∈ s, star (u a) * X a b * u b := by
  simp only [map_sum, sum_inner, inner_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [single_eq_smul a, single_eq_smul b, map_smul, inner_smul_left, inner_smul_right, opOf_coeff]
  simp only [RCLike.star_def]
  ring

lemma inner_self_op_mem (hpos : ∀ (s : Finset I) (z : I → ℂ),
      (∑ i ∈ s, ∑ j ∈ s, star (z i) * X i j * z j).im = 0 ∧
      0 ≤ (∑ i ∈ s, ∑ j ∈ s, star (z i) * X i j * z j).re) (u : Hilbert I) :
    (⟪u, opOf e u⟫_ℂ).im = 0 ∧ 0 ≤ (⟪u, opOf e u⟫_ℂ).re := by
  let K : Set ℂ := {z | z.im = 0 ∧ 0 ≤ z.re}
  have hK : IsClosed K :=
    (isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_re)
  have hT : Tendsto (fun s : Finset I => ∑ a ∈ s, lp.single 2 a (u a)) atTop (𝓝 u) :=
    lp.hasSum_single (by norm_num) u
  have hg : Continuous (fun x : Hilbert I => ⟪x, opOf e x⟫_ℂ) :=
    continuous_id.inner (opOf e).continuous
  have h2 := (hg.tendsto u).comp hT
  have hmem : u ∈ {x | ⟪x, opOf e x⟫_ℂ ∈ K} := by
    show ⟪u, opOf e u⟫_ℂ ∈ K
    refine hK.mem_of_tendsto h2 (Eventually.of_forall fun s => ?_)
    show ⟪∑ a ∈ s, lp.single 2 a (u a), opOf e (∑ b ∈ s, lp.single 2 b (u b))⟫_ℂ ∈ K
    rw [inner_partial]
    exact hpos s u
  exact hmem

lemma opOf_nonneg (hpos : ∀ (s : Finset I) (z : I → ℂ),
      (∑ i ∈ s, ∑ j ∈ s, star (z i) * X i j * z j).im = 0 ∧
      0 ≤ (∑ i ∈ s, ∑ j ∈ s, star (z i) * X i j * z j).re) : 0 ≤ opOf e := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro x
  have h := inner_self_op_mem e hpos x
  have hc : ⟪opOf e x, x⟫_ℂ = ⟪x, opOf e x⟫_ℂ := by
    rw [← inner_conj_symm]
    exact Complex.conj_eq_iff_im.2 h.1
  rw [hc]
  refine ⟨?_, h.2⟩
  apply Complex.ext <;> simp [h.1]

end Pos


lemma normsq (x : Hilbert I) : HasSum (fun i => ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
  have := lp.hasSum_norm (p := 2) (by norm_num) x
  simpa using this

section Pure

def pureExp (u : Hilbert I) : NuclearExpansion (rankOne u) where
  left := fun n => if n = 0 then u else 0
  right := fun n => if n = 0 then u else 0
  summable := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    simp at hn; simp [hn]
  coefficients := by
    intro i j
    rw [tsum_eq_single 0 (fun n hn => by simp [hn])]
    simp [rankOne]

lemma rankOne_diag (u : Hilbert I) (i : I) : (rankOne u i i).re = ‖u i‖ ^ 2 := by
  simp only [rankOne, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast

lemma rankOne_isDensity (u : Hilbert I) (hu : ‖u‖ = 1) : IsDensity (rankOne u) := by
  refine ⟨⟨pureExp u⟩, fun s z => ?_, ?_, ?_⟩
  · have hq : (∑ i ∈ s, ∑ j ∈ s, star (z i) * rankOne u i j * z j) =
        (∑ i ∈ s, star (z i) * u i) * conj (∑ i ∈ s, star (z i) * u i) := by
      rw [map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [rankOne, RCLike.star_def, map_mul, Complex.conj_conj]
      ring
    rw [hq, Complex.mul_conj]
    exact ⟨Complex.ofReal_im _, by simpa using Complex.normSq_nonneg _⟩
  · exact (normsq u).summable.congr fun i => (rankOne_diag u i).symm
  · simp_rw [rankOne_diag]
    rw [(normsq u).tsum_eq, hu, one_pow]

def pureOf (u : Hilbert I) (hu : ‖u‖ = 1) : State I := ⟨rankOne u, rankOne_isDensity u hu⟩

lemma pureOf_mem (u : Hilbert I) (hu : ‖u‖ = 1) : pureOf u hu ∈ pureStates I :=
  ⟨⟨pureOf u hu, u, hu, rfl⟩, rfl⟩

end Pure

section Decomp
variable (ρ : State I)

def expOf : NuclearExpansion ρ.coefficients := Classical.choice ρ.density.1
def Tρ : Hilbert I →L[ℂ] Hilbert I := opOf (expOf ρ)
lemma Tρ_nonneg : 0 ≤ Tρ ρ := opOf_nonneg _ ρ.density.2.1
lemma Tρ_coeff (a b : I) : ⟪e1 a, Tρ ρ (e1 b)⟫_ℂ = ρ.coefficients a b := opOf_coeff _ a b

def Sρ : Hilbert I →L[ℂ] Hilbert I := CFC.sqrt (Tρ ρ)
lemma Sρ_sa : IsSelfAdjoint (Sρ ρ) := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)
lemma Sρ_sq (x : Hilbert I) : Sρ ρ (Sρ ρ x) = Tρ ρ x := by
  have h := CFC.sqrt_mul_sqrt_self (Tρ ρ) (Tρ_nonneg ρ)
  rw [← h, Sρ]
  rfl
lemma Sρ_symm (x y : Hilbert I) : ⟪Sρ ρ x, y⟫_ℂ = ⟪x, Sρ ρ y⟫_ℂ := (Sρ_sa ρ).isSymmetric x y

def w (k : I) : Hilbert I := Sρ ρ (e1 k)

lemma w_coord (k a : I) : w ρ k a = conj ((Sρ ρ (e1 a)) k) := by
  rw [w, coord_eq_inner, ← Sρ_symm, ← inner_conj_symm, ← coord_eq_inner]

lemma coeff_eq_tsum (a b : I) :
    HasSum (fun k => w ρ k a * star (w ρ k b)) (ρ.coefficients a b) := by
  have h := lp.hasSum_inner (𝕜 := ℂ) (Sρ ρ (e1 a)) (Sρ ρ (e1 b))
  rw [Sρ_symm, Sρ_sq, Tρ_coeff] at h
  refine h.congr_fun fun k => ?_
  rw [w_coord, w_coord]
  simp [RCLike.inner_apply, mul_comm]

lemma hasSum_wsq (a : I) : HasSum (fun k => ‖w ρ k a‖ ^ 2) ((ρ.coefficients a a).re) := by
  have h := normsq (Sρ ρ (e1 a))
  have h2 : ‖Sρ ρ (e1 a)‖ ^ 2 = (ρ.coefficients a a).re := by
    rw [@norm_sq_eq_re_inner ℂ, Sρ_symm, Sρ_sq, Tρ_coeff]
    rfl
  rw [h2] at h
  refine h.congr_fun fun k => ?_
  rw [w_coord, Complex.norm_conj]

lemma diag_nonneg (a : I) : 0 ≤ (ρ.coefficients a a).re :=
  (hasSum_wsq ρ a).nonneg (fun _ => by positivity)

lemma sum_c : ∑' k, ENNReal.ofReal (‖w ρ k‖ ^ 2) = 1 := by
  have h1 : ∀ k, ENNReal.ofReal (‖w ρ k‖ ^ 2) = ∑' a, ENNReal.ofReal (‖w ρ k a‖ ^ 2) := fun k => by
    rw [← (normsq (w ρ k)).tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) (normsq _).summable]
  simp_rw [h1]
  rw [ENNReal.tsum_comm]
  have h2 : ∀ a, ∑' k, ENNReal.ofReal (‖w ρ k a‖ ^ 2) =
      ENNReal.ofReal (ρ.coefficients a a).re := fun a => by
    rw [← (hasSum_wsq ρ a).tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) (hasSum_wsq ρ a).summable]
  simp_rw [h2]
  rw [← ENNReal.ofReal_tsum_of_nonneg (diag_nonneg ρ) ρ.density.2.2.1, ρ.density.2.2.2,
    ENNReal.ofReal_one]

def ψ (k : I) : State I :=
  if h : w ρ k = 0 then ρ else pureOf ((‖w ρ k‖⁻¹ : ℂ) • w ρ k) (norm_smul_inv_norm h)

lemma c_smul_coeff (k a b : I) :
    (ENNReal.ofReal (‖w ρ k‖ ^ 2)).toReal • (ψ ρ k).coefficients a b =
      w ρ k a * star (w ρ k b) := by
  rw [ENNReal.toReal_ofReal (by positivity)]
  by_cases h : w ρ k = 0
  · simp [ψ, h]
  · have hn : ‖w ρ k‖ ≠ 0 := norm_ne_zero_iff.2 h
    simp only [ψ, h, dite_false, pureOf, rankOne, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      star_mul', RCLike.star_def, Complex.conj_ofReal, Complex.real_smul, map_inv₀]
    have hn' : ((‖w ρ k‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn
    push_cast
    field_simp

def decompMeasure : Measure (State I) :=
  Measure.sum (fun k => ENNReal.ofReal (‖w ρ k‖ ^ 2) • Measure.dirac (ψ ρ k))

instance : IsProbabilityMeasure (decompMeasure ρ) := ⟨by
  rw [decompMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact sum_c ρ⟩

lemma lintegral_decomp (f : State I → ℝ≥0∞) :
    ∫⁻ σ, f σ ∂(decompMeasure ρ) = ∑' k, ENNReal.ofReal (‖w ρ k‖ ^ 2) * f (ψ ρ k) := by
  rw [decompMeasure, lintegral_sum_measure]
  simp [lintegral_smul_measure, lintegral_dirac]

end Decomp

section Bary
variable (ρ : State I)

lemma enorm_term (k a b : I) :
    ENNReal.ofReal (‖w ρ k‖ ^ 2) * ‖(ψ ρ k).coefficients a b‖ₑ = ‖w ρ k a * star (w ρ k b)‖ₑ := by
  rw [← c_smul_coeff ρ k a b, enorm_smul, Real.enorm_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal ENNReal.ofReal_ne_top]

lemma enorm_prod_le (x y : ℂ) :
    ‖x * star y‖ₑ ≤ ENNReal.ofReal (‖x‖ ^ 2) + ENNReal.ofReal (‖y‖ ^ 2) := by
  rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [norm_mul, norm_star]
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), norm_nonneg x, norm_nonneg y]

lemma integrable_coeff (a b : I) :
    Integrable (fun σ : State I => σ.coefficients a b) (decompMeasure ρ) := by
  refine ⟨(continuous_coeff a b).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_decomp]
  simp_rw [enorm_term]
  have hsa : ∀ a, ∑' k, ENNReal.ofReal (‖w ρ k a‖ ^ 2) = ENNReal.ofReal (ρ.coefficients a a).re :=
    fun a => by
      rw [← (hasSum_wsq ρ a).tsum_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) (hasSum_wsq ρ a).summable]
  calc ∑' k, ‖w ρ k a * star (w ρ k b)‖ₑ
      ≤ ∑' k, (ENNReal.ofReal (‖w ρ k a‖ ^ 2) + ENNReal.ofReal (‖w ρ k b‖ ^ 2)) :=
        ENNReal.tsum_le_tsum fun k => enorm_prod_le _ _
    _ = ENNReal.ofReal (ρ.coefficients a a).re + ENNReal.ofReal (ρ.coefficients b b).re := by
        rw [ENNReal.tsum_add, hsa, hsa]
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩

lemma integral_coeff (a b : I) :
    ∫ σ, σ.coefficients a b ∂(decompMeasure ρ) = ρ.coefficients a b := by
  have hi := integrable_coeff ρ a b
  rw [decompMeasure] at hi ⊢
  rw [integral_sum_measure hi]
  simp only [integral_smul_measure, integral_dirac]
  rw [← (coeff_eq_tsum ρ a b).tsum_eq]
  exact tsum_congr (c_smul_coeff ρ · a b)

end Bary

theorem exists_pure_decomp (ρ : State I) : ∃ μ : GeneralizedEnsemble I,
    IsBarycenter (μ : Measure (State I)) State.coefficients ρ.coefficients ∧
    ∀ f : State I → ℝ≥0∞, (∀ σ ∈ pureStates I, f σ = 0) →
      ∫⁻ σ, f σ ∂(μ : Measure (State I)) = 0 := by
  refine ⟨⟨decompMeasure ρ, inferInstance⟩,
    fun a b => ⟨integrable_coeff ρ a b, (integral_coeff ρ a b).symm⟩, fun f hf => ?_⟩
  show ∫⁻ σ, f σ ∂(decompMeasure ρ) = 0
  rw [lintegral_decomp]
  refine ENNReal.tsum_eq_zero.2 fun k => ?_
  by_cases h : w ρ k = 0
  · simp [h]
  · simp only [ψ, h, dite_false]
    rw [hf _ (pureOf_mem _ _), mul_zero]

end Ha11B
end SecB

section SecC
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Ha11C

variable {d : Type} [Fintype d] [DecidableEq d]

def SuppLE (ρ σ : Matrix d d ℂ) : Prop := ∀ v : d → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0

lemma spec_eq {A : Matrix d d ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = (hA.eigenvectorUnitary : Matrix d d ℂ) *
      diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) * star (hA.eigenvectorUnitary : Matrix d d ℂ) := by
  rw [hA.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

lemma spec_self {A : Matrix d d ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix d d ℂ) *
      diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * star (hA.eigenvectorUnitary : Matrix d d ℂ) := by
  have := spec_eq hA id
  rw [cfc_id ℝ A] at this
  simpa using this

lemma trace_diag_W (a c : d → ℝ) (W : Matrix d d ℂ) :
    (diagonal (fun i => (a i : ℂ)) * W * diagonal (fun j => (c j : ℂ)) * star W).trace.re =
      ∑ i, ∑ j, Complex.normSq (W i j) * (a i * c j) := by
  have h1 : diagonal (fun i => (a i : ℂ)) * W * diagonal (fun j => (c j : ℂ)) =
      Matrix.of (fun i j => (a i : ℂ) * W i j * c j) := by
    ext i j; simp [mul_diagonal, diagonal_mul]
  rw [h1]
  simp only [trace, diag, mul_apply, Matrix.star_apply, Matrix.of_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

lemma tr_gen (U V : Matrix d d ℂ) (hU1 : star U * U = 1) (a c : d → ℝ) :
    (U * diagonal (fun i => (a i : ℂ)) * star U *
      (V * diagonal (fun i => (c i : ℂ)) * star V)).trace.re =
      ∑ i, ∑ j, Complex.normSq ((star U * V) i j) * (a i * c j) := by
  rw [← trace_diag_W]
  rw [show U * diagonal (fun i => (a i : ℂ)) * star U *
      (V * diagonal (fun i => (c i : ℂ)) * star V) =
      U * (diagonal (fun i => (a i : ℂ)) * star U *
      V * diagonal (fun i => (c i : ℂ)) * star V) by
        simp only [Matrix.mul_assoc], trace_mul_comm U]
  congr 2
  simp only [star_mul, star_star, Matrix.mul_assoc]

lemma tr_cfc {A B : Matrix d d ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (f : ℝ → ℝ) :
    (A * cfc f B).trace.re = ∑ i, ∑ j,
      Complex.normSq ((star (hA.eigenvectorUnitary : Matrix d d ℂ) *
        (hB.eigenvectorUnitary : Matrix d d ℂ)) i j) * (hA.eigenvalues i * f (hB.eigenvalues j)) := by
  rw [spec_eq hB f]
  conv_lhs => rw [spec_self hA]
  exact tr_gen _ _ (Unitary.coe_star_mul_self _) _ _

lemma contOn_spec (B : Matrix d d ℂ) (g : ℝ → ℝ) : ContinuousOn g (spectrum ℝ B) :=
  (Matrix.finite_real_spectrum (A := B)).continuousOn g

lemma cfc_log_comp (B : Matrix d d ℂ) (hB : B.IsHermitian) (h : ℝ → ℝ) :
    cfc Real.log (cfc h B) = cfc (fun x => Real.log (h x)) B := by
  have h1 : ContinuousOn Real.log (h '' spectrum ℝ B) :=
    ((Matrix.finite_real_spectrum (A := B)).image h).continuousOn _
  exact (cfc_comp' Real.log h B h1 (contOn_spec B h) hB.isSelfAdjoint).symm

lemma cfc_affine (B : Matrix d d ℂ) (hB : B.IsHermitian) (c e : ℝ) :
    cfc (fun x : ℝ => c * x + e) B = (c : ℂ) • B + (e : ℂ) • 1 := by
  have hB' : IsSelfAdjoint B := hB.isSelfAdjoint
  rw [cfc_add_const e (fun x => c * x) B, cfc_const_mul c (fun x => x) B, cfc_id' ℝ B]
  simp [Algebra.algebraMap_eq_smul_one]

lemma supp_iff {A B : Matrix d d ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    SuppLE A B ↔ ∀ i j, hB.eigenvalues j = 0 →
      (hA.eigenvalues i : ℂ) * (star (hA.eigenvectorUnitary : Matrix d d ℂ) *
        (hB.eigenvectorUnitary : Matrix d d ℂ)) i j = 0 := by
  set U : Matrix d d ℂ := (hA.eigenvectorUnitary : Matrix d d ℂ) with hUdef
  set V : Matrix d d ℂ := (hB.eigenvectorUnitary : Matrix d d ℂ) with hVdef
  set a := hA.eigenvalues
  set b := hB.eigenvalues
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self _
  have hV1 : star V * V = 1 := Unitary.coe_star_mul_self _
  have hV2 : V * star V = 1 := Unitary.coe_mul_star_self _
  have eρ : A = U * diagonal (fun i => (a i : ℂ)) * star U := spec_self hA
  have eσ : B = V * diagonal (fun i => (b i : ℂ)) * star V := spec_self hB
  have hρV : A * V = U * (diagonal (fun i => (a i : ℂ)) * (star U * V)) := by
    rw [eρ]; simp only [Matrix.mul_assoc]
  have hσV : B * V = V * diagonal (fun i => (b i : ℂ)) := by
    rw [eσ]; simp only [Matrix.mul_assoc]; rw [hV1, Matrix.mul_one]
  constructor
  · intro hs i j hbj
    have hv : B *ᵥ (V *ᵥ Pi.single j 1) = 0 := by
      rw [Matrix.mulVec_mulVec, hσV]
      funext k
      simp [mulVec, dotProduct, mul_diagonal, Pi.single_apply, hbj]
    have hρv := hs _ hv
    rw [Matrix.mulVec_mulVec, hρV] at hρv
    have h2 := congrArg (fun x => (star U *ᵥ x) i) hρv
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hU1, Matrix.one_mul, mulVec_zero] at h2
    have h3 : (diagonal (fun i => (a i : ℂ)) * (star U * V)) i j = 0 := by
      simpa [mulVec, dotProduct, Pi.single_apply, Matrix.mul_assoc] using h2
    rwa [diagonal_mul] at h3
  · intro h v hv
    set w := star V *ᵥ v with hw
    have hvw : v = V *ᵥ w := by rw [hw, mulVec_mulVec, hV2, one_mulVec]
    have hVB : star V * B = diagonal (fun i => (b i : ℂ)) * star V := by
      rw [eσ]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (star V) V, hV1, Matrix.one_mul]
    have h0 : diagonal (fun i => (b i : ℂ)) *ᵥ w = 0 := by
      rw [hw, mulVec_mulVec, ← hVB, ← mulVec_mulVec, hv, mulVec_zero]
    have hbw : ∀ j, (b j : ℂ) * w j = 0 := by
      intro j
      have := congrFun h0 j
      simpa [mulVec_diagonal] using this
    rw [hvw, mulVec_mulVec, hρV, ← mulVec_mulVec]
    have hz : (diagonal (fun i => (a i : ℂ)) * (star U * V)) *ᵥ w = 0 := by
      funext i
      simp only [mulVec, dotProduct, Pi.zero_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [diagonal_mul]
      by_cases hbj : b j = 0
      · rw [h i j hbj, zero_mul]
      · have : w j = 0 := (mul_eq_zero.1 (hbw j)).resolve_left (by exact_mod_cast hbj)
        rw [this, mul_zero]
    rw [hz, mulVec_zero]

lemma tr_psd_nonneg (P X : Matrix d d ℂ) (hP : P.PosSemidef) (hX : X.PosSemidef) :
    0 ≤ (P * X).trace.re := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.nonneg
  rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  have h := (hX.mul_mul_conjTranspose_same B).trace_nonneg
  rw [← Matrix.mul_assoc]
  rw [Matrix.star_eq_conjTranspose]
  exact (Complex.nonneg_iff.1 h).1

lemma log_tr_mono (ρ0 Y X : Matrix d d ℂ) (hρ0 : ρ0.PosSemidef) (hYX : Y ≤ X) (hY : Y.PosDef) :
    (ρ0 * cfc Real.log Y).trace.re ≤ (ρ0 * cfc Real.log X).trace.re := by
  have h := CFC.log_le_log hYX hY.isStrictlyPositive
  have hpsd : (cfc Real.log X - cfc Real.log Y).PosSemidef := Matrix.le_iff.1 h
  have := tr_psd_nonneg ρ0 _ hρ0 hpsd
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re] at this
  linarith

lemma shift (ρ0 R : Matrix d d ℂ) (h0 : ρ0.PosSemidef) (hR : R.PosSemidef) (hs : SuppLE ρ0 R)
    (δ : ℝ) (hδ : 0 < δ) :
    (ρ0 * cfc Real.log R).trace.re ≤ (ρ0 * cfc Real.log (R + (δ : ℂ) • 1)).trace.re := by
  have e1 : R + (δ : ℂ) • 1 = cfc (fun x : ℝ => 1 * x + δ) R := by
    rw [cfc_affine R hR.1 1 δ]; simp
  have hsupp := (supp_iff h0.1 hR.1).1 hs
  rw [e1, cfc_log_comp R hR.1]
  rw [tr_cfc h0.1 hR.1, tr_cfc h0.1 hR.1]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  set W := star (h0.1.eigenvectorUnitary : Matrix d d ℂ) * (hR.1.eigenvectorUnitary : Matrix d d ℂ)
  by_cases hW : W i j = 0
  · simp [hW]
  by_cases ha : h0.1.eigenvalues i = 0
  · simp [ha]
  have hc : hR.1.eigenvalues j ≠ 0 := by
    intro hc
    have := hsupp i j hc
    rcases mul_eq_zero.1 this with h | h
    · exact ha (by exact_mod_cast h)
    · exact hW h
  have hc' : 0 < hR.1.eigenvalues j := lt_of_le_of_ne (hR.eigenvalues_nonneg j) (Ne.symm hc)
  have ha' : 0 ≤ h0.1.eigenvalues i := h0.eigenvalues_nonneg i
  rw [← mul_assoc, ← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Complex.normSq_nonneg _) ha')
  exact Real.log_le_log hc' (by linarith)

lemma supp_of_le {A B : Matrix d d ℂ} (hB : B.PosSemidef) (hAB : (A - B).PosSemidef) :
    SuppLE B A := by
  intro v hv
  have h1 : star v ⬝ᵥ ((A - B) *ᵥ v) = - (star v ⬝ᵥ (B *ᵥ v)) := by
    rw [Matrix.sub_mulVec, hv, zero_sub, dotProduct_neg]
  have h2 := hAB.dotProduct_mulVec_nonneg v
  have h3 := hB.dotProduct_mulVec_nonneg v
  rw [h1] at h2
  have h4 : star v ⬝ᵥ (B *ᵥ v) = 0 := le_antisymm (neg_nonneg.1 h2) h3
  exact (hB.dotProduct_mulVec_zero_iff v).1 h4

lemma tr_mul_cfc_self {A : Matrix d d ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (A * cfc f A).trace.re = ∑ i, hA.eigenvalues i * f (hA.eigenvalues i) := by
  rw [tr_cfc hA hA, Unitary.coe_star_mul_self]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Matrix.one_apply, Ne.symm hj]
  · simp

lemma lemmaK {A B : Matrix d d ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hAB : (A - B).PosSemidef) :
    (B * cfc Real.log B).trace.re ≤ (B * cfc Real.log A).trace.re := by
  have hs : SuppLE B A := supp_of_le hB hAB
  have hsupp := (supp_iff hB.1 hA.1).1 hs
  have hform : ∀ δ : ℝ, (B * cfc Real.log (A + (δ : ℂ) • 1)).trace.re =
      ∑ i, ∑ j, Complex.normSq ((star (hB.1.eigenvectorUnitary : Matrix d d ℂ) *
        (hA.1.eigenvectorUnitary : Matrix d d ℂ)) i j) *
          (hB.1.eigenvalues i * Real.log (hA.1.eigenvalues j + δ)) := by
    intro δ
    have e1 : A + (δ : ℂ) • 1 = cfc (fun x : ℝ => 1 * x + δ) A := by
      rw [cfc_affine A hA.1 1 δ]; simp
    rw [e1, cfc_log_comp A hA.1, tr_cfc hB.1 hA.1]
    simp only [one_mul]
  have key : ∀ δ : ℝ, 0 < δ → (B * cfc Real.log B).trace.re ≤
      (B * cfc Real.log (A + (δ : ℂ) • 1)).trace.re := by
    intro δ hδ
    have s1 := shift B B hB hB (fun v hv => hv) δ hδ
    have hYX : B + (δ : ℂ) • 1 ≤ A + (δ : ℂ) • 1 := by
      rw [Matrix.le_iff]; simpa using hAB
    have hYpd : (B + (δ : ℂ) • 1).PosDef :=
      Matrix.PosDef.posSemidef_add hB (PosDef.one.smul (by exact_mod_cast hδ))
    have s2 := log_tr_mono B _ _ hB hYX hYpd
    linarith
  have hlim : Tendsto (fun δ : ℝ => (B * cfc Real.log (A + (δ : ℂ) • 1)).trace.re) (𝓝[>] 0)
      (𝓝 ((B * cfc Real.log (A + ((0 : ℝ) : ℂ) • 1)).trace.re)) := by
    simp only [hform]
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    by_cases hα : hA.1.eigenvalues j = 0
    · have h0 := hsupp i j hα
      have hz : Complex.normSq ((star (hB.1.eigenvectorUnitary : Matrix d d ℂ) *
          (hA.1.eigenvectorUnitary : Matrix d d ℂ)) i j) * hB.1.eigenvalues i = 0 := by
        rcases mul_eq_zero.1 h0 with h | h
        · rw [show hB.1.eigenvalues i = 0 by exact_mod_cast h, mul_zero]
        · rw [h]; simp
      have : ∀ δ : ℝ, Complex.normSq ((star (hB.1.eigenvectorUnitary : Matrix d d ℂ) *
          (hA.1.eigenvectorUnitary : Matrix d d ℂ)) i j) *
            (hB.1.eigenvalues i * Real.log (hA.1.eigenvalues j + δ)) = 0 := by
        intro δ; rw [← mul_assoc, hz, zero_mul]
      simp only [this]
      exact tendsto_const_nhds
    · have hpos : 0 < hA.1.eigenvalues j :=
        lt_of_le_of_ne (hA.eigenvalues_nonneg j) (Ne.symm hα)
      have hne : hA.1.eigenvalues j + 0 ≠ 0 := by rw [add_zero]; exact hpos.ne'
      have h1 : Tendsto (fun δ : ℝ => hA.1.eigenvalues j + δ) (𝓝 0)
          (𝓝 (hA.1.eigenvalues j + 0)) := tendsto_const_nhds.add tendsto_id
      have h2 := (Real.continuousAt_log hne).tendsto.comp h1
      exact tendsto_nhdsWithin_of_tendsto_nhds ((h2.const_mul _).const_mul _)
  have hfin := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun δ hδ => key δ hδ)
  simpa using hfin

def Sr (X : Matrix d d ℂ) : ℝ := X.trace.re * Real.log X.trace.re - (X * cfc Real.log X).trace.re

lemma trace_re_eq {A : Matrix d d ℂ} (hA : A.IsHermitian) : A.trace.re = ∑ i, hA.eigenvalues i := by
  rw [hA.trace_eq_sum_eigenvalues]; simp

lemma Sr_nonneg {A : Matrix d d ℂ} (hA : A.PosSemidef) : 0 ≤ Sr A := by
  unfold Sr
  rw [tr_mul_cfc_self hA.1, trace_re_eq hA.1, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun i _ => ?_
  rcases (hA.eigenvalues_nonneg i).eq_or_lt with h | h
  · rw [← h]; simp
  · have hle : hA.1.eigenvalues i ≤ ∑ j, hA.1.eigenvalues j :=
      Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i)
    have h3 := Real.log_le_log h hle
    have := mul_nonneg h.le (sub_nonneg.2 h3)
    linarith

lemma mul_log_ge (x : ℝ) (hx : 0 ≤ x) : x - 1 ≤ x * Real.log x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]; simp
  · have h1 := Real.one_sub_inv_le_log_of_pos h
    have h2 : x * (1 - x⁻¹) = x - 1 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h1 h.le]

lemma Sr_sum_le {m : ℕ} (B : Fin m → Matrix d d ℂ) (hB : ∀ i, (B i).PosSemidef)
    (htr : (∑ i, B i).trace.re ≤ 1) :
    Sr (∑ i, B i) ≤ ∑ i, Sr (B i) + m := by
  set A := ∑ i, B i with hAdef
  have hA : A.PosSemidef := Matrix.posSemidef_sum _ fun i _ => hB i
  have hK : ∀ i, (B i * cfc Real.log (B i)).trace.re ≤ (B i * cfc Real.log A).trace.re := by
    intro i
    apply lemmaK hA (hB i)
    have : A - B i = ∑ j ∈ Finset.univ.erase i, B j := by
      rw [hAdef, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_left]
    rw [this]
    exact Matrix.posSemidef_sum _ fun j _ => hB j
  have hsplit : (A * cfc Real.log A).trace.re = ∑ i, (B i * cfc Real.log A).trace.re := by
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  have ha0 : 0 ≤ A.trace.re := (Complex.nonneg_iff.1 hA.trace_nonneg).1
  have haa : A.trace.re * Real.log A.trace.re ≤ 0 := by
    have := Real.log_nonpos ha0 htr
    nlinarith
  have hb : ∀ i, -((B i).trace.re * Real.log (B i).trace.re) ≤ 1 := by
    intro i
    have h0 : 0 ≤ (B i).trace.re := (Complex.nonneg_iff.1 (hB i).trace_nonneg).1
    have := mul_log_ge _ h0
    linarith
  unfold Sr
  rw [hsplit]
  have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hK i
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hb i
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at h2 ⊢
  linarith

lemma mul_log_mul {c : ℝ} (hc : 0 < c) (y : ℝ) :
    y * Real.log (c * y) = y * Real.log c + y * Real.log y := by
  rcases eq_or_ne y 0 with h | h
  · simp [h]
  · rw [Real.log_mul hc.ne' h]; ring

lemma Sr_smul {A : Matrix d d ℂ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c) :
    Sr (c • A) = c * Sr A := by
  rcases hc.eq_or_lt with h | h
  · subst h; simp [Sr]
  · unfold Sr
    have e1 : cfc Real.log (c • A) = cfc (fun x => Real.log (c * x)) A :=
      (cfc_comp_const_mul c Real.log A
        (((Matrix.finite_real_spectrum (A := A)).image _).continuousOn _) hA.isSelfAdjoint).symm
    rw [e1, smul_mul_assoc, trace_smul, trace_smul, Complex.smul_re, Complex.smul_re,
      smul_eq_mul, smul_eq_mul, tr_mul_cfc_self hA, tr_mul_cfc_self hA, trace_re_eq hA]
    simp only [mul_log_mul h, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [mul_assoc c, mul_log_mul h]
    ring

lemma Sr_rankOne (v : d → ℂ) : Sr (vecMulVec v (star v)) = 0 := by
  have hA := posSemidef_vecMulVec_self_star v
  set A := vecMulVec v (star v) with hAdef
  have hsq : A * A = A.trace • A := by
    rw [hAdef, vecMulVec_mul_vecMulVec, vecMulVec_smul, trace_vecMulVec, dotProduct_comm]
  set t := ∑ i, hA.1.eigenvalues i with ht
  have htr : A.trace = (t : ℂ) := by
    rw [hA.1.trace_eq_sum_eigenvalues, ht]; push_cast; rfl
  have hsq2 : ∑ i, hA.1.eigenvalues i * hA.1.eigenvalues i = t * t := by
    have h1 := tr_mul_cfc_self hA.1 id
    rw [cfc_id ℝ A hA.1.isSelfAdjoint, hsq, trace_smul, htr, smul_eq_mul] at h1
    simp only [id] at h1
    rw [← h1]
    simp
  have hle : ∀ i, hA.1.eigenvalues i ≤ t := fun i =>
    Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i)
  have hz : ∀ i, hA.1.eigenvalues i * (t - hA.1.eigenvalues i) = 0 := by
    have hsum : ∑ i, hA.1.eigenvalues i * (t - hA.1.eigenvalues i) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, hsq2]
      rw [← Finset.sum_mul, ← ht]; ring
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg (hA.eigenvalues_nonneg j) (sub_nonneg.2 (hle j)))).1 hsum i (Finset.mem_univ i)
  have hlog : ∀ i, hA.1.eigenvalues i * Real.log (hA.1.eigenvalues i) =
      hA.1.eigenvalues i * Real.log t := by
    intro i
    rcases mul_eq_zero.1 (hz i) with h | h
    · rw [h]; simp
    · rw [show hA.1.eigenvalues i = t by linarith]
  unfold Sr
  rw [tr_mul_cfc_self hA.1, trace_re_eq hA.1]
  simp only [hlog, ← Finset.sum_mul, ← ht]
  ring

end Ha11C
end SecC

section SecD
open Filter MeasureTheory Topology Matrix
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33
open QAlgorithms.Papers.Independent.Frontier18.P07
open QAlgorithms.Papers.Independent.Next46.P42
open scoped ComplexOrder
attribute [local instance] Classical.propDecidable Classical.decEq

namespace Ha11D
open Ha11A Ha11B Ha11C

lemma psd_of_forms {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (h : ∀ x : n → ℂ, (star x ⬝ᵥ A *ᵥ x).im = 0 ∧ 0 ≤ (star x ⬝ᵥ A *ᵥ x).re) :
    A.PosSemidef := by
  have hH : A.IsHermitian := by
    rw [← Matrix.isSymmetric_toEuclideanLin_iff, LinearMap.isSymmetric_iff_inner_map_self_real]
    intro v
    have e : ⟪A.toEuclideanLin v, v⟫_ℂ = conj (star (WithLp.ofLp v) ⬝ᵥ A *ᵥ (WithLp.ofLp v)) := by
      simp [Matrix.toEuclideanLin, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Matrix.mulVec, map_sum]
    rw [e, Complex.conj_conj]
    exact (Complex.conj_eq_iff_im.2 (h _).1).symm
  refine .of_dotProduct_mulVec_nonneg hH fun x => ?_
  rw [Complex.nonneg_iff]
  exact ⟨(h x).2, (h x).1.symm⟩

variable {I : Type}

lemma finiteEntropy_eq {F : Type} [Fintype F] [DecidableEq F] (A : Matrix F F ℂ) :
    finiteEntropy A = ENNReal.ofReal (Sr A) := rfl

lemma submatrix_rankOne (u : Hilbert I) (s : Finset I) :
    (rankOne u).submatrix (fun i : s => i.val) (fun i : s => i.val) =
      vecMulVec (fun i : s => u i.val) (star (fun i : s => u i.val)) := by
  ext i j; simp [rankOne, vecMulVec_apply]

lemma entropy_rankOne (u : Hilbert I) : extendedEntropyNats (rankOne u) = 0 := by
  unfold extendedEntropyNats
  refine le_antisymm (iSup_le fun s => ?_) bot_le
  rw [finiteEntropy_eq, submatrix_rankOne, Sr_rankOne]; simp

lemma entropy_pure (σ : State I) (hσ : σ ∈ pureStates I) :
    extendedEntropyNats σ.coefficients = 0 := by
  obtain ⟨⟨τ, u, hu, hτ⟩, rfl⟩ := hσ
  simp only
  rw [hτ]; exact entropy_rankOne u

theorem P1 (ρ : State I) : entropyRoof id ρ.coefficients = 0 := by
  obtain ⟨μ, hbar, hint⟩ := exists_pure_decomp ρ
  refine le_antisymm ?_ bot_le
  refine (iInf_le _ ⟨μ, hbar⟩).trans ?_
  rw [hint (fun σ => extendedEntropyNats (id σ.coefficients)) (fun σ hσ => entropy_pure σ hσ)]

def ext0 (s : Finset I) (x : s → ℂ) : I → ℂ := fun i => if h : i ∈ s then x ⟨i, h⟩ else 0

lemma compress_forms (X : Matrix I I ℂ) (s : Finset I) (x : s → ℂ) :
    star x ⬝ᵥ (X.submatrix (fun i : s => i.val) (fun i : s => i.val)) *ᵥ x =
      ∑ i ∈ s, ∑ j ∈ s, star (ext0 s x i) * X i j * ext0 s x j := by
  rw [← Finset.sum_coe_sort s]
  simp only [dotProduct, mulVec, Finset.mul_sum, submatrix_apply, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_coe_sort s]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [ext0, mul_assoc]

lemma compress_psd (ρ : State I) (s : Finset I) :
    (ρ.coefficients.submatrix (fun i : s => i.val) (fun i : s => i.val)).PosSemidef := by
  apply psd_of_forms
  intro x
  rw [compress_forms]
  exact ρ.density.2.1 s _

lemma compress_trace_le (ρ : State I) (s : Finset I) :
    (ρ.coefficients.submatrix (fun i : s => i.val) (fun i : s => i.val)).trace.re ≤ 1 := by
  rw [trace, Complex.re_sum]
  simp only [diag, submatrix_apply]
  rw [Finset.sum_coe_sort s (fun i => (ρ.coefficients i i).re), ← ρ.density.2.2.2]
  exact ρ.density.2.2.1.sum_le_tsum s (fun i _ => diag_nonneg ρ i)

lemma avg_submatrix {m : ℕ} (e : LabelledEnsemble I m) (s : Finset I) :
    e.average.submatrix (fun i : s => i.val) (fun i : s => i.val) =
      ∑ k, ((e.weight k : ℝ)) •
        (e.state k).coefficients.submatrix (fun i : s => i.val) (fun i : s => i.val) := by
  ext a b
  simp [LabelledEnsemble.average, Matrix.sum_apply, Complex.real_smul]

lemma finite_bound {m : ℕ} (e : LabelledEnsemble I m) (s : Finset I) :
    finiteEntropy (e.average.submatrix (fun i : s => i.val) (fun i : s => i.val)) ≤
      e.cost id + m := by
  set C : Fin m → Matrix s s ℂ := fun k =>
    (e.state k).coefficients.submatrix (fun i : s => i.val) (fun i : s => i.val) with hC
  set B : Fin m → Matrix s s ℂ := fun k => ((e.weight k : ℝ)) • C k with hBdef
  have hB : ∀ k, (B k).PosSemidef := fun k =>
    (compress_psd (e.state k) s).smul (by positivity)
  have hsum : e.average.submatrix (fun i : s => i.val) (fun i : s => i.val) = ∑ k, B k :=
    avg_submatrix e s
  have htr : (∑ k, B k).trace.re ≤ 1 := by
    rw [trace_sum, Complex.re_sum]
    have : ∀ k, (B k).trace.re ≤ (e.weight k : ℝ) := by
      intro k
      rw [hBdef]; simp only
      rw [trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
      have := compress_trace_le (e.state k) s
      have hw : (0 : ℝ) ≤ e.weight k := (e.weight k).2
      nlinarith
    calc ∑ k, (B k).trace.re ≤ ∑ k, (e.weight k : ℝ) := Finset.sum_le_sum fun k _ => this k
      _ = 1 := by exact_mod_cast e.mass
  have hS := Sr_sum_le B hB htr
  have hSB : ∀ k, Sr (B k) = (e.weight k : ℝ) * Sr (C k) := fun k =>
    Sr_smul (compress_psd (e.state k) s).1 (e.weight k).2
  rw [finiteEntropy_eq, hsum]
  calc ENNReal.ofReal (Sr (∑ k, B k)) ≤ ENNReal.ofReal (∑ k, Sr (B k) + m) :=
        ENNReal.ofReal_le_ofReal hS
    _ = ∑ k, ENNReal.ofReal (Sr (B k)) + m := by
        rw [ENNReal.ofReal_add (Finset.sum_nonneg fun k _ => Sr_nonneg (hB k)) (by positivity),
          ENNReal.ofReal_sum_of_nonneg (fun k _ => Sr_nonneg (hB k)), ENNReal.ofReal_natCast]
    _ ≤ e.cost id + m := by
        gcongr
        unfold LabelledEnsemble.cost
        refine Finset.sum_le_sum fun k _ => ?_
        rw [hSB k, ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
        gcongr
        exact le_iSup (fun s : Finset I => finiteEntropy ((e.state k).coefficients.submatrix
          (fun i : s => i.val) (fun i : s => i.val))) s

theorem P2 (ρ : State I) (h : extendedEntropyNats ρ.coefficients = ⊤) :
    finiteHull id ρ.coefficients = ⊤ := by
  refine le_antisymm le_top (le_iInf fun m => le_iInf fun e => ?_)
  have hb : extendedEntropyNats ρ.coefficients ≤ e.val.cost id + m := by
    have h2 : extendedEntropyNats e.val.average ≤ e.val.cost id + m :=
      iSup_le fun s => finite_bound e.val s
    rwa [e.2] at h2
  rw [h, top_le_iff] at hb
  rw [top_le_iff]
  by_contra hne
  have h1 : e.val.cost id + m < ⊤ :=
    ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hne, ENNReal.natCast_lt_top m⟩
  exact h1.ne hb

end Ha11D
end SecD

section SecF
open Real Filter Topology

namespace Ha11F

def f (n : ℕ) : ℝ := 1 / (((n : ℝ) + 3) * Real.log ((n : ℝ) + 3) ^ 2)
def g (n : ℕ) : ℝ := 1 / (((n : ℝ) + 3) * Real.log ((n : ℝ) + 3))

lemma log_ge_one (x : ℝ) (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  have h : Real.exp 1 ≤ x := by have := Real.exp_one_lt_d9; linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) h

lemma log_n3 (n : ℕ) : 1 ≤ Real.log ((n : ℝ) + 3) :=
  log_ge_one _ (by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith)

lemma f_pos (n : ℕ) : 0 < f n := by
  unfold f; have := log_n3 n; positivity

lemma g_pos (n : ℕ) : 0 < g n := by
  unfold g; have := log_n3 n; positivity

lemma mono_aux {m n : ℕ} (hmn : m ≤ n) :
    ((m : ℝ) + 3 ≤ (n : ℝ) + 3) ∧ Real.log ((m : ℝ) + 3) ≤ Real.log ((n : ℝ) + 3) := by
  have h1 : (m : ℝ) + 3 ≤ (n : ℝ) + 3 := by
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    linarith
  exact ⟨h1, Real.log_le_log (by positivity) h1⟩

lemma f_anti : ∀ ⦃m n : ℕ⦄, 0 < m → m ≤ n → f n ≤ f m := by
  intro m n _ hmn
  obtain ⟨h1, h2⟩ := mono_aux hmn
  have h3 := log_n3 m
  unfold f
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul h1 (pow_le_pow_left₀ (by linarith) h2 2) (by positivity) (by positivity)

lemma g_anti : ∀ ⦃m n : ℕ⦄, 0 < m → m ≤ n → g n ≤ g m := by
  intro m n _ hmn
  obtain ⟨h1, h2⟩ := mono_aux hmn
  have h3 := log_n3 m
  unfold g
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

lemma log2_bounds : 0 < Real.log 2 ∧ Real.log 2 ≤ 1 := by
  refine ⟨Real.log_pos (by norm_num), ?_⟩
  have := Real.log_two_lt_d9; linarith

lemma log_pow_lower (k : ℕ) :
    ((k : ℝ) + 1) * Real.log 2 / 2 ≤ Real.log ((2 : ℝ) ^ k + 3) := by
  have h1 : (k : ℝ) * Real.log 2 ≤ Real.log ((2 : ℝ) ^ k + 3) := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) (by linarith)
  have h2 : 1 ≤ Real.log ((2 : ℝ) ^ k + 3) :=
    log_ge_one _ (by have := pow_pos (two_pos : (0 : ℝ) < 2) k; linarith)
  obtain ⟨h3, h4⟩ := log2_bounds
  nlinarith

lemma log_pow_upper (k : ℕ) :
    Real.log ((2 : ℝ) ^ k + 3) ≤ ((k : ℝ) + 2) * Real.log 2 := by
  have h : (2 : ℝ) ^ k + 3 ≤ 2 ^ (k + 2) := by
    have := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)
    rw [pow_add]; nlinarith
  calc Real.log ((2 : ℝ) ^ k + 3) ≤ Real.log (2 ^ (k + 2)) :=
        Real.log_le_log (by positivity) h
    _ = ((k : ℝ) + 2) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring

lemma summable_f : Summable f := by
  rw [← summable_condensed_iff_of_nonneg (fun n => (f_pos n).le) f_anti]
  obtain ⟨hl, hl1⟩ := log2_bounds
  have hs : Summable (fun k : ℕ => 4 / Real.log 2 ^ 2 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) :=
    ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left _
  refine Summable.of_nonneg_of_le (fun k => by have := f_pos (2 ^ k); positivity) (fun k => ?_) hs
  have hb := log_pow_lower k
  have hL : 0 < Real.log ((2 : ℝ) ^ k + 3) := by
    have : 0 < ((k : ℝ) + 1) * Real.log 2 / 2 := by positivity
    linarith
  unfold f
  push_cast
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [show 4 / Real.log 2 ^ 2 * (1 / ((k : ℝ) + 1) ^ 2) =
    4 / (Real.log 2 ^ 2 * ((k : ℝ) + 1) ^ 2) by field_simp]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have hsq : (((k : ℝ) + 1) * Real.log 2) ^ 2 ≤ 4 * Real.log ((2 : ℝ) ^ k + 3) ^ 2 := by
    have : ((k : ℝ) + 1) * Real.log 2 ≤ 2 * Real.log ((2 : ℝ) ^ k + 3) := by linarith
    nlinarith [mul_pos hk hl]
  have h3 : (2 : ℝ) ^ k ≤ 2 ^ k + 3 := by linarith
  calc (2 : ℝ) ^ k * (Real.log 2 ^ 2 * ((k : ℝ) + 1) ^ 2)
      = 2 ^ k * (((k : ℝ) + 1) * Real.log 2) ^ 2 := by ring
    _ ≤ (2 ^ k + 3) * (4 * Real.log ((2 : ℝ) ^ k + 3) ^ 2) :=
        mul_le_mul h3 hsq (by positivity) (by positivity)
    _ = 4 * ((2 ^ k + 3) * Real.log (2 ^ k + 3) ^ 2) := by ring

lemma not_summable_g : ¬ Summable g := by
  rw [← summable_condensed_iff_of_nonneg (fun n => (g_pos n).le) g_anti]
  intro hs
  obtain ⟨hl, hl1⟩ := log2_bounds
  have hlow : ∀ k : ℕ, 1 / (4 * Real.log 2) * (1 / ((k + 2 : ℕ) : ℝ)) ≤ 2 ^ k * g (2 ^ k) := by
    intro k
    have hu := log_pow_upper k
    have hL : 1 ≤ Real.log ((2 : ℝ) ^ k + 3) :=
      log_ge_one _ (by have := pow_pos (two_pos : (0 : ℝ) < 2) k; linarith)
    have hp : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    unfold g
    push_cast
    rw [one_div_mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : (2 : ℝ) ^ k + 3 ≤ 4 * 2 ^ k := by linarith
    calc 1 * (((2 : ℝ) ^ k + 3) * Real.log ((2 : ℝ) ^ k + 3))
        ≤ (4 * 2 ^ k) * (((k : ℝ) + 2) * Real.log 2) :=
          by rw [one_mul]; exact mul_le_mul h4 hu (by linarith) (by positivity)
      _ = 2 ^ k * (4 * Real.log 2 * ((k : ℝ) + 2)) := by ring
  have h2 : Summable (fun k : ℕ => 1 / ((k + 2 : ℕ) : ℝ)) := by
    have := (hs.of_nonneg_of_le (fun k => by positivity) hlow).mul_left (4 * Real.log 2)
    refine this.congr fun k => ?_
    field_simp
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 2).1 h2)

lemma f_mul_log (n : ℕ) : f n * Real.log ((n : ℝ) + 3) = g n := by
  have := log_n3 n
  unfold f g
  field_simp

/-- normalized distribution -/
def c : ℝ := ∑' n, f n
def q (n : ℕ) : ℝ := f n / c

lemma c_pos : 0 < c := summable_f.tsum_pos (fun n => (f_pos n).le) 0 (f_pos 0)

lemma q_pos (n : ℕ) : 0 < q n := div_pos (f_pos n) c_pos

lemma hasSum_q : HasSum q 1 := by
  have := (summable_f.hasSum).div_const c
  unfold q
  rwa [show (∑' n, f n) / c = 1 from div_self c_pos.ne'] at this

lemma negqlogq (n : ℕ) : q n * Real.log c + g n / c ≤ -(q n * Real.log (q n)) := by
  have hf := f_pos n
  have hc := c_pos
  have hL := log_n3 n
  have e1 : Real.log (q n) = Real.log (f n) - Real.log c := Real.log_div hf.ne' hc.ne'
  have e2 : Real.log (f n) = -(Real.log ((n : ℝ) + 3) + 2 * Real.log (Real.log ((n : ℝ) + 3))) := by
    unfold f
    rw [Real.log_div (by norm_num) (by positivity), Real.log_one, Real.log_mul (by positivity)
      (by positivity), Real.log_pow]
    push_cast; ring
  have hll : 0 ≤ Real.log (Real.log ((n : ℝ) + 3)) := Real.log_nonneg hL
  have e3 : g n / c = q n * Real.log ((n : ℝ) + 3) := by
    unfold q; rw [← f_mul_log]; ring
  rw [e3, e1, e2]
  have hq := q_pos n
  nlinarith

lemma partial_unbounded (M : ℝ) : ∃ N : ℕ,
    M ≤ ∑ n ∈ Finset.range N, -(q n * Real.log (q n)) := by
  have hg : Tendsto (fun N => ∑ n ∈ Finset.range N, g n) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => (g_pos n).le)).1 not_summable_g
  have hc := c_pos
  obtain ⟨N, hN⟩ := (hg.eventually_ge_atTop (c * (M + |Real.log c|))).exists
  refine ⟨N, ?_⟩
  have hsum := Finset.sum_le_sum fun n (_ : n ∈ Finset.range N) => negqlogq n
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div] at hsum
  have hq1 : ∑ n ∈ Finset.range N, q n ≤ 1 := by
    rw [← hasSum_q.tsum_eq]
    exact hasSum_q.summable.sum_le_tsum _ (fun n _ => (q_pos n).le)
  have hq0 : 0 ≤ ∑ n ∈ Finset.range N, q n := Finset.sum_nonneg fun n _ => (q_pos n).le
  have h1 : -|Real.log c| ≤ (∑ n ∈ Finset.range N, q n) * Real.log c := by
    have := neg_abs_le (Real.log c)
    have h2 : (∑ n ∈ Finset.range N, q n) * (-|Real.log c|) ≥ -|Real.log c| := by
      nlinarith [abs_nonneg (Real.log c)]
    nlinarith [neg_abs_le (Real.log c), le_abs_self (Real.log c)]
  have h3 : M + |Real.log c| ≤ (∑ n ∈ Finset.range N, g n) / c := by
    rw [le_div_iff₀ hc]; linarith
  linarith

end Ha11F
end SecF

section SecG
open Filter MeasureTheory Topology Matrix
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33
open QAlgorithms.Papers.Independent.Frontier18.P07
open QAlgorithms.Papers.Independent.Next46.P42
open scoped ComplexOrder
attribute [local instance] Classical.propDecidable Classical.decEq

namespace Ha11G
open Ha11A Ha11B Ha11C Ha11D

variable {I : Type} (E : I ≃ ℕ)

lemma e1_apply (a i : I) : e1 a i = if i = a then 1 else 0 := by
  simp [e1, lp.single_apply, Pi.single_apply]

lemma norm_e1 (a : I) : ‖e1 a‖ = 1 := by
  simp [e1, lp.norm_single]

def dg (d : ℕ → ℝ) : Matrix I I ℂ := fun i j => if i = j then ((d (E i) : ℝ) : ℂ) else 0

def dgExp (d : ℕ → ℝ) (hd : Summable (fun n => |d n|)) : NuclearExpansion (dg E d) where
  left n := ((d n : ℝ) : ℂ) • e1 (E.symm n)
  right n := e1 (E.symm n)
  summable := by
    refine hd.congr fun n => ?_
    rw [norm_smul, norm_e1, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
  coefficients := by
    intro i j
    show dg E d i j = ∑' n, (((d n : ℝ) : ℂ) • e1 (E.symm n)) i * star (e1 (E.symm n) j)
    have hl : ∀ n, (((d n : ℝ) : ℂ) • e1 (E.symm n)) i =
        ((d n : ℝ) : ℂ) * (if i = E.symm n then 1 else 0) := by
      intro n; rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, e1_apply]
    simp only [hl, e1_apply]
    rw [tsum_eq_single (E i) ?_]
    · by_cases h : i = j
      · subst h; simp [dg]
      · simp [dg, h, Ne.symm h]
    · intro n hn
      have : i ≠ E.symm n := by rintro rfl; simp at hn
      simp [this]

lemma traceSize_dg_le (d : ℕ → ℝ) (hd : Summable (fun n => |d n|)) :
    traceSize (dg E d) ≤ ENNReal.ofReal (∑' n, |d n|) := by
  refine (iInf_le _ (dgExp E d hd)).trans (le_of_eq ?_)
  congr 1
  refine tsum_congr fun n => ?_
  simp only [dgExp]
  rw [norm_smul, norm_e1, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs]

lemma dg_sub (d1 d2 : ℕ → ℝ) : dg E d1 - dg E d2 = dg E (d1 - d2) := by
  ext i j; by_cases h : i = j <;> simp [dg, h]

lemma dg_isDensity (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n) (hs : HasSum p 1) : IsDensity (dg E p) := by
  refine ⟨⟨dgExp E p (hs.summable.congr fun n => (abs_of_nonneg (hp n)).symm)⟩, fun s z => ?_, ?_, ?_⟩
  · have hq : (∑ i ∈ s, ∑ j ∈ s, star (z i) * dg E p i j * z j) =
        ((∑ i ∈ s, p (E i) * Complex.normSq (z i) : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_eq_single i]
      · simp only [dg, if_true]
        rw [mul_comm (star (z i)), mul_assoc, RCLike.star_def, Complex.conj_mul']
        rw [Complex.normSq_eq_norm_sq]; push_cast; ring
      · intro j _ hj; simp [dg, Ne.symm hj]
      · intro h; exact absurd hi h
    rw [hq]
    refine ⟨Complex.ofReal_im _, ?_⟩
    rw [Complex.ofReal_re]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hp _) (Complex.normSq_nonneg _)
  · have : (fun i => (dg E p i i).re) = p ∘ E := by funext i; simp [dg]
    rw [this]; exact (E.summable_iff).2 hs.summable
  · have : (fun i => (dg E p i i).re) = p ∘ E := by funext i; simp [dg]
    rw [this, Function.comp_def, E.tsum_eq (fun n => p n), hs.tsum_eq]

def dgState (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n) (hs : HasSum p 1) : State I :=
  ⟨dg E p, dg_isDensity E p hp hs⟩

lemma diag_herm {n : Type} [Fintype n] [DecidableEq n] (r : n → ℝ) :
    (diagonal fun i => (r i : ℂ)).IsHermitian :=
  isHermitian_diagonal_of_self_adjoint _ (by
    rw [IsSelfAdjoint]; funext i; simp [Pi.star_apply])

lemma sum_eig_diag {n : Type} [Fintype n] [DecidableEq n] (r : n → ℝ)
    (hA : (diagonal fun i => (r i : ℂ)).IsHermitian) (g : ℝ → ℝ) :
    ∑ i, g (hA.eigenvalues i) = ∑ i, g (r i) := by
  have h1 := hA.roots_charpoly_eq_eigenvalues
  rw [charpoly_diagonal, Polynomial.roots_prod _ _ (by
    simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero])] at h1
  simp only [Polynomial.roots_X_sub_C] at h1
  have h2 := congrArg (fun M : Multiset ℂ => (M.map (fun z => g z.re)).sum) h1
  simp only [Multiset.map_map, Function.comp_def, Multiset.bind_singleton] at h2
  rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
  simpa using h2.symm

lemma Sr_diag {n : Type} [Fintype n] [DecidableEq n] (r : n → ℝ) :
    Sr (diagonal fun i => (r i : ℂ)) =
      (∑ i, r i) * Real.log (∑ i, r i) - ∑ i, r i * Real.log (r i) := by
  have hA := diag_herm r
  unfold Sr
  rw [tr_mul_cfc_self hA, trace_re_eq hA]
  have h1 := sum_eig_diag r hA id
  have h2 := sum_eig_diag r hA (fun x => x * Real.log x)
  simp only [id] at h1 h2
  rw [h1, h2]

lemma dg_submatrix (d : ℕ → ℝ) (s : Finset I) :
    (dg E d).submatrix (fun i : s => i.val) (fun i : s => i.val) =
      diagonal fun i : s => ((d (E i.val) : ℝ) : ℂ) := by
  ext a b
  by_cases h : a = b
  · subst h; simp [dg]
  · have : a.val ≠ b.val := fun h' => h (Subtype.ext h')
    simp [dg, diagonal_apply, h, this]

def rhoInf : State I := dgState E Ha11F.q (fun n => (Ha11F.q_pos n).le) Ha11F.hasSum_q

lemma entropy_rhoInf : extendedEntropyNats (rhoInf E).coefficients = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  obtain ⟨N, hN⟩ := Ha11F.partial_unbounded ((r : ℝ) + 1)
  set s : Finset I := (Finset.range N).map E.symm.toEmbedding with hs
  have hsum : ∀ h : ℝ → ℝ, ∑ i : s, h (Ha11F.q (E i.val)) = ∑ n ∈ Finset.range N, h (Ha11F.q n) := by
    intro h
    rw [Finset.sum_coe_sort s (fun i => h (Ha11F.q (E i))), hs, Finset.sum_map]
    simp
  have hSr : (r : ℝ) ≤ Sr ((rhoInf E).coefficients.submatrix (fun i : s => i.val)
      (fun i : s => i.val)) := by
    show (r : ℝ) ≤ Sr ((dg E Ha11F.q).submatrix (fun i : s => i.val) (fun i : s => i.val))
    have hid := hsum id
    have hlog := hsum (fun x => x * Real.log x)
    simp only [id] at hid hlog
    rw [dg_submatrix, Sr_diag, hid, hlog]
    set t := ∑ n ∈ Finset.range N, Ha11F.q n
    have ht : 0 ≤ t := Finset.sum_nonneg fun n _ => (Ha11F.q_pos n).le
    have h1 := mul_log_ge t ht
    have h2 : ∑ n ∈ Finset.range N, -(Ha11F.q n * Real.log (Ha11F.q n)) =
        -∑ n ∈ Finset.range N, Ha11F.q n * Real.log (Ha11F.q n) := Finset.sum_neg_distrib _
    linarith
  calc (r : ℝ≥0∞) = ENNReal.ofReal r := (ENNReal.ofReal_coe_nnreal).symm
    _ ≤ finiteEntropy ((rhoInf E).coefficients.submatrix (fun i : s => i.val)
          (fun i : s => i.val)) := by
        rw [finiteEntropy_eq]; exact ENNReal.ofReal_le_ofReal hSr
    _ ≤ extendedEntropyNats (rhoInf E).coefficients :=
        le_iSup (fun s : Finset I => finiteEntropy ((rhoInf E).coefficients.submatrix
          (fun i : s => i.val) (fun i : s => i.val))) s

open Ha11F in
def Q (N : ℕ) : ℝ := ∑ n ∈ Finset.range (N + 1), q n

open Ha11F in
def pt (N : ℕ) (n : ℕ) : ℝ := if n ≤ N then q n / Q N else 0

open Ha11F in
lemma Q_ge (N : ℕ) : q 0 ≤ Q N := by
  unfold Q
  exact Finset.single_le_sum (f := q) (fun n _ => (q_pos n).le) (by simp)

lemma Q_pos (N : ℕ) : 0 < Q N := lt_of_lt_of_le (Ha11F.q_pos 0) (Q_ge N)

lemma pt_nonneg (N n : ℕ) : 0 ≤ pt N n := by
  unfold pt; split_ifs
  · exact div_nonneg (Ha11F.q_pos n).le (Q_pos N).le
  · exact le_rfl

lemma sum_pt (N : ℕ) : ∑ n ∈ Finset.range (N + 1), pt N n = 1 := by
  have : ∀ n ∈ Finset.range (N + 1), pt N n = Ha11F.q n / Q N := by
    intro n hn; simp only [pt, if_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))]
  rw [Finset.sum_congr rfl this, ← Finset.sum_div]
  exact div_self (Q_pos N).ne'

lemma hasSum_pt (N : ℕ) : HasSum (pt N) 1 := by
  have h : HasSum (pt N) (∑ n ∈ Finset.range (N + 1), pt N n) :=
    hasSum_sum_of_ne_finset_zero (fun n hn => by
    have : ¬ n ≤ N := fun h => hn (Finset.mem_range.2 (Nat.lt_succ_of_le h))
    simp [pt, this])
  rwa [sum_pt] at h

def sig (N : ℕ) : State I := dgState E (pt N) (pt_nonneg N) (hasSum_pt N)

def truncEns (N : ℕ) : LabelledEnsemble I (N + 1) where
  weight k := Real.toNNReal (pt N k)
  mass := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sum]
    simp_rw [Real.coe_toNNReal _ (pt_nonneg N _)]
    rw [Fin.sum_univ_eq_sum_range (fun k => pt N k) (N + 1), sum_pt]
    rfl
  state k := pureOf (e1 (E.symm k)) (norm_e1 _)

lemma trunc_avg (N : ℕ) : (truncEns E N).average = dg E (pt N) := by
  ext i j
  simp only [LabelledEnsemble.average, truncEns, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    pureOf, rankOne, e1_apply, Real.coe_toNNReal _ (pt_nonneg N _)]
  by_cases h : i = j
  · subst h
    by_cases hN : E i < N + 1
    · rw [Finset.sum_eq_single (⟨E i, hN⟩ : Fin (N + 1))]
      · simp [dg]
      · intro k _ hk
        have : i ≠ E.symm k := by
          rintro rfl; exact hk (Fin.ext (by simp))
        simp [this]
      · simp
    · rw [Finset.sum_eq_zero]
      · have : ¬ E i ≤ N := fun h' => hN (Nat.lt_succ_of_le h')
        simp [dg, pt, this]
      · intro k _
        have : i ≠ E.symm k := by
          rintro rfl; exact hN (by rw [Equiv.apply_symm_apply]; exact k.isLt)
        simp [this]
  · rw [Finset.sum_eq_zero]
    · simp [dg, h]
    · intro k _
      by_cases hik : i = E.symm k
      · have : j ≠ E.symm k := fun hj => h (hik.trans hj.symm)
        simp [this]
      · simp [hik]

lemma hull_trunc (N : ℕ) : finiteHull id (sig E N).coefficients = 0 := by
  refine le_antisymm ?_ bot_le
  refine (iInf_le _ (N + 1)).trans ((iInf_le _ ⟨truncEns E N, trunc_avg E N⟩).trans ?_)
  simp only [LabelledEnsemble.cost, truncEns, id, pureOf, entropy_rankOne, mul_zero,
    Finset.sum_const_zero, le_refl]

open Ha11F in
lemma tendsto_l1 : Tendsto (fun N => ∑' n, |pt N n - q n|) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ∑ i ∈ Finset.range n, q i) atTop (𝓝 1) :=
    HasSum.tendsto_sum_nat hasSum_q
  have hQ : Tendsto Q atTop (𝓝 1) := h1.comp (tendsto_add_atTop_nat 1)
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun N n => |pt N n - q n|) (g := fun _ => (0 : ℝ))
    (bound := fun n => q n * (1 / q 0 + 1))
    (hasSum_q.summable.mul_right _) ?_ ?_
  · simpa using h
  · intro k
    have hd : Tendsto (fun N => |q k / Q N - q k|) atTop (𝓝 0) := by
      have := ((tendsto_const_nhds (x := q k)).div hQ one_ne_zero).sub_const (q k)
      have := this.abs
      simpa using this
    refine hd.congr' ?_
    filter_upwards [eventually_ge_atTop k] with N hN
    simp [pt, hN]
  · refine Eventually.of_forall fun N k => ?_
    rw [Real.norm_eq_abs, abs_abs]
    have h1 : |pt N k - q k| ≤ pt N k + q k := by
      rw [abs_le]; constructor <;> linarith [pt_nonneg N k, (q_pos k).le]
    have h2 : pt N k ≤ q k * (1 / q 0) := by
      unfold pt; split_ifs
      · rw [mul_one_div]
        exact div_le_div_of_nonneg_left (q_pos k).le (q_pos 0) (Q_ge N)
      · exact mul_nonneg (q_pos k).le (by have := q_pos 0; positivity)
    nlinarith

lemma summable_diff (N : ℕ) : Summable (fun n => |(pt N - Ha11F.q) n|) := by
  refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_)
    ((hasSum_pt N).summable.add Ha11F.hasSum_q.summable)
  rw [Pi.sub_apply, abs_le]; constructor <;> linarith [pt_nonneg N n, (Ha11F.q_pos n).le]

lemma tendsto_trunc : Tendsto (fun N => sig E N) atTop (𝓝 (rhoInf E)) := by
  rw [TopologicalSpace.tendsto_nhds_generateFrom_iff]
  rintro U ⟨τ, ε, hε, rfl⟩ hρU
  simp only [Set.mem_setOf_eq] at hρU
  have h0 : Tendsto (fun N => ENNReal.ofReal (∑' n, |pt N n - Ha11F.q n|)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (tendsto_l1)
    simpa using this
  have hA := h0.add (tendsto_const_nhds (x := traceSize ((rhoInf E).coefficients - τ.coefficients)))
  rw [zero_add] at hA
  filter_upwards [hA (Iio_mem_nhds hρU)] with N hN
  simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_setOf_eq] at hN ⊢
  refine lt_of_le_of_lt ?_ hN
  have e1 : (sig E N).coefficients - τ.coefficients =
      ((sig E N).coefficients - (rhoInf E).coefficients) +
        ((rhoInf E).coefficients - τ.coefficients) := by abel
  rw [e1]
  refine (traceSize_add_le _ _).trans (add_le_add_left ?_ _)
  show traceSize (dg E (pt N) - dg E Ha11F.q) ≤ _
  rw [dg_sub]
  exact traceSize_dg_le E _ (summable_diff N)

theorem P3 [Countable I] [Infinite I] :
    (∃ rho : State I, extendedEntropyNats rho.coefficients = ⊤ ∧
      entropyRoof id rho.coefficients < finiteHull id rho.coefficients) ∧
    ¬ LowerSemicontinuous (fun rho : State I => finiteHull id rho.coefficients) := by
  obtain ⟨E⟩ : Nonempty (I ≃ ℕ) := nonempty_equiv_of_countable
  have hH := entropy_rhoInf E
  refine ⟨⟨rhoInf E, hH, ?_⟩, ?_⟩
  · rw [P1, P2 _ hH]; exact ENNReal.zero_lt_top
  · intro hL
    have h := hL (rhoInf E) 0 (by
      show (0 : ℝ≥0∞) < finiteHull id (rhoInf E).coefficients
      rw [P2 _ hH]; exact ENNReal.zero_lt_top)
    obtain ⟨N, hN⟩ := ((tendsto_trunc E).eventually h).exists
    have hN' : 0 < finiteHull id (sig E N).coefficients := hN
    rw [hull_trunc] at hN'
    exact lt_irrefl _ hN'

end Ha11G
end SecG

open Filter MeasureTheory

open scoped ENNReal NNReal Topology

open QAlgorithms.RealRegisters (Hilbert)

open QAlgorithms.Papers.Independent.Dependency50.P33
  (State PureState IsDensity IsBarycenter IsTraceClassChannel traceSize traceClosure
    productCoeff IsSeparable)

open QAlgorithms.Papers.Independent.Frontier18.P01
  (Channel IsPositive TraceOperatorLE RankAtMost SpectralPresentation spectralTruncation
    convexOperatorMixture traceSecond traceFirst channelTensorAction boundedConjugation)

open QAlgorithms.Papers.Independent.Frontier18.P07
  (GeneralizedEnsemble HasAverage HasFiniteSupport pureStates extendedEntropyNats
    extendedRelativeEntropyNats relativeIntegral finiteEnsembleCapacity stateChi)

open QAlgorithms.Papers.Independent.Claimed50.P13
  (PositiveObservable closedFormExpectation)

attribute [local instance] Classical.propDecidable Classical.decEq

open QAlgorithms.Papers.Independent.Next46.P42

theorem solution {I : Type} [Countable I] [Nonempty I]
    :
    (∀ rho : State I, entropyRoof id rho.coefficients = 0) ∧
    (∀ rho : State I, extendedEntropyNats rho.coefficients = ⊤ →
      finiteHull id rho.coefficients = ⊤) ∧
    (Infinite I →
      (∃ rho : State I, extendedEntropyNats rho.coefficients = ⊤ ∧
        entropyRoof id rho.coefficients < finiteHull id rho.coefficients) ∧
      ¬ LowerSemicontinuous (fun rho : State I => finiteHull id rho.coefficients)) :=
  ⟨fun rho => Ha11D.P1 rho, fun rho h => Ha11D.P2 rho h, fun _ => Ha11G.P3⟩

end
