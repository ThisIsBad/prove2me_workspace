import Definitions.Def_QAlgorithms_Papers_Independent_Advance50_P46


noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace Gc6Osc

section Duan
open Matrix Polynomial
open QAlgorithms.Papers.Independent.Frontier18.P01

attribute [local instance] Classical.propDecidable

noncomputable def TsumX (φ : ℝ → ℝ) (q : ℂ[X]) : ℝ := (q.roots.map fun z => φ z.re).sum

lemma trace_cfc_reX {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : Matrix Q Q ℂ) (hM : M.IsHermitian) (φ : ℝ → ℝ) :
    ((cfc φ M).trace).re = TsumX φ M.charpoly := by
  rw [TsumX, hM.roots_charpoly_eq_eigenvalues, hM.cfc_eq, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  simp [Multiset.map_map, Function.comp_def, Matrix.trace_diagonal]

lemma trace_cfc_diag {Q : Type} [Fintype Q] [DecidableEq Q] (d : Q → ℝ) (φ : ℝ → ℝ) :
    ((cfc φ (diagonal (fun s => (d s : ℂ)))).trace).re = ∑ s, φ (d s) := by
  have hH : (diagonal (fun s => (d s : ℂ))).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.diagonal_conjTranspose]
    congr 1; funext s; simp
  rw [trace_cfc_reX _ hH]
  have hcp : (diagonal (fun s => (d s : ℂ))).charpoly = ∏ s, (X - C (d s : ℂ)) := by
    simp [Matrix.charpoly_diagonal]
  rw [hcp, TsumX]
  have : (∏ s, (X - C (d s : ℂ))) =
      ((Finset.univ.val.map (fun s => (d s : ℂ))).map (fun a => X - C a)).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  rw [this, Polynomial.roots_multiset_prod_X_sub_C]
  simp [Multiset.map_map, Function.comp_def]

/-- the diagonal operator with real entries `d` -/
noncomputable def dg {I : Type} (d : I → ℝ) : Matrix I I ℂ := diagonal (fun s => (d s : ℂ))

lemma dg_eq {I : Type} (d : I → ℝ) (a : I) : dg d a a = (d a : ℂ) := by
  unfold dg; exact diagonal_apply_eq _ _

lemma dg_ne {I : Type} (d : I → ℝ) (a b : I) (h : a ≠ b) : dg d a b = 0 := by
  unfold dg; exact diagonal_apply_ne _ h

lemma finite_dg {Q : Type} [Fintype Q] [DecidableEq Q] (d : Q → ℝ) :
    finiteEntropy (dg d) = ENNReal.ofReal
      (∑ s, Real.negMulLog (d s) - Real.negMulLog (∑ s, d s)) := by
  have e : dg d = diagonal (fun s => (d s : ℂ)) := by
    unfold dg; congr 1; exact Subsingleton.elim _ _
  rw [e]
  unfold finiteEntropy
  rw [trace_cfc_diag]
  have : (diagonal (fun s => (d s : ℂ))).trace.re = ∑ s, d s := by
    simp [Matrix.trace_diagonal]
  rw [this]
  congr 1
  simp only [Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
  ring

lemma compress_dg {I : Type} (d : I → ℝ) (s : Finset I) :
    coordinateCompression s (dg d) = dg (fun i : s => d i) := by
  funext i j
  simp only [coordinateCompression, dg, diagonal_apply]
  by_cases h : i = j
  · simp [h]
  · have : (i : I) ≠ j := fun h' => h (Subtype.ext h')
    simp [h, this]

lemma entropy_dg {I : Type} (d : I → ℝ) (E : ℝ) (h0 : ∀ i, 0 ≤ d i) (h1 : HasSum d 1)
    (hE : HasSum (fun i => Real.negMulLog (d i)) E) :
    homogeneousEntropy (dg d) = ENNReal.ofReal E := by
  have hd1 : ∀ i, d i ≤ 1 := fun i => le_hasSum h1 i (fun _ _ => h0 _)
  have key : ∀ s : Finset I, finiteEntropy (coordinateCompression s (dg d)) =
      ENNReal.ofReal (∑ i ∈ s, Real.negMulLog (d i) - Real.negMulLog (∑ i ∈ s, d i)) := by
    intro s
    rw [compress_dg, finite_dg, Finset.sum_coe_sort s (fun i => Real.negMulLog (d i)),
      Finset.sum_coe_sort s d]
  unfold homogeneousEntropy
  apply le_antisymm
  · refine iSup_le fun s => ?_
    rw [key]
    apply ENNReal.ofReal_le_ofReal
    have a := sum_le_hasSum s (fun i _ => Real.negMulLog_nonneg (h0 i) (hd1 i)) hE
    have b := Real.negMulLog_nonneg (Finset.sum_nonneg fun i (_ : i ∈ s) => h0 i)
      (sum_le_hasSum s (fun i _ => h0 i) h1)
    linarith
  · have t : Tendsto (fun s : Finset I =>
        ENNReal.ofReal (∑ i ∈ s, Real.negMulLog (d i) - Real.negMulLog (∑ i ∈ s, d i)))
        atTop (𝓝 (ENNReal.ofReal E)) := by
      apply (ENNReal.continuous_ofReal.tendsto _).comp
      have h2 := (Real.continuous_negMulLog.tendsto 1).comp h1
      have := Tendsto.sub hE h2
      simpa using this
    refine le_of_tendsto' t fun s => ?_
    rw [← key]
    exact le_iSup (fun s : Finset I => finiteEntropy (coordinateCompression s (dg d))) s

end Duan

open QAlgorithms.Papers.Independent.Advance50.P46
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity IsTraceClass NuclearExpansion)

/-! ## Diagonal densities -/

lemma isDensity_dg (p : ℕ → ℝ) (h0 : ∀ n, 0 ≤ p n) (h1 : HasSum p 1) : IsDensity (dg p) := by
  refine ⟨⟨{ left := fun n => lp.single 2 n (p n : ℂ), right := fun n => lp.single 2 n (1 : ℂ),
             summable := ?_, coefficients := ?_ }⟩, ?_, ?_, ?_⟩
  · have : (fun n => ‖(lp.single 2 n (p n : ℂ) : QAlgorithms.RealRegisters.Hilbert ℕ)‖ *
        ‖(lp.single 2 n (1 : ℂ) : QAlgorithms.RealRegisters.Hilbert ℕ)‖) = p := by
      funext n
      rw [lp.norm_single (by norm_num), lp.norm_single (by norm_num)]
      simp [abs_of_nonneg (h0 n)]
    rw [this]; exact h1.summable
  · intro i j
    rw [tsum_eq_single i (fun n hn => by simp [Pi.single_apply, Ne.symm hn])]
    by_cases hij : i = j
    · subst hij; simp [dg_eq]
    · rw [dg_ne p i j hij]; simp [Pi.single_apply, Ne.symm hij]
  · intro s z
    have key : (∑ i ∈ s, ∑ j ∈ s, star (z i) * dg p i j * z j) =
        ((∑ i ∈ s, p i * Complex.normSq (z i) : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [Finset.sum_eq_single i]
      · rw [dg_eq, Complex.normSq_eq_conj_mul_self]
        simp only [Complex.star_def]
        ring
      · intro j _ hj; rw [dg_ne p i j (Ne.symm hj)]; ring
      · intro h; exact absurd hi h
    rw [key, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, Finset.sum_nonneg (fun i _ => mul_nonneg (h0 i) (Complex.normSq_nonneg _))⟩
  · have : (fun i => (dg p i i).re) = p := by funext i; rw [dg_eq, Complex.ofReal_re]
    rw [this]; exact h1.summable
  · have : (fun i => (dg p i i).re) = p := by funext i; rw [dg_eq, Complex.ofReal_re]
    rw [this]; exact h1.tsum_eq

/-! ## Oscillator partition function -/

lemma osc_energy (n : ℕ) : oscillatorHamiltonian.energy n = (n : ℝ) + 1 / 2 := rfl

lemma exp_osc (β : ℝ) (n : ℕ) :
    Real.exp (-β * ((n : ℝ) + 1 / 2)) = Real.exp (-β / 2) * Real.exp (-β) ^ n := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

lemma hasSum_Z (β : ℝ) (hβ : 0 < β) :
    HasSum (fun n : ℕ => Real.exp (-β * oscillatorHamiltonian.energy n))
      (Real.exp (-β / 2) * (1 - Real.exp (-β))⁻¹) := by
  have hq0 : 0 ≤ Real.exp (-β) := (Real.exp_pos _).le
  have hq1 : Real.exp (-β) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (Real.exp (-β / 2))
  have e : (fun n : ℕ => Real.exp (-β * oscillatorHamiltonian.energy n)) =
      (fun n : ℕ => Real.exp (-β / 2) * Real.exp (-β) ^ n) := by
    funext n; rw [osc_energy, exp_osc]
  rw [e]; exact this

lemma hasSum_EZ (β : ℝ) (hβ : 0 < β) :
    HasSum (fun n : ℕ => oscillatorHamiltonian.energy n *
        Real.exp (-β * oscillatorHamiltonian.energy n))
      (Real.exp (-β / 2) * (Real.exp (-β) / (1 - Real.exp (-β)) ^ 2 +
        1 / 2 * (1 - Real.exp (-β))⁻¹)) := by
  have hq0 : 0 ≤ Real.exp (-β) := (Real.exp_pos _).le
  have hq1 : Real.exp (-β) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := Real.exp (-β))
    (by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1)
  have h2 := hasSum_geometric_of_lt_one hq0 hq1
  have := (h1.add (h2.mul_left (1 / 2))).mul_left (Real.exp (-β / 2))
  have e : (fun n : ℕ => oscillatorHamiltonian.energy n *
        Real.exp (-β * oscillatorHamiltonian.energy n)) =
      (fun n : ℕ => Real.exp (-β / 2) * ((n : ℝ) * Real.exp (-β) ^ n + 1 / 2 * Real.exp (-β) ^ n)) := by
    funext n; rw [osc_energy, exp_osc]; ring
  rw [e]; exact this

lemma Z_eq (β : ℝ) (hβ : 0 < β) :
    spectralThermalTrace oscillatorHamiltonian β =
      ENNReal.ofReal (Real.exp (-β / 2) * (1 - Real.exp (-β))⁻¹) := by
  unfold spectralThermalTrace
  rw [← (hasSum_Z β hβ).tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun n => (Real.exp_pos _).le) (hasSum_Z β hβ).summable]

lemma Z_toReal (β : ℝ) (hβ : 0 < β) :
    (spectralThermalTrace oscillatorHamiltonian β).toReal =
      Real.exp (-β / 2) * (1 - Real.exp (-β))⁻¹ := by
  have hq1 : Real.exp (-β) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have : 0 < 1 - Real.exp (-β) := by linarith
  rw [Z_eq β hβ, ENNReal.toReal_ofReal (by positivity)]

lemma alg1 (c q E : ℝ) (hc : 0 < c) (hq1 : q < 1) :
    c * (q / (1 - q) ^ 2 + 1 / 2 * (1 - q)⁻¹) = E * (c * (1 - q)⁻¹) ↔ q / (1 - q) + 1 / 2 = E := by
  have h1q : 1 - q ≠ 0 := by linarith
  have hK : c * (1 - q)⁻¹ ≠ 0 := by positivity
  have key : c * (q / (1 - q) ^ 2 + 1 / 2 * (1 - q)⁻¹) = (c * (1 - q)⁻¹) * (q / (1 - q) + 1 / 2) := by
    field_simp
  rw [key, mul_comm E (c * _), mul_right_inj' hK]

lemma equil_iff (E β : ℝ) (hβ : 0 < β) :
    IsEquilibrium oscillatorHamiltonian E β ↔
      Real.exp (-β) / (1 - Real.exp (-β)) + 1 / 2 = E := by
  have hq1 : Real.exp (-β) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have h1q : 0 < 1 - Real.exp (-β) := by linarith
  have hc : 0 < Real.exp (-β / 2) := Real.exp_pos _
  unfold IsEquilibrium
  rw [Z_toReal β hβ, (hasSum_EZ β hβ).tsum_eq, alg1 _ _ _ hc hq1]
  constructor
  · rintro ⟨-, -, -, -, h⟩; exact h
  · intro h
    exact ⟨hβ, by positivity, (hasSum_Z β hβ).summable, (hasSum_EZ β hβ).summable, h⟩

lemma qE_pos (E : ℝ) (hE : 1 / 2 < E) : 0 < (2 * E - 1) / (2 * E + 1) := by
  apply div_pos <;> linarith

lemma qE_lt_one (E : ℝ) (hE : 1 / 2 < E) : (2 * E - 1) / (2 * E + 1) < 1 := by
  rw [div_lt_one (by linarith)]; linarith

lemma equil_at (E : ℝ) (hE : 1 / 2 < E) :
    IsEquilibrium oscillatorHamiltonian E (-Real.log ((2 * E - 1) / (2 * E + 1))) := by
  have hq0 := qE_pos E hE
  have hq1 := qE_lt_one E hE
  have hβ0 : 0 < -Real.log ((2 * E - 1) / (2 * E + 1)) := by
    have := Real.log_neg hq0 hq1; linarith
  have hexp : Real.exp (-(-Real.log ((2 * E - 1) / (2 * E + 1)))) = (2 * E - 1) / (2 * E + 1) := by
    rw [neg_neg, Real.exp_log hq0]
  rw [equil_iff E _ hβ0, hexp]
  have hb : 2 * E + 1 ≠ 0 := by linarith
  have hd : 1 - (2 * E - 1) / (2 * E + 1) = 2 / (2 * E + 1) := by field_simp; ring
  rw [hd]; field_simp; ring

lemma beta_osc (E : ℝ) (hE : 1 / 2 < E) :
    betaAtEnergy oscillatorHamiltonian E = -Real.log ((2 * E - 1) / (2 * E + 1)) := by
  have uniq : ∀ β, IsEquilibrium oscillatorHamiltonian E β →
      β = -Real.log ((2 * E - 1) / (2 * E + 1)) := by
    intro β hβ
    have hβpos : 0 < β := hβ.1
    have h := (equil_iff E β hβpos).1 hβ
    have hq1 : Real.exp (-β) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    have hne : 1 - Real.exp (-β) ≠ 0 := by linarith
    have h2 : Real.exp (-β) = (2 * E - 1) / (2 * E + 1) := by
      rw [eq_div_iff (by linarith)]
      have h3 : Real.exp (-β) = (E - 1 / 2) * (1 - Real.exp (-β)) := by
        have : Real.exp (-β) / (1 - Real.exp (-β)) = E - 1 / 2 := by linarith
        rwa [div_eq_iff hne] at this
      linear_combination 2 * h3
    rw [← h2, Real.log_exp, neg_neg]
  have hex : ∃ β, IsEquilibrium oscillatorHamiltonian E β := ⟨_, equil_at E hE⟩
  unfold betaAtEnergy
  rw [dif_pos hex]
  exact uniq _ (Classical.choose_spec hex)

lemma gibbs_eq (E : ℝ) (hE : 1 / 2 < E) :
    gibbsCoefficients oscillatorHamiltonian E =
      dg (fun n : ℕ => (1 - (2 * E - 1) / (2 * E + 1)) * ((2 * E - 1) / (2 * E + 1)) ^ n) := by
  have hq0 := qE_pos E hE
  have hq1 := qE_lt_one E hE
  have hβ := beta_osc E hE
  have hβpos : 0 < betaAtEnergy oscillatorHamiltonian E := by
    rw [hβ]; have := Real.log_neg hq0 hq1; linarith
  have hexp : Real.exp (-betaAtEnergy oscillatorHamiltonian E) = (2 * E - 1) / (2 * E + 1) := by
    rw [hβ, neg_neg, Real.exp_log hq0]
  unfold gibbsCoefficients dg
  congr 1
  funext n
  rw [Z_toReal _ hβpos, osc_energy, exp_osc, hexp]
  generalize (2 * E - 1) / (2 * E + 1) = q at hq0 hq1 ⊢
  have h1q : 1 - q ≠ 0 := by linarith
  have hc : Real.exp (-betaAtEnergy oscillatorHamiltonian E / 2) ≠ 0 := Real.exp_ne_zero _
  rw [← Complex.ofReal_div]
  congr 1
  field_simp

lemma hasSum_p (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (fun n : ℕ => (1 - q) * q ^ n) 1 := by
  have h1q : 1 - q ≠ 0 := by linarith
  have := (hasSum_geometric_of_lt_one hq0.le hq1).mul_left (1 - q)
  have v : (1 - q) * (1 - q)⁻¹ = 1 := by field_simp
  rw [v] at this; exact this

lemma hasSum_negMulLog_geom (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (fun n : ℕ => Real.negMulLog ((1 - q) * q ^ n))
      (-Real.log (1 - q) - Real.log q * (q / (1 - q))) := by
  have h1q : 0 < 1 - q := by linarith
  have hg := hasSum_geometric_of_lt_one hq0.le hq1
  have hn := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := q)
    (by rw [Real.norm_eq_abs, abs_of_pos hq0]; exact hq1)
  have := (hg.mul_left (-(1 - q) * Real.log (1 - q))).add (hn.mul_left (-(1 - q) * Real.log q))
  have e : (fun n : ℕ => Real.negMulLog ((1 - q) * q ^ n)) =
      (fun n : ℕ => -(1 - q) * Real.log (1 - q) * q ^ n + -(1 - q) * Real.log q * ((n : ℝ) * q ^ n)) := by
    funext n
    rw [Real.negMulLog, Real.log_mul h1q.ne' (pow_pos hq0 n).ne', Real.log_pow]
    ring
  have v : -(1 - q) * Real.log (1 - q) * (1 - q)⁻¹ + -(1 - q) * Real.log q * (q / (1 - q) ^ 2) =
      -Real.log (1 - q) - Real.log q * (q / (1 - q)) := by
    have : (1 - q) ≠ 0 := h1q.ne'
    field_simp
    ring
  rw [e, ← v]; exact this

lemma entropy_formula (E : ℝ) (hE : 1 / 2 < E) :
    -Real.log (1 - (2 * E - 1) / (2 * E + 1)) - Real.log ((2 * E - 1) / (2 * E + 1)) *
        ((2 * E - 1) / (2 * E + 1) / (1 - (2 * E - 1) / (2 * E + 1))) =
      Real.log (Real.sqrt (4 * E ^ 2 - 1) / 2) - E * Real.log ((2 * E - 1) / (2 * E + 1)) := by
  have ha : 0 < 2 * E - 1 := by linarith
  have hb : 0 < 2 * E + 1 := by linarith
  have h1 : 1 - (2 * E - 1) / (2 * E + 1) = 2 / (2 * E + 1) := by field_simp; ring
  have h2 : (2 * E - 1) / (2 * E + 1) / (1 - (2 * E - 1) / (2 * E + 1)) = E - 1 / 2 := by
    rw [h1]; field_simp
  have h4 : 4 * E ^ 2 - 1 = (2 * E - 1) * (2 * E + 1) := by ring
  have hpos : 0 < 4 * E ^ 2 - 1 := by rw [h4]; positivity
  rw [h2, h1, Real.log_div (by norm_num) hb.ne', Real.log_div ha.ne' hb.ne',
    Real.log_div (Real.sqrt_pos.2 hpos).ne' (by norm_num), Real.log_sqrt hpos.le, h4,
    Real.log_mul ha.ne' hb.ne']
  ring

lemma entropy_eq (E : ℝ) (hE : 1 / 2 < E) :
    equilibriumEntropyNats oscillatorHamiltonian E =
      Real.log (Real.sqrt (4 * E ^ 2 - 1) / 2) - E * Real.log ((2 * E - 1) / (2 * E + 1)) := by
  have hq0 := qE_pos E hE
  have hq1 := qE_lt_one E hE
  unfold equilibriumEntropyNats
  rw [gibbs_eq E hE]
  have hS := hasSum_negMulLog_geom _ hq0 hq1
  have h := entropy_dg _ _ (fun n => mul_nonneg (by linarith) (pow_pos hq0 n).le)
    (hasSum_p _ hq0 hq1) hS
  change (QAlgorithms.Papers.Independent.Frontier18.P01.homogeneousEntropy _).toReal = _
  rw [h, ENNReal.toReal_ofReal, entropy_formula E hE]
  have h1 : Real.log (1 - (2 * E - 1) / (2 * E + 1)) < 0 := Real.log_neg (by linarith) (by linarith)
  have h2 : Real.log ((2 * E - 1) / (2 * E + 1)) < 0 := Real.log_neg hq0 hq1
  have h3 : 0 < (2 * E - 1) / (2 * E + 1) / (1 - (2 * E - 1) / (2 * E + 1)) :=
    div_pos hq0 (by linarith)
  nlinarith

lemma gibbs_density (E : ℝ) (hE : 1 / 2 < E) :
    IsDensity (gibbsCoefficients oscillatorHamiltonian E) := by
  have hq0 := qE_pos E hE
  have hq1 := qE_lt_one E hE
  rw [gibbs_eq E hE]
  exact isDensity_dg _ (fun n => mul_nonneg (by linarith) (pow_pos hq0 n).le) (hasSum_p _ hq0 hq1)

end Gc6Osc


noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace Gc6Osc

open QAlgorithms.Papers.Independent.Advance50.P46

lemma beta_bound (E : ℝ) (hE : 1 ≤ E) :
    |-Real.log ((2 * E - 1) / (2 * E + 1)) - 1 / E| ≤ 1 / 2 * (1 / E ^ 3) := by
  have hE0 : 0 < E := by linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 1 / (2 * E) := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have hx1 : x ≤ 1 / 2 := by
    rw [hx, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hq : (2 * E - 1) / (2 * E + 1) = (1 - x) / (1 + x) := by
    rw [hx]; field_simp
  rw [hq, Real.log_div (by linarith) (by linarith)]
  have hA := Real.abs_log_sub_add_sum_range_le (x := x) (by rw [abs_of_pos hx0]; linarith) 2
  have hB := Real.abs_log_sub_add_sum_range_le (x := -x)
    (by rw [abs_neg, abs_of_pos hx0]; linarith) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, abs_of_pos hx0] at hA hB
  norm_num at hA hB
  have h1E : 1 / E = 2 * x := by rw [hx]; field_simp
  have hE3 : 1 / E ^ 3 = 8 * x ^ 3 := by rw [hx]; field_simp; ring
  rw [h1E, hE3]
  have hden : x ^ 3 / (1 - x) ≤ 2 * x ^ 3 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [pow_pos hx0 3]
  obtain ⟨hA1, hA2⟩ := abs_le.mp hA
  obtain ⟨hB1, hB2⟩ := abs_le.mp hB
  rw [abs_le]
  constructor <;> nlinarith

lemma beta_isBigO :
    Asymptotics.IsBigO atTop (fun E : ℝ => betaAtEnergy oscillatorHamiltonian E - 1 / E)
      (fun E : ℝ => 1 / E ^ 3) := by
  refine Asymptotics.IsBigO.of_bound (1 / 2) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with E hE
  have hE0 : (0 : ℝ) < 1 / E ^ 3 := by positivity
  rw [beta_osc E (by linarith), Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hE0]
  exact beta_bound E hE

lemma log_sqrt_eq (E : ℝ) (hE : 1 ≤ E) :
    Real.log (Real.sqrt (4 * E ^ 2 - 1) / 2) =
      Real.log E + 1 / 2 * Real.log (1 - 1 / (4 * E ^ 2)) := by
  have hE0 : 0 < E := by linarith
  have h1 : 0 < 1 - 1 / (4 * E ^ 2) := by
    have : 1 / (4 * E ^ 2) < 1 := by rw [div_lt_one (by positivity)]; nlinarith
    linarith
  have hy : 4 * E ^ 2 - 1 = 4 * E ^ 2 * (1 - 1 / (4 * E ^ 2)) := by field_simp
  have hpos : 0 < 4 * E ^ 2 - 1 := by nlinarith
  rw [Real.log_div (Real.sqrt_pos.2 hpos).ne' (by norm_num), Real.log_sqrt hpos.le, hy,
    Real.log_mul (by positivity) h1.ne', Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [h4]; push_cast; ring

lemma tendsto_Ebeta :
    Tendsto (fun E : ℝ => E * (-Real.log ((2 * E - 1) / (2 * E + 1)))) atTop (𝓝 1) := by
  have hb : Tendsto (fun E : ℝ => 1 / 2 * (1 / E ^ 2)) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop (α := ℝ) (n := 2) two_ne_zero).const_div_atTop 1
    have h2 := h.const_mul (1 / 2)
    rw [mul_zero] at h2
    exact h2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun E => norm_nonneg _) ?_ hb
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with E hE
  have hE0 : 0 < E := by linarith
  have h := beta_bound E hE
  rw [Real.norm_eq_abs]
  have e : E * (-Real.log ((2 * E - 1) / (2 * E + 1))) - 1 =
      E * (-Real.log ((2 * E - 1) / (2 * E + 1)) - 1 / E) := by field_simp
  rw [e, abs_mul, abs_of_pos hE0]
  calc E * |-Real.log ((2 * E - 1) / (2 * E + 1)) - 1 / E| ≤ E * (1 / 2 * (1 / E ^ 3)) := by
        gcongr
    _ = 1 / 2 * (1 / E ^ 2) := by field_simp

lemma tendsto_logterm :
    Tendsto (fun E : ℝ => 1 / 2 * Real.log (1 - 1 / (4 * E ^ 2))) atTop (𝓝 0) := by
  have h0 : Tendsto (fun E : ℝ => 1 / (4 * E ^ 2)) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop (α := ℝ) (n := 2) two_ne_zero).const_mul_atTop
      (by norm_num : (0 : ℝ) < 4)).const_div_atTop 1
    exact this
  have h1 : Tendsto (fun E : ℝ => 1 - 1 / (4 * E ^ 2)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  have := ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).const_mul (1 / 2)
  simpa using this

lemma entropy_tendsto :
    Tendsto (fun E => equilibriumEntropyNats oscillatorHamiltonian E / Real.log E)
      atTop (𝓝 (1 : ℝ)) := by
  have hS : ∀ E : ℝ, 1 < E → equilibriumEntropyNats oscillatorHamiltonian E / Real.log E =
      1 + (1 / 2 * Real.log (1 - 1 / (4 * E ^ 2)) +
        E * (-Real.log ((2 * E - 1) / (2 * E + 1)))) / Real.log E := by
    intro E hE
    rw [entropy_eq E (by linarith), log_sqrt_eq E hE.le]
    have hl : 0 < Real.log E := Real.log_pos hE
    field_simp
    ring
  have hlim := tendsto_logterm.add tendsto_Ebeta
  have := (hlim.div_atTop Real.tendsto_log_atTop).const_add 1
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with E hE
  rw [hS E hE]

end Gc6Osc


noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace Gc6Osc

open QAlgorithms.Papers.Independent.Advance50.P46

/-! ## Pair counts for the oscillator -/

def Tset (m : ℕ) : Finset (ℕ × ℕ) := (Finset.range (m + 1)).biUnion Finset.HasAntidiagonal.antidiagonal

lemma mem_Tset (m : ℕ) (p : ℕ × ℕ) : p ∈ Tset m ↔ p.1 + p.2 ≤ m := by
  simp only [Tset, Finset.mem_biUnion, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal]
  constructor
  · rintro ⟨a, ha, h⟩; omega
  · intro h; exact ⟨p.1 + p.2, by omega, rfl⟩

lemma cond_iff (L : ℝ) (hL : 1 ≤ L) (p : ℕ × ℕ) :
    oscillatorHamiltonian.energy p.1 + oscillatorHamiltonian.energy p.2 ≤ L ↔
      p.1 + p.2 ≤ ⌊L - 1⌋₊ := by
  rw [Nat.le_floor_iff (by linarith), osc_energy, osc_energy]
  push_cast
  constructor <;> intro h <;> linarith

lemma tsum_pair (f : ℕ × ℕ → ℝ) (L : ℝ) (hL : 1 ≤ L) :
    (∑' p : ℕ × ℕ, if oscillatorHamiltonian.energy p.1 + oscillatorHamiltonian.energy p.2 ≤ L
      then f p else 0) =
      ∑ s ∈ Finset.range (⌊L - 1⌋₊ + 1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal s, f p := by
  rw [tsum_eq_sum (s := Tset ⌊L - 1⌋₊)]
  · rw [Tset, Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro s hs
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.mem_range] at hs
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [if_pos ((cond_iff L hL p).2 (by omega))]
    · intro a _ b _ hab
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p ha hb
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at ha hb
      omega
  · intro p hp
    rw [if_neg]
    rw [cond_iff L hL, ← mem_Tset]
    exact hp

lemma sumHalf (n : ℕ) : ∑ k ∈ Finset.range n, ((k : ℝ) + 1 / 2) = (n : ℝ) ^ 2 / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma layerU (s : ℕ) : ∑ k ∈ Finset.range (s + 1), ((k : ℝ) + 1 / 2) ^ 2 =
    ((s : ℝ) + 1) * (2 * s + 1) * (2 * s + 3) / 12 := by
  induction s with
  | zero => norm_num
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma layerD (s : ℕ) : ∑ k ∈ Finset.range (s + 1), ((k : ℝ) + 1 / 2) * (((s - k : ℕ) : ℝ) + 1 / 2) =
    ((s : ℝ) + 1) * (2 * (s : ℝ) ^ 2 + 4 * s + 3) / 12 := by
  have h : ∀ k ∈ Finset.range (s + 1), ((k : ℝ) + 1 / 2) * (((s - k : ℕ) : ℝ) + 1 / 2) =
      ((s : ℝ) + 1) * ((k : ℝ) + 1 / 2) - ((k : ℝ) + 1 / 2) ^ 2 := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Nat.cast_sub (by omega)]
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, ← Finset.mul_sum, sumHalf, layerU]
  push_cast
  ring

def uS (s : ℕ) : ℝ := ((s : ℝ) + 1) * (2 * s + 1) * (2 * s + 3) / 12
def dS (s : ℕ) : ℝ := ((s : ℝ) + 1) * (2 * (s : ℝ) ^ 2 + 4 * s + 3) / 12

lemma up_eq (L : ℝ) (hL : 1 ≤ L) :
    pairCountUp oscillatorHamiltonian L = ∑ s ∈ Finset.range (⌊L - 1⌋₊ + 1), uS s := by
  unfold pairCountUp
  rw [tsum_pair (fun p => (oscillatorHamiltonian.energy p.1) ^ 2) L hL]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [osc_energy]
  rw [layerU]; rfl

lemma down_eq (L : ℝ) (hL : 1 ≤ L) :
    pairCountDown oscillatorHamiltonian L = ∑ s ∈ Finset.range (⌊L - 1⌋₊ + 1), dS s := by
  unfold pairCountDown
  rw [tsum_pair (fun p => oscillatorHamiltonian.energy p.1 * oscillatorHamiltonian.energy p.2) L hL]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [osc_energy]
  rw [layerD]; rfl

lemma up_down (m : ℕ) :
    ∑ s ∈ Finset.range (m + 1), uS s =
      2 * ∑ s ∈ Finset.range (m + 1), dS s - ((m : ℝ) + 1) * ((m : ℝ) + 2) / 8 := by
  induction m with
  | zero => simp [uS, dS]; norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ uS (n + 1), Finset.sum_range_succ dS (n + 1), ih]
    generalize ∑ s ∈ Finset.range (n + 1), dS s = T
    simp only [uS, dS]
    push_cast
    ring

lemma down_ge (m : ℕ) : ((m : ℝ) + 1) ^ 3 / 6 ≤ ∑ s ∈ Finset.range (m + 1), dS s := by
  have hnn : ∀ s ∈ Finset.range (m + 1), 0 ≤ dS s := by
    intro s _; unfold dS; positivity
  have h1 := Finset.single_le_sum hnn (Finset.self_mem_range_succ m)
  have h2 : ((m : ℝ) + 1) ^ 3 / 6 ≤ dS m := by
    unfold dS
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith [sq_nonneg ((m : ℝ) + 1)]
  linarith

lemma ratio_bound (L : ℝ) (hL : 2 ≤ L) :
    |pairCountUp oscillatorHamiltonian L / pairCountDown oscillatorHamiltonian L - 2| ≤
      3 / (2 * (L - 1)) := by
  rw [up_eq L (by linarith), down_eq L (by linarith), up_down]
  obtain ⟨m, hm⟩ : ∃ m, m = ⌊L - 1⌋₊ := ⟨_, rfl⟩
  rw [← hm]
  have hmL : L - 1 < (m : ℝ) + 1 := by rw [hm]; exact Nat.lt_floor_add_one _
  generalize hD : ∑ s ∈ Finset.range (m + 1), dS s = D
  have hDge : ((m : ℝ) + 1) ^ 3 / 6 ≤ D := hD ▸ down_ge m
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hDge
  have e : (2 * D - ((m : ℝ) + 1) * ((m : ℝ) + 2) / 8) / D - 2 =
      -(((m : ℝ) + 1) * ((m : ℝ) + 2) / (8 * D)) := by
    field_simp; ring
  rw [e, abs_neg, abs_of_nonneg (by positivity)]
  have hL1 : 0 < L - 1 := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc ((m : ℝ) + 1) * ((m : ℝ) + 2) * (2 * (L - 1))
      ≤ ((m : ℝ) + 1) * ((m : ℝ) + 2) * (2 * ((m : ℝ) + 1)) := by gcongr
    _ ≤ 4 * ((m : ℝ) + 1) ^ 3 := by nlinarith [mul_nonneg hm0 (sq_nonneg ((m : ℝ) + 1))]
    _ ≤ 3 * (8 * D) := by linarith

lemma pair_ratio : HasPairRatio oscillatorHamiltonian 2 := by
  refine ⟨by norm_num, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : Tendsto (fun L : ℝ => 3 / (2 * (L - 1))) atTop (𝓝 0) := by
    apply Filter.Tendsto.const_div_atTop
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨b / 2 + 1, fun L hL => by linarith⟩
  refine squeeze_zero' (Eventually.of_forall fun L => norm_nonneg _) ?_ hb
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with L hL
  rw [Real.norm_eq_abs]
  exact ratio_bound L hL

end Gc6Osc

noncomputable section



open MeasureTheory Filter

open scoped ENNReal NNReal Topology BigOperators Matrix.Norms.L2Operator

open QAlgorithms.Papers.Independent.Advance50.P46

open QAlgorithms.RealRegisters (Hilbert)

open QAlgorithms.Papers.Independent.Bridge50.P23 (energyMagnitude numberEnergy)

open QAlgorithms.Papers.Independent.Dependency50.P33
  (State IsDensity IsTraceClass traceSize rankOne tensorApply productCoeff IsBarycenter)

attribute [local instance] Classical.propDecidable Classical.decEq

export QAlgorithms.Papers.Independent.Claimed50.P39 (g)

theorem solution :
    HasPairRatio oscillatorHamiltonian 2 ∧ entropyExponent 2 = 1 ∧
    Tendsto (fun E => equilibriumEntropyNats oscillatorHamiltonian E / Real.log E)
      atTop (𝓝 (1 : ℝ)) := by
  refine ⟨Gc6Osc.pair_ratio, ?_, Gc6Osc.entropy_tendsto⟩
  unfold entropyExponent
  norm_num

end
