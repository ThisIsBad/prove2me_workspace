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

namespace Gc6Gibbs

open QAlgorithms.Papers.Independent.Advance50.P46

variable {I : Type} (H : Spectral.Hamiltonian I)

def Zf (β : ℝ) : ℝ := ∑' i, Real.exp (-β * H.energy i)
def Nf (β : ℝ) : ℝ := ∑' i, H.energy i * Real.exp (-β * H.energy i)
def Uf (β : ℝ) : ℝ := Nf H β / Zf H β

lemma summable_w (hG : H.gibbs) {β : ℝ} (hβ : 0 < β) :
    Summable (fun i => Real.exp (-β * H.energy i)) := by
  have h := ENNReal.summable_toReal (hG β hβ).ne
  simpa [ENNReal.toReal_ofReal (Real.exp_pos _).le] using h

lemma abs_mul_exp_le (β lower x : ℝ) (hβ : 0 < β) (hx : lower ≤ x) :
    |x| * Real.exp (-β * x) ≤
      (2 / β + |lower| * Real.exp (β / 2 * |lower|)) * Real.exp (-(β / 2) * x) := by
  have hsplit : Real.exp (-β * x) = Real.exp (-(β / 2) * x) * Real.exp (-(β / 2) * x) := by
    rw [← Real.exp_add]; ring_nf
  rw [hsplit, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h]
    have h1 : β / 2 * x + 1 ≤ Real.exp (β / 2 * x) := Real.add_one_le_exp _
    have h2 : x * Real.exp (-(β / 2) * x) ≤ 2 / β := by
      rw [show -(β / 2) * x = -(β / 2 * x) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_le_div_iff₀ (Real.exp_pos _) hβ]
      nlinarith
    have h3 : 0 ≤ |lower| * Real.exp (β / 2 * |lower|) := by positivity
    linarith
  · rw [abs_of_neg h]
    have h1 : -x ≤ |lower| := by have := neg_le_abs lower; linarith
    have h2 : Real.exp (-(β / 2) * x) ≤ Real.exp (β / 2 * |lower|) := by
      apply Real.exp_le_exp.2; nlinarith
    have h3 : 0 ≤ 2 / β := by positivity
    calc -x * Real.exp (-(β / 2) * x) ≤ |lower| * Real.exp (β / 2 * |lower|) := by
          apply mul_le_mul h1 h2 (Real.exp_pos _).le (abs_nonneg _)
      _ ≤ _ := by linarith

lemma summable_absE (hG : H.gibbs) {β : ℝ} (hβ : 0 < β) :
    Summable (fun i => |H.energy i| * Real.exp (-β * H.energy i)) :=
  Summable.of_nonneg_of_le (fun i => by positivity)
    (fun i => abs_mul_exp_le β H.lower _ hβ (H.bounded_below i))
    ((summable_w H hG (half_pos hβ)).mul_left _)

lemma summable_N (hG : H.gibbs) {β : ℝ} (hβ : 0 < β) :
    Summable (fun i => H.energy i * Real.exp (-β * H.energy i)) := by
  apply Summable.of_norm
  have : (fun i => ‖H.energy i * Real.exp (-β * H.energy i)‖) =
      (fun i => |H.energy i| * Real.exp (-β * H.energy i)) := by
    funext i; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [this]; exact summable_absE H hG hβ

lemma Zf_pos [Nonempty I] (hG : H.gibbs) {β : ℝ} (hβ : 0 < β) : 0 < Zf H β := by
  obtain ⟨i0⟩ : Nonempty I := inferInstance
  exact (summable_w H hG hβ).tsum_pos (fun i => (Real.exp_pos _).le) i0 (Real.exp_pos _)

lemma trace_toReal (hG : H.gibbs) {β : ℝ} (hβ : 0 < β) :
    (spectralThermalTrace H β).toReal = Zf H β := by
  unfold spectralThermalTrace Zf
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => (Real.exp_pos _).le) (summable_w H hG hβ),
    ENNReal.toReal_ofReal (tsum_nonneg (fun i => (Real.exp_pos _).le))]

lemma equil_iff' [Nonempty I] (hG : H.gibbs) (E β : ℝ) (hβ : 0 < β) :
    IsEquilibrium H E β ↔ Nf H β = E * Zf H β := by
  unfold IsEquilibrium
  rw [trace_toReal H hG hβ]
  constructor
  · rintro ⟨-, -, -, -, h⟩; exact h
  · intro h
    exact ⟨hβ, Zf_pos H hG hβ, summable_w H hG hβ, summable_N H hG hβ, h⟩

lemma equil_iff_U [Nonempty I] (hG : H.gibbs) (E β : ℝ) (hβ : 0 < β) :
    IsEquilibrium H E β ↔ Uf H β = E := by
  rw [equil_iff' H hG E β hβ, Uf, div_eq_iff (Zf_pos H hG hβ).ne']

lemma finite_level (hG : H.gibbs) (c : ℝ) : {i | H.energy i ≤ c}.Finite := by
  have hs := summable_w H hG one_pos
  have h := hs.tendsto_cofinite_zero.eventually (gt_mem_nhds (Real.exp_pos (-c)))
  rw [Filter.eventually_cofinite] at h
  refine h.subset ?_
  intro i hi
  simp only [Set.mem_setOf_eq, not_lt] at hi ⊢
  apply Real.exp_le_exp.2
  linarith

lemma exists_ground [Nonempty I] (hG : H.gibbs) : ∃ i0, ∀ i, H.energy i0 ≤ H.energy i := by
  obtain ⟨j⟩ : Nonempty I := inferInstance
  have hf := finite_level H hG (H.energy j)
  obtain ⟨i0, hi0, hmin⟩ := hf.toFinset.exists_min_image H.energy ⟨j, by simp⟩
  refine ⟨i0, fun i => ?_⟩
  by_cases h : H.energy i ≤ H.energy j
  · exact hmin i (by simp [h])
  · simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hi0
    linarith

lemma ground_eq (i0 : I) (h0 : ∀ i, H.energy i0 ≤ H.energy i) :
    semiboundedGroundEnergy H = H.energy i0 := by
  unfold semiboundedGroundEnergy QAlgorithms.Papers.Independent.Support50.P18.spectralGround
  rw [show sInf _ = H.energy i0 - H.lower from ?_]
  · ring
  apply IsLeast.csInf_eq
  refine ⟨⟨i0, rfl⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  change H.energy i0 - H.lower ≤ H.energy i - H.lower
  linarith [h0 i]

/-! ## Strict monotonicity -/

lemma k_nonneg (x y β1 β2 : ℝ) (h12 : β1 < β2) :
    0 ≤ (x - y) * (Real.exp (-β1 * x) * Real.exp (-β2 * y) -
      Real.exp (-β1 * y) * Real.exp (-β2 * x)) := by
  rw [← Real.exp_add, ← Real.exp_add]
  rcases lt_trichotomy x y with h | h | h
  · apply mul_nonneg_of_nonpos_of_nonpos (by linarith)
    rw [sub_nonpos]; apply Real.exp_le_exp.2
    nlinarith [mul_pos (sub_pos.2 h12) (sub_pos.2 h)]
  · subst h; simp
  · apply mul_nonneg (by linarith)
    rw [sub_nonneg]; apply Real.exp_le_exp.2
    nlinarith [mul_pos (sub_pos.2 h12) (sub_pos.2 h)]

lemma k_pos (x y β1 β2 : ℝ) (h12 : β1 < β2) (hxy : x ≠ y) :
    0 < (x - y) * (Real.exp (-β1 * x) * Real.exp (-β2 * y) -
      Real.exp (-β1 * y) * Real.exp (-β2 * x)) := by
  rw [← Real.exp_add, ← Real.exp_add]
  rcases lt_or_gt_of_ne hxy with h | h
  · apply mul_pos_of_neg_of_neg (by linarith)
    rw [sub_neg]; apply Real.exp_lt_exp.2
    nlinarith [mul_pos (sub_pos.2 h12) (sub_pos.2 h)]
  · apply mul_pos (by linarith)
    rw [sub_pos]; apply Real.exp_lt_exp.2
    nlinarith [mul_pos (sub_pos.2 h12) (sub_pos.2 h)]

lemma norm_w (β : ℝ) (x : ℝ) : ‖Real.exp (-β * x)‖ = Real.exp (-β * x) := by
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

lemma norm_Ew (β : ℝ) (x : ℝ) : ‖x * Real.exp (-β * x)‖ = |x| * Real.exp (-β * x) := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]

lemma swap_facts (h : I × I → ℝ) (sh : Summable h) :
    Summable (fun z : I × I => h z.swap) ∧ ∑' z : I × I, h z.swap = ∑' z, h z :=
  ⟨(Equiv.prodComm I I).summable_iff.2 sh, (Equiv.prodComm I I).tsum_eq h⟩

lemma double_sum (h k : I × I → ℝ) (sh : Summable h) (hk : ∀ z, h z + h z.swap = k z) :
    Summable k ∧ 2 * ∑' z, h z = ∑' z, k z := by
  obtain ⟨shs, eswap⟩ := swap_facts h sh
  have sk : Summable k := by
    have := sh.add shs
    simp only [hk] at this
    exact this
  refine ⟨sk, ?_⟩
  calc 2 * ∑' z, h z = ∑' z, h z + ∑' z : I × I, h z.swap := by rw [eswap, two_mul]
    _ = ∑' z : I × I, (h z + h z.swap) := (sh.tsum_add shs).symm
    _ = ∑' z, k z := tsum_congr hk

lemma cross_general (a b e : I → ℝ) (sa : Summable (fun i => ‖a i‖))
    (sb : Summable (fun i => ‖b i‖)) (sEa : Summable (fun i => ‖e i * a i‖))
    (sEb : Summable (fun i => ‖e i * b i‖)) :
    Summable (fun z : I × I => (e z.1 - e z.2) * (a z.1 * b z.2 - a z.2 * b z.1)) ∧
    2 * ((∑' i, e i * a i) * (∑' i, b i) - (∑' i, e i * b i) * (∑' i, a i)) =
      ∑' z : I × I, (e z.1 - e z.2) * (a z.1 * b z.2 - a z.2 * b z.1) := by
  have e1 : (∑' i, e i * a i) * (∑' i, b i) = ∑' z : I × I, (e z.1 * a z.1) * b z.2 :=
    tsum_mul_tsum_of_summable_norm sEa sb
  have e2 : (∑' i, e i * b i) * (∑' i, a i) = ∑' z : I × I, a z.1 * (e z.2 * b z.2) := by
    rw [mul_comm]; exact tsum_mul_tsum_of_summable_norm sa sEb
  have s1 : Summable (fun z : I × I => (e z.1 * a z.1) * b z.2) :=
    summable_mul_of_summable_norm sEa sb
  have s2 : Summable (fun z : I × I => a z.1 * (e z.2 * b z.2)) :=
    summable_mul_of_summable_norm sa sEb
  have t1 : (∑' z : I × I, (e z.1 * a z.1) * b z.2) - ∑' z : I × I, a z.1 * (e z.2 * b z.2) =
      ∑' z : I × I, ((e z.1 * a z.1) * b z.2 - a z.1 * (e z.2 * b z.2)) := (s1.tsum_sub s2).symm
  obtain ⟨sk, hk⟩ := double_sum (fun z : I × I => (e z.1 * a z.1) * b z.2 - a z.1 * (e z.2 * b z.2))
    (fun z : I × I => (e z.1 - e z.2) * (a z.1 * b z.2 - a z.2 * b z.1)) (s1.sub s2)
    (fun z => by simp only [Prod.fst_swap, Prod.snd_swap]; ring)
  refine ⟨sk, ?_⟩
  rw [e1, e2, t1]
  exact hk

lemma cross_pos [Infinite I] (hG : H.gibbs) {β1 β2 : ℝ} (h1 : 0 < β1) (h12 : β1 < β2) :
    Nf H β2 * Zf H β1 < Nf H β1 * Zf H β2 := by
  have h2 : 0 < β2 := lt_trans h1 h12
  have sa : Summable (fun i => ‖Real.exp (-β1 * H.energy i)‖) := by
    simp only [norm_w]; exact summable_w H hG h1
  have sb : Summable (fun i => ‖Real.exp (-β2 * H.energy i)‖) := by
    simp only [norm_w]; exact summable_w H hG h2
  have sEa : Summable (fun i => ‖H.energy i * Real.exp (-β1 * H.energy i)‖) := by
    simp only [norm_Ew]; exact summable_absE H hG h1
  have sEb : Summable (fun i => ‖H.energy i * Real.exp (-β2 * H.energy i)‖) := by
    simp only [norm_Ew]; exact summable_absE H hG h2
  obtain ⟨sk, hk⟩ := cross_general (fun i => Real.exp (-β1 * H.energy i))
    (fun i => Real.exp (-β2 * H.energy i)) H.energy sa sb sEa sEb
  obtain ⟨i0, hi0⟩ := exists_ground H hG
  obtain ⟨j, hj⟩ := (finite_level H hG (H.energy i0)).exists_notMem
  simp only [Set.mem_setOf_eq, not_le] at hj
  have kpos := sk.tsum_pos (fun z => k_nonneg _ _ _ _ h12) (j, i0) (k_pos _ _ _ _ h12 (ne_of_gt hj))
  unfold Nf Zf
  linarith

lemma U_strictAnti [Infinite I] (hG : H.gibbs) {β1 β2 : ℝ} (h1 : 0 < β1) (h12 : β1 < β2) :
    Uf H β2 < Uf H β1 := by
  have h2 : 0 < β2 := lt_trans h1 h12
  unfold Uf
  rw [div_lt_div_iff₀ (Zf_pos H hG h2) (Zf_pos H hG h1)]
  exact cross_pos H hG h1 h12

lemma U_anti [Infinite I] (hG : H.gibbs) {β1 β2 : ℝ} (h1 : 0 < β1) (h12 : β1 ≤ β2) :
    Uf H β2 ≤ Uf H β1 := by
  rcases h12.lt_or_eq with h | h
  · exact (U_strictAnti H hG h1 h).le
  · rw [h]

end Gc6Gibbs


noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace Gc6Gibbs

open QAlgorithms.Papers.Independent.Advance50.P46
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity IsTraceClass NuclearExpansion)

attribute [local instance] Classical.propDecidable

variable {I : Type} (H : Spectral.Hamiltonian I)

/-! ## Continuity -/

lemma w_bound (lower x a b β : ℝ) (hx : lower ≤ x) (hβ : β ∈ Set.Icc a b) :
    Real.exp (-β * x) ≤ Real.exp ((b - a) * |lower|) * Real.exp (-a * x) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have h1 : -x ≤ |lower| := by have := neg_le_abs lower; linarith
  obtain ⟨hβa, hβb⟩ := hβ
  nlinarith [mul_nonneg (sub_nonneg.2 hβa) (by linarith : 0 ≤ |lower| + x),
    mul_nonneg (sub_nonneg.2 hβb) (abs_nonneg lower)]

lemma contOn_Z (hG : H.gibbs) {a b : ℝ} (ha : 0 < a) : ContinuousOn (Zf H) (Set.Icc a b) := by
  unfold Zf
  refine continuousOn_tsum (f := fun i β => Real.exp (-β * H.energy i))
    (u := fun i => Real.exp ((b - a) * |H.lower|) * Real.exp (-a * H.energy i))
    (fun i => ?_) ((summable_w H hG ha).mul_left _) (fun i β hβ => ?_)
  · exact (by fun_prop : Continuous fun β : ℝ => Real.exp (-β * H.energy i)).continuousOn
  · rw [norm_w]; exact w_bound _ _ _ _ _ (H.bounded_below i) hβ

lemma contOn_N (hG : H.gibbs) {a b : ℝ} (ha : 0 < a) : ContinuousOn (Nf H) (Set.Icc a b) := by
  unfold Nf
  refine continuousOn_tsum (f := fun i β => H.energy i * Real.exp (-β * H.energy i))
    (u := fun i => Real.exp ((b - a) * |H.lower|) * (|H.energy i| * Real.exp (-a * H.energy i)))
    (fun i => ?_) ((summable_absE H hG ha).mul_left _) (fun i β hβ => ?_)
  · exact (by fun_prop : Continuous fun β : ℝ => H.energy i * Real.exp (-β * H.energy i)).continuousOn
  · rw [norm_Ew]
    have := w_bound _ _ _ _ _ (H.bounded_below i) hβ
    calc |H.energy i| * Real.exp (-β * H.energy i)
        ≤ |H.energy i| * (Real.exp ((b - a) * |H.lower|) * Real.exp (-a * H.energy i)) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = _ := by ring

lemma contOn_U [Nonempty I] (hG : H.gibbs) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (Uf H) (Set.Icc a b) := by
  unfold Uf
  exact (contOn_N H hG ha).div (contOn_Z H hG ha)
    (fun β hβ => (Zf_pos H hG (lt_of_lt_of_le ha hβ.1)).ne')

/-! ## High and low temperature -/

lemma U_large [Infinite I] (hG : H.gibbs) (M : ℝ) : ∃ β, 0 < β ∧ M < Uf H β := by
  obtain ⟨K, hK⟩ : ∃ K, K = |H.lower - M| := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; exact abs_nonneg _
  obtain ⟨F, hF⟩ : ∃ F : Finset I, ∀ i, i ∈ F ↔ H.energy i ≤ M + 1 :=
    ⟨(finite_level H hG (M + 1)).toFinset, fun i => by simp⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (F.card : ℝ) * Real.exp |H.lower| := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp 1 * ((1 + K) * A))
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq I n
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 1 + ∑ i ∈ S, |H.energy i| := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by
    have := Finset.sum_nonneg (fun i (_ : i ∈ S) => abs_nonneg (H.energy i)); linarith
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 1 / R := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hβ1 : β ≤ 1 := by rw [hβ, div_le_one (by linarith)]; exact hR1
  refine ⟨β, hβ0, ?_⟩
  have hZpos := Zf_pos H hG hβ0
  have sw := summable_w H hG hβ0
  have hZS : (n : ℝ) * Real.exp (-1) ≤ Zf H β := by
    have h1 : ∀ i ∈ S, Real.exp (-1) ≤ Real.exp (-β * H.energy i) := by
      intro i hi
      apply Real.exp_le_exp.2
      have ha : |H.energy i| ≤ R - 1 := by
        have := Finset.single_le_sum (fun j (_ : j ∈ S) => abs_nonneg (H.energy j)) hi
        linarith
      have hb : β * |H.energy i| ≤ 1 := by
        rw [hβ, div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]; linarith
      have := mul_le_mul_of_nonneg_left (le_abs_self (H.energy i)) hβ0.le
      linarith
    have h2 : ∑ i ∈ S, Real.exp (-1) ≤ ∑ i ∈ S, Real.exp (-β * H.energy i) := Finset.sum_le_sum h1
    rw [Finset.sum_const, hS, nsmul_eq_mul] at h2
    have h3 := sw.sum_le_tsum S (fun i _ => (Real.exp_pos _).le)
    unfold Zf; linarith
  have hFw : ∑ i ∈ F, Real.exp (-β * H.energy i) ≤ A := by
    have : ∀ i ∈ F, Real.exp (-β * H.energy i) ≤ Real.exp |H.lower| := by
      intro i _
      apply Real.exp_le_exp.2
      have h1 := H.bounded_below i
      have h2 := neg_abs_le H.lower
      nlinarith [abs_nonneg H.lower]
    calc ∑ i ∈ F, Real.exp (-β * H.energy i) ≤ ∑ i ∈ F, Real.exp |H.lower| :=
          Finset.sum_le_sum this
      _ = A := by rw [Finset.sum_const, nsmul_eq_mul, hA]
  have hpt : ∀ i, Real.exp (-β * H.energy i) -
      (1 + K) * (if i ∈ F then Real.exp (-β * H.energy i) else 0) ≤
      (H.energy i - M) * Real.exp (-β * H.energy i) := by
    intro i
    have hw := Real.exp_pos (-β * H.energy i)
    by_cases hi : i ∈ F
    · rw [if_pos hi]
      have : -K ≤ H.energy i - M := by
        have := neg_abs_le (H.lower - M); have := H.bounded_below i; rw [hK]; linarith
      nlinarith
    · rw [if_neg hi]
      have : M + 1 < H.energy i := by rw [hF] at hi; push_neg at hi; exact hi
      nlinarith
  have sind : Summable (fun i => if i ∈ F then Real.exp (-β * H.energy i) else 0) :=
    summable_of_ne_finset_zero (s := F) (fun i hi => if_neg hi)
  have hind : ∑' i, (if i ∈ F then Real.exp (-β * H.energy i) else 0) =
      ∑ i ∈ F, Real.exp (-β * H.energy i) := by
    rw [tsum_eq_sum (s := F) (fun i hi => if_neg hi)]
    exact Finset.sum_congr rfl (fun i hi => if_pos hi)
  have sL : Summable (fun i => Real.exp (-β * H.energy i) -
      (1 + K) * (if i ∈ F then Real.exp (-β * H.energy i) else 0)) := sw.sub (sind.mul_left _)
  have eR : (fun i => (H.energy i - M) * Real.exp (-β * H.energy i)) =
      (fun i => H.energy i * Real.exp (-β * H.energy i) - M * Real.exp (-β * H.energy i)) := by
    funext i; ring
  have sR : Summable (fun i => (H.energy i - M) * Real.exp (-β * H.energy i)) := by
    rw [eR]; exact (summable_N H hG hβ0).sub (sw.mul_left M)
  have hle := Summable.tsum_le_tsum hpt sL sR
  rw [sw.tsum_sub (sind.mul_left _), tsum_mul_left, hind, eR,
    (summable_N H hG hβ0).tsum_sub (sw.mul_left M), tsum_mul_left] at hle
  have hn' : (1 + K) * A < (n : ℝ) * Real.exp (-1) := by
    have he : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    have hpos : 0 < Real.exp (-1) := Real.exp_pos _
    nlinarith
  unfold Uf
  rw [lt_div_iff₀ hZpos]
  unfold Zf Nf at *
  nlinarith

lemma U_small [Nonempty I] (hG : H.gibbs) (i0 : I) (hi0 : ∀ i, H.energy i0 ≤ H.energy i)
    (E : ℝ) (hE : H.energy i0 < E) : ∃ β, 0 < β ∧ Uf H β < E := by
  obtain ⟨g, hg⟩ : ∃ g, g = H.energy i0 := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = E - g := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε, hg]; linarith
  have sd : Summable (fun i => (H.energy i - g) * Real.exp (-(H.energy i - g))) := by
    have e : (fun i => (H.energy i - g) * Real.exp (-(H.energy i - g))) = fun i =>
        Real.exp g * (H.energy i * Real.exp (-1 * H.energy i)) -
          g * Real.exp g * Real.exp (-1 * H.energy i) := by
      funext i; rw [show -(H.energy i - g) = g + (-1 * H.energy i) by ring, Real.exp_add]; ring
    rw [e]
    exact ((summable_N H hG one_pos).mul_left _).sub ((summable_w H hG one_pos).mul_left _)
  obtain ⟨C, hC⟩ : ∃ C, C = ∑' i, (H.energy i - g) * Real.exp (-(H.energy i - g)) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hC]
    exact tsum_nonneg (fun i => mul_nonneg (by rw [hg]; linarith [hi0 i]) (Real.exp_pos _).le)
  obtain ⟨y, hy⟩ : ∃ y, y = 2 * (C + 1) / ε := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; positivity
  obtain ⟨β, hβ⟩ : ∃ β, β = 1 + 2 * y / ε := ⟨_, rfl⟩
  have hβ1 : 1 ≤ β := by have : 0 < 2 * y / ε := by positivity
                         linarith
  have hβ0 : 0 < β := by linarith
  refine ⟨β, hβ0, ?_⟩
  have hdecay : (β - 1) * (ε / 2) = y := by rw [hβ]; field_simp; ring
  have hpt : ∀ i, (H.energy i - g) * Real.exp (-β * H.energy i) ≤
      ε / 2 * Real.exp (-β * H.energy i) +
        Real.exp (-β * g) * Real.exp (-y) * ((H.energy i - g) * Real.exp (-(H.energy i - g))) := by
    intro i
    have hd0 : 0 ≤ H.energy i - g := by rw [hg]; linarith [hi0 i]
    have hw := Real.exp_pos (-β * H.energy i)
    by_cases hd : H.energy i - g ≤ ε / 2
    · have : 0 ≤ Real.exp (-β * g) * Real.exp (-y) *
          ((H.energy i - g) * Real.exp (-(H.energy i - g))) := by positivity
      nlinarith
    · push_neg at hd
      have key : Real.exp (-β * H.energy i) ≤
          Real.exp (-β * g) * Real.exp (-y) * Real.exp (-(H.energy i - g)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.2
        nlinarith [mul_le_mul_of_nonneg_left hd.le (by linarith : (0 : ℝ) ≤ β - 1)]
      have : 0 ≤ ε / 2 * Real.exp (-β * H.energy i) := by positivity
      calc (H.energy i - g) * Real.exp (-β * H.energy i)
          ≤ (H.energy i - g) * (Real.exp (-β * g) * Real.exp (-y) *
              Real.exp (-(H.energy i - g))) := mul_le_mul_of_nonneg_left key hd0
        _ = Real.exp (-β * g) * Real.exp (-y) *
              ((H.energy i - g) * Real.exp (-(H.energy i - g))) := by ring
        _ ≤ _ := by linarith
  have sw := summable_w H hG hβ0
  have eL : (fun i => (H.energy i - g) * Real.exp (-β * H.energy i)) =
      (fun i => H.energy i * Real.exp (-β * H.energy i) - g * Real.exp (-β * H.energy i)) := by
    funext i; ring
  have sL : Summable (fun i => (H.energy i - g) * Real.exp (-β * H.energy i)) := by
    rw [eL]; exact (summable_N H hG hβ0).sub (sw.mul_left g)
  have sR : Summable (fun i => ε / 2 * Real.exp (-β * H.energy i) +
      Real.exp (-β * g) * Real.exp (-y) * ((H.energy i - g) * Real.exp (-(H.energy i - g)))) :=
    (sw.mul_left _).add (sd.mul_left _)
  have hle := Summable.tsum_le_tsum hpt sL sR
  rw [eL, (summable_N H hG hβ0).tsum_sub (sw.mul_left g), tsum_mul_left,
    (sw.mul_left _).tsum_add (sd.mul_left _), tsum_mul_left, tsum_mul_left, ← hC] at hle
  have hZ0 : Real.exp (-β * g) ≤ Zf H β := by
    rw [hg]; exact sw.le_tsum i0 (fun j _ => (Real.exp_pos _).le)
  have hZpos := Zf_pos H hG hβ0
  have hyb : C * Real.exp (-y) < ε / 2 := by
    have h1 : y + 1 ≤ Real.exp y := Real.add_one_le_exp y
    have h4 : Real.exp (-y) ≤ 1 / (y + 1) := by
      rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by linarith) h1
    have h5 : C / (y + 1) < (C + 1) / y := by
      rw [div_lt_div_iff₀ (by linarith) hy0]; nlinarith
    have h3 : (C + 1) / y = ε / 2 := by rw [hy]; field_simp
    calc C * Real.exp (-y) ≤ C * (1 / (y + 1)) := mul_le_mul_of_nonneg_left h4 hC0
      _ = C / (y + 1) := by ring
      _ < (C + 1) / y := h5
      _ = ε / 2 := h3
  have hey : 0 < Real.exp (-y) := Real.exp_pos _
  have hmain : Real.exp (-β * g) * Real.exp (-y) * C < ε / 2 * Zf H β := by
    have : Real.exp (-β * g) * Real.exp (-y) * C ≤ Zf H β * (C * Real.exp (-y)) := by
      have : 0 ≤ C * Real.exp (-y) := by positivity
      nlinarith
    nlinarith
  unfold Uf
  rw [div_lt_iff₀ hZpos]
  unfold Zf Nf at *
  rw [hε] at hmain hle
  nlinarith

/-! ## Equilibria -/

lemma exists_equil [Infinite I] (hG : H.gibbs) (E : ℝ) (hE : semiboundedGroundEnergy H < E) :
    ∃ β, IsEquilibrium H E β := by
  obtain ⟨i0, hi0⟩ := exists_ground H hG
  rw [ground_eq H i0 hi0] at hE
  obtain ⟨β1, hβ1, hU1⟩ := U_large H hG E
  obtain ⟨β2, hβ2, hU2⟩ := U_small H hG i0 hi0 E hE
  have h12 : β1 < β2 := by
    by_contra h
    push_neg at h
    have := U_anti H hG hβ2 h
    linarith
  obtain ⟨β, hβmem, hβU⟩ := intermediate_value_Icc' h12.le (contOn_U H hG hβ1) ⟨hU2.le, hU1.le⟩
  exact ⟨β, (equil_iff_U H hG E β (lt_of_lt_of_le hβ1 hβmem.1)).2 hβU⟩

lemma equil_unique [Infinite I] (hG : H.gibbs) {E β β' : ℝ} (h : IsEquilibrium H E β)
    (h' : IsEquilibrium H E β') : β = β' := by
  have hU := (equil_iff_U H hG E β h.1).1 h
  have hU' := (equil_iff_U H hG E β' h'.1).1 h'
  rcases lt_trichotomy β β' with hlt | heq | hgt
  · have := U_strictAnti H hG h.1 hlt; linarith
  · exact heq
  · have := U_strictAnti H hG h'.1 hgt; linarith

lemma beta_spec [Infinite I] (hG : H.gibbs) (E : ℝ) (hE : semiboundedGroundEnergy H < E) :
    IsEquilibrium H E (betaAtEnergy H E) := by
  have hex := exists_equil H hG E hE
  unfold betaAtEnergy
  rw [dif_pos hex]
  exact Classical.choose_spec hex

/-! ## Gibbs density -/

lemma isDensity_dg' [Countable I] [Infinite I] (p : I → ℝ) (h0 : ∀ i, 0 ≤ p i)
    (h1 : HasSum p 1) : IsDensity (Gc6Osc.dg p) := by
  obtain ⟨e⟩ : Nonempty (ℕ ≃ I) := nonempty_equiv_of_countable
  refine ⟨⟨{ left := fun n => lp.single 2 (e n) (p (e n) : ℂ),
             right := fun n => lp.single 2 (e n) (1 : ℂ),
             summable := ?_, coefficients := ?_ }⟩, ?_, ?_, ?_⟩
  · have : (fun n => ‖(lp.single 2 (e n) (p (e n) : ℂ) : QAlgorithms.RealRegisters.Hilbert I)‖ *
        ‖(lp.single 2 (e n) (1 : ℂ) : QAlgorithms.RealRegisters.Hilbert I)‖) = p ∘ e := by
      funext n
      rw [lp.norm_single (by norm_num), lp.norm_single (by norm_num)]
      simp [abs_of_nonneg (h0 (e n))]
    rw [this]; exact (e.summable_iff).2 h1.summable
  · intro i j
    rw [tsum_eq_single (e.symm i) (fun n hn => by
      have : e n ≠ i := fun h => hn (by rw [← h]; simp)
      simp [Pi.single_apply, Ne.symm this])]
    simp only [Equiv.apply_symm_apply]
    by_cases hij : i = j
    · subst hij; simp [Gc6Osc.dg_eq]
    · rw [Gc6Osc.dg_ne p i j hij]; simp [Ne.symm hij]
  · intro s z
    have key : (∑ i ∈ s, ∑ j ∈ s, star (z i) * Gc6Osc.dg p i j * z j) =
        ((∑ i ∈ s, p i * Complex.normSq (z i) : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [Finset.sum_eq_single i]
      · rw [Gc6Osc.dg_eq, Complex.normSq_eq_conj_mul_self]
        simp only [Complex.star_def]
        ring
      · intro j _ hj; rw [Gc6Osc.dg_ne p i j (Ne.symm hj)]; ring
      · intro h; exact absurd hi h
    rw [key, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, Finset.sum_nonneg (fun i _ => mul_nonneg (h0 i) (Complex.normSq_nonneg _))⟩
  · have : (fun i => (Gc6Osc.dg p i i).re) = p := by
      funext i; rw [Gc6Osc.dg_eq, Complex.ofReal_re]
    rw [this]; exact h1.summable
  · have : (fun i => (Gc6Osc.dg p i i).re) = p := by
      funext i; rw [Gc6Osc.dg_eq, Complex.ofReal_re]
    rw [this]; exact h1.tsum_eq

lemma gibbs_eq_dg [Nonempty I] (hG : H.gibbs) (E : ℝ) (hβ : 0 < betaAtEnergy H E) :
    gibbsCoefficients H E = Gc6Osc.dg (fun i => Real.exp (-betaAtEnergy H E * H.energy i) /
      Zf H (betaAtEnergy H E)) := by
  unfold gibbsCoefficients Gc6Osc.dg
  congr 1
  funext i
  rw [trace_toReal H hG hβ, Complex.ofReal_div]

lemma gibbs_props [Countable I] [Infinite I] (hG : H.gibbs) (E : ℝ)
    (hE : semiboundedGroundEnergy H < E) :
    IsDensity (gibbsCoefficients H E) ∧
      Spectral.homogeneousEntropy (gibbsCoefficients H E) < ⊤ := by
  have hβ : 0 < betaAtEnergy H E := (beta_spec H hG E hE).1
  set β := betaAtEnergy H E with hβdef
  have hZ := Zf_pos H hG hβ
  have sw := summable_w H hG hβ
  have hp1 : HasSum (fun i => Real.exp (-β * H.energy i) / Zf H β) 1 := by
    have := sw.hasSum.div_const (Zf H β)
    rw [show (∑' b, Real.exp (-β * H.energy b)) = Zf H β from rfl, div_self hZ.ne'] at this
    exact this
  have hp0 : ∀ i, 0 ≤ Real.exp (-β * H.energy i) / Zf H β := fun i => by positivity
  rw [gibbs_eq_dg H hG E hβ]
  refine ⟨isDensity_dg' _ hp0 hp1, ?_⟩
  have e : (fun i => Real.negMulLog (Real.exp (-β * H.energy i) / Zf H β)) =
      fun i => (β / Zf H β) * (H.energy i * Real.exp (-β * H.energy i)) +
        (Real.log (Zf H β) / Zf H β) * Real.exp (-β * H.energy i) := by
    funext i
    rw [Real.negMulLog, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
    field_simp
    ring
  have sS : Summable (fun i => Real.negMulLog (Real.exp (-β * H.energy i) / Zf H β)) := by
    rw [e]; exact ((summable_N H hG hβ).mul_left _).add (sw.mul_left _)
  rw [Gc6Osc.entropy_dg _ _ hp0 hp1 sS.hasSum]
  exact ENNReal.ofReal_lt_top

lemma seq_iff [Infinite I] (hG : H.gibbs) (energies : ℕ → ℝ)
    (hen : ∀ n, semiboundedGroundEnergy H < energies n) :
    Tendsto energies atTop atTop ↔
      Tendsto (fun n => betaAtEnergy H (energies n)) atTop (𝓝 (0 : ℝ)) := by
  have hb : ∀ n, IsEquilibrium H (energies n) (betaAtEnergy H (energies n)) :=
    fun n => beta_spec H hG _ (hen n)
  have hbpos : ∀ n, 0 < betaAtEnergy H (energies n) := fun n => (hb n).1
  have hbU : ∀ n, Uf H (betaAtEnergy H (energies n)) = energies n :=
    fun n => (equil_iff_U H hG _ _ (hbpos n)).1 (hb n)
  constructor
  · intro hE
    rw [tendsto_order]
    refine ⟨fun a' ha' => Eventually.of_forall fun n => lt_trans ha' (hbpos n), fun a' ha' => ?_⟩
    filter_upwards [hE.eventually_gt_atTop (Uf H a')] with n hn
    by_contra hcon
    push_neg at hcon
    have := U_anti H hG ha' hcon
    rw [hbU n] at this
    linarith
  · intro hβ
    rw [tendsto_atTop]
    intro M
    obtain ⟨β0, hβ0, hM⟩ := U_large H hG M
    filter_upwards [(tendsto_order.1 hβ).2 β0 hβ0] with n hn
    have := U_strictAnti H hG (hbpos n) hn
    rw [hbU n] at this
    linarith

end Gc6Gibbs


noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace Gc6Gibbs

open QAlgorithms.Papers.Independent.Advance50.P46

variable {I : Type} (H : Spectral.Hamiltonian I)

def Qf (β : ℝ) : ℝ := ∑' i, H.energy i ^ 2 * Real.exp (-β * H.energy i)

lemma sq_mul_exp_le (β lower x : ℝ) (hβ : 0 < β) (hx : lower ≤ x) :
    x ^ 2 * Real.exp (-β * x) ≤
      (2 / (β / 2) + |lower| * Real.exp (β / 2 / 2 * |lower|)) ^ 2 *
        Real.exp (-(β / 2) * x) := by
  have h := abs_mul_exp_le (β / 2) lower x (half_pos hβ) hx
  have e1 : x ^ 2 * Real.exp (-β * x) = (|x| * Real.exp (-(β / 2) * x)) ^ 2 := by
    rw [mul_pow, sq_abs, sq (Real.exp _), ← Real.exp_add]; ring_nf
  have e2 : ((2 / (β / 2) + |lower| * Real.exp (β / 2 / 2 * |lower|)) *
      Real.exp (-(β / 2 / 2) * x)) ^ 2 =
      (2 / (β / 2) + |lower| * Real.exp (β / 2 / 2 * |lower|)) ^ 2 *
        Real.exp (-(β / 2) * x) := by
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; ring_nf
  rw [e1, ← e2]
  exact pow_le_pow_left₀ (by positivity) h 2

lemma summable_Q (hG : H.gibbs) {β : ℝ} (hβ : 0 < β) :
    Summable (fun i => H.energy i ^ 2 * Real.exp (-β * H.energy i)) :=
  Summable.of_nonneg_of_le (fun i => by positivity)
    (fun i => sq_mul_exp_le β H.lower _ hβ (H.bounded_below i))
    ((summable_w H hG (half_pos hβ)).mul_left _)

lemma hasDerivAt_w (x b : ℝ) :
    HasDerivAt (fun y => Real.exp (-y * x)) (-(x * Real.exp (-b * x))) b := by
  have h1 : HasDerivAt (fun y : ℝ => -y * x) (-x) b :=
    ((hasDerivAt_id' b).neg.mul_const x).congr_deriv (by ring)
  have h := h1.exp
  refine h.congr_deriv ?_
  ring

lemma hasDerivAt_Ew (x b : ℝ) :
    HasDerivAt (fun y => x * Real.exp (-y * x)) (-(x ^ 2 * Real.exp (-b * x))) b := by
  have h := (hasDerivAt_w x b).const_mul x
  refine h.congr_deriv ?_
  ring

lemma hasDerivAt_Z (hG : H.gibbs) {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (Zf H) (-Nf H β) β := by
  have hmem : β ∈ Set.Ioo (β / 2) (2 * β) := ⟨by linarith, by linarith⟩
  have h := hasDerivAt_tsum_of_isPreconnected
    (g := fun i y => Real.exp (-y * H.energy i))
    (g' := fun i y => -(H.energy i * Real.exp (-y * H.energy i)))
    (u := fun i => Real.exp ((2 * β - β / 2) * |H.lower|) *
      (|H.energy i| * Real.exp (-(β / 2) * H.energy i)))
    ((summable_absE H hG (half_pos hβ)).mul_left _) isOpen_Ioo isPreconnected_Ioo
    (fun i y _ => hasDerivAt_w (H.energy i) y)
    (fun i y hy => by
      rw [norm_neg, norm_Ew]
      have := w_bound H.lower (H.energy i) (β / 2) (2 * β) y (H.bounded_below i)
        ⟨hy.1.le, hy.2.le⟩
      calc |H.energy i| * Real.exp (-y * H.energy i)
          ≤ |H.energy i| * (Real.exp ((2 * β - β / 2) * |H.lower|) *
              Real.exp (-(β / 2) * H.energy i)) :=
            mul_le_mul_of_nonneg_left this (abs_nonneg _)
        _ = _ := by ring)
    hmem (summable_w H hG hβ) hmem
  rw [tsum_neg] at h
  exact h

lemma hasDerivAt_N (hG : H.gibbs) {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (Nf H) (-Qf H β) β := by
  have hmem : β ∈ Set.Ioo (β / 2) (2 * β) := ⟨by linarith, by linarith⟩
  have h := hasDerivAt_tsum_of_isPreconnected
    (g := fun i y => H.energy i * Real.exp (-y * H.energy i))
    (g' := fun i y => -(H.energy i ^ 2 * Real.exp (-y * H.energy i)))
    (u := fun i => Real.exp ((2 * β - β / 2) * |H.lower|) *
      (H.energy i ^ 2 * Real.exp (-(β / 2) * H.energy i)))
    ((summable_Q H hG (half_pos hβ)).mul_left _) isOpen_Ioo isPreconnected_Ioo
    (fun i y _ => hasDerivAt_Ew (H.energy i) y)
    (fun i y hy => by
      rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have := w_bound H.lower (H.energy i) (β / 2) (2 * β) y (H.bounded_below i)
        ⟨hy.1.le, hy.2.le⟩
      calc H.energy i ^ 2 * Real.exp (-y * H.energy i)
          ≤ H.energy i ^ 2 * (Real.exp ((2 * β - β / 2) * |H.lower|) *
              Real.exp (-(β / 2) * H.energy i)) :=
            mul_le_mul_of_nonneg_left this (sq_nonneg _)
        _ = _ := by ring)
    hmem (summable_N H hG hβ) hmem
  rw [tsum_neg] at h
  exact h

/-! ## Abel summation bound -/

lemma abel_fin {J : Type} (x d : J → ℝ) (g : ℝ → ℝ) (hg : Antitone g) (hg0 : ∀ y, 0 ≤ g y) :
    ∀ (n : ℕ) (F : Finset J), F.card = n → ∀ (K v : ℝ), 0 ≤ K → (∀ p ∈ F, v ≤ x p) →
    (∀ L, ∑ p ∈ F.filter (fun p => x p ≤ L), d p ≤ K) →
    ∑ p ∈ F, d p * g (x p) ≤ K * g v := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro F hF K v hK hv hD
  rcases F.eq_empty_or_nonempty with h | hne
  · subst h; simp only [Finset.sum_empty]; exact mul_nonneg hK (hg0 v)
  obtain ⟨p0, hp0, hmin⟩ := F.exists_min_image x hne
  have hsplit : ∑ p ∈ F, d p * g (x p) =
      ∑ p ∈ F.filter (fun p => x p ≤ x p0), d p * g (x p) +
        ∑ p ∈ F.filter (fun p => ¬ x p ≤ x p0), d p * g (x p) :=
    (Finset.sum_filter_add_sum_filter_not F _ _).symm
  have hF0 : ∑ p ∈ F.filter (fun p => x p ≤ x p0), d p * g (x p) =
      (∑ p ∈ F.filter (fun p => x p ≤ x p0), d p) * g (x p0) := by
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro p hp
    rw [Finset.mem_filter] at hp
    rw [le_antisymm hp.2 (hmin p hp.1)]
  have hs : ∑ p ∈ F.filter (fun p => x p ≤ x p0), d p ≤ K := hD (x p0)
  have hcard : (F.filter (fun p => ¬ x p ≤ x p0)).card < n := by
    rw [← hF]; apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
    have := h hp0
    rw [Finset.mem_filter] at this
    exact this.2 le_rfl
  have ih' := ih _ hcard (F.filter (fun p => ¬ x p ≤ x p0)) rfl
    (K - ∑ p ∈ F.filter (fun p => x p ≤ x p0), d p) (x p0) (by linarith)
    (fun p hp => by rw [Finset.mem_filter] at hp; exact hmin p hp.1)
    (fun L => by
      by_cases hL : L ≤ x p0
      · have : (F.filter (fun p => ¬ x p ≤ x p0)).filter (fun p => x p ≤ L) = ∅ := by
          apply Finset.filter_eq_empty_iff.2
          intro p hp
          rw [Finset.mem_filter] at hp
          push_neg at hp
          intro h2; linarith [hp.2]
        rw [this, Finset.sum_empty]; linarith
      · push_neg at hL
        have h1 := hD L
        have h2 := (Finset.sum_filter_add_sum_filter_not (F.filter (fun p => x p ≤ L))
          (fun p => x p ≤ x p0) d)
        rw [Finset.filter_filter, Finset.filter_filter] at h2
        have e1 : F.filter (fun p => x p ≤ L ∧ x p ≤ x p0) =
            F.filter (fun p => x p ≤ x p0) := by
          apply Finset.filter_congr; intro p _
          constructor
          · exact fun h => h.2
          · exact fun h => ⟨le_trans h hL.le, h⟩
        have e2 : F.filter (fun p => x p ≤ L ∧ ¬ x p ≤ x p0) =
            (F.filter (fun p => ¬ x p ≤ x p0)).filter (fun p => x p ≤ L) := by
          rw [Finset.filter_filter]; apply Finset.filter_congr; intro p _
          exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
        rw [e1, e2] at h2
        linarith)
  rw [hsplit, hF0]
  have hgv : g (x p0) ≤ g v := hg (hv p0 hp0)
  have := mul_le_mul_of_nonneg_left hgv hK
  nlinarith

lemma tendsto_level_finset {J : Type} (x : J → ℝ) (hfin : ∀ L, {p | x p ≤ L}.Finite) :
    Tendsto (fun L => (hfin L).toFinset) atTop atTop := by
  classical
  rw [tendsto_atTop]
  intro S
  rw [eventually_atTop]
  refine ⟨∑ p ∈ S, |x p|, fun L hL p hp => ?_⟩
  rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  have h1 := Finset.single_le_sum (fun q (_ : q ∈ S) => abs_nonneg (x q)) hp
  linarith [le_abs_self (x p)]

lemma abel_tsum {J : Type} (x d : J → ℝ) (β m K : ℝ) (hK : 0 ≤ K)
    (hm : ∀ p, m ≤ x p) (hfin : ∀ L, {p | x p ≤ L}.Finite)
    (hs : Summable (fun p => d p * Real.exp (-β * x p))) (hβ : 0 ≤ β)
    (hD : ∀ L, ∑' p, (if x p ≤ L then d p else 0) ≤ K) :
    ∑' p, d p * Real.exp (-β * x p) ≤ K * Real.exp (-β * m) := by
  classical
  have hanti : Antitone (fun y : ℝ => Real.exp (-β * y)) := by
    intro a b hab; apply Real.exp_le_exp.2; nlinarith
  have key : ∀ L, ∑ p ∈ (hfin L).toFinset, d p * Real.exp (-β * x p) ≤
      K * Real.exp (-β * m) := by
    intro L
    refine abel_fin x d (fun y => Real.exp (-β * y)) hanti (fun y => (Real.exp_pos _).le) _ _
      rfl K m hK (fun p _ => hm p) (fun L' => ?_)
    have e : ∑ p ∈ (hfin L).toFinset.filter (fun p => x p ≤ L'), d p =
        ∑' p, (if x p ≤ min L L' then d p else 0) := by
      rw [tsum_eq_sum (s := (hfin L).toFinset.filter (fun p => x p ≤ L'))]
      · apply Finset.sum_congr rfl; intro p hp
        rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hp
        rw [if_pos (le_min hp.1 hp.2)]
      · intro p hp
        rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hp
        rw [if_neg]
        intro h
        exact hp ⟨le_trans h (min_le_left _ _), le_trans h (min_le_right _ _)⟩
    rw [e]; exact hD _
  have htend := hs.hasSum.comp (tendsto_level_finset x hfin)
  exact le_of_tendsto' htend key

/-! ## Pair sums -/

lemma pair_fin (hG : H.gibbs) (L : ℝ) :
    {p : I × I | H.energy p.1 + H.energy p.2 ≤ L}.Finite := by
  apply ((finite_level H hG (L - H.lower)).prod (finite_level H hG (L - H.lower))).subset
  intro p hp
  rw [Set.mem_setOf_eq] at hp
  have h1 := H.bounded_below p.1
  have h2 := H.bounded_below p.2
  exact ⟨by rw [Set.mem_setOf_eq]; linarith, by rw [Set.mem_setOf_eq]; linarith⟩

lemma summable_fin_supp (hG : H.gibbs) (L : ℝ) (f : I × I → ℝ) :
    Summable (fun p : I × I => if H.energy p.1 + H.energy p.2 ≤ L then f p else 0) := by
  apply summable_of_ne_finset_zero (s := (pair_fin H hG L).toFinset)
  intro p hp
  rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hp
  rw [if_neg hp]

lemma D_eq (hG : H.gibbs) (σ c L : ℝ) :
    ∑' p : I × I, (if H.energy p.1 + H.energy p.2 ≤ L then
      σ * (H.energy p.1 ^ 2 - c * (H.energy p.1 * H.energy p.2)) else 0) =
      σ * (pairCountUp H L - c * pairCountDown H L) := by
  unfold pairCountUp pairCountDown
  have e : (fun p : I × I => if H.energy p.1 + H.energy p.2 ≤ L then
      σ * (H.energy p.1 ^ 2 - c * (H.energy p.1 * H.energy p.2)) else 0) =
      fun p => σ * ((if H.energy p.1 + H.energy p.2 ≤ L then H.energy p.1 ^ 2 else 0) -
        c * (if H.energy p.1 + H.energy p.2 ≤ L then H.energy p.1 * H.energy p.2 else 0)) := by
    funext p; split_ifs <;> ring
  rw [e, tsum_mul_left, Summable.tsum_sub (summable_fin_supp H hG L _)
    ((summable_fin_supp H hG L _).mul_left c), tsum_mul_left]

lemma pair_exp (β a b : ℝ) : Real.exp (-β * (a + b)) = Real.exp (-β * a) * Real.exp (-β * b) := by
  rw [← Real.exp_add]; ring_nf

lemma summable_norm_w (hG : H.gibbs) {β : ℝ} (hβ : 0 < β) :
    Summable (fun i => ‖Real.exp (-β * H.energy i)‖) := by
  simp only [norm_w]; exact summable_w H hG hβ

lemma summable_norm_N (hG : H.gibbs) {β : ℝ} (hβ : 0 < β) :
    Summable (fun i => ‖H.energy i * Real.exp (-β * H.energy i)‖) := by
  simp only [norm_Ew]; exact summable_absE H hG hβ

lemma summable_norm_Q (hG : H.gibbs) {β : ℝ} (hβ : 0 < β) :
    Summable (fun i => ‖H.energy i ^ 2 * Real.exp (-β * H.energy i)‖) := by
  have e : (fun i => ‖H.energy i ^ 2 * Real.exp (-β * H.energy i)‖) =
      fun i => H.energy i ^ 2 * Real.exp (-β * H.energy i) := by
    funext i; rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [e]; exact summable_Q H hG hβ

lemma LA_eq (hG : H.gibbs) {β : ℝ} (hβ : 0 < β) :
    HasSum (fun p : I × I => H.energy p.1 ^ 2 * Real.exp (-β * (H.energy p.1 + H.energy p.2)))
      (Qf H β * Zf H β) := by
  have s := summable_mul_of_summable_norm (summable_norm_Q H hG hβ) (summable_norm_w H hG hβ)
  have t := tsum_mul_tsum_of_summable_norm (summable_norm_Q H hG hβ) (summable_norm_w H hG hβ)
  have e : (fun p : I × I => H.energy p.1 ^ 2 * Real.exp (-β * (H.energy p.1 + H.energy p.2))) =
      fun p : I × I => H.energy p.1 ^ 2 * Real.exp (-β * H.energy p.1) *
        Real.exp (-β * H.energy p.2) := by
    funext p; rw [pair_exp]; ring
  rw [e]
  unfold Qf Zf
  rw [t]
  exact s.hasSum

lemma LB_eq (hG : H.gibbs) {β : ℝ} (hβ : 0 < β) :
    HasSum (fun p : I × I => H.energy p.1 * H.energy p.2 *
      Real.exp (-β * (H.energy p.1 + H.energy p.2))) (Nf H β ^ 2) := by
  have s := summable_mul_of_summable_norm (summable_norm_N H hG hβ) (summable_norm_N H hG hβ)
  have t := tsum_mul_tsum_of_summable_norm (summable_norm_N H hG hβ) (summable_norm_N H hG hβ)
  have e : (fun p : I × I => H.energy p.1 * H.energy p.2 *
      Real.exp (-β * (H.energy p.1 + H.energy p.2))) =
      fun p : I × I => H.energy p.1 * Real.exp (-β * H.energy p.1) *
        (H.energy p.2 * Real.exp (-β * H.energy p.2)) := by
    funext p; rw [pair_exp]; ring
  rw [e, sq]
  unfold Nf
  rw [t]
  exact s.hasSum

lemma laplace_bound (hG : H.gibbs) (σ c L0 : ℝ)
    (hL : ∀ L, L0 ≤ L → σ * (pairCountUp H L - c * pairCountDown H L) ≤ 0) :
    ∃ K, ∀ β, 0 < β → β ≤ 1 → σ * (Qf H β * Zf H β - c * Nf H β ^ 2) ≤ K := by
  obtain ⟨d, hd⟩ : ∃ d : I × I → ℝ,
      d = fun p => σ * (H.energy p.1 ^ 2 - c * (H.energy p.1 * H.energy p.2)) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : I × I → ℝ, x = fun p => H.energy p.1 + H.energy p.2 := ⟨_, rfl⟩
  obtain ⟨K, hKdef⟩ : ∃ K, K = ∑' p : I × I, (if x p ≤ L0 then |d p| else 0) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hKdef]; exact tsum_nonneg (fun p => by split_ifs <;> simp [abs_nonneg])
  have hDK : ∀ L, ∑' p, (if x p ≤ L then d p else 0) ≤ K := by
    intro L
    by_cases hL0 : L0 ≤ L
    · have := hL L hL0
      simp only [hx, hd]; rw [D_eq H hG]; linarith
    · push_neg at hL0
      rw [hKdef]
      simp only [hx]
      apply Summable.tsum_le_tsum _ (summable_fin_supp H hG L _) (summable_fin_supp H hG L0 _)
      intro p
      split_ifs with h1 h2 h2
      · exact le_abs_self _
      · exact absurd (le_trans h1 hL0.le) h2
      · exact abs_nonneg _
      · exact le_rfl
  refine ⟨K * Real.exp (2 * |H.lower|), fun β hβ hβ1 => ?_⟩
  have hsA := (LA_eq H hG hβ)
  have hsB := (LB_eq H hG hβ)
  have hs : HasSum (fun p => d p * Real.exp (-β * x p))
      (σ * (Qf H β * Zf H β - c * Nf H β ^ 2)) := by
    have := (hsA.sub (hsB.mul_left c)).mul_left σ
    have e : (fun p => d p * Real.exp (-β * x p)) = fun p : I × I =>
        σ * (H.energy p.1 ^ 2 * Real.exp (-β * (H.energy p.1 + H.energy p.2)) -
          c * (H.energy p.1 * H.energy p.2 * Real.exp (-β * (H.energy p.1 + H.energy p.2)))) := by
      funext p; simp only [hd, hx]; ring
    rw [e]; exact this
  have hab := abel_tsum x d β (2 * H.lower) K hK0
    (fun p => by simp only [hx]; linarith [H.bounded_below p.1, H.bounded_below p.2])
    (fun L => by subst hx; exact pair_fin H hG L) hs.summable hβ.le hDK
  rw [hs.tsum_eq] at hab
  have : Real.exp (-β * (2 * H.lower)) ≤ Real.exp (2 * |H.lower|) := by
    apply Real.exp_le_exp.2
    have h1 := neg_abs_le H.lower
    have h2 : -β * (2 * H.lower) = β * (-(2 * H.lower)) := by ring
    rw [h2]
    have h3 : -(2 * H.lower) ≤ 2 * |H.lower| := by linarith
    have h4 : 0 ≤ 2 * |H.lower| := by positivity
    nlinarith
  calc σ * (Qf H β * Zf H β - c * Nf H β ^ 2) ≤ K * Real.exp (-β * (2 * H.lower)) := hab
    _ ≤ K * Real.exp (2 * |H.lower|) := mul_le_mul_of_nonneg_left this hK0

end Gc6Gibbs


noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace Gc6Gibbs

open QAlgorithms.Papers.Independent.Advance50.P46

variable {I : Type} (H : Spectral.Hamiltonian I)

/-! ## Behaviour near zero temperature parameter -/

lemma U_tendsto [Infinite I] (hG : H.gibbs) : Tendsto (Uf H) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]; intro M
  obtain ⟨β0, hβ0, hM⟩ := U_large H hG M
  filter_upwards [Ioo_mem_nhdsGT hβ0] with β hβ
  have := U_anti H hG hβ.1 hβ.2.le
  linarith

lemma Z_lower [Nonempty I] (hG : H.gibbs) :
    ∃ c, 0 < c ∧ ∀ β, 0 < β → β ≤ 1 → c ≤ Zf H β := by
  obtain ⟨i0⟩ := (inferInstance : Nonempty I)
  refine ⟨Real.exp (-|H.energy i0|), Real.exp_pos _, fun β hβ hβ1 => ?_⟩
  have h1 : Real.exp (-|H.energy i0|) ≤ Real.exp (-β * H.energy i0) := by
    apply Real.exp_le_exp.2
    have := neg_abs_le (H.energy i0)
    have h2 : β * H.energy i0 ≤ |H.energy i0| := by
      calc β * H.energy i0 ≤ β * |H.energy i0| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hβ.le
        _ ≤ 1 * |H.energy i0| := mul_le_mul_of_nonneg_right hβ1 (abs_nonneg _)
        _ = _ := one_mul _
    linarith
  exact le_trans h1 ((summable_w H hG hβ).le_tsum i0 (fun j _ => (Real.exp_pos _).le))

lemma N_sq_tendsto [Infinite I] (hG : H.gibbs) :
    Tendsto (fun β => Nf H β ^ 2) (𝓝[>] 0) atTop := by
  obtain ⟨c, hc, hZ⟩ := Z_lower H hG
  rw [tendsto_atTop]; intro M
  have hU := (U_tendsto H hG).eventually_ge_atTop ((|M| + 1) / c + 1)
  filter_upwards [hU, Ioo_mem_nhdsGT one_pos] with β hβU hβ
  have hZb := hZ β hβ.1 hβ.2.le
  have hZpos := Zf_pos H hG hβ.1
  have hN : Nf H β = Uf H β * Zf H β := by
    unfold Uf; field_simp
  have h1 : 0 ≤ (|M| + 1) / c := by positivity
  have h2 : (|M| + 1) / c * c = |M| + 1 := by field_simp
  have h3 : |M| + 1 + c ≤ Nf H β := by
    rw [hN]
    calc |M| + 1 + c = ((|M| + 1) / c + 1) * c := by rw [add_mul, h2, one_mul]
      _ ≤ Uf H β * c := mul_le_mul_of_nonneg_right hβU hc.le
      _ ≤ Uf H β * Zf H β := mul_le_mul_of_nonneg_left hZb (by linarith)
  have h4 : 1 ≤ Nf H β := by linarith [abs_nonneg M]
  nlinarith [abs_nonneg M, le_abs_self M]

lemma ratio_tendsto [Infinite I] (hG : H.gibbs) (xi : ℝ) (hxi : HasPairRatio H xi) :
    Tendsto (fun β => Qf H β * Zf H β / Nf H β ^ 2) (𝓝[>] 0) (𝓝 xi) := by
  obtain ⟨hxi1, hlim⟩ := hxi
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (ε / 2) (xi / 2) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact lt_min (half_pos hε) (by linarith)
  have hδε : δ ≤ ε / 2 := by rw [hδ]; exact min_le_left _ _
  have hδxi : δ ≤ xi / 2 := by rw [hδ]; exact min_le_right _ _
  obtain ⟨L0, hL0⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hlim δ hδ0)
  have hA0 : ∀ L, 0 ≤ pairCountUp H L := fun L => by
    unfold pairCountUp; exact tsum_nonneg (fun p => by split_ifs <;> positivity)
  have hbd : ∀ L, L0 ≤ L → 0 < pairCountDown H L ∧
      pairCountUp H L ≤ (xi + δ) * pairCountDown H L ∧
      (xi - δ) * pairCountDown H L ≤ pairCountUp H L := by
    intro L hL
    have h := hL0 L hL
    rw [Real.dist_eq, abs_lt] at h
    have hr : 0 < pairCountUp H L / pairCountDown H L := by linarith
    have hB : 0 < pairCountDown H L := by
      rcases lt_trichotomy (pairCountDown H L) 0 with h1 | h1 | h1
      · have := div_nonpos_of_nonneg_of_nonpos (hA0 L) h1.le; linarith
      · rw [h1, div_zero] at hr; exact absurd hr (lt_irrefl 0)
      · exact h1
    refine ⟨hB, ?_, ?_⟩
    · have : pairCountUp H L / pairCountDown H L < xi + δ := by linarith
      rw [div_lt_iff₀ hB] at this; linarith
    · have : xi - δ < pairCountUp H L / pairCountDown H L := by linarith
      rw [lt_div_iff₀ hB] at this; linarith
  obtain ⟨K1, hK1⟩ := laplace_bound H hG 1 (xi + δ) L0 (fun L hL => by
    have := (hbd L hL).2.1; linarith)
  obtain ⟨K2, hK2⟩ := laplace_bound H hG (-1) (xi - δ) L0 (fun L hL => by
    have := (hbd L hL).2.2; linarith)
  have hN := (N_sq_tendsto H hG).eventually_gt_atTop ((|K1| + |K2|) * 2 / ε)
  filter_upwards [hN, Ioo_mem_nhdsGT one_pos] with β hβN hβ
  have k1 := hK1 β hβ.1 hβ.2.le
  have k2 := hK2 β hβ.1 hβ.2.le
  have hN0 : 0 < Nf H β ^ 2 := lt_of_le_of_lt (by positivity) hβN
  have hNε : |K1| + |K2| < ε / 2 * Nf H β ^ 2 := by
    rw [div_lt_iff₀ hε] at hβN; linarith
  have e : Qf H β * Zf H β / Nf H β ^ 2 - xi =
      (Qf H β * Zf H β - xi * Nf H β ^ 2) / Nf H β ^ 2 := by
    rw [eq_div_iff hN0.ne', sub_mul, div_mul_cancel₀ _ hN0.ne']
  rw [Real.dist_eq, e, abs_div, abs_of_pos hN0, div_lt_iff₀ hN0, abs_lt]
  have a1 := le_abs_self K1
  have a2 := le_abs_self K2
  have a3 := abs_nonneg K1
  have a4 := abs_nonneg K2
  have hδN : δ * Nf H β ^ 2 ≤ ε / 2 * Nf H β ^ 2 := mul_le_mul_of_nonneg_right hδε hN0.le
  constructor <;> nlinarith

/-! ## Two elementary ODE lemmas -/

lemma mvt_mono (f f' : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) (hpos : ∀ x ∈ Set.Ioo a b, 0 ≤ f' x) :
    f a ≤ f b := by
  have hcont : ContinuousOn f (Set.Icc a b) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hab hcont
    (fun x hx => hd x ⟨hx.1.le, hx.2.le⟩)
  have h := hpos c hc
  rw [hslope] at h
  have := (div_nonneg_iff.1 h)
  rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
  · linarith
  · linarith

lemma ode_ratio (V V' : ℝ → ℝ) (c : ℝ)
    (hd : ∀ᶠ β in 𝓝[>] (0 : ℝ), HasDerivAt V (V' β) β)
    (hV' : Tendsto V' (𝓝[>] 0) (𝓝 c)) (hV : Tendsto V (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun β => V β / β) (𝓝[>] 0) (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 : ∀ᶠ β in 𝓝[>] (0 : ℝ), HasDerivAt V (V' β) β ∧ dist (V' β) c < ε / 2 :=
    hd.and (Metric.tendsto_nhds.1 hV' (ε / 2) (half_pos hε))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  filter_upwards [Ioo_mem_nhdsGT hu] with β hβ
  have key : ∀ s ∈ Set.Ioo 0 β, |V β - V s - c * (β - s)| ≤ ε / 2 * (β - s) := by
    intro s hs
    have hsb : 0 < β - s := sub_pos.2 hs.2
    have hin : ∀ y ∈ Set.Icc s β, y ∈ Set.Ioo 0 u :=
      fun y hy => ⟨lt_of_lt_of_le hs.1 hy.1, lt_of_le_of_lt hy.2 hβ.2⟩
    have hcont : ContinuousOn V (Set.Icc s β) :=
      fun y hy => (hsub (hin y hy)).1.continuousAt.continuousWithinAt
    obtain ⟨c1, hc1, hslope⟩ := exists_hasDerivAt_eq_slope V V' hs.2 hcont
      (fun y hy => (hsub (hin y ⟨hy.1.le, hy.2.le⟩)).1)
    have hc1' := (hsub (hin c1 ⟨hc1.1.le, hc1.2.le⟩)).2
    rw [Real.dist_eq] at hc1'
    have e : V β - V s = V' c1 * (β - s) := by
      rw [hslope]; field_simp
    rw [e, ← sub_mul, abs_mul, abs_of_pos hsb]
    exact mul_le_mul_of_nonneg_right hc1'.le hsb.le
  have hcs : Tendsto (fun s : ℝ => c * (β - s)) (𝓝[>] 0) (𝓝 (c * (β - 0))) :=
    ((continuous_const.mul (continuous_const.sub continuous_id)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have hes : Tendsto (fun s : ℝ => ε / 2 * (β - s)) (𝓝[>] 0) (𝓝 (ε / 2 * (β - 0))) :=
    ((continuous_const.mul (continuous_const.sub continuous_id)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have hlim : Tendsto (fun s => |V β - V s - c * (β - s)|) (𝓝[>] 0)
      (𝓝 |V β - 0 - c * (β - 0)|) :=
    ((tendsto_const_nhds.sub hV).sub hcs).abs
  have hle := le_of_tendsto_of_tendsto hlim hes
    (by filter_upwards [Ioo_mem_nhdsGT hβ.1] with s hs; exact key s hs)
  simp only [sub_zero] at hle
  rw [Real.dist_eq]
  have hb : 0 < β := hβ.1
  have e2 : V β / β - c = (V β - c * β) / β := by field_simp
  rw [e2, abs_div, abs_of_pos hb, div_lt_iff₀ hb]
  have := mul_pos hε hb
  linarith

lemma ode_log (φ φ' : ℝ → ℝ) (η : ℝ)
    (hd : ∀ᶠ β in 𝓝[>] (0 : ℝ), HasDerivAt φ (φ' β) β)
    (h : Tendsto (fun β => β * φ' β) (𝓝[>] 0) (𝓝 (-η))) :
    Tendsto (fun β => φ β / (-Real.log β)) (𝓝[>] 0) (𝓝 η) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 : ∀ᶠ β in 𝓝[>] (0 : ℝ), HasDerivAt φ (φ' β) β ∧ dist (β * φ' β) (-η) < ε / 2 :=
    hd.and (Metric.tendsto_nhds.1 h (ε / 2) (half_pos hε))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  obtain ⟨β1, hβ1⟩ : ∃ β1 : ℝ, β1 = min (u / 2) (1 / 2) := ⟨_, rfl⟩
  have hβ10 : 0 < β1 := by rw [hβ1]; exact lt_min (half_pos hu) (by norm_num)
  have hβ1u : β1 < u := by
    rw [hβ1]; exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hu)
  have hβ11 : β1 < 1 := by
    rw [hβ1]; exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨Ap, hAp⟩ : ∃ A, A = φ β1 + (η + ε / 2) * Real.log β1 := ⟨_, rfl⟩
  obtain ⟨Am, hAm⟩ : ∃ A, A = φ β1 + (η - ε / 2) * Real.log β1 := ⟨_, rfl⟩
  have hlog : Tendsto (fun β : ℝ => -Real.log β) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  filter_upwards [Ioo_mem_nhdsGT hβ10, hlog.eventually_gt_atTop ((|Ap| + |Am|) * 2 / ε)]
    with β hβ hℓ
  have hb0 : 0 < β := hβ.1
  have hin : ∀ y ∈ Set.Icc β β1, y ∈ Set.Ioo 0 u :=
    fun y hy => ⟨lt_of_lt_of_le hb0 hy.1, lt_of_le_of_lt hy.2 hβ1u⟩
  have hypos : ∀ y ∈ Set.Icc β β1, 0 < y := fun y hy => lt_of_lt_of_le hb0 hy.1
  -- upper bound
  have up : φ β + (η + ε / 2) * Real.log β ≤ φ β1 + (η + ε / 2) * Real.log β1 := by
    apply mvt_mono (fun s => φ s + (η + ε / 2) * Real.log s)
      (fun s => φ' s + (η + ε / 2) * s⁻¹) hβ.2
    · intro y hy
      exact (hsub (hin y hy)).1.add
        ((Real.hasDerivAt_log (hypos y hy).ne').const_mul (η + ε / 2))
    · intro y hy
      have hy0 : 0 < y := hypos y ⟨hy.1.le, hy.2.le⟩
      have hd2 := (hsub (hin y ⟨hy.1.le, hy.2.le⟩)).2
      rw [Real.dist_eq, abs_lt] at hd2
      have e : φ' y + (η + ε / 2) * y⁻¹ = (y * φ' y + (η + ε / 2)) / y := by field_simp
      rw [e]; apply div_nonneg _ hy0.le; linarith
  have lo : φ β1 + (η - ε / 2) * Real.log β1 ≤ φ β + (η - ε / 2) * Real.log β := by
    have := mvt_mono (fun s => -(φ s + (η - ε / 2) * Real.log s))
      (fun s => -(φ' s + (η - ε / 2) * s⁻¹)) hβ.2
      (fun y hy => ((hsub (hin y hy)).1.add
        ((Real.hasDerivAt_log (hypos y hy).ne').const_mul (η - ε / 2))).neg)
      (fun y hy => by
        have hy0 : 0 < y := hypos y ⟨hy.1.le, hy.2.le⟩
        have hd2 := (hsub (hin y ⟨hy.1.le, hy.2.le⟩)).2
        rw [Real.dist_eq, abs_lt] at hd2
        have e : -(φ' y + (η - ε / 2) * y⁻¹) = (-(y * φ' y) - (η - ε / 2)) / y := by
          field_simp; ring
        rw [e]; apply div_nonneg _ hy0.le; linarith)
    linarith
  have hℓ0 : 0 < -Real.log β := by
    have := Real.log_neg hb0 (lt_trans hβ.2 hβ11); linarith
  have hApℓ : |Ap| < ε / 2 * (-Real.log β) := by
    rw [div_lt_iff₀ hε] at hℓ; linarith [abs_nonneg Am]
  have hAmℓ : |Am| < ε / 2 * (-Real.log β) := by
    rw [div_lt_iff₀ hε] at hℓ; linarith [abs_nonneg Ap]
  rw [← hAp] at up
  rw [← hAm] at lo
  have up' : φ β ≤ Ap + η * (-Real.log β) + ε / 2 * (-Real.log β) := by
    linear_combination up
  have lo' : Am + η * (-Real.log β) - ε / 2 * (-Real.log β) ≤ φ β := by
    linear_combination lo
  have e3 : φ β / (-Real.log β) - η = (φ β - η * (-Real.log β)) / (-Real.log β) := by
    rw [eq_div_iff hℓ0.ne', sub_mul, div_mul_cancel₀ _ hℓ0.ne']
  rw [Real.dist_eq, e3, abs_div, abs_of_pos hℓ0, div_lt_iff₀ hℓ0, abs_lt]
  have e1 := le_abs_self Ap
  have e2 := neg_abs_le Am
  constructor <;> linarith

end Gc6Gibbs


noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace Gc6Gibbs

open QAlgorithms.Papers.Independent.Advance50.P46

variable {I : Type} (H : Spectral.Hamiltonian I)

lemma hasDerivAt_V (hG : H.gibbs) {β : ℝ} (hβ : 0 < β) (hN : Nf H β ≠ 0) :
    HasDerivAt (fun s => Zf H s / Nf H s)
      ((Zf H β * Qf H β - Nf H β ^ 2) / Nf H β ^ 2) β := by
  have h := (hasDerivAt_Z H hG hβ).div (hasDerivAt_N H hG hβ) hN
  refine h.congr_deriv ?_
  ring

lemma betaU_tendsto [Infinite I] (hG : H.gibbs) (xi : ℝ) (hxi : HasPairRatio H xi) :
    Tendsto (fun β => β * Uf H β) (𝓝[>] 0) (𝓝 (entropyExponent xi)) := by
  have hxi1 := hxi.1
  have hR := ratio_tendsto H hG xi hxi
  have hUpos : ∀ᶠ β in 𝓝[>] (0 : ℝ), 0 < Uf H β := (U_tendsto H hG).eventually_gt_atTop 0
  have hNne : ∀ᶠ β in 𝓝[>] (0 : ℝ), Nf H β ≠ 0 := by
    filter_upwards [hUpos] with β hU
    intro h0; unfold Uf at hU; rw [h0, zero_div] at hU; exact lt_irrefl 0 hU
  have hd : ∀ᶠ β in 𝓝[>] (0 : ℝ), HasDerivAt (fun s => Zf H s / Nf H s)
      ((Zf H β * Qf H β - Nf H β ^ 2) / Nf H β ^ 2) β := by
    filter_upwards [hNne, eventually_mem_nhdsWithin] with β hN hβ
    exact hasDerivAt_V H hG hβ hN
  have hV' : Tendsto (fun β => (Zf H β * Qf H β - Nf H β ^ 2) / Nf H β ^ 2) (𝓝[>] 0)
      (𝓝 (xi - 1)) := by
    have := hR.sub_const 1
    refine this.congr' ?_
    filter_upwards [hNne] with β hN
    have h2 : Nf H β ^ 2 ≠ 0 := pow_ne_zero 2 hN
    rw [eq_div_iff h2, sub_mul, div_mul_cancel₀ _ h2]
    ring
  have hV : Tendsto (fun β => Zf H β / Nf H β) (𝓝[>] 0) (𝓝 0) := by
    have := (U_tendsto H hG).inv_tendsto_atTop
    refine this.congr' ?_
    filter_upwards with β
    unfold Uf
    simp only [Pi.inv_apply, inv_div]
  have hVb := ode_ratio _ _ (xi - 1) hd hV' hV
  have hinv := hVb.inv₀ (by linarith : xi - 1 ≠ 0)
  unfold entropyExponent
  rw [one_div]
  refine hinv.congr' ?_
  filter_upwards with β
  unfold Uf
  rw [div_div, inv_div]
  ring

lemma logZ_tendsto [Infinite I] (hG : H.gibbs) (xi : ℝ) (hxi : HasPairRatio H xi) :
    Tendsto (fun β => Real.log (Zf H β) / (-Real.log β)) (𝓝[>] 0)
      (𝓝 (entropyExponent xi)) := by
  apply ode_log (fun β => Real.log (Zf H β)) (fun β => -Uf H β)
  · filter_upwards [eventually_mem_nhdsWithin] with β hβ
    have := (hasDerivAt_Z H hG hβ).log (Zf_pos H hG hβ).ne'
    refine this.congr_deriv ?_
    unfold Uf; ring
  · have := (betaU_tendsto H hG xi hxi).neg
    refine this.congr' (Eventually.of_forall fun β => ?_)
    ring

lemma beta_tendsto [Infinite I] (hG : H.gibbs) :
    Tendsto (betaAtEnergy H) atTop (𝓝[>] 0) := by
  have hspec : ∀ᶠ E in atTop, IsEquilibrium H E (betaAtEnergy H E) := by
    filter_upwards [eventually_gt_atTop (semiboundedGroundEnergy H)] with E hE
    exact beta_spec H hG E hE
  rw [tendsto_nhdsWithin_iff]
  refine ⟨tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩, ?_⟩
  · filter_upwards [hspec] with E hE; exact lt_trans ha hE.1
  · filter_upwards [hspec, eventually_gt_atTop (Uf H a)] with E hE hEa
    by_contra hcon
    push_neg at hcon
    have hU := (equil_iff_U H hG E _ hE.1).1 hE
    have := U_anti H hG ha hcon
    linarith
  · filter_upwards [hspec] with E hE; exact hE.1

lemma entropy_formula' [Infinite I] (hG : H.gibbs) (E : ℝ)
    (hE : semiboundedGroundEnergy H < E) :
    equilibriumEntropyNats H E =
      betaAtEnergy H E * E + Real.log (Zf H (betaAtEnergy H E)) := by
  have hspec := beta_spec H hG E hE
  have hβ : 0 < betaAtEnergy H E := hspec.1
  have hU := (equil_iff_U H hG E _ hβ).1 hspec
  unfold equilibriumEntropyNats
  rw [gibbs_eq_dg H hG E hβ]
  set β := betaAtEnergy H E with hβdef
  have hZ := Zf_pos H hG hβ
  have sw := summable_w H hG hβ
  have hp1 : HasSum (fun i => Real.exp (-β * H.energy i) / Zf H β) 1 := by
    have := sw.hasSum.div_const (Zf H β)
    rw [show (∑' b, Real.exp (-β * H.energy b)) = Zf H β from rfl, div_self hZ.ne'] at this
    exact this
  have hp0 : ∀ i, 0 ≤ Real.exp (-β * H.energy i) / Zf H β := fun i => by positivity
  have e : (fun i => Real.negMulLog (Real.exp (-β * H.energy i) / Zf H β)) =
      fun i => (β / Zf H β) * (H.energy i * Real.exp (-β * H.energy i)) +
        (Real.log (Zf H β) / Zf H β) * Real.exp (-β * H.energy i) := by
    funext i
    rw [Real.negMulLog, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
    field_simp
    ring
  have hv : β / Zf H β * Nf H β + Real.log (Zf H β) / Zf H β * Zf H β =
      β * E + Real.log (Zf H β) := by
    rw [← hU]; unfold Uf; field_simp
  have hS : HasSum (fun i => Real.negMulLog (Real.exp (-β * H.energy i) / Zf H β))
      (β * E + Real.log (Zf H β)) := by
    rw [e, ← hv]
    exact ((summable_N H hG hβ).hasSum.mul_left (β / Zf H β)).add
      (sw.hasSum.mul_left (Real.log (Zf H β) / Zf H β))
  rw [Gc6Osc.entropy_dg _ _ hp0 hp1 hS, ENNReal.toReal_ofReal]
  exact hS.nonneg (fun i => Real.negMulLog_nonneg (hp0 i) (le_hasSum hp1 i (fun j _ => hp0 j)))

lemma F_tendsto [Infinite I] (hG : H.gibbs) (xi : ℝ) (hxi : HasPairRatio H xi) :
    Tendsto (fun β => (β * Uf H β + Real.log (Zf H β)) /
      (entropyExponent xi * Real.log (Uf H β))) (𝓝[>] 0) (𝓝 1) := by
  have hη0 : 0 < entropyExponent xi := by
    unfold entropyExponent; have := hxi.1; apply div_pos one_pos; linarith
  have T1 := betaU_tendsto H hG xi hxi
  have T2 := logZ_tendsto H hG xi hxi
  have hlog : Tendsto (fun β : ℝ => -Real.log β) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have T3 : Tendsto (fun β => Real.log (β * Uf H β)) (𝓝[>] 0)
      (𝓝 (Real.log (entropyExponent xi))) :=
    (Real.continuousAt_log hη0.ne').tendsto.comp T1
  have hnum : Tendsto (fun β => β * Uf H β / (-Real.log β) + Real.log (Zf H β) / (-Real.log β))
      (𝓝[>] 0) (𝓝 (0 + entropyExponent xi)) := (T1.div_atTop hlog).add T2
  have hden : Tendsto (fun β => entropyExponent xi *
      (Real.log (β * Uf H β) / (-Real.log β) + 1)) (𝓝[>] 0)
      (𝓝 (entropyExponent xi * (0 + 1))) :=
    ((T3.div_atTop hlog).add tendsto_const_nhds).const_mul _
  have hlimit := hnum.div hden (by rw [zero_add, mul_one]; exact hη0.ne')
  rw [show (0 + entropyExponent xi) / (entropyExponent xi * (0 + 1)) = 1 by
    rw [zero_add, zero_add, mul_one, div_self hη0.ne']] at hlimit
  refine hlimit.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos, (U_tendsto H hG).eventually_gt_atTop 0]
    with β hβ1 hU
  have hℓ : -Real.log β ≠ 0 := by
    have := Real.log_neg hβ1.1 hβ1.2; exact ne_of_gt (by linarith)
  have hlogU : Real.log (Uf H β) = Real.log (β * Uf H β) + -Real.log β := by
    rw [Real.log_mul hβ1.1.ne' hU.ne']; ring
  rw [Pi.div_apply, hlogU, ← add_div, div_add_one hℓ, ← mul_div_assoc,
    div_div_div_cancel_right₀ hℓ]

theorem thm3 [Countable I] [Infinite I] (hG : H.gibbs) (xi : ℝ) (hxi : HasPairRatio H xi) :
    Tendsto (fun E => E * betaAtEnergy H E / entropyExponent xi) atTop (𝓝 (1 : ℝ)) ∧
    Tendsto (fun E => equilibriumEntropyNats H E / (entropyExponent xi * Real.log E))
      atTop (𝓝 (1 : ℝ)) ∧
    Tendsto (entropyRemainder H xi) atTop (𝓝 (0 : ℝ)) := by
  have hη0 : 0 < entropyExponent xi := by
    unfold entropyExponent; have := hxi.1; apply div_pos one_pos; linarith
  have Tb := beta_tendsto H hG
  have hspec : ∀ᶠ E in atTop, semiboundedGroundEnergy H < E := eventually_gt_atTop _
  have hUE : ∀ᶠ E in atTop, Uf H (betaAtEnergy H E) = E := by
    filter_upwards [hspec] with E hE
    exact (equil_iff_U H hG E _ (beta_spec H hG E hE).1).1 (beta_spec H hG E hE)
  have P2 : Tendsto (fun E => equilibriumEntropyNats H E / (entropyExponent xi * Real.log E))
      atTop (𝓝 1) := by
    have := (F_tendsto H hG xi hxi).comp Tb
    refine this.congr' ?_
    filter_upwards [hspec, hUE] with E hE hU
    simp only [Function.comp]
    rw [entropy_formula' H hG E hE, hU]
  refine ⟨?_, P2, ?_⟩
  · have := ((betaU_tendsto H hG xi hxi).comp Tb).div_const (entropyExponent xi)
    rw [div_self hη0.ne'] at this
    refine this.congr' ?_
    filter_upwards [hUE] with E hU
    simp only [Function.comp]
    rw [hU]; ring
  · have := P2.sub_const 1
    rw [sub_self] at this
    refine this.congr' ?_
    filter_upwards with E
    unfold entropyRemainder; rfl

end Gc6Gibbs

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

theorem solution {I : Type} [Countable I] [Infinite I]
    (H : Spectral.Hamiltonian I) (hG : H.gibbs) (xi : ℝ) (hxi : HasPairRatio H xi) :
    Tendsto (fun E => E * betaAtEnergy H E / entropyExponent xi) atTop (𝓝 (1 : ℝ)) ∧
    Tendsto (fun E => equilibriumEntropyNats H E / (entropyExponent xi * Real.log E))
      atTop (𝓝 (1 : ℝ)) ∧
    Tendsto (entropyRemainder H xi) atTop (𝓝 (0 : ℝ)) := by
  exact Gc6Gibbs.thm3 H hG xi hxi

end
