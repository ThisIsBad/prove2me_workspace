import Mathlib
import Definitions.Def_DuanEP_Pure_pairCoeff
import Definitions.Def_DuanEP_Pure_jointCoeff
import Definitions.Def_DuanEP_Pure_entanglement
import Definitions.Def_DuanEP_Pure_postState
import Definitions.Def_DuanEP_Pure_outcomeState
import Definitions.Def_DuanEP_Pure_IsMaximallyEntangled

open Filter Topology

/-! ### Concentration of the logarithm of the count -/

namespace DuanEP.Pure.LCC

lemma hs_conv {f g : ℕ → ℝ} {a b : ℝ} (h : HasSum f a) (e : ∀ j, g j = f j) (e2 : b = a) :
    HasSum g b := by
  rw [e2, funext e]; exact h

lemma fpos (m j : ℕ) (hm : 1 ≤ m) : 0 < fCount m j := by
  unfold fCount; exact Nat.choose_pos (by omega)

lemma f_succ (m j : ℕ) : ((j + 1 : ℕ) : ℝ) * fCount m (j + 1) = m * fCount (m + 1) j := by
  unfold fCount
  have h := Nat.choose_succ_right_eq (j + m) j
  have e1 : j + 1 + m - 1 = j + m := by omega
  have e2 : j + (m + 1) - 1 = j + m := by omega
  have e3 : j + m - j = m := by omega
  rw [e1, e2]
  rw [e3] at h
  have h' : ((j + m).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) = (j + m).choose j * m := by
    exact_mod_cast h
  linarith

lemma sum0 (x : ℝ) (h0 : 0 < x) (h1 : x < 1) (m : ℕ) (hm : 1 ≤ m) :
    HasSum (fun j : ℕ => (fCount m j : ℝ) * x ^ j) (1 / (1 - x) ^ m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h := hasSum_choose_mul_geometric_of_norm_lt_one (r := x) k
    (by rw [Real.norm_eq_abs, abs_of_pos h0]; exact h1)
  have e : (fun j : ℕ => (fCount (k + 1) j : ℝ) * x ^ j) =
      fun n : ℕ => ((n + k).choose k : ℝ) * x ^ n := by
    funext j
    have : fCount (k + 1) j = (j + k).choose k := by
      unfold fCount
      have : j + (k + 1) - 1 = j + k := by omega
      rw [this, Nat.choose_symm_add]
    rw [this]
  rw [e]; exact h

lemma sum1 (x : ℝ) (h0 : 0 < x) (h1 : x < 1) (m : ℕ) :
    HasSum (fun j : ℕ => (j : ℝ) * ((fCount m j : ℝ) * x ^ j)) (m * x / (1 - x) ^ (m + 1)) := by
  rw [← hasSum_nat_add_iff' 1]
  have h := (sum0 x h0 h1 (m + 1) (by omega)).mul_left (m * x)
  refine hs_conv h (fun j => ?_) ?_
  · have := f_succ m j
    rw [pow_succ]
    linear_combination (x ^ j * x) * this
  · simp; ring

lemma sum2 (x : ℝ) (h0 : 0 < x) (h1 : x < 1) (m : ℕ) :
    HasSum (fun j : ℕ => (j : ℝ) * ((j : ℝ) - 1) * ((fCount m j : ℝ) * x ^ j))
      (m * (m + 1) * x ^ 2 / (1 - x) ^ (m + 2)) := by
  rw [← hasSum_nat_add_iff' 1]
  have h := (sum1 x h0 h1 (m + 1)).mul_left (m * x)
  refine hs_conv h (fun j => ?_) ?_
  · have := f_succ m j
    rw [pow_succ]
    push_cast at this ⊢
    linear_combination (x ^ j * x * j) * this
  · simp; ring

lemma prob (x : ℝ) (h0 : 0 < x) (h1 : x < 1) (m : ℕ) (hm : 1 ≤ m) :
    HasSum (fun j : ℕ => (1 - x) ^ m * x ^ j * fCount m j) 1 := by
  have h := (sum0 x h0 h1 m hm).mul_left ((1 - x) ^ m)
  have hx : (1 - x) ≠ 0 := by linarith
  refine hs_conv h (fun j => ?_) ?_
  · ring
  · field_simp

lemma var (x : ℝ) (h0 : 0 < x) (h1 : x < 1) (m : ℕ) (hm : 1 ≤ m) :
    HasSum (fun j : ℕ => (1 - x) ^ m * x ^ j * fCount m j * ((j : ℝ) - m * (x / (1 - x))) ^ 2)
      (m * (x / (1 - x) ^ 2)) := by
  have hx : (1 - x) ≠ 0 := by linarith
  have h := (((sum2 x h0 h1 m).add ((sum1 x h0 h1 m).mul_left (1 - 2 * (m * (x / (1 - x)))))).add
    ((sum0 x h0 h1 m hm).mul_left ((m * (x / (1 - x))) ^ 2))).mul_left ((1 - x) ^ m)
  refine hs_conv h (fun j => ?_) ?_
  · ring
  · have h' : (1 - x) ^ m ≠ 0 := pow_ne_zero _ hx
    rw [pow_add, pow_add]
    field_simp
    ring

/-- log identity -/
lemma log_id (x : ℝ) (h0 : 0 < x) (h1 : x < 1) (m : ℕ) (hm : 1 ≤ m) (j : ℕ) :
    Real.log (fCount m j) - m * (-Real.log (1 - x) - x / (1 - x) * Real.log x) =
      Real.log ((1 - x) ^ m * x ^ j * fCount m j) + (j - m * (x / (1 - x))) * (-Real.log x) := by
  have hf : (fCount m j : ℝ) ≠ 0 := by exact_mod_cast (fpos m j hm).ne'
  have hx : (1 - x) ≠ 0 := by linarith
  rw [Real.log_mul (by positivity) hf, Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  ring

lemma prob_le_one (x : ℝ) (h0 : 0 < x) (h1 : x < 1) (m : ℕ) (hm : 1 ≤ m) (j : ℕ) :
    (1 - x) ^ m * x ^ j * fCount m j ≤ 1 := by
  have hx : 0 < 1 - x := by linarith
  exact le_hasSum (prob x h0 h1 m hm) j (fun _ _ => by positivity)

lemma pointwise (x : ℝ) (h0 : 0 < x) (h1 : x < 1) (E ε δ η : ℝ) (m : ℕ) (hm : 1 ≤ m)
    (hE : E = -Real.log (1 - x) - x / (1 - x) * Real.log x)
    (hδ : 0 < δ) (hD : η + δ * (-Real.log x) ≤ ε * E) (j : ℕ) :
    (1 - x) ^ m * x ^ j * fCount m j ≤
      (1 - x) ^ m * x ^ j * fCount m j *
        (if |Real.log (fCount m j) - m * E| ≤ ε * m * E then 1 else 0) +
      (1 - x) ^ m * x ^ j * fCount m j * ((j : ℝ) - m * (x / (1 - x))) ^ 2 * ((δ * m) ^ 2)⁻¹ +
      (if j ∈ Finset.range (⌊(x / (1 - x) + δ) * m⌋₊ + 1) then Real.exp (-η * m) else 0) := by
  have hx : 0 < 1 - x := by linarith
  have hf : (0 : ℝ) < fCount m j := by exact_mod_cast fpos m j hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hp1 := prob_le_one x h0 h1 m hm j
  have hid := log_id x h0 h1 m hm j
  rw [← hE] at hid
  set p := (1 - x) ^ m * x ^ j * (fCount m j : ℝ) with hp
  have hp0 : 0 < p := by positivity
  have hL : 0 ≤ -Real.log x := by
    have := Real.log_nonpos h0.le h1.le; linarith
  have t2 : 0 ≤ p * ((j : ℝ) - m * (x / (1 - x))) ^ 2 * ((δ * m) ^ 2)⁻¹ := by positivity
  have t3 : 0 ≤ (if j ∈ Finset.range (⌊(x / (1 - x) + δ) * m⌋₊ + 1) then Real.exp (-η * m) else 0) := by
    split_ifs <;> positivity
  by_cases hg : |Real.log (fCount m j) - m * E| ≤ ε * m * E
  · rw [if_pos hg]; linarith
  rw [if_neg hg, mul_zero, zero_add]
  by_cases hc : |(j : ℝ) - m * (x / (1 - x))| ≤ δ * m
  · -- small probability
    have hj : j ∈ Finset.range (⌊(x / (1 - x) + δ) * m⌋₊ + 1) := by
      rw [Finset.mem_range, Nat.lt_succ_iff]
      apply Nat.le_floor
      have := (abs_le.1 hc).2
      linarith
    rw [if_pos hj]
    have : p ≤ Real.exp (-η * m) := by
      by_contra hcon
      push Not at hcon
      apply hg
      have hl : -η * m < Real.log p := (Real.lt_log_iff_exp_lt hp0).2 hcon
      have hl0 : Real.log p ≤ 0 := Real.log_nonpos hp0.le hp1
      rw [hid]
      have a1 : |Real.log p| ≤ η * m := by rw [abs_le]; constructor <;> nlinarith
      have a2 : |((j : ℝ) - m * (x / (1 - x))) * (-Real.log x)| ≤ δ * m * (-Real.log x) := by
        rw [abs_mul, abs_of_nonneg hL]
        exact mul_le_mul_of_nonneg_right hc hL
      calc _ ≤ _ := abs_add_le _ _
        _ ≤ η * m + δ * m * (-Real.log x) := add_le_add a1 a2
        _ = (η + δ * (-Real.log x)) * m := by ring
        _ ≤ (ε * E) * m := mul_le_mul_of_nonneg_right hD hm'.le
        _ = _ := by ring
    linarith
  · push Not at hc
    have hsq : (δ * m) ^ 2 ≤ ((j : ℝ) - m * (x / (1 - x))) ^ 2 := by
      rw [← sq_abs ((j : ℝ) - m * (x / (1 - x)))]
      exact pow_le_pow_left₀ (by positivity) hc.le 2
    have : p ≤ p * ((j : ℝ) - m * (x / (1 - x))) ^ 2 * ((δ * m) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hsq hp0.le
    linarith

lemma E_pos (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    0 < -Real.log (1 - x) - x / (1 - x) * Real.log x := by
  have a := Real.log_neg (by linarith : 0 < 1 - x) (by linarith)
  have b := Real.log_neg h0 h1
  have : 0 < x / (1 - x) := div_pos h0 (by linarith)
  nlinarith

lemma core (x : ℝ) (h0 : 0 < x) (h1 : x < 1) (E ε : ℝ) (hε : 0 < ε)
    (hE : E = -Real.log (1 - x) - x / (1 - x) * Real.log x) :
    Tendsto (fun m : ℕ => ∑' j : ℕ,
      ENNReal.ofReal ((1 - x) ^ m * x ^ j * fCount m j) *
        (if |Real.log (fCount m j) - m * E| ≤ ε * m * E then 1 else 0))
      atTop (𝓝 1) := by
  have hx : 0 < 1 - x := by linarith
  have hEp : 0 < E := hE ▸ E_pos x h0 h1
  have hL : 0 < -Real.log x := by have := Real.log_neg h0 h1; linarith
  set η := ε * E / 2 with hη
  set δ := ε * E / (2 * (-Real.log x)) with hδ
  have hη0 : 0 < η := by positivity
  have hδ0 : 0 < δ := by positivity
  have hD : η + δ * (-Real.log x) ≤ ε * E := by
    apply le_of_eq; rw [hη, hδ]
    have : Real.log x ≠ 0 := by linarith
    field_simp; ring
  set K := x / (1 - x) + δ with hK
  have hK0 : 0 < K := by positivity
  set bad : ℕ → ℝ := fun m => m * (x / (1 - x) ^ 2) * ((δ * m) ^ 2)⁻¹ +
    (K * m + 1) * Real.exp (-η * m) with hbad
  have hbad0 : Tendsto bad atTop (𝓝 0) := by
    have t1 : Tendsto (fun m : ℕ => (x / (1 - x) ^ 2 / δ ^ 2) * (m : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (x / (1 - x) ^ 2 / δ ^ 2)
    have t2 : Tendsto (fun m : ℕ => K * ((m : ℝ) ^ (1:ℕ) * Real.exp (-η * m)) +
        (m : ℝ) ^ (0:ℕ) * Real.exp (-η * m)) atTop (𝓝 0) := by
      have a (n : ℕ) : Tendsto (fun m : ℕ => (m : ℝ) ^ n * Real.exp (-η * m)) atTop (𝓝 0) := by
        have := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) η hη0).comp
          tendsto_natCast_atTop_atTop
        refine this.congr fun m => ?_
        simp [Function.comp]
      simpa using ((a 1).const_mul K).add (a 0)
    have := t1.add t2
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm' : (m : ℝ) ≠ 0 := by positivity
    simp only [hbad]
    field_simp
  have hlow : Tendsto (fun m => ENNReal.ofReal (1 - bad m)) atTop (𝓝 1) := by
    have : Tendsto (fun m => 1 - bad m) atTop (𝓝 1) := by simpa using hbad0.const_sub 1
    have h := (ENNReal.continuous_ofReal.tendsto 1).comp this
    rw [ENNReal.ofReal_one] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hP := prob x h0 h1 m hm
    set ind : ℕ → ℝ := fun j => if |Real.log (fCount m j) - m * E| ≤ ε * m * E then 1 else 0
      with hind
    have i0 : ∀ j, 0 ≤ ind j := fun j => by simp only [hind]; split_ifs <;> norm_num
    have i1 : ∀ j, ind j ≤ 1 := fun j => by simp only [hind]; split_ifs <;> norm_num
    have p0 : ∀ j : ℕ, 0 ≤ (1 - x) ^ m * x ^ j * fCount m j := fun j => by positivity
    have hS : Summable (fun j : ℕ => (1 - x) ^ m * x ^ j * fCount m j * ind j) :=
      Summable.of_nonneg_of_le (fun j => mul_nonneg (p0 j) (i0 j))
        (fun j => mul_le_of_le_one_right (p0 j) (i1 j)) hP.summable
    have he : (fun j : ℕ => ENNReal.ofReal ((1 - x) ^ m * x ^ j * fCount m j) *
        (if |Real.log (fCount m j) - m * E| ≤ ε * m * E then 1 else 0)) =
        fun j => ENNReal.ofReal ((1 - x) ^ m * x ^ j * fCount m j * ind j) := by
      funext j
      rw [ENNReal.ofReal_mul (p0 j)]
      congr 1
      simp only [hind]; split_ifs <;> simp
    rw [he, ← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (p0 j) (i0 j)) hS]
    apply ENNReal.ofReal_le_ofReal
    have h3 : HasSum (fun j : ℕ => if j ∈ Finset.range (⌊K * m⌋₊ + 1) then Real.exp (-η * m) else 0)
        ((⌊K * m⌋₊ + 1 : ℕ) * Real.exp (-η * m)) := by
      have := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) (s := Finset.range (⌊K * m⌋₊ + 1))
        (f := fun j : ℕ => if j ∈ Finset.range (⌊K * m⌋₊ + 1) then Real.exp (-η * m) else 0)
        (fun j hj => if_neg hj)
      refine hs_conv this (fun _ => rfl) ?_
      rw [Finset.sum_congr rfl (fun j hj => if_pos hj)]
      simp
    have hle := hasSum_le (pointwise x h0 h1 E ε δ η m hm hE hδ0 hD) hP
      ((hS.hasSum.add ((var x h0 h1 m hm).mul_right _)).add h3)
    have hfl : ((⌊K * m⌋₊ + 1 : ℕ) : ℝ) ≤ K * m + 1 := by
      push_cast
      have := Nat.floor_le (by positivity : 0 ≤ K * (m : ℝ))
      linarith
    have := mul_le_mul_of_nonneg_right hfl (Real.exp_pos (-η * m)).le
    simp only [hbad]
    linarith
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hP := prob x h0 h1 m hm
    have p0 : ∀ j : ℕ, 0 ≤ (1 - x) ^ m * x ^ j * fCount m j := fun j => by positivity
    calc _ ≤ ∑' j : ℕ, ENNReal.ofReal ((1 - x) ^ m * x ^ j * fCount m j) :=
          ENNReal.tsum_le_tsum fun j => mul_le_of_le_one_right (zero_le) (by split_ifs <;> simp)
      _ = 1 := by rw [← ENNReal.ofReal_tsum_of_nonneg p0 hP.summable, hP.tsum_eq]; simp

lemma E_eq (r : ℝ) (hr : r ≠ 0) :
    Real.cosh r ^ 2 * Real.log (Real.cosh r ^ 2) - Real.sinh r ^ 2 * Real.log (Real.sinh r ^ 2) =
      -Real.log (1 - Real.tanh r ^ 2) -
        Real.tanh r ^ 2 / (1 - Real.tanh r ^ 2) * Real.log (Real.tanh r ^ 2) := by
  have hc : 0 < Real.cosh r := Real.cosh_pos r
  have hs : Real.sinh r ≠ 0 := by rwa [Ne, Real.sinh_eq_zero]
  have hcs := Real.cosh_sq r
  have e1 : 1 - Real.tanh r ^ 2 = (Real.cosh r ^ 2)⁻¹ := by
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp; linarith
  have e2 : Real.tanh r ^ 2 = Real.sinh r ^ 2 / Real.cosh r ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow]
  rw [e1, e2, Real.log_inv, Real.log_div (by positivity) (by positivity)]
  have : Real.sinh r ^ 2 / Real.cosh r ^ 2 / (Real.cosh r ^ 2)⁻¹ = Real.sinh r ^ 2 := by
    field_simp
  rw [this]
  linear_combination (Real.log (Real.cosh r ^ 2)) * hcs

end DuanEP.Pure.LCC

namespace DuanEP.Pure.LCC


theorem log_count_concentration (r ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun m : ℕ => ∑' j : ℕ,
      ENNReal.ofReal ((1 - Real.tanh r ^ 2) ^ m * Real.tanh r ^ (2 * j) * fCount m j) *
        (if |Real.log (fCount m j) - m * (Real.cosh r ^ 2 * Real.log (Real.cosh r ^ 2) -
              Real.sinh r ^ 2 * Real.log (Real.sinh r ^ 2))|
            ≤ ε * m * (Real.cosh r ^ 2 * Real.log (Real.cosh r ^ 2) -
              Real.sinh r ^ 2 * Real.log (Real.sinh r ^ 2)) then 1 else 0))
      atTop (𝓝 1) := by
  by_cases hr : r = 0
  · subst hr
    refine tendsto_const_nhds.congr fun m => ?_
    rw [tsum_eq_single 0]
    · simp [fCount]
    · intro j hj
      simp [hj]
  · have ht : Real.tanh r ≠ 0 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_ne_zero (by rwa [Ne, Real.sinh_eq_zero]) (Real.cosh_pos r).ne'
    have h0 : 0 < Real.tanh r ^ 2 := by positivity
    have h1 : Real.tanh r ^ 2 < 1 := by
      have : 0 < (Real.cosh r ^ 2)⁻¹ := by have := Real.cosh_pos r; positivity
      have e1 : 1 - Real.tanh r ^ 2 = (Real.cosh r ^ 2)⁻¹ := by
        have hc := Real.cosh_pos r
        have hcs := Real.cosh_sq r
        rw [Real.tanh_eq_sinh_div_cosh]; field_simp; linarith
      linarith
    simp only [pow_mul]
    exact core _ h0 h1 _ ε hε (E_eq r hr)

end DuanEP.Pure.LCC

section
open scoped ENNReal

namespace DuanEP.Pure.Ent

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

lemma hs_conv {I : Type} {f g : I → ℝ} {a b : ℝ} (h : HasSum f a) (e : ∀ j, g j = f j)
    (e2 : b = a) : HasSum g b := by
  rw [e2, funext e]; exact h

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

lemma marg {I : Type} (ψ : I × I → ℂ) (d : I → ℝ) (h0 : ∀ a b, a ≠ b → ψ (a, b) = 0)
    (h1 : ∀ a, ψ (a, a) * star (ψ (a, a)) = d a) :
    traceSecond (pureKernel ψ) = dg d := by
  funext i j
  unfold traceSecond pureKernel dg
  rw [tsum_eq_single i (fun r hr => by rw [h0 i r hr.symm, zero_mul])]
  by_cases h : i = j
  · subst h; rw [h1, diagonal_apply_eq]
  · rw [h0 j i (Ne.symm h), diagonal_apply_ne _ h]; simp

lemma card_adt (m j : ℕ) : (Finset.Nat.antidiagonalTuple m j).card = (j + m - 1).choose j := by
  have h := Finset.card_finsuppAntidiag_nat_eq_choose (s := (Finset.univ : Finset (Fin m))) j
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [Nat.add_comm j m, ← h]
  symm
  apply Finset.card_bij (fun (f : Fin m →₀ ℕ) _ => (⇑f : Fin m → ℕ))
  · intro f hf
    rw [Finset.mem_finsuppAntidiag] at hf
    rw [Finset.Nat.mem_antidiagonalTuple]
    simpa [Finsupp.sum_fintype] using hf.1
  · intro f _ g _ h
    exact DFunLike.coe_injective h
  · intro b hb
    rw [Finset.Nat.mem_antidiagonalTuple] at hb
    refine ⟨Finsupp.equivFunOnFinite.symm b, ?_, rfl⟩
    rw [Finset.mem_finsuppAntidiag]
    refine ⟨?_, by simp⟩
    simpa [Finsupp.sum_fintype] using hb

lemma fCount_pos (m j : ℕ) (hm : 1 ≤ m) : 0 < fCount m j := by
  unfold fCount; exact Nat.choose_pos (by omega)

/-- uniform weights on the tuples of sum `j` -/
noncomputable def w (m j : ℕ) (a : Fin m → ℕ) : ℝ :=
  if a ∈ Finset.Nat.antidiagonalTuple m j then ((fCount m j : ℝ))⁻¹ else 0

lemma marg_outcome (m j : ℕ) :
    traceSecond (pureKernel (outcomeState m j)) = dg (w m j) := by
  apply marg
  · intro a b hab; simp [outcomeState, hab]
  · intro a
    have hiff : totalNumber a = j ↔ a ∈ Finset.Nat.antidiagonalTuple m j :=
      Finset.Nat.mem_antidiagonalTuple.symm
    unfold outcomeState w
    by_cases h : totalNumber a = j
    · rw [if_pos ⟨rfl, h⟩, if_pos (hiff.1 h), Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul]
      congr 1
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    · rw [if_neg (fun h' => h h'.2), if_neg (fun h' => h (hiff.2 h'))]
      simp

lemma sum_w (m j : ℕ) (g : ℝ → ℝ) (g0 : g 0 = 0) :
    HasSum (fun a => g (w m j a)) (fCount m j * g ((fCount m j : ℝ))⁻¹) := by
  have := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional _)
    (s := Finset.Nat.antidiagonalTuple m j) (f := fun a => g (w m j a))
    (fun a ha => by simp only [w, if_neg ha, g0])
  refine hs_conv this (fun _ => rfl) ?_
  rw [Finset.sum_congr rfl (fun a ha => by rw [w, if_pos ha] : ∀ a ∈ Finset.Nat.antidiagonalTuple m j,
    g (w m j a) = g ((fCount m j : ℝ))⁻¹), Finset.sum_const, card_adt, nsmul_eq_mul]
  rfl

lemma entropy_outcome (m : ℕ) (hm : 1 ≤ m) (j : ℕ) :
    entanglement (outcomeState m j) = ENNReal.ofReal (Real.log (fCount m j)) := by
  have hf : (0 : ℝ) < fCount m j := by exact_mod_cast fCount_pos m j hm
  unfold entanglement
  rw [marg_outcome]
  apply entropy_dg
  · intro a; unfold w; split_ifs <;> positivity
  · refine hs_conv (sum_w m j id rfl) (fun _ => rfl) ?_
    simp only [id]; field_simp
  · refine hs_conv (sum_w m j Real.negMulLog Real.negMulLog_zero) (fun _ => rfl) ?_
    unfold Real.negMulLog
    rw [Real.log_inv]; field_simp

lemma maxent_outcome (m : ℕ) (hm : 1 ≤ m) (j : ℕ) :
    IsMaximallyEntangled (outcomeState m j) (fCount m j) := by
  refine ⟨fCount_pos m j hm, ?_⟩
  have e : Fin (fCount m j) ≃ {a // a ∈ Finset.Nat.antidiagonalTuple m j} :=
    (Finset.equivFinOfCardEq (card_adt m j)).symm
  refine ⟨fun k => lp.single 2 (e k : Fin m → ℕ) (1 : ℂ), ?_, ?_⟩
  · rw [orthonormal_iff_ite]
    intro k l
    rw [lp.inner_single_left]
    by_cases h : k = l
    · subst h; simp [lp.single_apply]
    · have : (e k : Fin m → ℕ) ≠ e l := fun h' => h (e.injective (Subtype.ext h'))
      simp [lp.single_apply, h, this]
  · rw [marg_outcome]
    funext a b
    have hr : ∀ k, QAlgorithms.Papers.Independent.Dependency50.P33.rankOne
        (lp.single 2 (e k : Fin m → ℕ) (1 : ℂ) : QAlgorithms.RealRegisters.Hilbert (Fin m → ℕ)) a b =
        if a = b ∧ (e k : Fin m → ℕ) = a then 1 else 0 := by
      intro k
      unfold QAlgorithms.Papers.Independent.Dependency50.P33.rankOne
      by_cases h1 : (e k : Fin m → ℕ) = a
      · by_cases h2 : a = b
        · subst h2; simp [lp.single_apply, h1]
        · have : b ≠ (e k : Fin m → ℕ) := by rw [h1]; exact Ne.symm h2
          simp [lp.single_apply, h2, this]
      · simp [lp.single_apply, h1, Ne.symm h1]
    simp only [hr]
    by_cases hab : a = b
    · subst hab
      rw [dg_eq]
      unfold w
      by_cases ha : a ∈ Finset.Nat.antidiagonalTuple m j
      · rw [if_pos ha, Finset.sum_eq_single (e.symm ⟨a, ha⟩)]
        · simp
        · intro k _ hk
          rw [if_neg]
          rintro ⟨_, h⟩
          apply hk
          rw [Equiv.eq_symm_apply]; exact Subtype.ext h
        · simp
      · rw [if_neg ha, Finset.sum_eq_zero]
        · simp
        · intro k _
          rw [if_neg]
          rintro ⟨_, h⟩
          exact ha (h ▸ (e k).2)
    · rw [dg_ne _ _ _ hab]
      simp [hab]

end DuanEP.Pure.Ent

namespace DuanEP.Pure.Ent
lemma log_mul_pow (x : ℝ) (h1 : x < 1) (n : ℕ) :
    Real.negMulLog ((1 - x) * x ^ n) =
      (-(1 - x) * Real.log (1 - x)) * x ^ n + (-(1 - x) * Real.log x) * (n * x ^ n) := by
  unfold Real.negMulLog
  by_cases hx : x ^ n = 0
  · simp [hx]
  · rw [Real.log_mul (by linarith) hx, Real.log_pow]; ring



theorem pair_entanglement (r : ℝ) :
    HasSum (fun p : ℕ × ℕ => ‖pairCoeff r p‖ ^ 2) 1 ∧
      entanglement (pairCoeff r) = ENNReal.ofReal
        (Real.cosh r ^ 2 * Real.log (Real.cosh r ^ 2) - Real.sinh r ^ 2 * Real.log (Real.sinh r ^ 2)) := by
  have hc : 0 < Real.cosh r := Real.cosh_pos r
  have hcs := Real.cosh_sq r
  have e1 : 1 - Real.tanh r ^ 2 = (Real.cosh r ^ 2)⁻¹ := by
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp; linarith
  have e2 : Real.tanh r ^ 2 = Real.sinh r ^ 2 / Real.cosh r ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow]
  have hpos : 0 < 1 - Real.tanh r ^ 2 := by rw [e1]; positivity
  set x := Real.tanh r ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hn : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hx0]; linarith
  have hg := (hasSum_geometric_of_norm_lt_one hn)
  have hd : HasSum (fun n : ℕ => (1 - x) * x ^ n) 1 := by
    have := hg.mul_left (1 - x)
    rwa [mul_inv_cancel₀ hpos.ne'] at this
  have hsq : ∀ a : ℕ, (Real.sqrt (1 - x) * Real.tanh r ^ a) ^ 2 = (1 - x) * x ^ a := by
    intro a
    rw [mul_pow, Real.sq_sqrt hpos.le, hx, ← pow_mul, ← pow_mul, mul_comm a 2]
  constructor
  · have hinj : Function.Injective (fun n : ℕ => (n, n)) := fun a b h => (Prod.mk.inj h).1
    rw [← hinj.hasSum_iff]
    · convert hd using 1
      funext a
      simp only [Function.comp, pairCoeff, if_true, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact hsq a
    · rintro ⟨a, b⟩ hab
      have : a ≠ b := fun h => hab ⟨a, by simp [h]⟩
      simp [pairCoeff, this]
  · unfold entanglement
    rw [marg (pairCoeff r) (fun n => (1 - x) * x ^ n)]
    · apply entropy_dg _ _ (fun i => by positivity) hd
      simp only [log_mul_pow x (by linarith)]
      have h2 := (hg.mul_left (-(1 - x) * Real.log (1 - x))).add
        ((hasSum_coe_mul_geometric_of_norm_lt_one hn).mul_left (-(1 - x) * Real.log x))
      refine hs_conv h2 (fun _ => rfl) ?_
      rw [e1, Real.log_inv]
      by_cases hs : Real.sinh r = 0
      · have : x = 0 := by rw [e2, hs]; simp
        have hc1 : Real.cosh r ^ 2 = 1 := by rw [hcs, hs]; simp
        rw [this, hc1, hs]; simp
      · rw [e2, Real.log_div (by positivity) (by positivity)]
        field_simp
        rw [hcs]; ring
    · intro a b hab; simp [pairCoeff, hab]
    · intro a
      simp only [pairCoeff, if_true]
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1
      rw [← hsq a, pow_two (√(1 - x) * _)]

end DuanEP.Pure.Ent

end

namespace DuanEP.Pure.Goal

/-- a global phase does not change the rank-one operator -/
lemma kernel_phase {I : Type} (ψ : I → ℂ) (c : ℂ) (hc : c * star c = 1) :
    pureKernel (fun p => c * ψ p) = pureKernel ψ := by
  funext p q
  simp only [pureKernel, star_mul']
  linear_combination (ψ p * star (ψ q)) * hc

lemma joint_diag (m : ℕ) (r : ℝ) (a b : Fin m → ℕ) : jointCoeff m r (a, b) =
    if a = b then (((Real.sqrt (1 - Real.tanh r ^ 2)) ^ m * Real.tanh r ^ (totalNumber a) : ℝ) : ℂ)
      else 0 := by
  by_cases hab : a = b
  · subst hab
    simp only [jointCoeff, pairCoeff, if_true]
    rw [← Complex.ofReal_prod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
    rfl
  · rw [if_neg hab]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hab
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [pairCoeff, hi]

/-- amplitude in the sector of total number `j` -/
noncomputable def amp (m : ℕ) (r : ℝ) (j : ℕ) : ℝ :=
  (Real.sqrt (1 - Real.tanh r ^ 2)) ^ m * Real.tanh r ^ j

lemma proj_eq (m : ℕ) (r : ℝ) (j : ℕ) (a b : Fin m → ℕ) :
    numberProj j (jointCoeff m r) (a, b) =
      if a = b ∧ totalNumber a = j then (amp m r j : ℂ) else 0 := by
  unfold numberProj amp
  rw [joint_diag]
  by_cases h1 : a = b <;> by_cases h2 : totalNumber a = j <;> simp [h1, h2]
  all_goals (subst h1; simp [h2])

lemma tanh_lt (r : ℝ) : 0 < 1 - Real.tanh r ^ 2 := by
  have hc : 0 < Real.cosh r := Real.cosh_pos r
  have hcs := Real.cosh_sq r
  have e1 : 1 - Real.tanh r ^ 2 = (Real.cosh r ^ 2)⁻¹ := by
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp; linarith
  rw [e1]; positivity

lemma amp_sq (m : ℕ) (r : ℝ) (j : ℕ) :
    amp m r j ^ 2 = (1 - Real.tanh r ^ 2) ^ m * Real.tanh r ^ (2 * j) := by
  unfold amp
  rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul, Real.sq_sqrt (tanh_lt r).le, ← pow_mul,
    mul_comm j 2]

lemma born_eq (m : ℕ) (r : ℝ) (j : ℕ) : bornProb (jointCoeff m r) j =
    ENNReal.ofReal ((1 - Real.tanh r ^ 2) ^ m * Real.tanh r ^ (2 * j) * fCount m j) := by
  classical
  unfold bornProb
  rw [tsum_eq_sum (s := (Finset.Nat.antidiagonalTuple m j).image (fun a => (a, a)))]
  · rw [Finset.sum_image (fun x _ y _ h => (Prod.mk.inj h).1)]
    have : ∀ a ∈ Finset.Nat.antidiagonalTuple m j,
        (‖numberProj j (jointCoeff m r) (a, a)‖₊ : ENNReal) ^ 2 = ENNReal.ofReal (amp m r j ^ 2) := by
      intro a ha
      have ht : totalNumber a = j := Finset.Nat.mem_antidiagonalTuple.1 ha
      rw [proj_eq, if_pos ⟨rfl, ht⟩, ← enorm_eq_nnnorm, ← ofReal_norm,
        ← ENNReal.ofReal_pow (norm_nonneg _), Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Ent.card_adt, nsmul_eq_mul, amp_sq,
      mul_comm _ (fCount m j : ℝ), ENNReal.ofReal_mul (p := (fCount m j : ℝ)) (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rfl
  · rintro ⟨a, b⟩ hp
    rw [proj_eq, if_neg]
    · simp
    · rintro ⟨h, ht⟩
      apply hp
      rw [Finset.mem_image]
      exact ⟨a, Finset.Nat.mem_antidiagonalTuple.2 ht, by rw [h]⟩

lemma post_kernel (m : ℕ) (hm : 1 ≤ m) (r : ℝ) (j : ℕ) (h : bornProb (jointCoeff m r) j ≠ 0) :
    pureKernel (postState (jointCoeff m r) j) = pureKernel (outcomeState m j) := by
  have hC : amp m r j ≠ 0 := by
    intro h0
    apply h
    rw [born_eq, ← amp_sq, h0]; simp
  have hf : (0 : ℝ) < fCount m j := by exact_mod_cast Ent.fCount_pos m j hm
  have e : postState (jointCoeff m r) j =
      fun p => ((amp m r j / |amp m r j| : ℝ) : ℂ) * outcomeState m j p := by
    funext ⟨a, b⟩
    unfold postState outcomeState
    rw [proj_eq, born_eq, ← amp_sq, ENNReal.toReal_ofReal (by positivity),
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    by_cases hc : a = b ∧ totalNumber a = j
    · rw [if_pos hc, if_pos hc, ← Complex.ofReal_div, ← Complex.ofReal_mul]
      congr 1
      rw [div_mul_eq_div_div, div_eq_mul_inv (amp m r j / _)]
    · rw [if_neg hc, if_neg hc]; simp
  rw [e]
  apply kernel_phase
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, div_mul_div_comm,
    abs_mul_abs_self, div_self (mul_ne_zero hC hC), Complex.ofReal_one]

lemma post_good (m : ℕ) (hm : 1 ≤ m) (r : ℝ) (j : ℕ) (h : bornProb (jointCoeff m r) j ≠ 0) :
    IsMaximallyEntangled (postState (jointCoeff m r) j) (fCount m j) ∧
      entanglement (postState (jointCoeff m r) j) = ENNReal.ofReal (Real.log (fCount m j)) := by
  have hk := post_kernel m hm r j h
  have ho := And.intro (Ent.maxent_outcome m hm j) (Ent.entropy_outcome m hm j)
  unfold IsMaximallyEntangled entanglement at ho ⊢
  rw [hk]; exact ho

/-- the total Born probability is one -/
lemma born_sum (m : ℕ) (hm : 1 ≤ m) (r : ℝ) : ∑' j, bornProb (jointCoeff m r) j = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hx1 : 0 < 1 - Real.tanh r ^ 2 := by
    have hc : 0 < Real.cosh r := Real.cosh_pos r
    have hcs := Real.cosh_sq r
    have e1 : 1 - Real.tanh r ^ 2 = (Real.cosh r ^ 2)⁻¹ := by
      rw [Real.tanh_eq_sinh_div_cosh]; field_simp; linarith
    rw [e1]; positivity
  have hx0 : 0 ≤ Real.tanh r ^ 2 := by positivity
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one (r := Real.tanh r ^ 2) k
    (by rw [Real.norm_eq_abs, abs_of_nonneg hx0]; linarith)).mul_left
      ((1 - Real.tanh r ^ 2) ^ (k + 1))
  have ef : ∀ j, fCount (k + 1) j = (j + k).choose k := by
    intro j
    unfold fCount
    have : j + (k + 1) - 1 = j + k := by omega
    rw [this, Nat.choose_symm_add]
  have e : ∀ j, bornProb (jointCoeff (k + 1) r) j = ENNReal.ofReal
      ((1 - Real.tanh r ^ 2) ^ (k + 1) * (((j + k).choose k : ℝ) * (Real.tanh r ^ 2) ^ j)) := by
    intro j
    rw [born_eq, ef, pow_mul]
    congr 1; ring
  rw [tsum_congr e, ← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) h.summable, h.tsum_eq,
    mul_one_div_cancel (pow_ne_zero _ hx1.ne'), ENNReal.ofReal_one]

end DuanEP.Pure.Goal

open DuanEP.Pure DuanEP.Pure.Goal

open Classical in
theorem solution (r ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun m : ℕ => ∑' j : ℕ, bornProb (jointCoeff m r) j *
      (if (∃ d : ℕ, IsMaximallyEntangled (postState (jointCoeff m r) j) d) ∧
          ENNReal.ofReal ((1 - ε) * m) * entanglement (pairCoeff r)
            ≤ entanglement (postState (jointCoeff m r) j) ∧
          entanglement (postState (jointCoeff m r) j)
            ≤ ENNReal.ofReal ((1 + ε) * m) * entanglement (pairCoeff r)
        then 1 else 0)) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (LCC.log_count_concentration r ε hε)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    refine ENNReal.tsum_le_tsum fun j => ?_
    rw [← born_eq]
    by_cases hb : bornProb (jointCoeff m r) j = 0
    · simp [hb]
    refine mul_le_mul_right ?_ _
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      apply h2
      obtain ⟨hmax, hent⟩ := post_good m hm r j hb
      rw [hent, (Ent.pair_entanglement r).2]
      set E := Real.cosh r ^ 2 * Real.log (Real.cosh r ^ 2) -
        Real.sinh r ^ 2 * Real.log (Real.sinh r ^ 2) with hE
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      have hE0 : 0 ≤ E := by
        have : 0 ≤ ε * m * E := (abs_nonneg _).trans h1
        exact nonneg_of_mul_nonneg_right this (by positivity)
      obtain ⟨a, b⟩ := abs_le.1 h1
      refine ⟨⟨_, hmax⟩, ?_, ?_⟩
      · rw [← ENNReal.ofReal_mul' hE0]
        apply ENNReal.ofReal_le_ofReal
        linarith
      · rw [← ENNReal.ofReal_mul' hE0]
        apply ENNReal.ofReal_le_ofReal
        linarith
    · exact zero_le
    · exact le_rfl
  · filter_upwards [eventually_ge_atTop 1] with m hm
    calc _ ≤ ∑' j : ℕ, bornProb (jointCoeff m r) j :=
          ENNReal.tsum_le_tsum fun j => mul_le_of_le_one_right zero_le (by split_ifs <;> simp)
      _ = 1 := born_sum m hm r
