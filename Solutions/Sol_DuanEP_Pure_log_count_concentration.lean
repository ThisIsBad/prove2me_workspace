import Mathlib
import Definitions.Def_DuanEP_Pure_fCount

open Filter Topology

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

open DuanEP.Pure DuanEP.Pure.LCC

theorem solution (r ε : ℝ) (hε : 0 < ε) :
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
