import Definitions.Def_QAlgorithms_Papers_Independent_Intakenext100_P23

noncomputable section

open scoped BigOperators Topology

open Filter Set MeasureTheory

open QAlgorithms.Papers.Independent.Intakenext100.P23
open QAlgorithms.Papers.Independent.Information100.P37 (quadratic)

theorem quad_succ {d : ℕ} (G : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) (hs : ∀ i j, G i j = G j i)
    (v : Fin (d+1) → ℝ) :
    quadratic G v = G 0 0 * v 0 ^ 2 + 2 * v 0 * (∑ i : Fin d, G 0 i.succ * v i.succ) +
      ∑ i : Fin d, ∑ j : Fin d, v i.succ * G i.succ j.succ * v j.succ := by
  unfold quadratic
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp_rw [Fin.sum_univ_succ (fun j => v _ * G _ j * v j)]
  rw [Finset.sum_add_distrib]
  have : ∑ x : Fin d, v x.succ * G x.succ 0 * v 0 = v 0 * ∑ i : Fin d, G 0 i.succ * v i.succ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [hs i.succ 0]; ring
  have h2 : ∑ x : Fin d, v 0 * G 0 x.succ * v x.succ = v 0 * ∑ i : Fin d, G 0 i.succ * v i.succ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [this, h2]; ring

/-- real positive definiteness in elementary form -/
def PD {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ i j, G i j = G j i) ∧ ∀ v : Fin d → ℝ, v ≠ 0 → 0 < quadratic G v

/-- Schur complement of the first coordinate -/
def schur {d : ℕ} (G : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => G i.succ j.succ - G 0 i.succ * G 0 j.succ / G 0 0

theorem PD.a_pos {d : ℕ} {G : Matrix (Fin (d+1)) (Fin (d+1)) ℝ} (h : PD G) : 0 < G 0 0 := by
  have := h.2 (Pi.single 0 1) (by intro h; have := congrFun h 0; simp at this)
  rw [quad_succ G h.1] at this
  simpa [Pi.single_apply, Fin.succ_ne_zero] using this

theorem quad_schur {d : ℕ} (G : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) (v : Fin d → ℝ) :
    quadratic (schur G) v = (∑ i : Fin d, ∑ j : Fin d, v i * G i.succ j.succ * v j) -
      (∑ i : Fin d, G 0 i.succ * v i) ^ 2 / G 0 0 := by
  unfold quadratic schur
  rw [sq, Finset.sum_mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem quad_complete {d : ℕ} {G : Matrix (Fin (d+1)) (Fin (d+1)) ℝ} (h : PD G)
    (v : Fin (d+1) → ℝ) :
    quadratic G v = G 0 0 * (v 0 + (∑ i : Fin d, G 0 i.succ * v i.succ) / G 0 0) ^ 2 +
      quadratic (schur G) (fun i => v i.succ) := by
  rw [quad_succ G h.1, quad_schur]
  have := h.a_pos.ne'
  field_simp
  ring

theorem PD.schur {d : ℕ} {G : Matrix (Fin (d+1)) (Fin (d+1)) ℝ} (h : PD G) : PD (schur G) := by
  refine ⟨fun i j => ?_, fun v hv => ?_⟩
  · unfold _root_.schur; rw [h.1 i.succ j.succ]; ring
  · have h0 := h.a_pos
    have := h.2 (Fin.cons (-(∑ i : Fin d, G 0 i.succ * v i) / G 0 0) v) (by
      intro hh; apply hv; funext i; simpa using congrFun hh i.succ)
    rw [quad_complete h] at this
    simp only [Fin.cons_zero, Fin.cons_succ] at this
    have e : (-(∑ i : Fin d, G 0 i.succ * v i) / G 0 0 + (∑ i : Fin d, G 0 i.succ * v i) / G 0 0) = 0 := by
      ring
    rw [e] at this
    simpa using this

theorem det_schur {d : ℕ} {G : Matrix (Fin (d+1)) (Fin (d+1)) ℝ} (h : PD G) :
    G.det = G 0 0 * (schur G).det := by
  have h0 := h.a_pos.ne'
  let B : Matrix (Fin (d+1)) (Fin (d+1)) ℝ := fun i j =>
    G i j - (if i = 0 then 0 else G 0 i / G 0 0) * G 0 j
  have h1 : G.det = B.det := by
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const (fun i => if i = 0 then 0 else G 0 i / G 0 0) 0
      (by simp) ?_
    intro i j
    simp [B]
  rw [h1, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have h2 : ∀ i : Fin d, B i.succ 0 = 0 := by
    intro i
    simp only [B, Fin.succ_ne_zero, if_false]
    rw [h.1 i.succ 0]; field_simp; ring
  simp only [h2]
  have h3 : B.submatrix (Fin.succAbove 0) Fin.succ = _root_.schur G := by
    ext i j
    rw [Matrix.submatrix_apply]
    simp only [B, Fin.succAbove_zero, Fin.succ_ne_zero, if_false, _root_.schur]
    ring
  rw [h3]
  simp [B]

theorem PD.det_pos : ∀ {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ}, PD G → 0 < G.det
  | 0, G, _ => by simp
  | d+1, G, h => by rw [det_schur h]; exact mul_pos h.a_pos h.schur.det_pos

/-- lower bound -/
theorem PD.lower {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (h : PD G) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Fin d → ℝ, c * ∑ i, v i ^ 2 ≤ quadratic G v := by
  induction d with
  | zero => exact ⟨1, one_pos, fun v => by simp [quadratic]⟩
  | succ d ih =>
    obtain ⟨c, hc, hcv⟩ := ih h.schur
    have ha := h.a_pos
    set a := G 0 0 with hadef
    set B : ℝ := ∑ i : Fin d, (G 0 i.succ) ^ 2 with hB
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => sq_nonneg _
    -- choose c' with v0^2 ≤ 2 (v0 + s/a)^2 + 2 s^2/a^2, s^2 ≤ B |v'|^2
    set K : ℝ := 2 / a + (2 * B / a ^ 2 + 1) / c with hK
    have hKpos : 0 < K := by positivity
    refine ⟨1 / K, by positivity, fun v => ?_⟩
    rw [quad_complete h, Fin.sum_univ_succ]
    have h1 := hcv (fun i => v i.succ)
    set N : ℝ := ∑ i : Fin d, v i.succ ^ 2 with hN
    have hN0 : 0 ≤ N := Finset.sum_nonneg fun i _ => sq_nonneg _
    set s : ℝ := ∑ i : Fin d, G 0 i.succ * v i.succ with hs
    have h2 : s ^ 2 ≤ B * N := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    set q := quadratic (_root_.schur G) (fun i => v i.succ) with hq
    have hq0 : 0 ≤ q := le_trans (by positivity) h1
    have h3 : N ≤ q / c := by rw [le_div_iff₀ hc]; linarith
    have h4 : v 0 ^ 2 ≤ 2 * (v 0 + s / a) ^ 2 + 2 * (s ^ 2 / a ^ 2) := by
      have : (s / a) ^ 2 = s ^ 2 / a ^ 2 := by rw [div_pow]
      rw [← this]; nlinarith [sq_nonneg (v 0 + s / a + s / a)]
    have h5 : s ^ 2 / a ^ 2 ≤ B * (q / c) / a ^ 2 := by
      gcongr; exact h2.trans (by gcongr)
    set u := (v 0 + s / a) ^ 2 with hu
    have hu0 : 0 ≤ u := sq_nonneg _
    rw [one_div, inv_mul_le_iff₀ hKpos]
    have e : K * (a * u + q) = 2 * u + 2 * (B * (q / c) / a ^ 2) + q / c
        + (2 * q / a + (2 * B / a ^ 2 + 1) / c * (a * u)) := by
      rw [hK]; field_simp; ring
    rw [e]
    have : 0 ≤ (2 * q / a + (2 * B / a ^ 2 + 1) / c * (a * u)) := by positivity
    linarith

theorem summable_pi_prod : ∀ {d : ℕ} (f : Fin d → ℤ → ℝ), (∀ i m, 0 ≤ f i m) → (∀ i, Summable (f i)) →
    Summable (fun m : Fin d → ℤ => ∏ i, f i (m i))
  | 0, f, _, _ => by
      have : Finite (Fin 0 → ℤ) := inferInstance
      exact Summable.of_finite
  | d+1, f, h0, h => by
      have h1 := summable_pi_prod (fun i => f i.succ) (fun i => h0 _) (fun i => h _)
      have h2 := (h 0).mul_of_nonneg h1 (h0 0) (fun m => Finset.prod_nonneg fun i _ => h0 _ _)
      rw [← (Fin.consEquiv (fun _ : Fin (d+1) => ℤ)).summable_iff]
      refine h2.congr fun p => ?_
      simp [Fin.prod_univ_succ, Fin.consEquiv]

theorem summable_gauss1 {c : ℝ} (hc : 0 < c) (z : ℝ) :
    Summable (fun m : ℤ => Real.exp (-Real.pi * (c * ((m : ℝ) + z) ^ 2))) := by
  have h := summable_pow_mul_jacobiTheta₂_term_bound (S := c * |z|) (T := c) hc 0
  refine (h.mul_left (Real.exp 0)).of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun m => ?_
  simp only [pow_zero, one_mul]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have h1 : -(2 * |(m:ℝ)| * |z|) ≤ 2 * m * z := by
    have := neg_abs_le ((m:ℝ) * z); rw [abs_mul] at this; linarith
  have h2 := Real.pi_pos
  have : c * (m:ℝ)^2 - 2 * (c * |z|) * |(m:ℝ)| ≤ c * ((m:ℝ)+z)^2 := by
    nlinarith [sq_nonneg z, mul_nonneg hc.le (sq_nonneg z), mul_le_mul_of_nonneg_left h1 hc.le]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left this h2.le]

theorem PD.summable {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (h : PD G) (z : Fin d → ℝ) :
    Summable (fun m : Fin d → ℤ => Real.exp (-Real.pi * quadratic G (fun i => (m i : ℝ) + z i))) := by
  obtain ⟨c, hc, hcv⟩ := h.lower
  refine (summable_pi_prod (fun i m => Real.exp (-Real.pi * (c * ((m : ℝ) + z i) ^ 2)))
    (fun _ _ => (Real.exp_pos _).le) (fun i => summable_gauss1 hc _)).of_nonneg_of_le
    (fun _ => (Real.exp_pos _).le) fun m => ?_
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.2
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have := hcv (fun i => (m i : ℝ) + z i)
  nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left this Real.pi_pos.le]

theorem poisson1 {a : ℝ} (ha : 0 < a) (c y : ℝ) :
    ∑' m : ℤ, Complex.exp (-(Real.pi : ℂ) * (a * ((m : ℂ) + c) ^ 2) + 2 * Real.pi * Complex.I * (y * m)) =
    ((1 / Real.sqrt a : ℝ) : ℂ) * ∑' l : ℤ, Complex.exp (-(Real.pi : ℂ) * (((l : ℂ) - y) ^ 2 / a) +
      2 * Real.pi * Complex.I * ((l - y) * c)) := by
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have h := Complex.tsum_exp_neg_quadratic (a := (a : ℂ)) (by simpa using ha) (-(a * c) + Complex.I * y)
  have e1 : ∀ m : ℤ, Complex.exp (-(Real.pi : ℂ) * (a * ((m : ℂ) + c) ^ 2) + 2 * Real.pi * Complex.I * (y * m))
      = Complex.exp (-(Real.pi : ℂ) * (a * c ^ 2)) *
        Complex.exp (-Real.pi * a * m ^ 2 + 2 * Real.pi * (-(a * c) + Complex.I * y) * m) := by
    intro m; rw [← Complex.exp_add]; congr 1; ring
  simp_rw [e1]
  rw [tsum_mul_left, h]
  have e2 : (a : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt a : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ha.le]; norm_num
  rw [e2, mul_left_comm, ← tsum_mul_left]
  push_cast
  congr 1
  refine tsum_congr fun l => ?_
  rw [← Complex.exp_add]; congr 1
  have hI : Complex.I * (-(a * c) + Complex.I * y) = -(a * c) * Complex.I - y := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [hI]
  have h2 : ((l : ℂ) + (-(a * c) * Complex.I - y)) ^ 2 =
      ((l : ℂ) - y) ^ 2 - 2 * (a * c) * Complex.I * (l - y) - a ^ 2 * c ^ 2 := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [h2]
  field_simp
  ring

theorem norm_gauss (r s : ℝ) :
    ‖Complex.exp (-(Real.pi : ℂ) * (r : ℂ) + 2 * Real.pi * Complex.I * (s : ℂ))‖ = Real.exp (-Real.pi * r) := by
  rw [Complex.norm_exp]; congr 1; simp

/-- lower right block -/
def tailM {d : ℕ} (H : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => H i.succ j.succ

theorem inv_block {d : ℕ} {G H : Matrix (Fin (d+1)) (Fin (d+1)) ℝ} (h : PD G)
    (hH : G * H = 1) :
    _root_.schur G * (tailM H) = 1 ∧
    ∀ v : Fin (d+1) → ℝ, quadratic H v = v 0 ^ 2 / G 0 0 +
      quadratic (tailM H) (fun i => v i.succ - v 0 * (G 0 i.succ / G 0 0)) := by
  have ha := h.a_pos.ne'
  have hsG : G.transpose = G := by ext i j; exact h.1 j i
  have hsH : ∀ i j, H i j = H j i := by
    have h1 : H.transpose * G = 1 := by
      have := congrArg Matrix.transpose hH
      rwa [Matrix.transpose_mul, hsG, Matrix.transpose_one] at this
    have h2 : H.transpose = H := by
      calc H.transpose = H.transpose * (G * H) := by rw [hH, Matrix.mul_one]
        _ = H := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
    intro i j; exact (congrFun (congrFun h2 i) j).symm
  have hE : ∀ i j, G i 0 * H 0 j + ∑ k : Fin d, G i k.succ * H k.succ j = if i = j then 1 else 0 := by
    intro i j
    have := congrFun (congrFun hH i) j
    rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] at this
    exact this
  -- R b = - a q
  have hq : ∀ j : Fin d, ∑ k : Fin d, G 0 k.succ * H k.succ j.succ = - (G 0 0 * H 0 j.succ) := by
    intro j; have := hE 0 j.succ
    rw [if_neg (Fin.succ_ne_zero j).symm] at this; linarith
  have hp : ∑ k : Fin d, G 0 k.succ * H k.succ 0 = 1 - G 0 0 * H 0 0 := by
    have := hE 0 0; simp only [if_true] at this; linarith
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 := hE i.succ j.succ
    simp only [Fin.succ_inj] at h1
    rw [← h1]
    simp only [_root_.schur, tailM, sub_mul, Finset.sum_sub_distrib]
    have : ∑ x : Fin d, G 0 i.succ * G 0 x.succ / G 0 0 * H x.succ j.succ =
        G 0 i.succ / G 0 0 * ∑ k : Fin d, G 0 k.succ * H k.succ j.succ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; ring
    rw [this, hq, h.1 i.succ 0]; field_simp; ring
  · rw [quad_succ H hsH]
    set b : Fin d → ℝ := fun i => G 0 i.succ / G 0 0 with hb
    set t := v 0
    set w : Fin d → ℝ := fun i => v i.succ with hw
    have hbR : ∀ j : Fin d, ∑ i : Fin d, b i * H i.succ j.succ = - H 0 j.succ := by
      intro j
      have : ∑ i : Fin d, b i * H i.succ j.succ = (∑ k : Fin d, G 0 k.succ * H k.succ j.succ) / G 0 0 := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => ?_; simp only [hb]; ring
      rw [this, hq]; field_simp
    have hbq : ∑ i : Fin d, b i * H 0 i.succ = (1 - G 0 0 * H 0 0) / G 0 0 := by
      rw [← hp, Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hb]; rw [hsH 0]; ring
    have e : quadratic (tailM H) (fun i => v i.succ - t * b i) =
        (∑ i : Fin d, ∑ j : Fin d, w i * H i.succ j.succ * w j)
        - t * (∑ j : Fin d, (∑ i : Fin d, b i * H i.succ j.succ) * w j)
        - t * (∑ i : Fin d, w i * (∑ j : Fin d, b j * H j.succ i.succ))
        + t ^ 2 * (∑ j : Fin d, (∑ i : Fin d, b i * H i.succ j.succ) * b j) := by
      have e1 : ∑ j : Fin d, (∑ i : Fin d, b i * H i.succ j.succ) * w j =
          ∑ i : Fin d, ∑ j : Fin d, b i * H i.succ j.succ * w j := by
        rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
      have e2 : ∑ j : Fin d, (∑ i : Fin d, b i * H i.succ j.succ) * b j =
          ∑ i : Fin d, ∑ j : Fin d, b i * H i.succ j.succ * b j := by
        rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
      rw [e1, e2]
      simp only [quadratic, tailM, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hsH j.succ i.succ]
      simp only [hw]; ring
    rw [e]
    simp_rw [hbR]
    have e3 : ∑ j : Fin d, -H 0 j.succ * b j = - ((1 - G 0 0 * H 0 0) / G 0 0) := by
      rw [← hbq, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => ?_; ring
    have e4 : ∑ j : Fin d, -H 0 j.succ * w j = - ∑ i : Fin d, H 0 i.succ * v i.succ := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => ?_; simp only [hw]; ring
    have e5 : ∑ j : Fin d, w j * -H 0 j.succ = - ∑ i : Fin d, H 0 i.succ * v i.succ := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => ?_; simp only [hw]; ring
    rw [e3, e4, e5]
    field_simp
    ring

theorem PD.inv {d : ℕ} {G H : Matrix (Fin d) (Fin d) ℝ} (h : PD G) (hH : G * H = 1) : PD H := by
  have hsG : G.transpose = G := by ext i j; exact h.1 j i
  have h1 : H.transpose * G = 1 := by
    have := congrArg Matrix.transpose hH
    rwa [Matrix.transpose_mul, hsG, Matrix.transpose_one] at this
  have h2 : H.transpose = H := by
    calc H.transpose = H.transpose * (G * H) := by rw [hH, Matrix.mul_one]
      _ = H := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hq : ∀ (M : Matrix (Fin d) (Fin d) ℝ) v, quadratic M v = v ⬝ᵥ M.mulVec v := by
    intro M v; simp only [quadratic, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  refine ⟨fun i j => (congrFun (congrFun h2 i) j).symm, fun v hv => ?_⟩
  have h3 : quadratic H v = quadratic G (H.mulVec v) := by
    rw [hq, hq, Matrix.mulVec_mulVec, hH, Matrix.one_mulVec, dotProduct_comm]
  rw [h3]
  apply h.2
  intro h0
  apply hv
  have : G.mulVec (H.mulVec v) = v := by rw [Matrix.mulVec_mulVec, hH, Matrix.one_mulVec]
  rw [← this, h0, Matrix.mulVec_zero]

theorem poisson : ∀ {d : ℕ} (G H : Matrix (Fin d) (Fin d) ℝ), PD G → G * H = 1 → ∀ z y : Fin d → ℝ,
    ∑' m : Fin d → ℤ, Complex.exp (-(Real.pi : ℂ) * ((quadratic G (fun i => (m i : ℝ) + z i) : ℝ) : ℂ) +
      2 * Real.pi * Complex.I * ((∑ i, y i * m i : ℝ) : ℂ)) =
    ((1 / Real.sqrt G.det : ℝ) : ℂ) * ∑' l : Fin d → ℤ,
      Complex.exp (-(Real.pi : ℂ) * ((quadratic H (fun i => (l i : ℝ) - y i) : ℝ) : ℂ) +
      2 * Real.pi * Complex.I * ((∑ i, ((l i : ℝ) - y i) * z i : ℝ) : ℂ))
  | 0, G, H, _, _, z, y => by simp [quadratic]
  | d+1, G, H, h, hH, z, y => by
    have ha := h.a_pos
    obtain ⟨hR, hQ⟩ := inv_block h hH
    have ih := poisson (_root_.schur G) (tailM H) h.schur hR
    have hPR := h.schur.inv hR
    set R : Matrix (Fin d) (Fin d) ℝ := tailM H with hRdef
    set S := _root_.schur G with hS
    set a := G 0 0 with hadef
    let b : Fin d → ℝ := fun i => G 0 i.succ / a
    let z' : Fin d → ℝ := fun i => z i.succ
    let y' : Fin d → ℝ := fun i => y i.succ
    let e := (Fin.consEquiv (fun _ : Fin (d+1) => ℤ))
    have ecomp0 : ∀ p : ℤ × (Fin d → ℤ), e p 0 = p.1 := fun p => rfl
    have ecompS : ∀ (p : ℤ × (Fin d → ℤ)) i, e p (Fin.succ i) = p.2 i := fun p i => rfl
    let c : (Fin d → ℤ) → ℝ := fun m' => z 0 + ∑ i, b i * ((m' i : ℝ) + z' i)
    -- left
    have sumL : Summable (fun m : Fin (d+1) → ℤ => Complex.exp (-(Real.pi : ℂ) * ((quadratic G (fun i => (m i : ℝ) + z i) : ℝ) : ℂ) +
      2 * Real.pi * Complex.I * ((∑ i, y i * m i : ℝ) : ℂ))) := by
      apply Summable.of_norm
      simp_rw [norm_gauss]
      exact h.summable z
    have sumR : Summable (fun l : Fin (d+1) → ℤ => Complex.exp (-(Real.pi : ℂ) * ((quadratic H (fun i => (l i : ℝ) - y i) : ℝ) : ℂ) +
      2 * Real.pi * Complex.I * ((∑ i, ((l i : ℝ) - y i) * z i : ℝ) : ℂ))) := by
      apply Summable.of_norm
      simp_rw [norm_gauss]
      simpa [sub_eq_add_neg] using (h.inv hH).summable (fun i => - y i)
    have sumM : Summable (fun p : (Fin d → ℤ) × ℤ =>
        Complex.exp (-(Real.pi : ℂ) * ((quadratic S (fun i => (p.1 i : ℝ) + z' i) : ℝ) : ℂ) +
          2 * Real.pi * Complex.I * ((∑ i, y' i * p.1 i : ℝ) : ℂ)) *
        Complex.exp (-(Real.pi : ℂ) * ((((p.2 : ℝ) - y 0) ^ 2 / a : ℝ) : ℂ) +
          2 * Real.pi * Complex.I * ((((p.2 : ℝ) - y 0) * c p.1 : ℝ) : ℂ))) := by
      apply Summable.of_norm
      simp_rw [norm_mul, norm_gauss]
      refine (h.schur.summable z').mul_of_nonneg (g := fun l : ℤ => Real.exp (-Real.pi * ((l - y 0) ^ 2 / a)))
        ?_ (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
      refine (summable_gauss1 (inv_pos.2 ha) (- y 0)).congr fun l => ?_
      congr 2; rw [div_eq_inv_mul, sub_eq_add_neg]
    have sumL' := (Equiv.prodComm _ _).summable_iff.2 (e.summable_iff.2 sumL)
    have sumR' := e.summable_iff.2 sumR
    have tL := ((Equiv.prodComm (Fin d → ℤ) ℤ).tsum_eq _).trans (e.tsum_eq (fun m : Fin (d+1) → ℤ => Complex.exp (-(Real.pi : ℂ) * ((quadratic G (fun i => (m i : ℝ) + z i) : ℝ) : ℂ) +
      2 * Real.pi * Complex.I * ((∑ i, y i * m i : ℝ) : ℂ))))
    have tR := e.tsum_eq (fun l : Fin (d+1) → ℤ => Complex.exp (-(Real.pi : ℂ) * ((quadratic H (fun i => (l i : ℝ) - y i) : ℝ) : ℂ) +
      2 * Real.pi * Complex.I * ((∑ i, ((l i : ℝ) - y i) * z i : ℝ) : ℂ)))
    rw [← tL, ← tR]
    refine (sumL'.tsum_prod).trans (Eq.trans ?_ (congrArg _ (sumR'.tsum_prod).symm))
    have stepL : ∀ m' : Fin d → ℤ, ∑' m0 : ℤ,
        (((fun m : Fin (d+1) → ℤ => Complex.exp (-(Real.pi : ℂ) * ((quadratic G (fun i => (m i : ℝ) + z i) : ℝ) : ℂ) +
      2 * Real.pi * Complex.I * ((∑ i, y i * m i : ℝ) : ℂ))) ∘ e) ∘ (Equiv.prodComm (Fin d → ℤ) ℤ)) (m', m0) =
        ((1 / Real.sqrt a : ℝ) : ℂ) * ∑' l : ℤ,
        Complex.exp (-(Real.pi : ℂ) * ((quadratic S (fun i => (m' i : ℝ) + z' i) : ℝ) : ℂ) +
          2 * Real.pi * Complex.I * ((∑ i, y' i * m' i : ℝ) : ℂ)) *
        Complex.exp (-(Real.pi : ℂ) * ((((l : ℝ) - y 0) ^ 2 / a : ℝ) : ℂ) +
          2 * Real.pi * Complex.I * ((((l : ℝ) - y 0) * c m' : ℝ) : ℂ)) := by
      intro m'
      rw [tsum_mul_left, mul_left_comm]
      have := poisson1 ha (c m') (y 0)
      push_cast at this ⊢
      rw [← this, ← tsum_mul_left]
      refine tsum_congr fun m0 => ?_
      rw [← Complex.exp_add]
      simp only [Function.comp, Equiv.prodComm_apply, Prod.swap]
      rw [quad_complete h, Fin.sum_univ_succ]
      simp only [ecomp0, ecompS]
      have e1 : ((m0 : ℝ) + z 0 + (∑ i : Fin d, G 0 i.succ * ((m' i : ℝ) + z i.succ)) / G 0 0) = m0 + c m' := by
        simp only [c, b, z', Finset.sum_div]; rw [add_assoc]; congr 2
        refine Finset.sum_congr rfl fun i _ => ?_; ring
      rw [e1]
      congr 1
      push_cast
      ring
    have stepR : ∀ l0 : ℤ, ∑' l' : Fin d → ℤ,
        ((fun l : Fin (d+1) → ℤ => Complex.exp (-(Real.pi : ℂ) * ((quadratic H (fun i => (l i : ℝ) - y i) : ℝ) : ℂ) +
      2 * Real.pi * Complex.I * ((∑ i, ((l i : ℝ) - y i) * z i : ℝ) : ℂ))) ∘ e) (l0, l') =
        (Real.sqrt S.det : ℂ) * ∑' m' : Fin d → ℤ,
        Complex.exp (-(Real.pi : ℂ) * ((quadratic S (fun i => (m' i : ℝ) + z' i) : ℝ) : ℂ) +
          2 * Real.pi * Complex.I * ((∑ i, y' i * m' i : ℝ) : ℂ)) *
        Complex.exp (-(Real.pi : ℂ) * ((((l0 : ℝ) - y 0) ^ 2 / a : ℝ) : ℂ) +
          2 * Real.pi * Complex.I * ((((l0 : ℝ) - y 0) * c m' : ℝ) : ℂ)) := by
      intro l0
      set t : ℝ := (l0 : ℝ) - y 0 with ht
      have h1 := ih z' (fun i => y' i + t * b i)
      have hsd : (Real.sqrt S.det : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.2 h.schur.det_pos).ne'
      have e1 : ∀ m' : Fin d → ℤ,
          Complex.exp (-(Real.pi : ℂ) * ((quadratic S (fun i => (m' i : ℝ) + z' i) : ℝ) : ℂ) +
          2 * Real.pi * Complex.I * ((∑ i, y' i * m' i : ℝ) : ℂ)) *
        Complex.exp (-(Real.pi : ℂ) * ((t ^ 2 / a : ℝ) : ℂ) +
          2 * Real.pi * Complex.I * ((t * c m' : ℝ) : ℂ)) =
          Complex.exp (-(Real.pi : ℂ) * ((t ^ 2 / a : ℝ) : ℂ) +
            2 * Real.pi * Complex.I * ((t * (z 0 + ∑ i, b i * z' i) : ℝ) : ℂ)) *
          Complex.exp (-(Real.pi : ℂ) * ((quadratic S (fun i => (m' i : ℝ) + z' i) : ℝ) : ℂ) +
          2 * Real.pi * Complex.I * ((∑ i, (y' i + t * b i) * m' i : ℝ) : ℂ)) := by
        intro m'
        rw [← Complex.exp_add, ← Complex.exp_add]
        have : (∑ i, (y' i + t * b i) * (m' i : ℝ)) + t * (z 0 + ∑ i, b i * z' i) =
            (∑ i, y' i * (m' i : ℝ)) + t * c m' := by
          simp only [c, mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]; ring
        have this2 := congrArg (fun r : ℝ => (r : ℂ)) this
        simp only [Complex.ofReal_add] at this2
        congr 1
        linear_combination (-(2 * Real.pi * Complex.I)) * this2
      simp_rw [e1]
      rw [tsum_mul_left, h1, mul_left_comm (Real.sqrt S.det : ℂ), ← mul_assoc (Real.sqrt S.det : ℂ)]
      have : (Real.sqrt S.det : ℂ) * ((1 / Real.sqrt S.det : ℝ) : ℂ) = 1 := by
        push_cast; field_simp
      rw [this, one_mul, ← tsum_mul_left]
      refine tsum_congr fun l' => ?_
      rw [← Complex.exp_add]
      simp only [Function.comp]
      rw [hQ, Fin.sum_univ_succ]
      simp only [ecomp0, ecompS]
      have e2 : (fun i : Fin d => (l' i : ℝ) - y i.succ - ((l0 : ℝ) - y 0) * (G 0 i.succ / G 0 0)) =
          fun i => (l' i : ℝ) - (y' i + t * b i) := by
        funext i; simp only [y', b, ht]; ring
      rw [e2]
      have e3 : ∑ i, ((l' i : ℝ) - (y' i + t * b i)) * z' i = ∑ i : Fin d, ((l' i : ℝ) - y i.succ) * z i.succ
          - t * ∑ i, b i * z' i := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [y', z']; ring
      rw [e3]
      have ht' : (t : ℂ) = (l0 : ℂ) - (y 0 : ℂ) := by rw [ht]; push_cast; ring
      generalize quadratic R (fun i => (l' i : ℝ) - (y' i + t * b i)) = qq
      generalize ∑ i, b i * z' i = q1
      generalize ∑ i : Fin d, ((l' i : ℝ) - y i.succ) * z i.succ = q2
      congr 1
      push_cast
      rw [ht']
      ring
    simp_rw [stepL, stepR]
    have sw := Summable.tsum_comm (f := fun (m' : Fin d → ℤ) (l : ℤ) =>
        Complex.exp (-(Real.pi : ℂ) * ((quadratic S (fun i => (m' i : ℝ) + z' i) : ℝ) : ℂ) +
          2 * Real.pi * Complex.I * ((∑ i, y' i * m' i : ℝ) : ℂ)) *
        Complex.exp (-(Real.pi : ℂ) * ((((l : ℝ) - y 0) ^ 2 / a : ℝ) : ℂ) +
          2 * Real.pi * Complex.I * ((((l : ℝ) - y 0) * c m' : ℝ) : ℂ))) sumM
    rw [tsum_mul_left, tsum_mul_left, ← sw, det_schur h, ← hS, ← hadef, Real.sqrt_mul ha.le, ← mul_assoc]
    congr 1
    have hsd : (Real.sqrt S.det : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.2 h.schur.det_pos).ne'
    have hsa : (Real.sqrt a : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.2 ha).ne'
    push_cast
    field_simp

theorem theta_poisson {d : ℕ} (G H : Matrix (Fin d) (Fin d) ℝ) (h : PD G) (hH : G * H = 1) :
    theta0 G = 1 / Real.sqrt G.det * theta0 H := by
  have := poisson G H h hH 0 0
  simp only [Pi.zero_apply, zero_mul, add_zero, sub_zero, mul_zero, Finset.sum_const_zero,
    Complex.ofReal_zero] at this
  unfold theta0 thetaTerm
  have e : ∀ M : Matrix (Fin d) (Fin d) ℝ, ((∑' m : Fin d → ℤ, Real.exp (-Real.pi * quadratic M (fun r => (m r : ℝ))) : ℝ) : ℂ)
      = ∑' m : Fin d → ℤ, Complex.exp (-(Real.pi : ℂ) * ((quadratic M (fun i => (m i : ℝ)) : ℝ) : ℂ)) := by
    intro M; rw [Complex.ofReal_tsum]; refine tsum_congr fun m => ?_; push_cast; rfl
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, e, e]
  exact this

/-- the additive character `exp (2 π i j / n)` -/
def ee (n : ℕ) (j : ℤ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (n : ℂ))

theorem ee_add (n : ℕ) (i j : ℤ) : ee n (i + j) = ee n i * ee n j := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem ee_zero (n : ℕ) : ee n 0 = 1 := by simp [ee]

theorem ee_ne (n : ℕ) (j : ℤ) : ee n j ≠ 0 := Complex.exp_ne_zero _

theorem ee_neg (n : ℕ) (j : ℤ) : ee n (-j) = (ee n j)⁻¹ := by
  unfold ee; rw [← Complex.exp_neg]; congr 1; push_cast; ring

theorem ee_mul_nat (n : ℕ) (j : ℤ) (k : ℕ) : ee n (j * k) = ee n j ^ k := by
  unfold ee; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem ee_eq_one_iff {n : ℕ} (hn : 1 ≤ n) (j : ℤ) : ee n j = 1 ↔ (n : ℤ) ∣ j := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  unfold ee
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have : (j : ℂ) = n * m := by
      field_simp at hm
      have h2 := mul_left_cancel₀ hpi (show 2 * Real.pi * Complex.I * (j : ℂ) = 2 * Real.pi * Complex.I * (n * m) by
        linear_combination 2 * Real.pi * Complex.I * hm)
      exact h2
    exact_mod_cast this
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    push_cast; field_simp

theorem ee_sum {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    ∑ k : Fin (n - 1), ee n (j * ((k.val + 1 : ℕ) : ℤ)) = (if (n : ℤ) ∣ j then (n : ℂ) else 0) - 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have h1 : ∑ k ∈ Finset.range (d + 1), ee (d+1) j ^ k = if ((d + 1 : ℕ) : ℤ) ∣ j then ((d + 1 : ℕ) : ℂ) else 0 := by
    by_cases h : ((d + 1 : ℕ) : ℤ) ∣ j
    · rw [if_pos h, (ee_eq_one_iff hn j).2 h]; simp
    · rw [if_neg h]
      have h2 : ee (d+1) j ≠ 1 := fun h' => h ((ee_eq_one_iff hn j).1 h')
      rw [geom_sum_eq h2, ← ee_mul_nat, (ee_eq_one_iff hn _).2 (dvd_mul_left _ _)]
      simp
  rw [← h1, Finset.sum_range_succ', pow_zero, add_sub_cancel_right, Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ee_mul_nat]

/-- coefficients -/
def sk (n : ℕ) (k : Fin (n - 1)) : ℝ := Real.sin (Real.pi * ((k.val + 1 : ℕ) : ℝ) / (n : ℝ))

theorem sk_pos (n : ℕ) (k : Fin (n - 1)) : 0 < sk n k := by
  have hk := k.isLt
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : ((k.val + 1 : ℕ) : ℝ) < n := by exact_mod_cast (by omega : k.val + 1 < n)
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · rw [div_lt_iff₀ hn]; exact mul_lt_mul_of_pos_left h1 Real.pi_pos

theorem sk_sq (n : ℕ) (k : Fin (n - 1)) :
    (4 * (sk n k : ℂ) ^ 2) = (1 - ee n ((k.val + 1 : ℕ) : ℤ)) * (1 - ee n (-((k.val + 1 : ℕ) : ℤ))) := by
  have hk := k.isLt
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  set x : ℂ := Real.pi * ((k.val + 1 : ℕ) : ℂ) / n with hx
  have h1 : (sk n k : ℂ) = Complex.sin x := by
    unfold sk; rw [Complex.ofReal_sin]; congr 1; rw [hx]; push_cast; ring
  have h2 : ee n ((k.val + 1 : ℕ) : ℤ) = Complex.exp (x * Complex.I) ^ 2 := by
    unfold ee; rw [← Complex.exp_nat_mul]; congr 1; rw [hx]; push_cast; ring
  have h3 : ee n (-((k.val + 1 : ℕ) : ℤ)) = Complex.exp (-x * Complex.I) ^ 2 := by
    unfold ee; rw [← Complex.exp_nat_mul]; congr 1; rw [hx]; push_cast; ring
  have h4 : Complex.exp (x * Complex.I) * Complex.exp (-x * Complex.I) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [h1, h2, h3, Complex.sin]
  generalize Complex.exp (x * Complex.I) = A at *
  generalize Complex.exp (-x * Complex.I) = B at *
  have : ((B - A) * Complex.I / 2) ^ 2 = -(B - A) ^ 2 / 4 := by
    rw [div_pow, mul_pow, Complex.I_sq]; ring
  rw [this]
  linear_combination (- 1 - A * B) * h4 + 2 * h4

def Umat (n : ℕ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ := fun r k =>
  ee n (((r.val + 1 : ℕ) : ℤ) * ((k.val + 1 : ℕ) : ℤ))
def Vmat (n : ℕ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ := fun k r =>
  ee n (-(((r.val + 1 : ℕ) : ℤ) * ((k.val + 1 : ℕ) : ℤ)))

/-- unipotent integer matrix of ones on and above the diagonal -/
def Emat (n : ℕ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℤ := fun r p => if r ≤ p then 1 else 0

theorem Emat_det (n : ℕ) : (Emat n).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [Emat]
  · intro i j hij
    simp only [id] at hij
    simp [Emat, not_le.2 hij]

theorem tail_geom {n : ℕ} (x : ℂ) (hx : x ^ n = 1) (r : Fin (n - 1)) :
    (1 - x) * ∑ p : Fin (n - 1), (if r ≤ p then 1 else 0) * x ^ (p.val + 1) = x ^ (r.val + 1) - 1 := by
  have h : ∀ d : ℕ, ∀ r : ℕ, r < d → (1 - x) * ∑ p ∈ Finset.range d, (if r ≤ p then 1 else 0) * x ^ (p + 1) =
      x ^ (r + 1) - x ^ (d + 1) := by
    intro d
    induction d with
    | zero => intro r hr; omega
    | succ d ih =>
      intro r hr
      rw [Finset.sum_range_succ, mul_add]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hr with h1 | h1
      · rw [ih r h1, if_pos h1.le]; ring
      · subst h1
        rw [Finset.sum_eq_zero, if_pos le_rfl]
        · ring
        · intro p hp; rw [if_neg (by have := Finset.mem_range.1 hp; omega)]; ring
  have h1 := h (n - 1) r.val r.isLt
  rw [show n - 1 + 1 = n from by have := r.isLt; omega, hx, Finset.sum_range] at h1
  rw [← h1]; rfl

theorem Emat_cast (n : ℕ) (r p) : (Emat n).map (Int.cast : ℤ → ℂ) r p = if r ≤ p then 1 else 0 := by
  simp only [Matrix.map_apply, Emat]; split_ifs <;> simp

theorem ee_pow_n {n : ℕ} (hn : 1 ≤ n) (j : ℤ) : ee n j ^ n = 1 := by
  rw [← ee_mul_nat]; exact (ee_eq_one_iff hn _).2 (dvd_mul_left _ _)

theorem idx_dvd {n : ℕ} (i j : Fin (n - 1)) :
    ((n : ℤ) ∣ ((i.val + 1 : ℕ) : ℤ) - ((j.val + 1 : ℕ) : ℤ)) ↔ i = j := by
  have hi := i.isLt; have hj := j.isLt
  constructor
  · intro h
    have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; constructor <;> push_cast <;> omega)
    apply Fin.ext; push_cast at this; omega
  · rintro rfl; simp

theorem idx_not_dvd {n : ℕ} (i : Fin (n - 1)) : ¬ ((n : ℤ) ∣ ((i.val + 1 : ℕ) : ℤ)) := by
  have hi := i.isLt
  intro h
  have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; constructor <;> push_cast <;> omega)
  push_cast at this; omega

theorem one_sub_ee_ne {n : ℕ} (k : Fin (n - 1)) : (1 - ee n ((k.val + 1 : ℕ) : ℤ)) ≠ 0 := by
  have hk := k.isLt
  intro h
  exact idx_not_dvd k ((ee_eq_one_iff (by omega) _).1 (sub_eq_zero.1 h).symm)

theorem VEU (n : ℕ) : Vmat n * ((Emat n).map (Int.cast : ℤ → ℂ)) * Umat n =
    Matrix.diagonal (fun k => (n : ℂ) / (1 - ee n ((k.val + 1 : ℕ) : ℤ))) := by
  ext j k
  have hn : 1 ≤ n := by have := j.isLt; omega
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  have h1 : ∀ r, ((Emat n).map (Int.cast : ℤ → ℂ) * Umat n) r k =
      (ee n (((r.val + 1 : ℕ) : ℤ) * ((k.val + 1 : ℕ) : ℤ)) - 1) / (1 - ee n ((k.val + 1 : ℕ) : ℤ)) := by
    intro r
    rw [eq_div_iff (one_sub_ee_ne k), Matrix.mul_apply, mul_comm]
    have := tail_geom (ee n ((k.val + 1 : ℕ) : ℤ)) (ee_pow_n hn _) r
    rw [mul_comm ((r.val + 1 : ℕ) : ℤ), ee_mul_nat, ← this]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Emat_cast, Umat, mul_comm ((p.val + 1 : ℕ) : ℤ), ee_mul_nat]
  simp_rw [h1]
  have h2 : ∀ r : Fin (n - 1), Vmat n j r * ((ee n (((r.val + 1 : ℕ) : ℤ) * ((k.val + 1 : ℕ) : ℤ)) - 1) / (1 - ee n ((k.val + 1 : ℕ) : ℤ)))
      = (ee n ((((k.val + 1 : ℕ) : ℤ) - ((j.val + 1 : ℕ) : ℤ)) * ((r.val + 1 : ℕ) : ℤ)) -
        ee n ((-((j.val + 1 : ℕ) : ℤ)) * ((r.val + 1 : ℕ) : ℤ))) / (1 - ee n ((k.val + 1 : ℕ) : ℤ)) := by
    intro r
    unfold Vmat
    rw [mul_div_assoc', mul_sub, ← ee_add, mul_one]
    congr 3 <;> ring
  simp_rw [h2]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ee_sum hn, ee_sum hn, Matrix.diagonal_apply]
  rw [if_neg (show ¬ ((n : ℤ) ∣ -((j.val + 1 : ℕ) : ℤ)) by rw [dvd_neg]; exact idx_not_dvd j)]
  by_cases hjk : j = k
  · subst hjk; simp
  · rw [if_neg (fun h => hjk ((idx_dvd k j).1 h).symm), if_neg hjk]; simp

theorem UVE (n : ℕ) : Umat n * Matrix.diagonal (fun k => 1 - ee n (-((k.val + 1 : ℕ) : ℤ))) * Vmat n *
    ((Emat n).map (Int.cast : ℤ → ℂ)).transpose = (n : ℂ) • 1 := by
  ext r s
  have hn : 1 ≤ n := by have := r.isLt; omega
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  have h1 : ∀ k, (1 - ee n (-((k.val + 1 : ℕ) : ℤ))) * (Vmat n * ((Emat n).map (Int.cast : ℤ → ℂ)).transpose) k s =
      (ee n (-(((s.val + 1 : ℕ) : ℤ) * ((k.val + 1 : ℕ) : ℤ))) - 1) := by
    intro k
    rw [Matrix.mul_apply]
    have := tail_geom (ee n (-((k.val + 1 : ℕ) : ℤ))) (ee_pow_n hn _) s
    rw [show -(((s.val + 1 : ℕ) : ℤ) * ((k.val + 1 : ℕ) : ℤ)) = (-((k.val + 1 : ℕ) : ℤ)) * ((s.val + 1 : ℕ) : ℤ) by ring,
      ee_mul_nat, ← this]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.transpose_apply, Emat_cast, Vmat, mul_comm,
      show -(((p.val + 1 : ℕ) : ℤ) * ((k.val + 1 : ℕ) : ℤ)) = (-((k.val + 1 : ℕ) : ℤ)) * ((p.val + 1 : ℕ) : ℤ) by ring,
      ee_mul_nat]
  have h2 : ∀ k : Fin (n - 1), (Umat n * Matrix.diagonal (fun k : Fin (n - 1) => 1 - ee n (-((k.val + 1 : ℕ) : ℤ)))) r k *
      (Vmat n * ((Emat n).map (Int.cast : ℤ → ℂ)).transpose) k s =
      ee n ((((r.val + 1 : ℕ) : ℤ) - ((s.val + 1 : ℕ) : ℤ)) * ((k.val + 1 : ℕ) : ℤ)) -
        ee n ((((r.val + 1 : ℕ) : ℤ)) * ((k.val + 1 : ℕ) : ℤ)) := by
    intro k
    rw [Matrix.mul_diagonal, mul_assoc, h1, mul_sub, mul_one, Umat, ← ee_add]
    congr 2; ring
  simp_rw [h2]
  rw [Finset.sum_sub_distrib, ee_sum hn, ee_sum hn, if_neg (idx_not_dvd r), Matrix.smul_apply, Matrix.one_apply]
  by_cases hjk : r = s
  · subst hjk; simp
  · rw [if_neg (fun h => hjk ((idx_dvd r s).1 h)), if_neg hjk]; simp

/-- the symmetric weights -/
def SymW (n : ℕ) (w : ℕ → ℝ) : Prop := ∀ k, 1 ≤ k → k < n → w (n - k) = w k

theorem kernel_complex {n : ℕ} {w : ℕ → ℝ} (hw : SymW n w) :
    (periodKernel n (n - 1) w).map (fun x : ℝ => (x : ℂ)) =
      (1 / (n : ℂ)) • (Umat n * Matrix.diagonal (fun k => ((2 * sk n k * w (k.val + 1) : ℝ) : ℂ)) * Vmat n) := by
  ext r s
  have hn : 1 ≤ n := by have := r.isLt; omega
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [Matrix.map_apply, Matrix.smul_apply, Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal]
  -- phases
  let t : Fin (n - 1) → ℝ := fun k => 2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) / (n : ℝ) * ((r.val : ℝ) - (s.val : ℝ))
  have h1 : ∀ k, Umat n r k * ((2 * sk n k * w (k.val + 1) : ℝ) : ℂ) * Vmat n k s =
      ((2 * sk n k * w (k.val + 1) * Real.cos (t k) : ℝ) : ℂ) +
        ((2 * sk n k * w (k.val + 1) * Real.sin (t k) : ℝ) : ℂ) * Complex.I := by
    intro k
    have : Umat n r k * Vmat n k s = Complex.exp ((t k : ℂ) * Complex.I) := by
      unfold Umat Vmat; rw [← ee_add]; unfold ee; congr 1; simp only [t]; push_cast; field_simp; ring
    rw [mul_right_comm, this, Complex.exp_mul_I]; push_cast; ring
  simp_rw [h1]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum]
  have h2 : ∑ k, 2 * sk n k * w (k.val + 1) * Real.sin (t k) = 0 := by
    have h3 : ∑ k, 2 * sk n k * w (k.val + 1) * Real.sin (t k) = ∑ k, - (2 * sk n k * w (k.val + 1) * Real.sin (t k)) := by
      rw [← Equiv.sum_comp Fin.revPerm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk := k.isLt
      have hv : (Fin.revPerm k).val + 1 = n - (k.val + 1) := by simp [Fin.val_rev]; omega
      have hc : (((Fin.revPerm k).val + 1 : ℕ) : ℝ) = n - ((k.val + 1 : ℕ) : ℝ) := by
        rw [hv, Nat.cast_sub (by omega)]
      have e1 : sk n (Fin.revPerm k) = sk n k := by
        unfold sk; rw [hc, ← Real.sin_pi_sub]; congr 1; field_simp; ring
      have e2 : w ((Fin.revPerm k).val + 1) = w (k.val + 1) := by
        rw [hv]; exact hw _ (by omega) (by omega)
      have e3 : Real.sin (t (Fin.revPerm k)) = - Real.sin (t k) := by
        have : t (Fin.revPerm k) = -(t k) + ((r.val : ℤ) - (s.val : ℤ) : ℤ) * (2 * Real.pi) := by
          simp only [t]; rw [hc]; push_cast; field_simp; ring
        rw [this, Real.sin_add_int_mul_two_pi, Real.sin_neg]
      rw [e1, e2, e3]; ring
    rw [Finset.sum_neg_distrib] at h3; linarith
  rw [h2]
  simp only [Complex.ofReal_zero, zero_mul, add_zero, smul_eq_mul]
  rw [show (1 / (n : ℂ)) = ((1 / n : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_mul]
  congr 1
  unfold periodKernel cosineMatrix sk
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [t]; ring

theorem kernel_inv {n : ℕ} {w : ℕ → ℝ} (hw : SymW n w) (hpos : ∀ k, 1 ≤ k → k < n → 0 < w k) :
    periodKernel n (n - 1) w * ((Emat n).map (Int.cast : ℤ → ℝ) * periodKernel n (n - 1) (fun k => (w k)⁻¹) *
      ((Emat n).map (Int.cast : ℤ → ℝ)).transpose) = 1 := by
  have hw' : SymW n (fun k => (w k)⁻¹) := fun k h1 h2 => by simp only; rw [hw k h1 h2]
  have hinj : Function.Injective (fun M : Matrix (Fin (n-1)) (Fin (n-1)) ℝ => M.map Complex.ofRealHom) :=
    Matrix.map_injective Complex.ofRealHom.injective
  apply hinj
  have hE : ((Emat n).map (Int.cast : ℤ → ℝ)).map Complex.ofRealHom = (Emat n).map (Int.cast : ℤ → ℂ) := by
    ext i j; simp
  simp only [Matrix.map_mul, Matrix.transpose_map, hE]
  rw [Matrix.map_one _ (map_zero _) (map_one _)]
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have : IsEmpty (Fin (n - 1)) := by
      rw [show n - 1 = 0 by omega]; infer_instance
    exact Subsingleton.elim _ _
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have k1 := kernel_complex hw
  have k2 := kernel_complex hw'
  change (periodKernel n (n - 1) w).map (fun x : ℝ => (x : ℂ)) *
    ((Emat n).map (Int.cast : ℤ → ℂ) * (periodKernel n (n - 1) (fun k => (w k)⁻¹)).map (fun x : ℝ => (x : ℂ)) *
      ((Emat n).map (Int.cast : ℤ → ℂ)).transpose) = 1
  rw [k1, k2]
  set D1 := Matrix.diagonal (fun k : Fin (n - 1) => ((2 * sk n k * w (k.val + 1) : ℝ) : ℂ))
  set D2 := Matrix.diagonal (fun k : Fin (n - 1) => ((2 * sk n k * (w (k.val + 1))⁻¹ : ℝ) : ℂ))
  set E := (Emat n).map (Int.cast : ℤ → ℂ) with hEdef
  have h1 : D1 * (Vmat n * E * Umat n) * D2 = (n : ℂ) • Matrix.diagonal (fun k => 1 - ee n (-((k.val + 1 : ℕ) : ℤ))) := by
    rw [VEU, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
    congr 1
    funext k
    have hs := sk_sq n k
    have hne := one_sub_ee_ne k
    have hwk : (w (k.val + 1) : ℂ) ≠ 0 := by
      exact_mod_cast (hpos (k.val + 1) (by omega) (by have := k.isLt; omega)).ne'
    simp only [Pi.smul_apply, smul_eq_mul]
    have h5 : 1 - ee n (-((k.val + 1 : ℕ) : ℤ)) = 4 * (sk n k : ℂ) ^ 2 / (1 - ee n ((k.val + 1 : ℕ) : ℤ)) := by
      rw [hs]; field_simp
    rw [h5]
    generalize ee n ((k.val + 1 : ℕ) : ℤ) = q at *
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_inv]
    generalize (w (k.val + 1) : ℂ) = ww at *
    push_cast
    field_simp
    ring
  calc _ = ((1 / (n : ℂ)) * (1 / (n : ℂ))) • (Umat n * (D1 * (Vmat n * E * Umat n) * D2) * Vmat n * E.transpose) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    _ = 1 := by
        rw [h1]
        simp only [Matrix.smul_mul, Matrix.mul_smul]
        rw [UVE, smul_smul, smul_smul]
        rw [show 1 / (n : ℂ) * (1 / (n : ℂ)) * (n : ℂ) * n = 1 by field_simp, one_smul]

theorem kernel_quad {n d : ℕ} (w : ℕ → ℝ) (v : Fin d → ℝ) :
    quadratic (periodKernel n d w) v = 2 / (n : ℝ) * ∑ k : Fin (n - 1), sk n k * w (k.val + 1) *
      ((∑ r : Fin d, v r * Real.cos (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) / (n : ℝ) * r.val)) ^ 2 +
       (∑ r : Fin d, v r * Real.sin (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) / (n : ℝ) * r.val)) ^ 2) := by
  have h1 : ∀ k : Fin (n - 1), (∑ r : Fin d, v r * Real.cos (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) / (n : ℝ) * r.val)) ^ 2 +
       (∑ r : Fin d, v r * Real.sin (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) / (n : ℝ) * r.val)) ^ 2 =
       ∑ r : Fin d, ∑ s : Fin d, v r * cosineMatrix n (k.val + 1) d r s * v s := by
    intro k
    rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold cosineMatrix
    rw [mul_sub, Real.cos_sub]; ring
  simp_rw [h1]
  unfold quadratic periodKernel sk
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun r _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

theorem kernel_symm (n d : ℕ) (w : ℕ → ℝ) (i j) : periodKernel n d w i j = periodKernel n d w j i := by
  unfold periodKernel cosineMatrix
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [← Real.cos_neg]; congr 1; ring

theorem kernel_PD {n : ℕ} {w : ℕ → ℝ} (hw : SymW n w) (hpos : ∀ k, 1 ≤ k → k < n → 0 < w k) :
    PD (periodKernel n (n - 1) w) := by
  refine ⟨kernel_symm n _ w, fun v hv => ?_⟩
  have hwk : ∀ k : Fin (n - 1), 0 < sk n k * w (k.val + 1) := fun k =>
    mul_pos (sk_pos n k) (hpos _ (by omega) (by have := k.isLt; omega))
  have hn : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exfalso; subst h; apply hv; funext i; exact i.elim0
    · exact_mod_cast h
  rw [kernel_quad]
  have hnn : 0 ≤ ∑ k : Fin (n - 1), sk n k * w (k.val + 1) *
      ((∑ r : Fin (n-1), v r * Real.cos (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) / (n : ℝ) * r.val)) ^ 2 +
       (∑ r : Fin (n-1), v r * Real.sin (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) / (n : ℝ) * r.val)) ^ 2) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hwk k).le (by positivity)
  rcases hnn.lt_or_eq with h | h
  · positivity
  · exfalso
    apply hv
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (hwk k).le (by positivity))).1 h.symm
    have hc : ∀ k : Fin (n - 1), (∑ r : Fin (n-1), v r * Real.cos (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) / (n : ℝ) * r.val)) = 0 ∧
       (∑ r : Fin (n-1), v r * Real.sin (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) / (n : ℝ) * r.val)) = 0 := by
      intro k
      have h1 := (mul_eq_zero.1 (h0 k (Finset.mem_univ _))).resolve_left (hwk k).ne'
      constructor <;> nlinarith [sq_nonneg (∑ r : Fin (n-1), v r * Real.cos (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) / (n : ℝ) * r.val)), sq_nonneg (∑ r : Fin (n-1), v r * Real.sin (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) / (n : ℝ) * r.val))]
    have hK : (periodKernel n (n - 1) w).mulVec v = 0 := by
      funext r
      simp only [Matrix.mulVec, dotProduct, periodKernel, Pi.zero_apply]
      have : ∀ s : Fin (n - 1), (2 / (n : ℝ) * ∑ k : Fin (n - 1), Real.sin (Real.pi * ((k.val + 1 : ℕ) : ℝ) / (n : ℝ)) *
          w (k.val + 1) * cosineMatrix n (k.val + 1) (n - 1) r s) * v s =
          ∑ k : Fin (n - 1), 2 / (n : ℝ) * Real.sin (Real.pi * ((k.val + 1 : ℕ) : ℝ) / (n : ℝ)) * w (k.val + 1) *
           (Real.cos (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) / (n : ℝ) * r.val) * (v s * Real.cos (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) / (n : ℝ) * s.val))
            + Real.sin (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) / (n : ℝ) * r.val) * (v s * Real.sin (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) / (n : ℝ) * s.val))) := by
        intro s
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold cosineMatrix; rw [mul_sub, Real.cos_sub]; ring
      simp_rw [this]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, (hc k).1, (hc k).2]
      simp
    have := kernel_inv hw hpos
    have h2 := mul_eq_one_comm.1 this
    calc v = Matrix.mulVec 1 v := (Matrix.one_mulVec v).symm
      _ = 0 := by rw [← h2, ← Matrix.mulVec_mulVec, hK, Matrix.mulVec_zero]

theorem kernel_det_mul {n : ℕ} {w : ℕ → ℝ} (hw : SymW n w) :
    (periodKernel n (n - 1) w).det = (periodKernel n (n - 1) (fun _ => 1)).det * ∏ k : Fin (n - 1), w (k.val + 1) := by
  have h1 := congrArg Matrix.det (kernel_complex hw)
  have h2 := congrArg Matrix.det (kernel_complex (n := n) (w := fun _ => 1) (fun _ _ _ => rfl))
  have hd : ∀ M : Matrix (Fin (n-1)) (Fin (n-1)) ℝ, (M.map (fun x : ℝ => (x : ℂ))).det = (M.det : ℂ) :=
    fun M => (RingHom.map_det Complex.ofRealHom M).symm
  rw [hd, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at h1 h2
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, h1, h2]
  push_cast
  simp only [Finset.prod_mul_distrib, Finset.prod_const_one]
  ring

theorem kernel_one_det (n : ℕ) : (periodKernel n (n - 1) (fun _ => 1)).det = 1 := by
  have hs : SymW n (fun _ => 1) := fun _ _ _ => rfl
  have hp : ∀ k, 1 ≤ k → k < n → (0 : ℝ) < (fun _ : ℕ => (1 : ℝ)) k := fun _ _ _ => one_pos
  have h1 := congrArg Matrix.det (kernel_inv hs hp)
  have h2 := (kernel_PD hs hp).det_pos
  have hE : ((Emat n).map (Int.cast : ℤ → ℝ)).det = 1 := by
    have := RingHom.map_det (Int.castRingHom ℝ) (Emat n)
    rw [Emat_det] at this
    simpa using this.symm
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hE, Matrix.det_one] at h1
  simp only [inv_one, one_mul, mul_one] at h1
  nlinarith

theorem kernel_det {n : ℕ} {w : ℕ → ℝ} (hw : SymW n w) :
    (periodKernel n (n - 1) w).det = ∏ k : Fin (n - 1), w (k.val + 1) := by
  rw [kernel_det_mul hw, kernel_one_det, one_mul]

theorem theta_unimod {d : ℕ} (P : Matrix (Fin d) (Fin d) ℤ) (hP : P.det = 1) (M : Matrix (Fin d) (Fin d) ℝ) :
    theta0 (P.map (Int.cast : ℤ → ℝ) * M * (P.map (Int.cast : ℤ → ℝ)).transpose) = theta0 M := by
  have hu : IsUnit P.transpose.det := by rw [Matrix.det_transpose, hP]; exact isUnit_one
  let e : (Fin d → ℤ) ≃ (Fin d → ℤ) :=
    { toFun := fun m => P.transpose.mulVec m
      invFun := fun m => P.transpose⁻¹.mulVec m
      left_inv := fun m => by
        simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
      right_inv := fun m => by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec] }
  have hq : ∀ (M : Matrix (Fin d) (Fin d) ℝ) v, quadratic M v = v ⬝ᵥ M.mulVec v := by
    intro M v; simp only [quadratic, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  unfold theta0
  rw [← e.tsum_eq (thetaTerm M)]
  refine tsum_congr fun m => ?_
  unfold thetaTerm
  congr 2
  have hv : (fun r => ((e m r : ℤ) : ℝ)) = (P.map (Int.cast : ℤ → ℝ)).transpose.mulVec (fun r => (m r : ℝ)) := by
    funext r
    simp [e, Matrix.mulVec, dotProduct]
  rw [hv, hq, hq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]

/-- PD is stable under positive scaling -/
theorem PD.smul {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (h : PD G) {t : ℝ} (ht : 0 < t) : PD (t • G) := by
  refine ⟨fun i j => by simp only [Matrix.smul_apply]; rw [h.1 i j], fun v hv => ?_⟩
  have : quadratic (t • G) v = t * quadratic G v := by
    simp only [quadratic, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [this]; exact mul_pos ht (h.2 v hv)

/-- the inversion law for the replica kernels -/
theorem kernel_theta {n : ℕ} {w : ℕ → ℝ} (hw : SymW n w) (hpos : ∀ k, 1 ≤ k → k < n → 0 < w k)
    {t : ℝ} (ht : 0 < t) :
    theta0 (t • periodKernel n (n - 1) w) =
      1 / Real.sqrt (t ^ (n - 1) * ∏ k : Fin (n - 1), w (k.val + 1)) *
        theta0 (t⁻¹ • periodKernel n (n - 1) (fun k => (w k)⁻¹)) := by
  have h1 := kernel_inv hw hpos
  have h2 := theta_poisson (t • periodKernel n (n - 1) w) (t⁻¹ • ((Emat n).map (Int.cast : ℤ → ℝ) * periodKernel n (n - 1) (fun k => (w k)⁻¹) *
      ((Emat n).map (Int.cast : ℤ → ℝ)).transpose)) ((kernel_PD hw hpos).smul ht) (by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h1, mul_inv_cancel₀ ht.ne', one_smul])
  rw [h2, Matrix.det_smul, kernel_det hw, Fintype.card_fin]
  congr 1
  rw [← theta_unimod (Emat n) (Emat_det n) (t⁻¹ • periodKernel n (n - 1) (fun k => (w k)⁻¹))]
  simp only [Matrix.smul_mul, Matrix.mul_smul]

theorem hcoef_nonneg {y : ℝ} (hy : 0 < y ∧ y < 1) (a : ℕ) : 0 < (y + (a : ℝ)) * (1 - y + (a : ℝ)) := by
  have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  exact mul_pos (by linarith [hy.1]) (by linarith [hy.2])

theorem hcoef_pos {y : ℝ} (hy : 0 < y ∧ y < 1) (j : ℕ) :
    0 < (∏ a ∈ Finset.range j, (y + (a : ℝ)) * (1 - y + (a : ℝ))) / ((Nat.factorial j : ℝ) ^ 2) :=
  div_pos (Finset.prod_pos fun a _ => hcoef_nonneg hy a) (by positivity)

theorem hcoef_le_one {y : ℝ} (hy : 0 < y ∧ y < 1) (j : ℕ) :
    (∏ a ∈ Finset.range j, (y + (a : ℝ)) * (1 - y + (a : ℝ))) / ((Nat.factorial j : ℝ) ^ 2) ≤ 1 := by
  rw [div_le_one (by positivity), ← Finset.prod_range_add_one_eq_factorial]
  push_cast
  rw [← Finset.prod_pow]
  refine Finset.prod_le_prod (fun a _ => (hcoef_nonneg hy a).le) fun a _ => ?_
  have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  nlinarith [hy.1, hy.2]

theorem hcoef_lower {y : ℝ} (hy : 0 < y ∧ y < 1) (j : ℕ) :
    y * (1 - y) / ((j : ℝ) + 1) ≤
    (∏ a ∈ Finset.range (j + 1), (y + (a : ℝ)) * (1 - y + (a : ℝ))) / ((Nat.factorial (j + 1) : ℝ) ^ 2) := by
  have hyy : 0 < y * (1 - y) := mul_pos hy.1 (by linarith [hy.2])
  have h : y * (1 - y) * ((j + 1 : ℝ) * (Nat.factorial j : ℝ) ^ 2) ≤
      ∏ a ∈ Finset.range (j + 1), (y + (a : ℝ)) * (1 - y + (a : ℝ)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.prod_range_succ, Nat.factorial_succ]
      push_cast
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have h2 : ((j : ℝ) + 1) * (j + 1 + 1) ≤ (y + (j + 1)) * (1 - y + (j + 1)) := by nlinarith
      calc y * (1 - y) * ((j + 1 + 1 : ℝ) * (((j : ℝ) + 1) * (Nat.factorial j : ℝ)) ^ 2)
          = (y * (1 - y) * ((j + 1 : ℝ) * (Nat.factorial j : ℝ) ^ 2)) * (((j : ℝ) + 1) * (j + 1 + 1)) := by ring
        _ ≤ _ := by
          apply mul_le_mul ih h2 (by positivity)
          exact (Finset.prod_pos fun a _ => hcoef_nonneg hy a).le
  rw [div_le_div_iff₀ (by positivity) (by positivity), Nat.factorial_succ]
  push_cast
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith

theorem hterm_nonneg {y x : ℝ} (hy : 0 < y ∧ y < 1) (hx : 0 < x) (j : ℕ) : 0 < hypergeometricTerm y x j :=
  mul_pos (hcoef_pos hy j) (pow_pos hx j)

theorem hterm_le {y x : ℝ} (hy : 0 < y ∧ y < 1) (hx : 0 < x) (j : ℕ) : hypergeometricTerm y x j ≤ x ^ j := by
  unfold hypergeometricTerm
  have := mul_le_mul_of_nonneg_right (hcoef_le_one hy j) (pow_nonneg hx.le j)
  linarith

theorem hterm_summable {y x : ℝ} (hy : 0 < y ∧ y < 1) (hx : 0 < x ∧ x < 1) :
    Summable (hypergeometricTerm y x) :=
  (summable_geometric_of_lt_one hx.1.le hx.2).of_nonneg_of_le (fun j => (hterm_nonneg hy hx.1 j).le)
    (hterm_le hy hx.1)

theorem hF_pos {y x : ℝ} (hy : 0 < y ∧ y < 1) (hx : 0 < x ∧ x < 1) : 0 < hypergeometricF y x :=
  (hterm_summable hy hx).tsum_pos (fun j => (hterm_nonneg hy hx.1 j).le) 0 (hterm_nonneg hy hx.1 0)

theorem hF_le {y x : ℝ} (hy : 0 < y ∧ y < 1) (hx : 0 < x ∧ x < 1) : hypergeometricF y x ≤ (1 - x)⁻¹ := by
  rw [← tsum_geometric_of_lt_one hx.1.le hx.2]
  exact (hterm_summable hy hx).tsum_le_tsum (hterm_le hy hx.1) (summable_geometric_of_lt_one hx.1.le hx.2)

theorem hratio_pos {y x : ℝ} (hy : 0 < y ∧ y < 1) (hx : 0 < x ∧ x < 1) : 0 < hypergeometricRatio y x :=
  div_pos (hF_pos hy ⟨by linarith [hx.2], by linarith [hx.1]⟩) (hF_pos hy hx)

theorem hF_symm (y x : ℝ) : hypergeometricF (1 - y) x = hypergeometricF y x := by
  unfold hypergeometricF
  refine tsum_congr fun j => ?_
  unfold hypergeometricTerm
  congr 2
  refine Finset.prod_congr rfl fun a _ => ?_
  ring

theorem hratio_symm (y x : ℝ) : hypergeometricRatio (1 - y) x = hypergeometricRatio y x := by
  unfold hypergeometricRatio; rw [hF_symm, hF_symm]

theorem hratio_refl (y x : ℝ) : hypergeometricRatio y (1 - x) = (hypergeometricRatio y x)⁻¹ := by
  unfold hypergeometricRatio; rw [sub_sub_cancel, inv_div]

theorem hF_tendsto {y : ℝ} (hy : 0 < y ∧ y < 1) :
    Tendsto (fun x => hypergeometricF y (1 - x)) (nhdsWithin 0 (Ioi 0)) atTop := by
  rw [tendsto_atTop]
  intro M
  have hyy : 0 < y * (1 - y) := mul_pos hy.1 (by linarith [hy.2])
  have h1 : Tendsto (fun N : ℕ => y * (1 - y) * ∑ i ∈ Finset.range N, (1 / ((i : ℝ) + 1))) atTop atTop :=
    Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop hyy
  obtain ⟨N, hN⟩ := (h1.eventually_gt_atTop M).exists
  have hc : Continuous (fun x : ℝ => ∑ j ∈ Finset.range (N + 1), hypergeometricTerm y (1 - x) j) := by
    unfold hypergeometricTerm; fun_prop
  have h2 : M < ∑ j ∈ Finset.range (N + 1), hypergeometricTerm y (1 - 0) j := by
    refine hN.trans_le ?_
    rw [Finset.sum_range_succ', Finset.mul_sum]
    have : ∑ i ∈ Finset.range N, y * (1 - y) * (1 / ((i : ℝ) + 1)) ≤
        ∑ k ∈ Finset.range N, hypergeometricTerm y (1 - 0) (k + 1) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have := hcoef_lower hy j
      unfold hypergeometricTerm
      rw [sub_zero, one_pow, mul_one, mul_one_div]; exact this
    have h0 : 0 < hypergeometricTerm y (1 - 0) 0 := hterm_nonneg hy (by norm_num) 0
    exact this.trans (le_add_of_nonneg_right h0.le)
  have h3 := (hc.tendsto 0).eventually (lt_mem_nhds h2)
  have h4 : ∀ᶠ x : ℝ in nhdsWithin 0 (Ioi 0), x < 1 :=
    nhdsWithin_le_nhds (eventually_lt_nhds one_pos)
  filter_upwards [nhdsWithin_le_nhds h3, self_mem_nhdsWithin, h4] with x hx h0 h1
  have h0' : (0 : ℝ) < x := h0
  have hx1 : 0 < 1 - x ∧ 1 - x < 1 := ⟨by linarith, by linarith⟩
  exact hx.le.trans ((hterm_summable hy hx1).sum_le_tsum _ (fun j _ => (hterm_nonneg hy hx1.1 j).le))

theorem hratio_tendsto {y : ℝ} (hy : 0 < y ∧ y < 1) :
    Tendsto (fun x => hypergeometricRatio y x) (nhdsWithin 0 (Ioi 0)) atTop := by
  have h4 : ∀ᶠ x : ℝ in nhdsWithin 0 (Ioi 0), x < 1 / 2 :=
    nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num))
  refine tendsto_atTop_mono' _ ?_ ((hF_tendsto hy).atTop_div_const (r := 2) two_pos)
  filter_upwards [self_mem_nhdsWithin, h4] with x h0 h1
  have h0' : (0 : ℝ) < x := h0
  have hx : 0 < x ∧ x < 1 := ⟨h0', by linarith⟩
  unfold hypergeometricRatio
  have h5 := hF_pos hy hx
  have h6 : hypergeometricF y x ≤ 2 := (hF_le hy hx).trans (by
    rw [inv_le_comm₀ (by linarith) two_pos]; linarith)
  exact div_le_div_of_nonneg_left (hF_pos hy ⟨by linarith, by linarith⟩).le h5 h6

/-- weights of the replica problem -/
def wt (n : ℕ) (x : ℝ) : ℕ → ℝ := fun k => hypergeometricRatio ((k : ℝ) / (n : ℝ)) x

theorem frac_mem {n k : ℕ} (h1 : 1 ≤ k) (h2 : k < n) : 0 < (k : ℝ) / (n : ℝ) ∧ (k : ℝ) / (n : ℝ) < 1 := by
  have hk : (0 : ℝ) < k := by exact_mod_cast h1
  have hn : (k : ℝ) < n := by exact_mod_cast h2
  exact ⟨div_pos hk (hk.trans hn), (div_lt_one (hk.trans hn)).2 hn⟩

theorem wt_symm (n : ℕ) (x : ℝ) : SymW n (wt n x) := by
  intro k h1 h2
  unfold wt
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [Nat.cast_sub h2.le, sub_div, div_self hn, hratio_symm]

theorem wt_pos {n : ℕ} {x : ℝ} (hx : 0 < x ∧ x < 1) : ∀ k, 1 ≤ k → k < n → 0 < wt n x k :=
  fun _ h1 h2 => hratio_pos (frac_mem h1 h2) hx

theorem gamma_eq (n : ℕ) (x : ℝ) : gammaMatrix n x = periodKernel n (n - 1) (wt n x) := rfl

theorem dual_eq (n : ℕ) (x : ℝ) : dualGammaMatrix n x = periodKernel n (n - 1) (fun k => (wt n x k)⁻¹) := rfl

theorem gamma_refl (n : ℕ) (x : ℝ) : gammaMatrix n (1 - x) = dualGammaMatrix n x := by
  unfold gammaMatrix dualGammaMatrix; simp_rw [hratio_refl]

theorem dual_theta (n : ℕ) (eta x : ℝ) (heta : 0 < eta) (hx : 0 < x ∧ x < 1) :
    theta0 (eta • dualGammaMatrix n x) =
      eta ^ (-((n - 1 : ℕ) : ℝ) / 2) * Real.sqrt (betaProduct n x) *
        theta0 (eta⁻¹ • gammaMatrix n x) := by
  have hs : SymW n (fun k => (wt n x k)⁻¹) := fun k h1 h2 => by simp only; rw [wt_symm n x k h1 h2]
  have hp : ∀ k, 1 ≤ k → k < n → 0 < (fun k => (wt n x k)⁻¹) k := fun k h1 h2 => inv_pos.2 (wt_pos hx k h1 h2)
  rw [dual_eq, kernel_theta hs hp heta, gamma_eq]
  simp only [inv_inv]
  congr 1
  have hb : ∏ k : Fin (n - 1), (wt n x (k.val + 1))⁻¹ = (betaProduct n x)⁻¹ := by
    rw [Finset.prod_inv_distrib]; rfl
  have hbp : 0 < betaProduct n x := Finset.prod_pos fun k _ =>
    wt_pos (n := n) hx (k.val + 1) (by omega) (by have := k.isLt; omega)
  rw [hb, Real.sqrt_mul (by positivity), Real.sqrt_inv, neg_div, Real.rpow_neg heta.le]
  have : Real.sqrt (eta ^ (n - 1)) = eta ^ (((n - 1 : ℕ) : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul heta.le]; congr 1; ring
  rw [this, one_div, mul_inv, inv_inv]

theorem betaProduct_pos (n : ℕ) {x : ℝ} (hx : 0 < x ∧ x < 1) : 0 < betaProduct n x :=
  Finset.prod_pos fun k _ => wt_pos (n := n) hx (k.val + 1) (by omega) (by have := k.isLt; omega)

theorem PD.theta_summable {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (h : PD G) : Summable (thetaTerm G) := by
  refine (h.summable 0).congr fun m => ?_
  simp [thetaTerm]

theorem PD.theta_pos {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (h : PD G) : 0 < theta0 G :=
  h.theta_summable.tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)

theorem gamma_PD (n : ℕ) {x : ℝ} (hx : 0 < x ∧ x < 1) : PD (gammaMatrix n x) :=
  kernel_PD (wt_symm n x) (wt_pos hx)

theorem dual_PD (n : ℕ) {x : ℝ} (hx : 0 < x ∧ x < 1) : PD (dualGammaMatrix n x) := by
  rw [← gamma_refl]; exact gamma_PD n ⟨by linarith [hx.2], by linarith [hx.1]⟩

theorem kernel_smul (n d : ℕ) (w : ℕ → ℝ) (t : ℝ) :
    t • periodKernel n d w = periodKernel n d (fun k => t * w k) := by
  ext i j
  simp only [Matrix.smul_apply, periodKernel, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem kernel_mono {n d : ℕ} {u w : ℕ → ℝ} (h : ∀ k, 1 ≤ k → k < n → u k ≤ w k) (v : Fin d → ℝ) :
    quadratic (periodKernel n d u) v ≤ quadratic (periodKernel n d w) v := by
  rw [kernel_quad, kernel_quad]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact mul_le_mul_of_nonneg_left (h _ (by omega) (by have := k.isLt; omega)) (sk_pos n k).le

theorem theta_tendsto_one {α : Type*} {l : Filter α} (n : ℕ) (W : α → ℕ → ℝ)
    (h : ∀ k, 1 ≤ k → k < n → Tendsto (fun a => W a k) l atTop) :
    Tendsto (fun a => theta0 (periodKernel n (n - 1) (W a))) l (𝓝 1) := by
  have hs : SymW n (fun _ => 1) := fun _ _ _ => rfl
  have hp : ∀ k, 1 ≤ k → k < n → (0 : ℝ) < (fun _ : ℕ => (1 : ℝ)) k := fun _ _ _ => one_pos
  have hA := kernel_PD hs hp
  have key : ∀ M : ℝ, ∀ᶠ a in l, ∀ k, 1 ≤ k → k < n → M ≤ W a k := by
    intro M
    have : ∀ᶠ a in l, ∀ k ∈ Finset.range n, 1 ≤ k → M ≤ W a k := by
      rw [Filter.eventually_all_finset]
      intro k hk
      by_cases h1 : 1 ≤ k
      · filter_upwards [(h k h1 (Finset.mem_range.1 hk)).eventually_ge_atTop M] with a ha _ using ha
      · exact Eventually.of_forall fun a h2 => absurd h2 h1
    filter_upwards [this] with a ha k h1 h2 using ha k (Finset.mem_range.2 h2) h1
  have h1 : (1 : ℝ) = ∑' m : Fin (n - 1) → ℤ, if m = 0 then 1 else 0 := by simp
  rw [h1]
  refine tendsto_tsum_of_dominated_convergence hA.theta_summable (fun m => ?_) ?_
  · by_cases hm : m = 0
    · subst hm
      simp [thetaTerm, quadratic, tendsto_const_nhds]
    · rw [if_neg hm]
      have hq : 0 < quadratic (periodKernel n (n - 1) (fun _ => 1)) (fun r => (m r : ℝ)) := hA.2 _ (by
        intro h0; apply hm; funext r; have := congrFun h0 r; simp only [Pi.zero_apply] at this ⊢; exact_mod_cast this)
      set q := quadratic (periodKernel n (n - 1) (fun _ => 1)) (fun r => (m r : ℝ))
      unfold thetaTerm
      refine Real.tendsto_exp_atBot.comp ?_
      simp_rw [neg_mul]
      refine tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop Real.pi_pos ?_)
      rw [tendsto_atTop]
      intro M
      filter_upwards [key (M / q)] with a ha
      have := kernel_mono (d := n - 1) (u := fun k => M / q * 1) (by simpa using ha) (fun r => (m r : ℝ))
      rw [← kernel_smul] at this
      refine le_trans (le_of_eq ?_) this
      have e : quadratic ((M / q) • periodKernel n (n - 1) (fun _ => 1)) (fun r => (m r : ℝ)) = (M / q) * q := by
        simp only [q, quadratic, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [e]; field_simp
  · filter_upwards [key 1] with a ha m
    rw [Real.norm_of_nonneg (show 0 ≤ thetaTerm _ m from (Real.exp_pos _).le)]
    apply Real.exp_le_exp.2
    have := kernel_mono (d := n - 1) ha (fun r => (m r : ℝ))
    nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left this Real.pi_pos.le]

/-- the hexagonal norm form -/
def Nm (x y : ℝ) : ℝ := x ^ 2 - x * y + y ^ 2

/-- shifted hexagonal theta sum -/
def TT (s p q : ℝ) : ℝ := ∑' v : ℤ × ℤ, Real.exp (-s * Nm (v.1 + p) (v.2 + q))

theorem gauss_sum {c : ℝ} (hc : 0 < c) (z : ℝ) : Summable (fun m : ℤ => Real.exp (-c * ((m : ℝ) + z) ^ 2)) := by
  refine (summable_gauss1 (div_pos hc Real.pi_pos) z).congr fun m => ?_
  congr 1; have := Real.pi_pos.ne'; field_simp

theorem TT_summable {s : ℝ} (hs : 0 < s) (p q : ℝ) :
    Summable (fun v : ℤ × ℤ => Real.exp (-s * Nm (v.1 + p) (v.2 + q))) := by
  have h := (gauss_sum (half_pos hs) p).mul_of_nonneg (gauss_sum (half_pos hs) q)
    (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  refine h.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun v => ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  unfold Nm
  nlinarith [mul_nonneg hs.le (sq_nonneg ((v.1 : ℝ) + p - (v.2 + q)))]

theorem TT_shift (s p q : ℝ) (a b : ℤ) : TT s (p + a) (q + b) = TT s p q := by
  unfold TT
  rw [← ((Equiv.addRight a).prodCongr (Equiv.addRight b)).tsum_eq (fun v : ℤ × ℤ => Real.exp (-s * Nm (v.1 + p) (v.2 + q)))]
  refine tsum_congr fun v => ?_
  simp only [Equiv.prodCongr_apply, Prod.map, Equiv.coe_addRight]
  push_cast
  congr 3 <;> ring

theorem TT_neg (s p q : ℝ) : TT s (-p) (-q) = TT s p q := by
  unfold TT
  rw [← ((Equiv.neg ℤ).prodCongr (Equiv.neg ℤ)).tsum_eq (fun v : ℤ × ℤ => Real.exp (-s * Nm (v.1 + p) (v.2 + q)))]
  refine tsum_congr fun v => ?_
  simp only [Equiv.prodCongr_apply, Prod.map, Equiv.neg_apply]
  push_cast
  congr 2; unfold Nm; ring

/-- multiplication by the cube root of unity -/
def rotE : ℤ × ℤ ≃ ℤ × ℤ where
  toFun v := (-v.2, v.1 - v.2)
  invFun v := (v.2 - v.1, -v.1)
  left_inv v := by ext <;> simp
  right_inv v := by ext <;> simp

theorem TT_rot (s p q : ℝ) : TT s (-q) (p - q) = TT s p q := by
  unfold TT
  rw [← rotE.tsum_eq (fun v : ℤ × ℤ => Real.exp (-s * Nm (v.1 + -q) (v.2 + (p - q))))]
  refine tsum_congr fun v => ?_
  simp only [rotE, Equiv.coe_fn_mk]
  push_cast
  congr 2; unfold Nm; ring

/-- splitting a sum along a finite family of affine embeddings -/
theorem split_sum {ι α β : Type*} [Fintype ι] {f : β → ℝ} (hf : Summable f) (e : ι × α → β)
    (he : Function.Bijective e) : ∑' b, f b = ∑ i, ∑' a, f (e (i, a)) := by
  have h1 := (Equiv.ofBijective e he).tsum_eq f
  have h2 : Summable (fun p : ι × α => f (e p)) := (Equiv.ofBijective e he).summable_iff.2 hf
  rw [← h1]
  change ∑' p : ι × α, f (e p) = _
  rw [h2.tsum_prod, tsum_fintype]

/-- index three sublattice -/
def thE : Fin 3 × (ℤ × ℤ) → ℤ × ℤ := fun p =>
  (p.2.1 - 2 * p.2.2 + (p.1.val : ℤ), 2 * p.2.1 - p.2.2)

theorem thE_bij : Function.Bijective thE := by
  constructor
  · rintro ⟨r, x, y⟩ ⟨r', x', y'⟩ h
    simp only [thE, Prod.mk.injEq] at h
    have h1 := r.isLt; have h2 := r'.isLt
    obtain ⟨h3, h4⟩ := h
    have : r = r' := Fin.ext (by omega)
    subst this
    simp only [Prod.mk.injEq, true_and]; constructor <;> omega
  · rintro ⟨a, b⟩
    refine ⟨(⟨((a + b) % 3).toNat, by omega⟩, ((2 * b - (a - (a + b) % 3)) / 3, (b - 2 * (a - (a + b) % 3)) / 3)), ?_⟩
    simp only [thE, Prod.mk.injEq]
    constructor <;> omega

theorem TT_split {s : ℝ} (hs : 0 < s) (p q : ℝ) :
    TT s p q = ∑ r : Fin 3, TT (3 * s) ((2 * q - (p + r.val)) / 3) ((q - 2 * (p + r.val)) / 3) := by
  unfold TT
  rw [split_sum (TT_summable hs p q) thE thE_bij]
  refine Finset.sum_congr rfl fun r _ => tsum_congr fun v => ?_
  simp only [thE]
  push_cast
  congr 1; unfold Nm; ring

/-- the nine classes -/
def AA (s : ℝ) (j r : ℤ) : ℝ := TT (3 * s) (-((r : ℝ) + j) / 3) (-2 * (r : ℝ) / 3)

theorem AA_per (s : ℝ) (j r k : ℤ) : AA s j (r + 3 * k) = AA s j r := by
  unfold AA
  rw [← TT_shift (3 * s) (-((r : ℝ) + j) / 3) (-2 * (r : ℝ) / 3) (-k) (-2 * k)]
  congr 1 <;> push_cast <;> ring

theorem AA_perj (s : ℝ) (j r k : ℤ) : AA s (j + 3 * k) r = AA s j r := by
  unfold AA
  rw [← TT_shift (3 * s) (-((r : ℝ) + j) / 3) (-2 * (r : ℝ) / 3) (-k) 0]
  congr 1 <;> push_cast <;> ring

theorem AA_neg (s : ℝ) (j r : ℤ) : AA s (-j) (-r) = AA s j r := by
  unfold AA
  rw [← TT_neg (3 * s) (-((r : ℝ) + j) / 3) (-2 * (r : ℝ) / 3)]
  congr 1 <;> push_cast <;> ring

theorem AA_rot (s : ℝ) (j r : ℤ) : AA s j (r - j) = AA s j r := by
  have h := TT_rot (3 * s) (-((r : ℝ) + j) / 3) (-2 * (r : ℝ) / 3)
  unfold AA
  rw [← h, ← TT_shift (3 * s) (-(-2 * (r : ℝ) / 3)) (-((r : ℝ) + j) / 3 - -2 * (r : ℝ) / 3) (-r) (-r + j)]
  congr 1 <;> push_cast <;> ring

theorem AA_one (s : ℝ) (r : ℤ) : AA s 1 r = AA s 1 0 := by
  have h1 : AA s 1 1 = AA s 1 0 := by have := AA_rot s 1 1; simpa using this.symm
  have h2 : AA s 1 2 = AA s 1 1 := by have := AA_rot s 1 2; simpa using this.symm
  have h3 := AA_per s 1 (r % 3) (r / 3)
  rw [Int.emod_add_mul_ediv] at h3
  rw [h3]
  have : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
  rcases this with h | h | h <;> rw [h]
  · exact h1
  · rw [h2, h1]

theorem AA_two (s : ℝ) (r : ℤ) : AA s 2 r = AA s 1 0 := by
  have h1 := AA_perj s (-1) r 1
  have h2 := AA_neg s 1 (-r)
  rw [neg_neg] at h2
  rw [show (2 : ℤ) = -1 + 3 * 1 by norm_num, h1, h2, AA_one]

theorem AA_zero (s : ℝ) (r : ℤ) : AA s 0 r = if r % 3 = 0 then AA s 0 0 else AA s 0 1 := by
  have h3 := AA_per s 0 (r % 3) (r / 3)
  rw [Int.emod_add_mul_ediv] at h3
  rw [h3]
  have h2 : AA s 0 2 = AA s 0 1 := by
    have h4 := AA_per s 0 (-1) 1
    have h5 := AA_neg s 0 1
    rw [neg_zero] at h5
    rw [show (2 : ℤ) = -1 + 3 * 1 by norm_num, h4, h5]
  have : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
  rcases this with h | h | h <;> rw [h]
  · simp
  · simp
  · rw [h2]; simp

theorem AA_zz (s : ℝ) : AA s 0 0 = TT (3 * s) 0 0 := by unfold AA; congr 1 <;> simp

theorem TT_zero_split {s : ℝ} (hs : 0 < s) : TT s 0 0 = TT (3 * s) 0 0 + 2 * AA s 0 1 := by
  have h : TT s 0 0 = ∑ r : Fin 3, AA s 0 (r.val : ℤ) := by
    rw [TT_split hs]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold AA; congr 1 <;> push_cast <;> ring
  rw [h, Fin.sum_univ_three]
  have h2 := AA_zero s 2
  norm_num at h2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  rw [h2, AA_zz]; ring

theorem TT_one_split {s : ℝ} (hs : 0 < s) : TT s (-1 / 3) (-2 / 3) = 3 * AA s 1 0 := by
  have h : TT s (-1 / 3) (-2 / 3) = ∑ r : Fin 3, AA s 1 (r.val : ℤ) := by
    rw [TT_split hs]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold AA
    rw [← TT_shift (3 * s) (-((((r.val : ℤ)) : ℝ) + ((1 : ℤ) : ℝ)) / 3) (-2 * (((r.val : ℤ)) : ℝ) / 3) 0 0]
    congr 1 <;> push_cast <;> ring
  rw [h, Fin.sum_univ_three, AA_one, AA_one s ((1 : Fin 3).val : ℤ), AA_one s ((2 : Fin 3).val : ℤ)]; ring

abbrev L2 := ℤ × ℤ

/-- the unitary ternary substitution over the Eisenstein integers -/
def terE : (Fin 3 × Fin 3 × Fin 3) × (L2 × L2 × L2) → L2 × L2 × L2 := fun p =>
  let j : ℤ := p.1.1.val
  let r1 : ℤ := p.1.2.1.val
  let r2 : ℤ := p.1.2.2.val
  let x1 := p.2.1.1; let y1 := p.2.1.2
  let x2 := p.2.2.1.1; let y2 := p.2.2.1.2
  let x3 := p.2.2.2.1; let y3 := p.2.2.2.2
  ((-(x1 + x2 + x3) + j, -(y1 + y2 + y3)),
   (-(x1 + (y2 - x2) - y3) + r1 + r2, -(y1 - x2 + (x3 - y3)) + r1),
   (-(x1 - y2 + (y3 - x3)) - r2, -(y1 + (x2 - y2) - x3) + r1))

theorem terE_bij : Function.Bijective terE := by
  constructor
  · rintro ⟨⟨j, r, t⟩, ⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩⟩ ⟨⟨j', r', t'⟩, ⟨x1', y1'⟩, ⟨x2', y2'⟩, ⟨x3', y3'⟩⟩ h
    simp only [terE, Prod.mk.injEq] at h
    have h1 := j.isLt; have h2 := j'.isLt
    have h3 := r.isLt; have h4 := r'.isLt
    have h5 := t.isLt; have h6 := t'.isLt
    obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩⟩ := h
    have e1 : (r.val : ℤ) = r'.val := by omega
    have e2 : (t.val : ℤ) = t'.val := by omega
    have e3 : (j.val : ℤ) = j'.val := by omega
    have : r = r' := Fin.ext (by omega)
    subst this
    have : t = t' := Fin.ext (by omega)
    subst this
    have : j = j' := Fin.ext (by omega)
    subst this
    simp only [Prod.mk.injEq, true_and]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩⟩
    -- W1 = v1+v2+v3, W2 = v1+ω v2+ω² v3, W3 = v1+ω² v2+ω v3
    obtain ⟨r1, hr1, y1, hy1⟩ : ∃ r1 : ℤ, (0 ≤ r1 ∧ r1 < 3) ∧ ∃ y1 : ℤ, b + d + f = -3 * y1 + 2 * r1 :=
      ⟨(2 * (b + d + f)) % 3, by omega, (2 * ((2 * (b + d + f)) % 3) - (b + d + f)) / 3, by omega⟩
    obtain ⟨j, hj, x1, hx1⟩ : ∃ j : ℤ, (0 ≤ j ∧ j < 3) ∧ ∃ x1 : ℤ, a + c + e = -3 * x1 + r1 + j :=
      ⟨(a + c + e - r1) % 3, by omega, (r1 + (a + c + e - r1) % 3 - (a + c + e)) / 3, by omega⟩
    -- ω (c + d ω) = -d + (c - d) ω ; ω² (e + f ω) = (f - e) - e ω
    obtain ⟨r2, hr2, y2, hy2⟩ : ∃ r2 : ℤ, (0 ≤ r2 ∧ r2 < 3) ∧ ∃ y2 : ℤ, b + (c - d) - e = -3 * y2 + 2 * r2 :=
      ⟨(2 * (b + (c - d) - e)) % 3, by omega, (2 * ((2 * (b + (c - d) - e)) % 3) - (b + (c - d) - e)) / 3, by omega⟩
    obtain ⟨x2, hx2⟩ : ∃ x2 : ℤ, a - d + (f - e) = -3 * x2 + r2 + j :=
      ⟨(r2 + j - (a - d + (f - e))) / 3, by omega⟩
    obtain ⟨y3, hy3⟩ : ∃ y3 : ℤ, b - c + (e - f) = -3 * y3 - 2 * (r1 + r2) :=
      ⟨(- 2 * (r1 + r2) - (b - c + (e - f))) / 3, by omega⟩
    obtain ⟨x3, hx3⟩ : ∃ x3 : ℤ, a + (d - c) - f = -3 * x3 - (r1 + r2) + j :=
      ⟨(- (r1 + r2) + j - (a + (d - c) - f)) / 3, by omega⟩
    refine ⟨((⟨j.toNat, by omega⟩, ⟨r1.toNat, by omega⟩, ⟨r2.toNat, by omega⟩), ((x1, y1), (x2, y2), (x3, y3))), ?_⟩
    simp only [terE, Prod.mk.injEq]
    have g1 : ((j.toNat : ℕ) : ℤ) = j := by omega
    have g2 : ((r1.toNat : ℕ) : ℤ) = r1 := by omega
    have g3 : ((r2.toNat : ℕ) : ℤ) = r2 := by omega
    rw [g1, g2, g3]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega

theorem prod3 {f g h : L2 → ℝ} (hf : Summable f) (hg : Summable g) (hh : Summable h)
    (f0 : ∀ v, 0 ≤ f v) (g0 : ∀ v, 0 ≤ g v) (h0 : ∀ v, 0 ≤ h v) :
    HasSum (fun p : L2 × L2 × L2 => f p.1 * (g p.2.1 * h p.2.2)) ((∑' v, f v) * ((∑' v, g v) * ∑' v, h v)) := by
  have s1 := hg.mul_of_nonneg hh g0 h0
  have h1 := hg.hasSum.mul hh.hasSum s1
  have s2 := hf.mul_of_nonneg s1 f0 (fun p => mul_nonneg (g0 _) (h0 _))
  exact hf.hasSum.mul h1 s2

theorem cube_expand {s : ℝ} (hs : 0 < s) : TT s 0 0 ^ 3 =
    ∑ i : Fin 3 × Fin 3 × Fin 3, AA s i.1.val i.2.1.val * (AA s i.1.val i.2.2.val * AA s i.1.val (-((i.2.1.val : ℤ) + i.2.2.val))) := by
  have hS := TT_summable hs 0 0
  have hpos : ∀ v : L2, 0 ≤ Real.exp (-s * Nm (v.1 + 0) (v.2 + 0)) := fun _ => (Real.exp_pos _).le
  have h := prod3 hS hS hS hpos hpos hpos
  have e : TT s 0 0 ^ 3 = TT s 0 0 * (TT s 0 0 * TT s 0 0) := by ring
  rw [e]
  unfold TT
  rw [← h.tsum_eq, split_sum h.summable terE terE_bij]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs3 : 0 < 3 * s := by linarith
  have h' := prod3 (TT_summable hs3 (-((((i.2.1.val : ℤ)) : ℝ) + ((i.1.val : ℤ) : ℝ)) / 3) (-2 * ((i.2.1.val : ℤ) : ℝ) / 3))
    (TT_summable hs3 (-((((i.2.2.val : ℤ)) : ℝ) + ((i.1.val : ℤ) : ℝ)) / 3) (-2 * ((i.2.2.val : ℤ) : ℝ) / 3))
    (TT_summable hs3 (-((((-((i.2.1.val : ℤ) + i.2.2.val) : ℤ)) : ℝ) + ((i.1.val : ℤ) : ℝ)) / 3) (-2 * ((-((i.2.1.val : ℤ) + i.2.2.val) : ℤ) : ℝ) / 3))
    (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  unfold AA TT
  rw [← h'.tsum_eq]
  refine tsum_congr fun v => ?_
  obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩⟩ := v
  simp only [terE]
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  unfold Nm
  push_cast
  ring

/-- the Borwein cubic identity in linear form -/
theorem borwein {s : ℝ} (hs : 0 < s) :
    TT s 0 0 ^ 3 = ((3 * TT (3 * s) 0 0 - TT s 0 0) / 2) ^ 3 + (TT s (-1 / 3) (-2 / 3)) ^ 3 := by
  have h1 := cube_expand hs
  have h2 := TT_zero_split hs
  have h3 := TT_one_split hs
  have h4 : TT s 0 0 ^ 3 = AA s 0 0 ^ 3 + 2 * AA s 0 1 ^ 3 + 6 * AA s 0 0 * AA s 0 1 ^ 2 + 18 * AA s 1 0 ^ 3 := by
    rw [h1]
    have o1 := AA_one s
    have o2 := AA_two s
    have z0 := AA_zero s
    generalize AA s 1 0 = c at *
    have zA : ∀ r : ℤ, r % 3 = 0 → AA s 0 r = AA s 0 0 := fun r hr => by rw [z0 r, if_pos hr]
    have zB : ∀ r : ℤ, r % 3 ≠ 0 → AA s 0 r = AA s 0 1 := fun r hr => by rw [z0 r, if_neg hr]
    have b2 := zB 2 (by norm_num)
    have b3 := zB (-1) (by norm_num)
    have b4 := zB (-2) (by norm_num)
    have b5 := zA (-3) (by norm_num)
    have b6 := zB (-4) (by norm_num)
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    simp only [o1, o2]
    norm_num only [b2, b3, b4, b5, b6]
    ring
  rw [AA_zz] at h4
  rw [h3]
  have h5 : AA s 1 0 ^ 3 = (TT s 0 0 ^ 3 - (TT (3 * s) 0 0 ^ 3 + 2 * AA s 0 1 ^ 3 + 6 * TT (3 * s) 0 0 * AA s 0 1 ^ 2)) / 18 := by linarith
  have h6 : (3 * AA s 1 0) ^ 3 = 27 * AA s 1 0 ^ 3 := by ring
  rw [h6, h5, h2]
  ring

/-- power series with bounded coefficients growth -/
def PS (c : ℕ → ℝ) (x : ℝ) : ℝ := ∑' j : ℕ, c j * x ^ j

theorem PS_summable {c : ℕ → ℝ} {C : ℝ} {k : ℕ} (hc : ∀ j, |c j| ≤ C * ((j : ℝ) + 1) ^ k) {x : ℝ} (hx : |x| < 1) :
    Summable (fun j => c j * x ^ j) := by
  have h1 : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ k * |x| ^ j) := by
    by_cases h0 : |x| = 0
    · refine summable_of_ne_finset_zero (s := {0}) fun j hj => ?_
      rw [Finset.mem_singleton] at hj
      rw [h0, zero_pow hj, mul_zero]
    · have h := summable_pow_mul_geometric_of_norm_lt_one k (r := |x|) (by rwa [Real.norm_eq_abs, abs_abs])
      have h2 := (summable_nat_add_iff 1).2 h
      refine (h2.div_const |x|).congr fun j => ?_
      push_cast; rw [pow_succ]; field_simp
  refine Summable.of_norm_bounded (h1.mul_left C) fun j => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc j) (by positivity)

theorem PS_deriv {c : ℕ → ℝ} {C : ℝ} {k : ℕ} (hc : ∀ j, |c j| ≤ C * ((j : ℝ) + 1) ^ k) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (PS c) (PS (fun j => ((j : ℝ) + 1) * c (j + 1)) x) x := by
  have hC : 0 ≤ C := by have := (abs_nonneg _).trans (hc 0); simpa using this
  obtain ⟨r, hr1, hr2⟩ := exists_between hx
  have hr0 : 0 < r := (abs_nonneg x).trans_lt hr1
  let u : ℕ → ℝ := fun j => (C * ((j : ℝ) + 1) ^ (k + 1)) * r ^ (j - 1)
  have hu : Summable u := by
    have h := PS_summable (c := fun j => C * ((j : ℝ) + 1) ^ (k + 1)) (C := C) (k := k + 1)
      (fun j => le_of_eq (abs_of_nonneg (by positivity))) (x := r) (by rwa [abs_of_pos hr0])
    rw [← summable_nat_add_iff 1]
    refine (((summable_nat_add_iff 1).2 h).div_const r).congr fun j => ?_
    simp only [u, Nat.add_sub_cancel]
    rw [pow_succ r]; field_simp
  have hd := hasDerivAt_tsum_of_isPreconnected (u := u) (t := Metric.ball (0 : ℝ) r)
    (g := fun j y => c j * y ^ j) (g' := fun j y => c j * (j * y ^ (j - 1))) (y₀ := 0) (y := x) hu Metric.isOpen_ball
    (convex_ball _ _).isPreconnected
    (fun j y _ => (hasDerivAt_pow j y).const_mul (c j))
    (fun j y hy => by
      have hy' : |y| < r := by simpa using hy
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
      have h1 : |((j : ℕ) : ℝ)| ≤ (j : ℝ) + 1 := by rw [abs_of_nonneg (Nat.cast_nonneg j)]; linarith
      have h2 : |y| ^ (j - 1) ≤ r ^ (j - 1) := pow_le_pow_left₀ (abs_nonneg _) hy'.le _
      calc |c j| * (|((j : ℕ) : ℝ)| * |y| ^ (j - 1)) ≤ (C * ((j : ℝ) + 1) ^ k) * (((j : ℝ) + 1) * r ^ (j - 1)) := by
            gcongr; exact hc j
        _ = u j := by simp only [u]; ring)
    (by simpa using hr0) (PS_summable hc (by simp)) (by simpa using hr1)
  refine hd.congr_deriv ?_
  have hs : Summable (fun j : ℕ => c j * ((j : ℝ) * x ^ (j - 1))) := by
    refine Summable.of_norm_bounded hu fun j => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
    have h1 : |((j : ℕ) : ℝ)| ≤ (j : ℝ) + 1 := by rw [abs_of_nonneg (Nat.cast_nonneg j)]; linarith
    have h2 : |x| ^ (j - 1) ≤ r ^ (j - 1) := pow_le_pow_left₀ (abs_nonneg _) hr1.le _
    calc |c j| * (|((j : ℕ) : ℝ)| * |x| ^ (j - 1)) ≤ (C * ((j : ℝ) + 1) ^ k) * (((j : ℝ) + 1) * r ^ (j - 1)) := by
          gcongr; exact hc j
      _ = u j := by simp only [u]; ring
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
  refine tsum_congr fun j => ?_
  push_cast; ring

/-- coefficients of `F_{1/3}` -/
def c3 (j : ℕ) : ℝ := (∏ a ∈ Finset.range j, ((1 / 3 : ℝ) + (a : ℝ)) * (1 - 1 / 3 + (a : ℝ))) / ((Nat.factorial j : ℝ) ^ 2)

theorem c3_bd (j : ℕ) : |c3 j| ≤ 1 * ((j : ℝ) + 1) ^ 0 := by
  have h1 := hcoef_pos (y := 1 / 3) (by norm_num) j
  have h2 := hcoef_le_one (y := 1 / 3) (by norm_num) j
  unfold c3
  rw [abs_of_pos h1]; simpa using h2

theorem c3_pos (j : ℕ) : 0 < c3 j := hcoef_pos (y := 1 / 3) (by norm_num) j

theorem c3_zero : c3 0 = 1 := by simp [c3]

theorem c3_rec (j : ℕ) : ((j : ℝ) + 1) ^ 2 * c3 (j + 1) = ((j : ℝ) ^ 2 + j + 2 / 9) * c3 j := by
  unfold c3
  rw [Finset.prod_range_succ, Nat.factorial_succ]
  push_cast
  have : ((Nat.factorial j : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  ring

def F3 (x : ℝ) : ℝ := PS c3 x
def F3' (x : ℝ) : ℝ := PS (fun j => ((j : ℝ) + 1) * c3 (j + 1)) x

theorem F3_eq (x : ℝ) : hypergeometricF (1 / 3) x = F3 x := rfl

theorem F3_deriv {x : ℝ} (hx : |x| < 1) : HasDerivAt F3 (F3' x) x := PS_deriv c3_bd hx

theorem c3'_bd (j : ℕ) : |((j : ℝ) + 1) * c3 (j + 1)| ≤ 1 * ((j : ℝ) + 1) ^ 1 := by
  have h := c3_bd (j + 1)
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rw [abs_mul, abs_of_pos (by positivity), pow_one, one_mul]
  simp only [pow_zero, mul_one] at h
  nlinarith

/-- the flux `x (1 - x) F'` -/
theorem flux_deriv {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (fun x => x * (1 - x) * F3' x) (2 / 9 * F3 x) x := by
  let g : ℕ → ℝ := fun j => j * c3 j - (j - 1) * c3 (j - 1)
  have hg0 : g 0 = 1 := by simp [g, c3_zero]
  let g' : ℕ → ℝ := fun j => if j = 0 then 0 else g j
  have hgbd : ∀ j, |g' j| ≤ 2 * ((j : ℝ) + 1) ^ 1 := by
    intro j
    simp only [g']
    split_ifs with h
    · rw [abs_zero]; positivity
    · have h1 := c3_bd j; have h2 := c3_bd (j - 1)
      simp only [pow_zero, mul_one] at h1 h2
      have hj : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
      rw [abs_le] at h1 h2 ⊢
      simp only [g, pow_one]
      constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  have h := PS_deriv hgbd hx
  have e1 : PS (fun j => ((j : ℝ) + 1) * g' (j + 1)) x = 2 / 9 * F3 x := by
    unfold F3 PS
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    simp only [g', g, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    have := c3_rec j
    push_cast
    linear_combination x ^ j * this
  rw [e1] at h
  refine h.congr_of_eventuallyEq ?_
  have hnhds : ∀ᶠ y in 𝓝 x, |y| < 1 := (continuous_abs.tendsto x).eventually (gt_mem_nhds hx)
  filter_upwards [hnhds] with y hy
  have s1 := PS_summable c3'_bd hy
  have s2 : Summable (fun j : ℕ => ((j : ℝ) * c3 j) * y ^ j) := by
    refine PS_summable (C := 1) (k := 1) (fun j => ?_) hy
    have h := c3_bd j
    simp only [pow_zero, mul_one] at h
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    rw [abs_mul, abs_of_nonneg hj, pow_one, one_mul]; nlinarith [abs_nonneg (c3 j)]
  have e2 : ∑' j : ℕ, ((j : ℝ) * c3 j) * y ^ j = y * F3' y := by
    rw [s2.tsum_eq_zero_add]
    unfold F3' PS
    rw [← tsum_mul_left]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    refine tsum_congr fun j => ?_
    push_cast; rw [pow_succ]; ring
  have s3 := PS_summable hgbd hy
  unfold PS
  rw [s3.tsum_eq_zero_add]
  simp only [g', if_true, zero_mul, zero_add, Nat.succ_ne_zero, if_false]
  have e3 : ∀ j : ℕ, g (j + 1) * y ^ (j + 1) = y * ((((j : ℝ) + 1) * c3 (j + 1)) * y ^ j) - y * (((j : ℝ) * c3 j) * y ^ j) := by
    intro j; simp only [g, Nat.add_sub_cancel]; push_cast; rw [pow_succ]; ring
  simp_rw [e3]
  rw [(s1.mul_left y).tsum_sub (s2.mul_left y), tsum_mul_left, tsum_mul_left, e2]
  unfold F3' PS; ring

theorem F3_zero : F3 0 = 1 := by
  unfold F3 PS
  rw [tsum_eq_single 0 (fun j hj => by rw [zero_pow hj, mul_zero])]
  simp [c3_zero]

theorem F3_ge {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : 1 ≤ F3 x := by
  have h := (PS_summable c3_bd (x := x) (by rwa [abs_of_nonneg h0])).sum_le_tsum {0} (fun j _ => by
    have := c3_pos j; positivity)
  unfold F3 PS
  simp only [Finset.sum_singleton, pow_zero, mul_one, c3_zero] at h
  exact h

/-- cubic argument -/
def phi (s : ℝ) : ℝ := 1 - ((1 - s) / (1 + 2 * s)) ^ 3

theorem phi_mem {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) : 0 ≤ phi s ∧ phi s < 1 := by
  have h2 : 0 < (1 - s) / (1 + 2 * s) := div_pos (by linarith) (by linarith)
  have h3 : (1 - s) / (1 + 2 * s) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h4 := pow_pos h2 3
  have h5 := pow_le_one₀ (n := 3) h2.le h3
  unfold phi; constructor <;> linarith

theorem phi_deriv {s : ℝ} (h0 : 0 ≤ s) : HasDerivAt phi (9 * (1 - s) ^ 2 / (1 + 2 * s) ^ 4) s := by
  have hne : (1 + 2 * s) ≠ 0 := by linarith
  have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) s := by simpa using (hasDerivAt_id s).const_sub 1
  have h2 : HasDerivAt (fun s : ℝ => 1 + 2 * s) 2 s := by
    simpa using ((hasDerivAt_id s).const_mul 2).const_add 1
  have h := ((h1.div h2 hne).pow 3).const_sub 1
  refine h.congr_deriv ?_
  simp only [Pi.div_apply]
  push_cast
  field_simp
  ring

theorem phi_flux {s : ℝ} (h0 : 0 ≤ s) :
    phi s * (1 - phi s) = s * (1 - s ^ 3) / (1 + 2 * s) ^ 2 * (9 * (1 - s) ^ 2 / (1 + 2 * s) ^ 4) := by
  have hne : (1 + 2 * s) ≠ 0 := by linarith
  unfold phi
  field_simp
  ring

/-- the cubic transformation of `F_{1/3}` -/
theorem cubic_transf {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : F3 (phi s) = (1 + 2 * s) * F3 (s ^ 3) := by
  -- functions on [0,1)
  let G : ℝ → ℝ := fun s => F3 (phi s)
  let G' : ℝ → ℝ := fun s => F3' (phi s) * (9 * (1 - s) ^ 2 / (1 + 2 * s) ^ 4)
  let H : ℝ → ℝ := fun s => (1 + 2 * s) * F3 (s ^ 3)
  let H' : ℝ → ℝ := fun s => 2 * F3 (s ^ 3) + (1 + 2 * s) * (F3' (s ^ 3) * (3 * s ^ 2))
  have hcube : ∀ s : ℝ, 0 ≤ s → s < 1 → |s ^ 3| < 1 := fun s h0 h1 => by
    rw [abs_of_nonneg (by positivity)]; exact pow_lt_one₀ h0 h1 (by norm_num)
  have hphi : ∀ s, 0 ≤ s → s < 1 → |phi s| < 1 := fun s h0 h1 => by
    rw [abs_of_nonneg (phi_mem h0 h1).1]; exact (phi_mem h0 h1).2
  have dcube : ∀ s : ℝ, HasDerivAt (fun s : ℝ => s ^ 3) (3 * s ^ 2) s := fun s => by
    simpa using hasDerivAt_pow 3 s
  have dlin : ∀ s : ℝ, HasDerivAt (fun s : ℝ => 1 + 2 * s) 2 s := fun s => by
    simpa using ((hasDerivAt_id s).const_mul 2).const_add 1
  have dG : ∀ s, 0 ≤ s → s < 1 → HasDerivAt G (G' s) s := fun s h0 h1 =>
    (F3_deriv (hphi s h0 h1)).comp s (phi_deriv h0)
  have dF : ∀ s, 0 ≤ s → s < 1 → HasDerivAt (fun s => F3 (s ^ 3)) (F3' (s ^ 3) * (3 * s ^ 2)) s := fun s h0 h1 =>
    (F3_deriv (hcube s h0 h1)).comp (h := fun s : ℝ => s ^ 3) s (dcube s)
  have dH : ∀ s, 0 ≤ s → s < 1 → HasDerivAt H (H' s) s := fun s h0 h1 => (dlin s).mul (dF s h0 h1)
  -- fluxes
  let U : ℝ → ℝ := fun x => x * (1 - x) * F3' x
  let V : ℝ → ℝ := fun s => 2 * (s * (1 - s ^ 3)) * F3 (s ^ 3) / (1 + 2 * s) ^ 2 + 3 * U (s ^ 3) / (1 + 2 * s)
  let W : ℝ → ℝ := fun s => U (phi s) * H s - G s * V s
  have dU1 : ∀ s, 0 ≤ s → s < 1 → HasDerivAt (fun s => U (phi s)) (2 / 9 * F3 (phi s) * (9 * (1 - s) ^ 2 / (1 + 2 * s) ^ 4)) s :=
    fun s h0 h1 => (flux_deriv (hphi s h0 h1)).comp s (phi_deriv h0)
  have dU2 : ∀ s, 0 ≤ s → s < 1 → HasDerivAt (fun s => U (s ^ 3)) (2 / 9 * F3 (s ^ 3) * (3 * s ^ 2)) s :=
    fun s h0 h1 => (flux_deriv (hcube s h0 h1)).comp (h := fun s : ℝ => s ^ 3) s (dcube s)
  have dP : ∀ s : ℝ, HasDerivAt (fun s : ℝ => 2 * (s * (1 - s ^ 3))) (2 * (1 - 4 * s ^ 3)) s := fun s => by
    have h := ((hasDerivAt_id s).mul ((dcube s).const_sub 1)).const_mul 2
    refine h.congr_deriv ?_
    simp only [id]; ring
  have hV : ∀ s, V s = s * (1 - s ^ 3) / (1 + 2 * s) ^ 2 * H' s ∨ 1 + 2 * s = 0 := by
    intro s
    by_cases hne : 1 + 2 * s = 0
    · right; exact hne
    · left; simp only [V, H', U]; field_simp
  have dV : ∀ s, 0 ≤ s → s < 1 → HasDerivAt V (2 * (1 - s) ^ 2 / (1 + 2 * s) ^ 4 * H s) s := by
    intro s h0 h1
    have hne : (1 + 2 * s) ≠ 0 := by linarith
    have hne2 : (1 + 2 * s) ^ 2 ≠ 0 := pow_ne_zero 2 hne
    have h2 := (((dP s).mul (dF s h0 h1)).div ((dlin s).pow 2) hne2).add (((dU2 s h0 h1).const_mul 3).div (dlin s) hne)
    refine h2.congr_deriv ?_
    simp only [Pi.mul_apply, Pi.pow_apply, H, U]
    push_cast
    field_simp
    ring
  have dW : ∀ s, 0 ≤ s → s < 1 → HasDerivAt W 0 s := by
    intro s h0 h1
    have h2 := ((dU1 s h0 h1).mul (dH s h0 h1)).sub ((dG s h0 h1).mul (dV s h0 h1))
    refine h2.congr_deriv ?_
    have hne : (1 + 2 * s) ≠ 0 := by linarith
    have hv := (hV s).resolve_right hne
    have hu : U (phi s) = s * (1 - s ^ 3) / (1 + 2 * s) ^ 2 * G' s := by
      simp only [U, G']; rw [phi_flux h0]; ring
    rw [hu, hv]
    simp only [G]
    field_simp
    ring
  have W0 : W 0 = 0 := by
    have : phi 0 = 0 := by unfold phi; norm_num
    simp [W, U, V, this]
  have hW : ∀ t, 0 ≤ t → t < 1 → W t = 0 := by
    intro t ht0 ht1
    rw [← W0]
    refine constant_of_has_deriv_right_zero (a := 0) (b := t) (f := W) ?_ ?_ t ⟨ht0, le_rfl⟩
    · intro u hu; exact (dW u hu.1 (hu.2.trans_lt ht1)).continuousAt.continuousWithinAt
    · intro u hu; exact (dW u hu.1 (hu.2.trans ht1)).hasDerivWithinAt
  have Hpos : ∀ t, 0 ≤ t → t < 1 → 0 < H t := by
    intro t ht0 ht1
    have := F3_ge (x := t ^ 3) (by positivity) (pow_lt_one₀ ht0 ht1 (by norm_num))
    exact mul_pos (by linarith) (by linarith)
  let K : ℝ → ℝ := fun t => G t / H t
  have dK : ∀ t, 0 ≤ t → t < 1 → HasDerivAt K ((G' t * H t - G t * H' t) / H t ^ 2) t := fun t ht0 ht1 =>
    (dG t ht0 ht1).div (dH t ht0 ht1) (Hpos t ht0 ht1).ne'
  have dK0 : ∀ t, 0 < t → t < 1 → deriv K t = 0 := by
    intro t ht0 ht1
    rw [(dK t ht0.le ht1).deriv]
    have hne : (1 + 2 * t) ≠ 0 := by linarith
    have hv := (hV t).resolve_right hne
    have hu : U (phi t) = t * (1 - t ^ 3) / (1 + 2 * t) ^ 2 * G' t := by
      simp only [U, G']; rw [phi_flux ht0.le]; ring
    have hw := hW t ht0.le ht1
    simp only [W] at hw
    rw [hu, hv] at hw
    have hp : t * (1 - t ^ 3) / (1 + 2 * t) ^ 2 ≠ 0 := by
      have : t ^ 3 < 1 := pow_lt_one₀ ht0.le ht1 (by norm_num)
      have : 0 < 1 - t ^ 3 := by linarith
      positivity
    have : G' t * H t - G t * H' t = 0 := by
      apply mul_left_cancel₀ hp
      rw [mul_zero, ← hw]; ring
    rw [this, zero_div]
  have hcont : ContinuousOn K (Set.Icc 0 s) := fun t ht =>
    (dK t ht.1 (ht.2.trans_lt h1)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ K (interior (Set.Icc 0 s)) := by
    rw [interior_Icc]
    exact fun t ht => (dK t ht.1.le (ht.2.trans h1)).differentiableAt.differentiableWithinAt
  have m1 := monotoneOn_of_deriv_nonneg (convex_Icc 0 s) hcont hdiff (fun t ht => by
    rw [interior_Icc] at ht; exact (dK0 t ht.1 (ht.2.trans h1)).ge)
  have m2 := antitoneOn_of_deriv_nonpos (convex_Icc 0 s) hcont hdiff (fun t ht => by
    rw [interior_Icc] at ht; exact (dK0 t ht.1 (ht.2.trans h1)).le)
  have a1 := m1 (Set.left_mem_Icc.2 h0.le) (Set.right_mem_Icc.2 h0.le) h0.le
  have a2 := m2 (Set.left_mem_Icc.2 h0.le) (Set.right_mem_Icc.2 h0.le) h0.le
  have K0 : K 0 = 1 := by
    have : phi 0 = 0 := by unfold phi; norm_num
    simp [K, G, H, this, F3_zero]
  have Ks : K s = 1 := by rw [← K0]; exact le_antisymm a2 a1
  exact (div_eq_one_iff_eq (Hpos s h0.le h1).ne').1 Ks

def parE : Fin 2 × (ℤ × ℤ) → ℤ × ℤ := fun p => (p.2.1 + p.2.2 + (p.1.val : ℤ), p.2.1 - p.2.2)

theorem parE_bij : Function.Bijective parE := by
  constructor
  · rintro ⟨r, x, y⟩ ⟨r', x', y'⟩ h
    simp only [parE, Prod.mk.injEq] at h
    have h1 := r.isLt; have h2 := r'.isLt
    obtain ⟨h3, h4⟩ := h
    have : r = r' := Fin.ext (by omega)
    subst this
    simp only [Prod.mk.injEq, true_and]; constructor <;> omega
  · rintro ⟨a, b⟩
    refine ⟨(⟨((a + b) % 2).toNat, by omega⟩, ((a + b) / 2, (a + b) / 2 - b)), ?_⟩
    simp only [parE, Prod.mk.injEq]
    constructor <;> omega

def hexE : Fin 2 × (ℤ × ℤ) → ℤ × ℤ := fun p => (p.2.1 + p.2.2 + (p.1.val : ℤ), 2 * p.2.2 + (p.1.val : ℤ))

theorem hexE_bij : Function.Bijective hexE := by
  constructor
  · rintro ⟨r, x, y⟩ ⟨r', x', y'⟩ h
    simp only [hexE, Prod.mk.injEq] at h
    have h1 := r.isLt; have h2 := r'.isLt
    obtain ⟨h3, h4⟩ := h
    have : r = r' := Fin.ext (by omega)
    subst this
    simp only [Prod.mk.injEq, true_and]; constructor <;> omega
  · rintro ⟨a, b⟩
    refine ⟨(⟨(b % 2).toNat, by omega⟩, (a - b / 2 - b % 2, b / 2)), ?_⟩
    simp only [hexE, Prod.mk.injEq]
    constructor <;> omega

theorem j3s {t : ℝ} (ht : 0 < t) : Summable (fun m : ℤ => Real.exp (-Real.pi * t * (m : ℝ) ^ 2)) := by
  refine (summable_gauss1 ht 0).congr fun m => ?_
  congr 1; ring

theorem j2s {t : ℝ} (ht : 0 < t) : Summable (fun m : ℤ => Real.exp (-Real.pi * t * ((m : ℝ) + 1 / 2) ^ 2)) := by
  refine (summable_gauss1 ht (1 / 2)).congr fun m => ?_
  congr 1; ring

theorem j4n {t : ℝ} (ht : 0 < t) : Summable (fun m : ℤ => ‖(-1 : ℝ) ^ m * Real.exp (-Real.pi * t * (m : ℝ) ^ 2)‖) := by
  refine (j3s ht).congr fun m => ?_
  rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem prod_split {f g : ℤ → ℝ} (hf : Summable fun m => ‖f m‖) (hg : Summable fun m => ‖g m‖)
    (e : Fin 2 × (ℤ × ℤ) → ℤ × ℤ) (he : Function.Bijective e) :
    (∑' m, f m) * (∑' m, g m) = (∑' v : ℤ × ℤ, f (e (0, v)).1 * g (e (0, v)).2) + ∑' v : ℤ × ℤ, f (e (1, v)).1 * g (e (1, v)).2 := by
  rw [tsum_mul_tsum_of_summable_norm hf hg, split_sum (summable_mul_of_summable_norm hf hg) e he, Fin.sum_univ_two]

theorem jac3 {t : ℝ} (ht : 0 < t) : jacobiTheta3 t ^ 2 = jacobiTheta3 (2 * t) ^ 2 + jacobiTheta2 (2 * t) ^ 2 := by
  have h2 : 0 < 2 * t := by linarith
  rw [sq, sq, sq]
  unfold jacobiTheta3 jacobiTheta2
  rw [prod_split (j3s ht).norm (j3s ht).norm parE parE_bij, tsum_mul_tsum_of_summable_norm (j3s h2).norm (j3s h2).norm,
    tsum_mul_tsum_of_summable_norm (j2s h2).norm (j2s h2).norm]
  congr 1
  · refine tsum_congr fun v => ?_
    simp only [parE, ← Real.exp_add]; congr 1; push_cast; simp; ring
  · refine tsum_congr fun v => ?_
    simp only [parE, ← Real.exp_add]; congr 1; push_cast; simp; ring

theorem jac4 {t : ℝ} (ht : 0 < t) : jacobiTheta4 t ^ 2 = jacobiTheta3 (2 * t) ^ 2 - jacobiTheta2 (2 * t) ^ 2 := by
  have h2 : 0 < 2 * t := by linarith
  rw [sq, sq, sq, sub_eq_add_neg]
  unfold jacobiTheta3 jacobiTheta2 jacobiTheta4
  rw [prod_split (j4n ht) (j4n ht) parE parE_bij, tsum_mul_tsum_of_summable_norm (j3s h2).norm (j3s h2).norm,
    tsum_mul_tsum_of_summable_norm (j2s h2).norm (j2s h2).norm, ← tsum_neg]
  have hm : (-1 : ℝ) ≠ 0 := by norm_num
  have hev : ∀ k : ℤ, (-1 : ℝ) ^ (2 * k) = 1 := fun k => by rw [zpow_mul]; norm_num
  congr 1
  · refine tsum_congr fun v => ?_
    simp only [parE]
    rw [mul_mul_mul_comm, ← zpow_add₀ hm, ← Real.exp_add, ← Real.exp_add,
      show v.1 + v.2 + (((0 : Fin 2).val : ℕ) : ℤ) + (v.1 - v.2) = 2 * v.1 by simp; ring, hev, one_mul]
    congr 1; push_cast; simp; ring
  · refine tsum_congr fun v => ?_
    simp only [parE]
    rw [mul_mul_mul_comm, ← zpow_add₀ hm, ← Real.exp_add, ← Real.exp_add,
      show v.1 + v.2 + (((1 : Fin 2).val : ℕ) : ℤ) + (v.1 - v.2) = 2 * v.1 + 1 by simp; ring, zpow_add₀ hm, hev, one_mul, zpow_one,
      neg_one_mul]
    congr 2; push_cast; simp; ring

theorem jac2 {t : ℝ} (ht : 0 < t) : jacobiTheta2 t ^ 2 = 2 * jacobiTheta3 (2 * t) * jacobiTheta2 (2 * t) := by
  have h2 : 0 < 2 * t := by linarith
  have e : 2 * jacobiTheta3 (2 * t) * jacobiTheta2 (2 * t) =
      jacobiTheta2 (2 * t) * jacobiTheta3 (2 * t) + jacobiTheta3 (2 * t) * jacobiTheta2 (2 * t) := by ring
  rw [e, sq]
  unfold jacobiTheta3 jacobiTheta2
  rw [prod_split (j2s ht).norm (j2s ht).norm parE parE_bij, tsum_mul_tsum_of_summable_norm (j2s h2).norm (j3s h2).norm,
    tsum_mul_tsum_of_summable_norm (j3s h2).norm (j2s h2).norm]
  congr 1
  · refine tsum_congr fun v => ?_
    simp only [parE, ← Real.exp_add]; congr 1; push_cast; simp; ring
  · -- `(m+n+1)/2 = p + 1`: shift the first summation index
    rw [← ((Equiv.addRight (1 : ℤ)).prodCongr (Equiv.refl ℤ)).tsum_eq
      (fun v : ℤ × ℤ => Real.exp (-Real.pi * (2 * t) * (v.1 : ℝ) ^ 2) * Real.exp (-Real.pi * (2 * t) * ((v.2 : ℝ) + 1 / 2) ^ 2))]
    refine tsum_congr fun v => ?_
    simp only [parE, ← Real.exp_add, Equiv.prodCongr_apply, Prod.map, Equiv.coe_addRight, Equiv.refl_apply]
    congr 1; push_cast; simp; ring

theorem hex_jac {t : ℝ} (ht : 0 < t) : TT (2 * Real.pi * t / 3) 0 0 =
    jacobiTheta3 (2 * (t / 3)) * jacobiTheta3 (2 * t) + jacobiTheta2 (2 * (t / 3)) * jacobiTheta2 (2 * t) := by
  have h1 : 0 < 2 * (t / 3) := by linarith
  have h2 : 0 < 2 * t := by linarith
  have hs : 0 < 2 * Real.pi * t / 3 := by have := Real.pi_pos; positivity
  have h := split_sum (TT_summable hs 0 0) hexE hexE_bij
  rw [Fin.sum_univ_two] at h
  unfold TT
  rw [h]
  unfold jacobiTheta3 jacobiTheta2
  rw [tsum_mul_tsum_of_summable_norm (j3s h1).norm (j3s h2).norm, tsum_mul_tsum_of_summable_norm (j2s h1).norm (j2s h2).norm]
  congr 1
  · refine tsum_congr fun v => ?_
    simp only [hexE, ← Real.exp_add]; congr 1; unfold Nm; push_cast; simp; ring
  · refine tsum_congr fun v => ?_
    simp only [hexE, ← Real.exp_add]; congr 1; unfold Nm; push_cast; simp; ring

theorem hex_triple {t : ℝ} (ht : 0 < t) : TT (2 * Real.pi * t / 3) 0 0 ^ 2 = thetaTriple t / 2 := by
  have h1 : 0 < t / 3 := by linarith
  unfold thetaTriple
  rw [hex_jac ht, jac3 ht, jac3 h1, jac4 ht, jac4 h1, jac2 ht, jac2 h1]
  ring

/-- the scale `2 π / √3` -/
def sg : ℝ := 2 * Real.pi / Real.sqrt 3

theorem sg_pos : 0 < sg := by unfold sg; have := Real.pi_pos; positivity

/-- cubic theta function `a` in inversion-symmetric normalization -/
def aa (t : ℝ) : ℝ := TT (sg * t) 0 0
def cc (t : ℝ) : ℝ := TT (sg * t) (-1 / 3) (-2 / 3)

theorem K3 (r s : Fin (3 - 1)) : periodKernel 3 (3 - 1) (fun _ => 1) r s =
    if r = s then 2 / Real.sqrt 3 else -(1 / Real.sqrt 3) := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h0 : Real.sqrt 3 ≠ 0 := by positivity
  have s1 : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
  have s2 : Real.sin (Real.pi * 2 / 3) = Real.sqrt 3 / 2 := by
    rw [show Real.pi * 2 / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, s1]
  have c1 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have c2 : Real.cos (2 * Real.pi * 2 / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_three]
  have key : periodKernel 3 (3 - 1) (fun _ => 1) r s = 2 / 3 * (Real.sin (Real.pi / 3) * Real.cos (2 * Real.pi / 3 * ((r.val : ℝ) - s.val)) +
      Real.sin (Real.pi * 2 / 3) * Real.cos (2 * Real.pi * 2 / 3 * ((r.val : ℝ) - s.val))) := by
    unfold periodKernel cosineMatrix
    rw [show (∑ k : Fin (3 - 1), Real.sin (Real.pi * ((k.val + 1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) * 1 * Real.cos (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) * ((r.val : ℝ) - (s.val : ℝ)))) = _ from
      Fin.sum_univ_two _]
    norm_num
  rw [key, s1, s2]
  have hr : r.val = 0 ∨ r.val = 1 := by have := r.isLt; omega
  have hs : s.val = 0 ∨ s.val = 1 := by have := s.isLt; omega
  rcases hr with hr | hr <;> rcases hs with hs | hs
  · rw [if_pos (Fin.ext (by omega)), hr, hs]; simp; field_simp; nlinarith
  · rw [if_neg (fun h => by rw [h] at hr; omega), hr, hs]
    rw [show 2 * Real.pi / 3 * (((0 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) = -(2 * Real.pi / 3) by push_cast; ring,
      show 2 * Real.pi * 2 / 3 * (((0 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) = -(2 * Real.pi * 2 / 3) by push_cast; ring,
      Real.cos_neg, Real.cos_neg, c1, c2]
    field_simp; nlinarith
  · rw [if_neg (fun h => by rw [h] at hr; omega), hr, hs]
    rw [show 2 * Real.pi / 3 * (((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) = (2 * Real.pi / 3) by push_cast; ring,
      show 2 * Real.pi * 2 / 3 * (((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) = (2 * Real.pi * 2 / 3) by push_cast; ring,
      c1, c2]
    field_simp; nlinarith
  · rw [if_pos (Fin.ext (by omega)), hr, hs]; simp; field_simp; nlinarith

theorem aa_theta (t : ℝ) : theta0 (t • periodKernel 3 (3 - 1) (fun _ => 1)) = aa t := by
  unfold theta0 aa TT
  rw [← (finTwoArrowEquiv ℤ).tsum_eq (fun v : ℤ × ℤ => Real.exp (-(sg * t) * Nm (v.1 + 0) (v.2 + 0)))]
  refine tsum_congr fun m => ?_
  unfold thetaTerm quadratic
  congr 1
  simp only [Matrix.smul_apply, K3, smul_eq_mul]
  change -Real.pi * ∑ i : Fin 2, ∑ j : Fin 2, (m i : ℝ) * (t * if i = j then 2 / Real.sqrt 3 else -(1 / Real.sqrt 3)) * (m j : ℝ) = _
  simp only [Fin.sum_univ_two, finTwoArrowEquiv, Equiv.coe_fn_mk]
  unfold Nm sg
  have h0 : Real.sqrt 3 ≠ 0 := by positivity
  simp
  field_simp
  ring

theorem aa_inv {t : ℝ} (ht : 0 < t) : aa t⁻¹ = t * aa t := by
  have h := kernel_theta (n := 3) (w := fun _ => 1) (fun _ _ _ => rfl) (fun _ _ _ => one_pos) ht
  simp only [inv_one, Finset.prod_const_one, mul_one] at h
  rw [aa_theta, aa_theta, Real.sqrt_sq ht.le] at h
  rw [h]; field_simp

theorem aa_pos {t : ℝ} (ht : 0 < t) : 0 < aa t :=
  (TT_summable (mul_pos sg_pos ht) 0 0).tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)

theorem cc_pos {t : ℝ} (ht : 0 < t) : 0 < cc t :=
  (TT_summable (mul_pos sg_pos ht) _ _).tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)

theorem aa_split {t : ℝ} (ht : 0 < t) : aa t = aa (3 * t) + 2 * cc (3 * t) := by
  have h := TT_zero_split (mul_pos sg_pos ht)
  have e : AA (sg * t) 0 1 = cc (3 * t) := by
    unfold AA cc; congr 1
    · ring
    · push_cast; ring
    · push_cast; ring
  rw [e] at h
  unfold aa
  rw [h]; congr 2; ring

/-- the second cubic theta function -/
def bb (t : ℝ) : ℝ := aa (3 * t) - cc (3 * t)

theorem bb_eq {t : ℝ} (ht : 0 < t) : bb t = (3 * aa (3 * t) - aa t) / 2 := by
  rw [aa_split ht]; unfold bb; ring

theorem bb_inv {t : ℝ} (ht : 0 < t) : bb t⁻¹ = t * cc t := by
  have h1 := aa_split (t := t / 3) (by linarith)
  rw [show 3 * (t / 3) = t by ring] at h1
  have h2 := aa_inv (t := t / 3) (by linarith)
  rw [show (t / 3)⁻¹ = 3 * t⁻¹ by rw [inv_div]; ring] at h2
  rw [bb_eq (inv_pos.2 ht), h2, aa_inv ht, h1]; ring

theorem bb_pos {t : ℝ} (ht : 0 < t) : 0 < bb t := by
  have h := bb_inv (inv_pos.2 ht)
  rw [inv_inv] at h
  rw [h]; exact mul_pos (inv_pos.2 ht) (cc_pos (inv_pos.2 ht))

theorem cubic_id {t : ℝ} (ht : 0 < t) : aa t ^ 3 = bb t ^ 3 + cc t ^ 3 := by
  have h := borwein (mul_pos sg_pos ht)
  rw [bb_eq ht]
  unfold aa cc
  rw [h, show sg * (3 * t) = 3 * (sg * t) by ring, ← h]

/-- the cross ratio as a function of the modulus -/
def xx (t : ℝ) : ℝ := (cc t / aa t) ^ 3

theorem one_sub_xx {t : ℝ} (ht : 0 < t) : 1 - xx t = (bb t / aa t) ^ 3 := by
  have h := cubic_id ht
  have h1 := (aa_pos ht).ne'
  unfold xx
  rw [div_pow, div_pow]; field_simp; linarith

theorem xx_mem {t : ℝ} (ht : 0 < t) : 0 < xx t ∧ xx t < 1 := by
  have h1 : 0 < xx t := pow_pos (div_pos (cc_pos ht) (aa_pos ht)) 3
  have h2 := one_sub_xx ht
  have h3 : 0 < (bb t / aa t) ^ 3 := pow_pos (div_pos (bb_pos ht) (aa_pos ht)) 3
  exact ⟨h1, by linarith⟩

theorem xx_inv {t : ℝ} (ht : 0 < t) : xx t⁻¹ = 1 - xx t := by
  rw [one_sub_xx ht]
  have h := bb_inv (inv_pos.2 ht)
  rw [inv_inv] at h
  unfold xx
  rw [h, aa_inv ht]
  have h1 := (aa_pos ht).ne'
  congr 1; field_simp

theorem step {t : ℝ} (ht : 0 < t) : aa t / F3 (xx t) = aa (3 * t) / F3 (xx (3 * t)) := by
  have h3 : 0 < 3 * t := by linarith
  have ha := aa_pos h3
  have hc := cc_pos h3
  have hb := bb_pos ht
  unfold bb at hb
  set s := cc (3 * t) / aa (3 * t) with hs
  have s0 : 0 < s := div_pos hc ha
  have s1 : s < 1 := by rw [hs, div_lt_one ha]; linarith
  have e1 : xx t = phi s := by
    have h := one_sub_xx ht
    have : bb t / aa t = (1 - s) / (1 + 2 * s) := by
      rw [aa_split ht, hs]; unfold bb
      have : aa (3 * t) + 2 * cc (3 * t) ≠ 0 := by positivity
      field_simp
    rw [this] at h
    unfold phi; linarith
  have e2 : xx (3 * t) = s ^ 3 := rfl
  have e3 : aa t = (1 + 2 * s) * aa (3 * t) := by rw [aa_split ht, hs]; field_simp
  have hF := F3_ge (x := s ^ 3) (by positivity) (pow_lt_one₀ s0.le s1 (by norm_num))
  rw [e1, e2, cubic_transf s0 s1, e3]
  have : (1 + 2 * s) ≠ 0 := by positivity
  field_simp

theorem aa_lim : Tendsto aa atTop (𝓝 1) := by
  have h := theta_tendsto_one (l := (atTop : Filter ℝ)) 3 (fun t _ => t) (fun _ _ _ => tendsto_id)
  refine h.congr fun t => ?_
  rw [← aa_theta, kernel_smul]; simp

theorem aa_hyp {t : ℝ} (ht : 0 < t) : aa t = F3 (xx t) := by
  have hiter : ∀ k : ℕ, aa t / F3 (xx t) = aa (3 ^ k * t) / F3 (xx (3 ^ k * t)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [ih, step (by positivity)]; congr 2 <;> [skip; congr 1] <;> ring_nf
  have htop : Tendsto (fun k : ℕ => (3 : ℝ) ^ k * t) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const ht
  have l1 := aa_lim.comp htop
  have l2 : Tendsto (fun k : ℕ => xx (3 ^ (k + 1) * t)) atTop (𝓝 0) := by
    have l3 : Tendsto (fun k : ℕ => aa (3 ^ (k + 1) * t)) atTop (𝓝 1) := l1.comp (tendsto_add_atTop_nat 1)
    have l4 : Tendsto (fun k : ℕ => cc (3 ^ (k + 1) * t)) atTop (𝓝 0) := by
      have := (l1.sub l3).div_const 2
      rw [sub_self, zero_div] at this
      refine this.congr fun k => ?_
      have h := aa_split (t := 3 ^ k * t) (by positivity)
      rw [show 3 * (3 ^ k * t) = 3 ^ (k + 1) * t by ring] at h
      simp only [Function.comp]; rw [h]; ring
    have := (l4.div l3 one_ne_zero).pow 3
    simpa [xx] using this
  have l5 : Tendsto (fun k : ℕ => F3 (xx (3 ^ (k + 1) * t))) atTop (𝓝 1) := by
    have hc := (F3_deriv (x := 0) (by simp)).continuousAt.tendsto
    rw [F3_zero] at hc
    exact hc.comp l2
  have l6 := (l1.comp (tendsto_add_atTop_nat 1)).div l5 one_ne_zero
  have l7 : Tendsto (fun _ : ℕ => aa t / F3 (xx t)) atTop (𝓝 (1 / 1)) := l6.congr fun k => (hiter (k + 1)).symm
  have h := tendsto_nhds_unique tendsto_const_nhds l7
  have hx := xx_mem ht
  have hF := F3_ge hx.1.le hx.2
  rw [div_one, div_eq_one_iff_eq (by linarith)] at h
  exact h

theorem ratio_xx {t : ℝ} (ht : 0 < t) : hypergeometricRatio (1 / 3) (xx t) = t := by
  unfold hypergeometricRatio
  rw [F3_eq, F3_eq, ← xx_inv ht, ← aa_hyp ht, ← aa_hyp (inv_pos.2 ht), aa_inv ht]
  have := (aa_pos ht).ne'
  field_simp

theorem F3_strict {x y : ℝ} (h0 : 0 < x) (hxy : x < y) (h1 : y < 1) : F3 x < F3 y := by
  have hx : |x| < 1 := by rw [abs_of_pos h0]; linarith
  have hy : |y| < 1 := by rw [abs_of_pos (h0.trans hxy)]; exact h1
  refine Summable.tsum_lt_tsum (i := 1) (fun j => ?_) ?_ (PS_summable c3_bd hx) (PS_summable c3_bd hy)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0.le hxy.le j) (c3_pos j).le
  · simp only [pow_one]; exact mul_lt_mul_of_pos_left hxy (c3_pos 1)

theorem ratio_anti {x y : ℝ} (h0 : 0 < x) (hxy : x < y) (h1 : y < 1) :
    hypergeometricRatio (1 / 3) y < hypergeometricRatio (1 / 3) x := by
  unfold hypergeometricRatio
  rw [F3_eq, F3_eq, F3_eq, F3_eq]
  have a1 := F3_strict h0 hxy h1
  have a2 := F3_strict (x := 1 - y) (y := 1 - x) (by linarith) (by linarith) (by linarith)
  have p1 := F3_ge h0.le (by linarith)
  have p2 := F3_ge (x := 1 - y) (by linarith) (by linarith)
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem aa_ratio {x : ℝ} (hx : 0 < x ∧ x < 1) : aa (hypergeometricRatio (1 / 3) x) = hypergeometricF (1 / 3) x := by
  have ht : 0 < hypergeometricRatio (1 / 3) x := hratio_pos (by norm_num) hx
  have h1 := ratio_xx ht
  have hm := xx_mem ht
  have : xx (hypergeometricRatio (1 / 3) x) = x := by
    rcases lt_trichotomy (xx (hypergeometricRatio (1 / 3) x)) x with h | h | h
    · have := ratio_anti hm.1 h hx.2; linarith
    · exact h
    · have := ratio_anti hx.1 h hm.2; linarith
  rw [aa_hyp ht, this, F3_eq]

theorem gamma3 (x : ℝ) : gammaMatrix 3 x = hypergeometricRatio (1 / 3) x • periodKernel 3 (3 - 1) (fun _ => 1) := by
  rw [kernel_smul]
  ext r s
  unfold gammaMatrix periodKernel
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2
  rw [mul_one]
  have hk : k.val = 0 ∨ k.val = 1 := by have := k.isLt; omega
  rcases hk with hk | hk
  · rw [hk]; norm_num
  · rw [hk, ← hratio_symm]; norm_num

theorem solution (eta x : ℝ) (heta : 0 < eta)
    (hx : 0 < x ∧ x < 1) :
    let t := Real.sqrt 3 * hypergeometricRatio (1 / 3) x
    theta0 (eta • gammaMatrix 3 x) ^ 2 = thetaTriple (eta * t) / 2 ∧
    replicaFactor 3 eta x ^ 2 =
      thetaTriple (eta * t) * thetaTriple (t / eta) /
        (4 * hypergeometricF (1 / 3) x ^ 4) := by
  intro t
  have hb : 0 < hypergeometricRatio (1 / 3) x := hratio_pos (by norm_num) hx
  have hF : 0 < hypergeometricF (1 / 3) x := hF_pos (by norm_num) hx
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h30 : 0 < Real.sqrt 3 := by positivity
  have key : ∀ e : ℝ, 0 < e → theta0 (e • gammaMatrix 3 x) ^ 2 = thetaTriple (e * t) / 2 := by
    intro e he
    have ht : 0 < e * t := by positivity
    rw [← hex_triple ht, gamma3, smul_smul, aa_theta]
    unfold aa
    congr 2
    simp only [sg, t]
    field_simp
    nlinarith
  have h1 : theta0 (gammaMatrix 3 x) = hypergeometricF (1 / 3) x := by
    rw [gamma3, aa_theta, aa_ratio hx]
  refine ⟨key eta heta, ?_⟩
  unfold replicaFactor
  rw [div_pow, mul_pow, key eta heta, key eta⁻¹ (inv_pos.2 heta), h1, inv_mul_eq_div]
  field_simp
  ring
