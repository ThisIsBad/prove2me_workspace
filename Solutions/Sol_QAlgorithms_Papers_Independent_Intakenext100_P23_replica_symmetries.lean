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

theorem solution (n : ℕ) (hn : 1 ≤ n) (eta x : ℝ)
    (heta : 0 < eta) (hx : 0 < x ∧ x < 1) :
    replicaFactor n eta x = replicaFactor n eta⁻¹ x ∧
    replicaFactor n eta x = replicaFactor n eta (1 - x) ∧
    replicaFactor n 1 x = 1 ∧
    (n = 1 → replicaFactor n eta x = 1) ∧
    selfDualContinuation (n : ℝ) = replicaFactor n 1 x ∧
    (∀ t : ℝ, 0 < t → selfDualContinuation t = 1) ∧
    HasDerivAt selfDualContinuation 0 1 ∧
    Tendsto (fun z => replicaFactor n eta z) (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
  have hpos := (gamma_PD n hx).theta_pos
  have h1 : replicaFactor n 1 x = 1 := by
    unfold replicaFactor
    rw [inv_one, one_smul]; field_simp
  refine ⟨?_, ?_, h1, ?_, ?_, fun _ _ => rfl, ?_, ?_⟩
  · unfold replicaFactor; rw [inv_inv, mul_comm (theta0 (eta • _))]
  · unfold replicaFactor
    rw [gamma_refl, dual_theta n eta x heta hx, dual_theta n eta⁻¹ x (inv_pos.2 heta) hx]
    have h2 := dual_theta n 1 x one_pos hx
    rw [Real.one_rpow, inv_one, one_smul, one_smul, one_mul] at h2
    rw [h2, inv_inv]
    have hb := Real.sqrt_pos.2 (betaProduct_pos n hx)
    have he : eta⁻¹ ^ (-((n - 1 : ℕ) : ℝ) / 2) * eta ^ (-((n - 1 : ℕ) : ℝ) / 2) = 1 := by
      rw [← Real.mul_rpow (inv_pos.2 heta).le heta.le, inv_mul_cancel₀ heta.ne', Real.one_rpow]
    generalize eta⁻¹ ^ (-((n - 1 : ℕ) : ℝ) / 2) = e1 at *
    generalize eta ^ (-((n - 1 : ℕ) : ℝ) / 2) = e2 at *
    generalize Real.sqrt (betaProduct n x) = b at *
    generalize theta0 (gammaMatrix n x) = T at *
    generalize theta0 (eta • gammaMatrix n x) = T1 at *
    generalize theta0 (eta⁻¹ • gammaMatrix n x) = T2 at *
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (- T1 * T2 * T ^ 2 * b ^ 2) * he
  · intro h; subst h
    unfold replicaFactor
    have : ∀ G : Matrix (Fin (1 - 1)) (Fin (1 - 1)) ℝ, theta0 G = 1 := by
      intro G
      unfold theta0 thetaTerm quadratic
      simp
    simp [this]
  · rw [h1]; rfl
  · exact hasDerivAt_const _ _
  · have key : ∀ t : ℝ, 0 < t → Tendsto (fun z => theta0 (t • gammaMatrix n z)) (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
      intro t ht
      simp_rw [gamma_eq, kernel_smul]
      exact theta_tendsto_one n (fun z k => t * wt n z k) fun k h1 h2 =>
        (hratio_tendsto (frac_mem h1 h2)).const_mul_atTop ht
    have h3 := ((key eta heta).mul (key eta⁻¹ (inv_pos.2 heta))).div ((key 1 one_pos).pow 2) (by norm_num)
    simp only [one_smul, one_mul, one_pow, div_one] at h3
    exact h3
