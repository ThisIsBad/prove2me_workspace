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

/-- extension by zero -/
def ext0 {N : ℕ} (m : Fin N → ℤ) (i : ℕ) : ℤ := if h : i < N then m ⟨i, h⟩ else 0

theorem ext0_val {N : ℕ} (m : Fin N → ℤ) (i : Fin N) : ext0 m i.val = m i := by simp [ext0]

theorem ext0_sum {N : ℕ} (m : Fin N → ℤ) (j : ℕ) : (∑ r : Fin N, if r.val = j then m r else 0) = ext0 m j := by
  unfold ext0
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨j, h⟩ : Fin N)]
    · simp
    · intro b _ hb; rw [if_neg]; intro h'; exact hb (Fin.ext h')
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · refine Finset.sum_eq_zero fun r _ => if_neg ?_
    have := r.isLt; omega

/-- shifted extension -/
def LL {N : ℕ} (m : Fin N → ℤ) (i : ℕ) : ℤ := if i = 0 then 0 else ext0 m (i - 1)

theorem energy_range {N : ℕ} (hN : 1 ≤ N) (m : Fin (N + 1 - 1) → ℤ) :
    windingEnergy (N + 1) m = ∑ j ∈ Finset.range N, (ext0 m j ^ 2 - ext0 m j * ext0 m (j + 1)) := by
  unfold windingEnergy
  simp_rw [ext0_sum]
  rw [Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact congrArg (· ^ 2) (ext0_val m j).symm
  · obtain ⟨d, rfl⟩ : ∃ d, N = d + 1 := ⟨N - 1, by omega⟩
    rw [Finset.sum_range_succ]
    have : ext0 m (d + 1) = 0 := by unfold ext0; rw [dif_neg (by omega)]
    rw [this, mul_zero, add_zero, Finset.sum_range]
    rfl

theorem energy_sq {n : ℕ} (hn : 2 ≤ n) (m : Fin (n - 1) → ℤ) :
    2 * windingEnergy n m = ∑ i ∈ Finset.range n, (LL m (i + 1) - LL m i) ^ 2 := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  rw [energy_range (by omega), Finset.sum_range_succ']
  have h1 : ∀ i, LL m (i + 1) = ext0 m i := fun i => by simp [LL]
  have h2 : LL m 0 = 0 := by simp [LL]
  simp_rw [h1]
  rw [h2]
  have h3 : ∑ i ∈ Finset.range N, (ext0 m (i + 1) ^ 2 - ext0 m i ^ 2) = 0 - ext0 m 0 ^ 2 := by
    rw [Finset.sum_range_sub (fun i => ext0 m i ^ 2)]
    have : ext0 m N = 0 := by unfold ext0; rw [dif_neg (by omega)]
    rw [this]; ring
  have h4 : ∑ i ∈ Finset.range N, (ext0 m (i + 1) - ext0 m i) ^ 2 =
      2 * ∑ j ∈ Finset.range N, (ext0 m j ^ 2 - ext0 m j * ext0 m (j + 1)) +
      ∑ i ∈ Finset.range N, (ext0 m (i + 1) ^ 2 - ext0 m i ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; ring
  rw [h4, h3]; ring

theorem LL_sum {N : ℕ} (m : Fin N → ℤ) (i : ℕ) : LL m i = ∑ j ∈ Finset.range i, (LL m (j + 1) - LL m j) := by
  rw [Finset.sum_range_sub]; simp [LL]

theorem LL_last {n : ℕ} (hn : 2 ≤ n) (m : Fin (n - 1) → ℤ) : LL m n = 0 := by
  unfold LL ext0; rw [if_neg (by omega), dif_neg (by omega)]

theorem two_jumps {n : ℕ} (hn : 2 ≤ n) (m : Fin (n - 1) → ℤ) (hm : m ≠ 0) :
    ∃ a b, a < b ∧ b < n ∧ LL m (a + 1) - LL m a ≠ 0 ∧ LL m (b + 1) - LL m b ≠ 0 := by
  have h1 : ∃ a ∈ Finset.range n, LL m (a + 1) - LL m a ≠ 0 := by
    by_contra h
    push Not at h
    apply hm
    funext r
    have h2 : LL m (r.val + 1) = 0 := by
      rw [LL_sum]
      refine Finset.sum_eq_zero fun j hj => h j ?_
      have := r.isLt; have := Finset.mem_range.1 hj; exact Finset.mem_range.2 (by omega)
    have : LL m (r.val + 1) = m r := by simp [LL, ext0]
    rw [← this, h2]; rfl
  obtain ⟨a, ha, hda⟩ := h1
  have h2 : ∃ b ∈ Finset.range n, b ≠ a ∧ LL m (b + 1) - LL m b ≠ 0 := by
    by_contra h
    push Not at h
    have h3 := LL_sum m n
    rw [LL_last hn, Finset.sum_eq_single a (fun b hb hba => h b hb hba) (fun h' => absurd ha h')] at h3
    exact hda h3.symm
  obtain ⟨b, hb, hba, hdb⟩ := h2
  rw [Finset.mem_range] at ha hb
  rcases lt_or_gt_of_ne hba with h | h
  · exact ⟨b, a, h, ha, hdb, hda⟩
  · exact ⟨a, b, h, hb, hda, hdb⟩

theorem sq_ge_one {z : ℤ} (hz : z ≠ 0) : 1 ≤ z ^ 2 := by
  have := sq_nonneg z; have : z ^ 2 ≠ 0 := pow_ne_zero 2 hz; omega

theorem pair_le {n : ℕ} (d : ℕ → ℤ) {a b : ℕ} (hab : a < b) (hb : b < n) :
    ∑ i ∈ Finset.range n, d i ^ 2 = d a ^ 2 + d b ^ 2 + ∑ i ∈ (Finset.range n \ {a, b}), d i ^ 2 := by
  rw [← Finset.sum_pair (f := fun i => d i ^ 2) hab.ne, add_comm, Finset.sum_sdiff]
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rw [Finset.mem_range]; omega

theorem energy_ge {n : ℕ} (hn : 2 ≤ n) (m : Fin (n - 1) → ℤ) (hm : m ≠ 0) : 1 ≤ windingEnergy n m := by
  obtain ⟨a, b, hab, hb, h1, h2⟩ := two_jumps hn m hm
  have h := energy_sq hn m
  rw [pair_le (fun i => LL m (i + 1) - LL m i) hab hb] at h
  have h3 : 0 ≤ ∑ i ∈ (Finset.range n \ {a, b}), (LL m (i + 1) - LL m i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have := sq_ge_one h1; have := sq_ge_one h2
  omega

theorem LL_block {n : ℕ} (ell a : ℕ) (s : Bool) (h1 : a + ell < n) (i : ℕ) :
    LL (windingBlock n ell a s) i = if a < i ∧ i ≤ a + ell then (if s then 1 else -1) else 0 := by
  unfold LL ext0 windingBlock
  by_cases h0 : i = 0
  · rw [if_pos h0, if_neg (by omega)]
  · rw [if_neg h0]
    by_cases h2 : i - 1 < n - 1
    · rw [dif_pos h2]
      simp only
      by_cases h3 : a < i ∧ i ≤ a + ell
      · rw [if_pos h3, if_pos (by omega)]
      · rw [if_neg h3, if_neg (by omega)]
    · rw [dif_neg h2, if_neg (by omega)]

theorem energy_block {n ell a : ℕ} (hn : 2 ≤ n) (h1 : 1 ≤ ell) (h2 : a + ell < n) (s : Bool) :
    windingEnergy n (windingBlock n ell a s) = 1 := by
  have h := energy_sq hn (windingBlock n ell a s)
  rw [pair_le (fun i => LL (windingBlock n ell a s) (i + 1) - LL (windingBlock n ell a s) i)
    (show a < a + ell by omega) h2] at h
  rw [Finset.sum_eq_zero] at h
  · simp only [LL_block ell a s h2] at h
    have b1 : a < a + 1 ∧ a + 1 ≤ a + ell := by omega
    have b2 : ¬ (a < a ∧ a ≤ a + ell) := by omega
    have b3 : ¬ (a < a + ell + 1 ∧ a + ell + 1 ≤ a + ell) := by omega
    have b4 : a < a + ell ∧ a + ell ≤ a + ell := by omega
    rw [if_pos b1, if_neg b2, if_neg b3, if_pos b4] at h
    cases s
    · norm_num at h; omega
    · norm_num at h; omega
  · intro i hi
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp only [LL_block ell a s h2]
    by_cases h3 : a < i ∧ i ≤ a + ell
    · rw [if_pos h3, if_pos (by omega)]; simp
    · rw [if_neg h3, if_neg (by omega)]; simp

theorem energy_one {n : ℕ} (hn : 2 ≤ n) (m : Fin (n - 1) → ℤ) (h : windingEnergy n m = 1) :
    ∃ ell : ℕ, 1 ≤ ell ∧ ell < n ∧ ∃ a : Fin (n - ell), ∃ s : Bool, m = windingBlock n ell a.val s := by
  have hm : m ≠ 0 := by
    rintro rfl
    simp [windingEnergy] at h
  obtain ⟨a, b, hab, hb, h1, h2⟩ := two_jumps hn m hm
  have h0 := energy_sq hn m
  rw [pair_le (fun i => LL m (i + 1) - LL m i) hab hb, h] at h0
  have h3 : 0 ≤ ∑ i ∈ (Finset.range n \ {a, b}), (LL m (i + 1) - LL m i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h4 := sq_ge_one h1; have h5 := sq_ge_one h2
  have h6 : ∑ i ∈ (Finset.range n \ {a, b}), (LL m (i + 1) - LL m i) ^ 2 = 0 := by omega
  have ha1 : (LL m (a + 1) - LL m a) ^ 2 = 1 := by omega
  have h7 : ∀ i, i < n → i ≠ a → i ≠ b → LL m (i + 1) - LL m i = 0 := by
    intro i hi hia hib
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 h6 i (by
      simp [Finset.mem_sdiff, hi, hia, hib])
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  set da := LL m (a + 1) - LL m a with hda
  set db := LL m (b + 1) - LL m b with hdb
  have h8 : ∀ i, i ≤ n → LL m i = (if a < i then da else 0) + (if b < i then db else 0) := by
    intro i
    induction i with
    | zero => intro _; simp [LL]
    | succ i ih =>
      intro hi
      have h9 := ih (by omega)
      by_cases hia : i = a
      · subst hia
        rw [if_neg (lt_irrefl _), if_neg (by omega)] at h9
        rw [if_pos (by omega), if_neg (by omega)]; omega
      · by_cases hib : i = b
        · subst hib
          rw [if_pos hab, if_neg (lt_irrefl _)] at h9
          rw [if_pos (by omega), if_pos (by omega)]; omega
        · have := h7 i (by omega) hia hib
          have e : LL m (i + 1) = LL m i := by omega
          rw [e, h9]
          congr 1
          · by_cases h' : a < i
            · rw [if_pos h', if_pos (by omega)]
            · rw [if_neg h', if_neg (by omega)]
          · by_cases h' : b < i
            · rw [if_pos h', if_pos (by omega)]
            · rw [if_neg h', if_neg (by omega)]
  have h10 := h8 n le_rfl
  rw [LL_last hn, if_pos (by omega), if_pos hb] at h10
  refine ⟨b - a, by omega, by omega, ⟨a, by omega⟩, decide (da = 1), ?_⟩
  funext r
  have hr := r.isLt
  have e1 : LL m (r.val + 1) = m r := by simp [LL, ext0]
  rw [← e1, h8 _ (by omega)]
  have hda1 : da = 1 ∨ da = -1 := by
    have h' : (da - 1) * (da + 1) = 0 := by linear_combination ha1
    rcases mul_eq_zero.1 h' with h | h
    · left; omega
    · right; omega
  unfold windingBlock
  simp only
  by_cases c1 : a < r.val + 1
  · by_cases c2 : b < r.val + 1
    · rw [if_pos c1, if_pos c2, if_neg (by omega)]; omega
    · rw [if_pos c1, if_neg c2, if_pos (by omega)]
      rcases hda1 with h | h <;> simp [h]
  · rw [if_neg c1, if_neg (by omega), if_neg (by omega)]; rfl

theorem block_inj {n ell : ℕ} (h1 : 1 ≤ ell) :
    Function.Injective (fun p : Fin (n - ell) × Bool => windingBlock n ell p.1.val p.2) := by
  rintro ⟨a, s⟩ ⟨b, t⟩ h
  have ha := a.isLt; have hb := b.isLt
  have key : ∀ i, (if a.val < i ∧ i ≤ a.val + ell then (if s then (1 : ℤ) else -1) else 0) =
      if b.val < i ∧ i ≤ b.val + ell then (if t then 1 else -1) else 0 := by
    intro i
    have ca : a.val + ell < n := by omega
    have cb : b.val + ell < n := by omega
    rw [← LL_block ell a.val s ca, ← LL_block ell b.val t cb]
    simp only at h
    rw [h]
  have nz : ∀ u : Bool, (if u then (1 : ℤ) else -1) ≠ 0 := by intro u; cases u <;> simp
  have pa : a.val < a.val + 1 ∧ a.val + 1 ≤ a.val + ell := by omega
  have pb : b.val < b.val + 1 ∧ b.val + 1 ≤ b.val + ell := by omega
  have k1 := key (a.val + 1)
  have k2 := key (b.val + 1)
  have ns := nz s
  have nt := nz t
  have inj : (if s then (1 : ℤ) else -1) = (if t then (1 : ℤ) else -1) → s = t := by
    cases s <;> cases t <;> simp
  generalize (if s then (1 : ℤ) else -1) = σ at *
  generalize (if t then (1 : ℤ) else -1) = τ at *
  rw [if_pos pa] at k1
  rw [if_pos pb] at k2
  have c1 : b.val < a.val + 1 := by
    by_contra h'
    rw [if_neg (fun q => h' q.1)] at k1
    exact ns k1
  have c2 : a.val < b.val + 1 := by
    by_contra h'
    rw [if_neg (fun q => h' q.1)] at k2
    exact nt k2.symm
  have e : a = b := Fin.ext (by omega)
  subst e
  rw [if_pos pa] at k1
  rw [inj k1]

theorem sin_sq_ee {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    (4 * (Real.sin (Real.pi * (j : ℝ) / n) : ℂ) ^ 2) = (1 - ee n j) * (1 - ee n (-j)) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  set x : ℂ := Real.pi * (j : ℂ) / n with hx
  have h1 : (Real.sin (Real.pi * (j : ℝ) / n) : ℂ) = Complex.sin x := by
    rw [Complex.ofReal_sin]; congr 1; rw [hx]; push_cast; ring
  have h2 : ee n j = Complex.exp (x * Complex.I) ^ 2 := by
    unfold ee; rw [← Complex.exp_nat_mul]; congr 1; rw [hx]; push_cast; ring
  have h3 : ee n (-j) = Complex.exp (-x * Complex.I) ^ 2 := by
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

theorem block_sum {N ell a : ℕ} (h : a + ell ≤ N) (x : ℂ) :
    ∑ j : Fin N, (if a ≤ j.val ∧ j.val < a + ell then x ^ j.val else 0) = x ^ a * ∑ i ∈ Finset.range ell, x ^ i := by
  rw [← Finset.sum_range (fun j => if a ≤ j ∧ j < a + ell then x ^ j else 0), ← Finset.sum_filter]
  have : (Finset.range N).filter (fun j => a ≤ j ∧ j < a + ell) = Finset.Ico a (a + ell) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [this, Finset.sum_Ico_eq_sum_range, Finset.mul_sum, add_tsub_cancel_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_add]

theorem block_quad {n ell : ℕ} (h1 : 1 ≤ ell) (h2 : ell < n) (a : Fin (n - ell)) (s : Bool) (k : Fin (n - 1)) :
    quadratic (cosineMatrix n (k.val + 1) (n - 1)) (fun j => (windingBlock n ell a.val s j : ℝ)) =
      (Real.sin (Real.pi * ((k.val + 1 : ℕ) : ℝ) * (ell : ℝ) / (n : ℝ)) /
        Real.sin (Real.pi * ((k.val + 1 : ℕ) : ℝ) / (n : ℝ))) ^ 2 := by
  have ha := a.isLt
  have hn : 1 ≤ n := by omega
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hs := sk_pos n k
  set K : ℤ := ((k.val + 1 : ℕ) : ℤ) with hK
  set c : ℂ := if s then 1 else -1 with hc
  have hcc : c * c = 1 := by cases s <;> simp [hc]
  let v : Fin (n - 1) → ℝ := fun j => (windingBlock n ell a.val s j : ℝ)
  -- Fourier transforms
  have hP : ∀ J : ℤ, ∑ j : Fin (n - 1), (v j : ℂ) * ee n (J * (j.val : ℤ)) = c * (ee n J ^ a.val * ∑ i ∈ Finset.range ell, ee n J ^ i) := by
    intro J
    rw [← block_sum (N := n - 1) (by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ee_mul_nat]
    simp only [v, windingBlock]
    split_ifs with h3 h4 <;> simp [hc, *]
  have hq : ((quadratic (cosineMatrix n (k.val + 1) (n - 1)) v : ℝ) : ℂ) =
      (∑ j : Fin (n - 1), (v j : ℂ) * ee n (K * (j.val : ℤ))) * (∑ j : Fin (n - 1), (v j : ℂ) * ee n ((-K) * (j.val : ℤ))) := by
    have hre : ∀ J : ℤ, ∀ j : Fin (n - 1), ee n (J * (j.val : ℤ)) = Complex.exp (((2 * Real.pi * (J : ℝ) / n * (j.val : ℝ) : ℝ) : ℂ) * Complex.I) := by
      intro J j; unfold ee; congr 1; push_cast; ring
    have e1 : ∑ j : Fin (n - 1), (v j : ℂ) * ee n (K * (j.val : ℤ)) =
        ((∑ j : Fin (n - 1), v j * Real.cos (2 * Real.pi * (K : ℝ) / n * (j.val : ℝ)) : ℝ) : ℂ) +
        ((∑ j : Fin (n - 1), v j * Real.sin (2 * Real.pi * (K : ℝ) / n * (j.val : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hre, Complex.exp_mul_I]; push_cast; ring
    have e2 : ∑ j : Fin (n - 1), (v j : ℂ) * ee n ((-K) * (j.val : ℤ)) =
        ((∑ j : Fin (n - 1), v j * Real.cos (2 * Real.pi * (K : ℝ) / n * (j.val : ℝ)) : ℝ) : ℂ) -
        ((∑ j : Fin (n - 1), v j * Real.sin (2 * Real.pi * (K : ℝ) / n * (j.val : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hre, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        show 2 * Real.pi * ((-K : ℤ) : ℝ) / n * (j.val : ℝ) = -(2 * Real.pi * (K : ℝ) / n * (j.val : ℝ)) by push_cast; ring,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    have e3 : quadratic (cosineMatrix n (k.val + 1) (n - 1)) v =
        (∑ j : Fin (n - 1), v j * Real.cos (2 * Real.pi * (K : ℝ) / n * (j.val : ℝ))) ^ 2 +
        (∑ j : Fin (n - 1), v j * Real.sin (2 * Real.pi * (K : ℝ) / n * (j.val : ℝ))) ^ 2 := by
      rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      unfold quadratic
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      unfold cosineMatrix
      rw [mul_sub, Real.cos_sub, hK]; push_cast; ring
    rw [e1, e2, e3]
    push_cast
    ring_nf
    rw [Complex.I_sq]; ring
  have hg : ∀ J : ℤ, (1 - ee n J) * ∑ i ∈ Finset.range ell, ee n J ^ i = 1 - ee n (J * ell) := by
    intro J; rw [mul_neg_geom_sum, ee_mul_nat]
  have hprod : ee n K ^ a.val * ee n (-K) ^ a.val = 1 := by
    rw [← mul_pow, ← ee_add, add_neg_cancel, ee_zero, one_pow]
  have hs1 := sin_sq_ee hn K
  have hs2 := sin_sq_ee hn (K * ell)
  have hfin : ((quadratic (cosineMatrix n (k.val + 1) (n - 1)) v * Real.sin (Real.pi * (K : ℝ) / n) ^ 2 : ℝ) : ℂ) =
      ((Real.sin (Real.pi * ((K * ell : ℤ) : ℝ) / n) ^ 2 : ℝ) : ℂ) := by
    have g1 := hg K
    have g2 := hg (-K)
    rw [show -K * (ell : ℤ) = -(K * ell) by ring] at g2
    rw [Complex.ofReal_mul, hq, hP, hP]
    push_cast at hs1 hs2 ⊢
    generalize ∑ i ∈ Finset.range ell, ee n K ^ i = G1 at *
    generalize ∑ i ∈ Finset.range ell, ee n (-K) ^ i = G2 at *
    generalize ee n K ^ a.val = A1 at *
    generalize ee n (-K) ^ a.val = A2 at *
    rw [← g1, ← g2] at hs2
    have four : (4 : ℂ) ≠ 0 := by norm_num
    apply mul_left_cancel₀ four
    rw [hs2]
    have : 4 * (c * (A1 * G1) * (c * (A2 * G2)) * Complex.sin (Real.pi * (K : ℂ) / n) ^ 2) =
      (c * c) * (A1 * A2) * (G1 * G2) * (4 * Complex.sin (Real.pi * (K : ℂ) / n) ^ 2) := by ring
    rw [this, hcc, hprod, hs1]; ring
  have hfin' := Complex.ofReal_injective hfin
  have hKr : (K : ℝ) = ((k.val + 1 : ℕ) : ℝ) := by rw [hK]; push_cast; rfl
  have hs' : 0 < Real.sin (Real.pi * ((k.val + 1 : ℕ) : ℝ) / (n : ℝ)) := hs
  rw [div_pow, eq_div_iff (by positivity)]
  rw [hKr] at hfin'
  rw [show Real.pi * ((k.val + 1 : ℕ) : ℝ) * (ell : ℝ) / (n : ℝ) = Real.pi * ((K * ell : ℤ) : ℝ) / n by
    rw [Int.cast_mul, hKr]; push_cast; ring]
  exact hfin'

theorem fourier_energy {n : ℕ} (hn : 2 ≤ n) (m : Fin (n - 1) → ℤ) : windingFourier n m = (windingEnergy n m : ℝ) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  let w : ℕ → ℝ := fun k => Real.sin (Real.pi * (k : ℝ) / n)
  have hw : SymW n w := by
    intro k h1 h2
    simp only [w]
    have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [Nat.cast_sub h2.le, ← Real.sin_pi_sub]; congr 1; field_simp; ring
  have h1 : windingFourier n m = quadratic (periodKernel n (n - 1) w) (fun r => (m r : ℝ)) := by
    unfold windingFourier quadratic periodKernel
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    symm
    rw [Finset.sum_congr rfl fun r _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [w]; ring
  have h2 : ∀ r s, periodKernel n (n - 1) w r s =
      (if r = s then 1 else 0) - (1 / 2) * (if s.val = r.val + 1 then 1 else 0) - (1 / 2) * (if r.val = s.val + 1 then 1 else 0) := by
    intro r s
    have hr := r.isLt; have hs := s.isLt
    have hc := congrFun (congrFun (kernel_complex hw) r) s
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.mul_apply] at hc
    simp_rw [Matrix.mul_diagonal] at hc
    set R : ℤ := ((r.val + 1 : ℕ) : ℤ) with hR
    set S : ℤ := ((s.val + 1 : ℕ) : ℤ) with hS
    have h3 : ∀ k : Fin (n - 1), Umat n r k * ((2 * sk n k * w (k.val + 1) : ℝ) : ℂ) * Vmat n k s =
        (1 / 2) * (2 * ee n ((R - S) * ((k.val + 1 : ℕ) : ℤ)) - ee n ((R - S + 1) * ((k.val + 1 : ℕ) : ℤ))
          - ee n ((R - S - 1) * ((k.val + 1 : ℕ) : ℤ))) := by
      intro k
      have e1 : ((2 * sk n k * w (k.val + 1) : ℝ) : ℂ) = (1 / 2) * (4 * (sk n k : ℂ) ^ 2) := by
        have : w (k.val + 1) = sk n k := rfl
        rw [this]; push_cast; ring
      rw [e1, sk_sq]
      unfold Umat Vmat
      rw [show (R - S) * ((k.val + 1 : ℕ) : ℤ) = R * ((k.val + 1 : ℕ) : ℤ) + -(S * ((k.val + 1 : ℕ) : ℤ)) by ring,
        show (R - S + 1) * ((k.val + 1 : ℕ) : ℤ) = R * ((k.val + 1 : ℕ) : ℤ) + -(S * ((k.val + 1 : ℕ) : ℤ)) + ((k.val + 1 : ℕ) : ℤ) by ring,
        show (R - S - 1) * ((k.val + 1 : ℕ) : ℤ) = R * ((k.val + 1 : ℕ) : ℤ) + -(S * ((k.val + 1 : ℕ) : ℤ)) + -((k.val + 1 : ℕ) : ℤ) by ring]
      simp only [ee_add]
      have h4 : ee n ((k.val + 1 : ℕ) : ℤ) * ee n (-((k.val + 1 : ℕ) : ℤ)) = 1 := by
        rw [← ee_add, add_neg_cancel, ee_zero]
      linear_combination (1 / 2) * ee n (R * ((k.val + 1 : ℕ) : ℤ)) * ee n (-(S * ((k.val + 1 : ℕ) : ℤ))) * h4
    simp_rw [h3] at hc
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ee_sum (by omega),
      ee_sum (by omega), ee_sum (by omega)] at hc
    have d1 : ((n : ℤ) ∣ R - S) ↔ r = s := idx_dvd r s
    have aux : ∀ z : ℤ, -(n : ℤ) < z → z < n → ((n : ℤ) ∣ z ↔ z = 0) := by
      intro z h1 h2
      exact ⟨fun h => Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 ⟨h1, h2⟩), fun h => by rw [h]; exact dvd_zero _⟩
    have d2 : ((n : ℤ) ∣ R - S + 1) ↔ s.val = r.val + 1 := by
      rw [aux _ (by omega) (by omega)]; omega
    have d3 : ((n : ℤ) ∣ R - S - 1) ↔ r.val = s.val + 1 := by
      rw [aux _ (by omega) (by omega)]; omega
    simp only [d1, d2, d3] at hc
    apply Complex.ofReal_injective
    rw [hc]
    push_cast
    simp only [smul_eq_mul]
    split_ifs <;> push_cast <;> field_simp <;> ring
  rw [h1]
  have h3 : ∑ j : Fin (n - 2), (∑ r : Fin (n - 1), if r.val = j.val then m r else 0) *
    (∑ s : Fin (n - 1), if s.val = j.val + 1 then m s else 0) =
      ∑ r : Fin (n - 1), ∑ s : Fin (n - 1), m r * m s * (if s.val = r.val + 1 then 1 else 0) := by
    simp_rw [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hr := r.isLt; have hs := s.isLt
    by_cases h : s.val = r.val + 1
    · rw [if_pos h, Finset.sum_eq_single (⟨r.val, by omega⟩ : Fin (n - 2))]
      · simp [h]
      · intro j _ hj
        rw [if_neg (fun h' => hj (Fin.ext h'.symm)), zero_mul]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [if_neg h, mul_zero]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases h' : r.val = j.val
      · rw [if_neg (show ¬ s.val = j.val + 1 by omega), mul_zero]
      · rw [if_neg h', zero_mul]
  unfold windingEnergy
  rw [h3]
  push_cast
  unfold quadratic
  simp_rw [h2]
  have h4 : ∀ r s : Fin (n - 1), (m r : ℝ) * ((if r = s then 1 else 0) - (1 / 2) * (if s.val = r.val + 1 then 1 else 0) - (1 / 2) * (if r.val = s.val + 1 then 1 else 0)) * m s =
      (if r = s then (m r : ℝ) * m s else 0) - (1 / 2) * ((m r : ℝ) * m s * (if s.val = r.val + 1 then 1 else 0)) - (1 / 2) * ((m s : ℝ) * m r * (if r.val = s.val + 1 then 1 else 0)) := by
    intro r s; split_ifs <;> ring
  simp_rw [h4, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun r s : Fin (n - 1) => (m s : ℝ) * m r * (if r.val = s.val + 1 then 1 else 0))]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp_rw [sq]
  ring

theorem ee_pow_n' {n : ℕ} (hn : 1 ≤ n) (j : ℤ) : ee n j ^ n = 1 := by
  rw [← ee_mul_nat]; exact (ee_eq_one_iff hn _).2 (dvd_mul_left _ _)

/-- real digamma -/
def psi (y : ℝ) : ℝ := logDeriv Real.Gamma y

theorem lgam_diff {y : ℝ} (hy : 0 < y) : HasDerivAt (fun t => Real.log (Real.Gamma t)) (psi y) y := by
  have hd : DifferentiableAt ℝ Real.Gamma y := Real.differentiableAt_Gamma (fun m => by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith)
  have h := hd.hasDerivAt.log (Real.Gamma_pos_of_pos hy).ne'
  exact h

theorem psi_add_one {y : ℝ} (hy : 0 < y) : psi (y + 1) = psi y + 1 / y := by
  have h1 : HasDerivAt (fun t => Real.log (Real.Gamma (t + 1))) (psi (y + 1)) y :=
    HasDerivAt.comp_add_const y 1 (lgam_diff (by linarith))
  have h2 : HasDerivAt (fun t => Real.log (Real.Gamma t) + Real.log t) (psi y + 1 / y) y := by
    have := (lgam_diff hy).add (Real.hasDerivAt_log hy.ne')
    rwa [one_div]
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  filter_upwards [lt_mem_nhds hy] with t ht
  rw [Real.Gamma_add_one ht.ne', Real.log_mul ht.ne' (Real.Gamma_pos_of_pos ht).ne', add_comm]

theorem psi_add_nat {y : ℝ} (hy : 0 < y) (J : ℕ) :
    psi (y + J) = psi y + ∑ j ∈ Finset.range J, 1 / (y + j) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, ← psi_add_one (by positivity)]
    congr 1; push_cast; ring

theorem lgam_step {y : ℝ} (hy : 0 < y) : Real.log (Real.Gamma (y + 1)) - Real.log (Real.Gamma y) = Real.log y := by
  rw [Real.Gamma_add_one hy.ne', Real.log_mul hy.ne' (Real.Gamma_pos_of_pos hy).ne']; ring

theorem psi_le {y : ℝ} (hy : 0 < y) : psi y ≤ Real.log y := by
  have h := Real.convexOn_log_Gamma.le_slope_of_hasDerivAt (x := y) (y := y + 1) hy (show (0:ℝ) < y + 1 by linarith) (by linarith) (lgam_diff hy)
  rw [slope_def_field] at h
  simp only [Function.comp, add_sub_cancel_left, div_one] at h
  rwa [lgam_step hy] at h

theorem le_psi {y : ℝ} (hy : 0 < y) : Real.log y ≤ psi (y + 1) := by
  have h := Real.convexOn_log_Gamma.slope_le_of_hasDerivAt (x := y) (y := y + 1) hy (show (0:ℝ) < y + 1 by linarith) (by linarith) (lgam_diff (by linarith))
  rw [slope_def_field] at h
  simp only [Function.comp, add_sub_cancel_left, div_one] at h
  rwa [lgam_step hy] at h

theorem psi_asym {y : ℝ} (hy : 0 < y) : Tendsto (fun J : ℕ => psi (y + J) - Real.log J) atTop (𝓝 0) := by
  have hlog : ∀ c : ℝ, Tendsto (fun J : ℕ => Real.log (c + J) - Real.log J) atTop (𝓝 0) := by
    intro c
    have h1 : Tendsto (fun J : ℕ => c / (J : ℝ) + 1) atTop (𝓝 (0 + 1)) :=
      (tendsto_const_div_atTop_nhds_zero_nat c).add_const 1
    rw [zero_add] at h1
    have h2 := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    rw [Real.log_one] at h2
    refine h2.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt |c|
    filter_upwards [eventually_ge_atTop (N + 1)] with J hJ
    have hJ' : (N : ℝ) + 1 ≤ J := by exact_mod_cast hJ
    have hJ0 : (0 : ℝ) < J := by have := abs_nonneg c; linarith
    have hc : 0 < c + J := by have := neg_abs_le c; linarith
    simp only [Function.comp]
    rw [← Real.log_div hc.ne' hJ0.ne']; congr 1; field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlog (y - 1)) (hlog y) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with J hJ
    have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    have := le_psi (y := y - 1 + J) (by linarith)
    rw [show y - 1 + (J : ℝ) + 1 = y + J by ring] at this
    linarith
  · refine Eventually.of_forall fun J => ?_
    have := psi_le (y := y + J) (by positivity)
    linarith

/-- the conditionally convergent logarithmic cosine series -/
theorem log_series {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) :
    Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N, z ^ (m + 1) / ((m : ℂ) + 1)) atTop (𝓝 (-Complex.log (1 - z))) := by
  have hb : ∀ N, ‖∑ i ∈ Finset.range N, z ^ (i + 1)‖ ≤ 2 / ‖z - 1‖ := by
    intro N
    have : ∑ i ∈ Finset.range N, z ^ (i + 1) = z * ((z ^ N - 1) / (z - 1)) := by
      rw [← geom_sum_eq hz1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [pow_succ, mul_comm]
    rw [this, norm_mul, hz, one_mul, norm_div]
    gcongr
    calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hz, one_pow, norm_one]; norm_num
  have hanti : Antitone (fun m : ℕ => 1 / ((m : ℝ) + 1)) := by
    intro a b hab
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    show 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1)
    gcongr
  have hc := hanti.cauchySeq_series_mul_of_tendsto_zero_of_bounded tendsto_one_div_add_atTop_nhds_zero_nat hb
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  have hterm : ∀ m : ℕ, (1 / ((m : ℝ) + 1)) • z ^ (m + 1) = z ^ (m + 1) / ((m : ℂ) + 1) := by
    intro m; rw [Complex.real_smul]; push_cast; ring
  simp_rw [hterm] at hL
  have hAbel := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt hL
  -- the Abel means are `-log (1 - r z) / r`
  have h2 : Tendsto (fun r : ℂ => r * ∑' m : ℕ, z ^ (m + 1) / ((m : ℂ) + 1) * r ^ m)
      (map Complex.ofReal (nhdsWithin 1 (Iio 1))) (𝓝 (1 * L)) := by
    refine Tendsto.mul ?_ hAbel
    rw [tendsto_map'_iff]
    exact (Complex.continuous_ofReal.tendsto' 1 1 (by simp)).mono_left nhdsWithin_le_nhds
  rw [tendsto_map'_iff, one_mul] at h2
  have hslit : 1 - z ∈ Complex.slitPlane := by
    left
    rw [Complex.sub_re, Complex.one_re, sub_pos]
    have h1 := Complex.re_le_norm z
    rw [hz] at h1
    refine lt_of_le_of_ne h1 fun h => hz1 ?_
    have h3 := Complex.sq_norm z
    rw [hz, Complex.normSq_apply, h] at h3
    apply Complex.ext
    · simp [h]
    · simp only [Complex.one_im]; nlinarith
  have h3 : Tendsto (fun r : ℝ => -Complex.log (1 - (r : ℂ) * z)) (nhdsWithin 1 (Iio 1)) (𝓝 (-Complex.log (1 - z))) := by
    have hcont : ContinuousAt (fun r : ℝ => -Complex.log (1 - (r : ℂ) * z)) 1 := by
      refine (ContinuousAt.clog (by fun_prop) ?_).neg
      simpa using hslit
    have := hcont.tendsto
    simp only [Complex.ofReal_one, one_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h4 : (fun r : ℝ => -Complex.log (1 - (r : ℂ) * z)) =ᶠ[nhdsWithin 1 (Iio 1)]
      ((fun r : ℂ => r * ∑' m : ℕ, z ^ (m + 1) / ((m : ℂ) + 1) * r ^ m) ∘ Complex.ofReal) := by
    have : ∀ᶠ r : ℝ in nhdsWithin 1 (Iio 1), 0 < r := nhdsWithin_le_nhds (lt_mem_nhds one_pos)
    filter_upwards [this, self_mem_nhdsWithin] with r h0 h1
    have h1' : r < 1 := h1
    have hn : ‖(r : ℂ) * z‖ < 1 := by
      rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_of_nonneg h0.le]; exact h1'
    rw [← (Complex.hasSum_taylorSeries_neg_log' hn).tsum_eq]
    simp only [Function.comp]
    rw [← tsum_mul_left]
    refine tsum_congr fun m => ?_
    rw [mul_pow, pow_succ (r : ℂ)]; ring
  have := tendsto_nhds_unique (h3.congr' h4) h2
  rw [this]
  exact hL

theorem cos_series {n ell : ℕ} (h1 : 1 ≤ ell) (h2 : ell < n) :
    Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N, Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * ell / n) / ((m : ℝ) + 1)) atTop
      (𝓝 (-Real.log (2 * Real.sin (Real.pi * ell / n)))) := by
  have hn : 1 ≤ n := by omega
  have hsin : 0 < Real.sin (Real.pi * ell / n) := sk_pos n ⟨ell - 1, by omega⟩ |> fun h => by
    unfold sk at h; simpa [Nat.sub_add_cancel h1] using h
  have hz1 : ee n ell ≠ 1 := by
    intro h
    have := (ee_eq_one_iff hn _).1 h
    have := Int.le_of_dvd (by omega) this
    omega
  have hre : ∀ j : ℤ, ee n j = Complex.exp (((2 * Real.pi * j / n : ℝ) : ℂ) * Complex.I) := by
    intro j; unfold ee; congr 1; push_cast; ring
  have hz : ‖ee n ell‖ = 1 := by rw [hre, Complex.norm_exp_ofReal_mul_I]
  have h := (Complex.continuous_re.tendsto _).comp (log_series hz hz1)
  rw [Complex.neg_re, Complex.log_re] at h
  have hnorm : ‖1 - ee n ell‖ = 2 * Real.sin (Real.pi * ell / n) := by
    have e := sin_sq_ee hn ell
    have e2 : ee n (-(ell : ℤ)) = (starRingEnd ℂ) (ee n ell) := by
      rw [hre, hre, ← Complex.exp_conj]; congr 1
      rw [map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
    have e3 : ((‖1 - ee n ell‖ ^ 2 : ℝ) : ℂ) = ((2 * Real.sin (Real.pi * ell / n)) ^ 2 : ℝ) := by
      rw [Complex.sq_norm, ← Complex.mul_conj, map_sub, map_one, ← e2, ← e]; push_cast; ring
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (Complex.ofReal_injective e3)
  rw [hnorm] at h
  refine h.congr fun N => ?_
  simp only [Function.comp, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← ee_mul_nat, hre, show ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re,
    Complex.exp_ofReal_mul_I_re]
  congr 2; push_cast; ring

theorem block_split (n J : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ Finset.range (n * J), f m = ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range n, f (n * j + k) := by
  induction J with
  | zero => simp
  | succ J ih => rw [Finset.sum_range_succ, ← ih, mul_add, mul_one, Finset.sum_range_add]

theorem cos_period {n ell : ℕ} (hn : 1 ≤ n) (j k : ℕ) :
    Real.cos (2 * Real.pi * ((n * j + k + 1 : ℕ) : ℝ) * ell / n) = Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * ell / n) := by
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have : 2 * Real.pi * ((n * j + k + 1 : ℕ) : ℝ) * ell / n = 2 * Real.pi * ((k + 1 : ℕ) : ℝ) * ell / n + ((j * ell : ℕ) : ℝ) * (2 * Real.pi) := by
    push_cast; field_simp; ring
  rw [this, Real.cos_add_nat_mul_two_pi]

theorem cos_total {n ell : ℕ} (h1 : 1 ≤ ell) (h2 : ell < n) :
    ∑ k ∈ Finset.range n, Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * ell / n) = 0 := by
  have hn : 1 ≤ n := by omega
  have hd : ¬ (n : ℤ) ∣ (ell : ℤ) := by
    intro h; have := Int.le_of_dvd (by omega) h; omega
  have hz1 : ee n ell ≠ 1 := fun h => hd ((ee_eq_one_iff hn _).1 h)
  have h : ∑ k ∈ Finset.range n, ee n (ell * ((k + 1 : ℕ) : ℤ)) = 0 := by
    simp_rw [ee_mul_nat, pow_succ]
    rw [← Finset.sum_mul, geom_sum_eq hz1, ee_pow_n' hn]; simp
  have h' := congrArg Complex.re h
  rw [Complex.re_sum, Complex.zero_re] at h'
  rw [← h']
  refine Finset.sum_congr rfl fun k _ => ?_
  have : ee n (ell * ((k + 1 : ℕ) : ℤ)) = Complex.exp (((2 * Real.pi * ((k + 1 : ℕ) : ℝ) * ell / n : ℝ) : ℂ) * Complex.I) := by
    unfold ee; congr 1; push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_re]

theorem digamma_cos {n ell : ℕ} (h1 : 1 ≤ ell) (h2 : ell < n) :
    ∑ k ∈ Finset.range n, (1 - Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * ell / n)) *
      (Real.eulerMascheroniConstant + psi (((k + 1 : ℕ) : ℝ) / n)) =
    -(n : ℝ) * Real.log (2 * n * Real.sin (Real.pi * ell / n)) := by
  have hn : 1 ≤ n := by omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hsin : 0 < Real.sin (Real.pi * ell / n) := sk_pos n ⟨ell - 1, by omega⟩ |> fun h => by
    unfold sk at h; simpa [Nat.sub_add_cancel h1] using h
  let c : ℕ → ℝ := fun k => 1 - Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * ell / n)
  have hcsum : ∑ k ∈ Finset.range n, c k = n := by
    simp only [c]; rw [Finset.sum_sub_distrib, cos_total h1 h2]; simp
  have hypos : ∀ k : ℕ, (0 : ℝ) < ((k + 1 : ℕ) : ℝ) / n := fun k => by positivity
  -- exact finite identity
  have key : ∀ J : ℕ, ∑ k ∈ Finset.range n, c k * (Real.eulerMascheroniConstant + psi (((k + 1 : ℕ) : ℝ) / n)) =
      n * Real.eulerMascheroniConstant + ∑ k ∈ Finset.range n, c k * (psi (((k + 1 : ℕ) : ℝ) / n + J) - Real.log J) + n * Real.log J
      - n * ∑ m ∈ Finset.range (n * J), (1 / ((m : ℝ) + 1))
      + n * ∑ m ∈ Finset.range (n * J), Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * ell / n) / ((m : ℝ) + 1) := by
    intro J
    have e1 : n * ∑ m ∈ Finset.range (n * J), (1 / ((m : ℝ) + 1)) - n * ∑ m ∈ Finset.range (n * J), Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * ell / n) / ((m : ℝ) + 1)
        = ∑ k ∈ Finset.range n, c k * ∑ j ∈ Finset.range J, 1 / (((k + 1 : ℕ) : ℝ) / n + j) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, block_split, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [cos_period hn]
      simp only [c]
      have : (0 : ℝ) < (k : ℝ) + 1 + n * j := by positivity
      push_cast
      field_simp
      ring
    have e2 : ∀ k ∈ Finset.range n, c k * (psi (((k + 1 : ℕ) : ℝ) / n + J) - Real.log J) =
        c k * (Real.eulerMascheroniConstant + psi (((k + 1 : ℕ) : ℝ) / n)) + c k * ∑ j ∈ Finset.range J, 1 / (((k + 1 : ℕ) : ℝ) / n + j)
          - c k * (Real.eulerMascheroniConstant + Real.log J) := by
      intro k _
      rw [psi_add_nat (hypos k)]; ring
    rw [Finset.sum_congr rfl e2, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← e1, ← Finset.sum_mul, hcsum]
    ring
  have hnJ : Tendsto (fun J : ℕ => n * J) atTop atTop := tendsto_id.const_mul_atTop' (by omega)
  have l1 : Tendsto (fun J : ℕ => ∑ k ∈ Finset.range n, c k * (psi (((k + 1 : ℕ) : ℝ) / n + J) - Real.log J)) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.range n) (fun k _ => (psi_asym (hypos k)).const_mul (c k))
    simpa using this
  have l2 : Tendsto (fun J : ℕ => ∑ m ∈ Finset.range (n * J), (1 / ((m : ℝ) + 1)) - Real.log ((n * J : ℕ) : ℝ)) atTop
      (𝓝 Real.eulerMascheroniConstant) := by
    refine (Real.tendsto_harmonic_sub_log.comp hnJ).congr fun J => ?_
    simp only [Function.comp, harmonic]
    push_cast
    simp only [one_div]
  have l3 := (cos_series h1 h2).comp hnJ
  have hlim := (((l1.const_add (n * Real.eulerMascheroniConstant)).sub (l2.const_mul (n : ℝ))).add (l3.const_mul (n : ℝ))).sub_const (n * Real.log n)
  have hconst : Tendsto (fun _ : ℕ => ∑ k ∈ Finset.range n, c k * (Real.eulerMascheroniConstant + psi (((k + 1 : ℕ) : ℝ) / n))) atTop
      (𝓝 _) := tendsto_const_nhds
  have hEq := tendsto_nhds_unique hconst (hlim.congr' (by
    filter_upwards [eventually_ge_atTop 1] with J hJ
    have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
    rw [key J]
    simp only [Function.comp]
    rw [Nat.cast_mul, Real.log_mul hnr.ne' hJ0.ne']; ring))
  refine hEq.trans ?_
  rw [show 2 * (n : ℝ) * Real.sin (Real.pi * ell / n) = n * (2 * Real.sin (Real.pi * ell / n)) by ring,
    Real.log_mul hnr.ne' (by positivity)]
  ring

theorem winding_id (n ell : ℕ) (hn : 2 ≤ n)
    (hell : 1 ≤ ell ∧ ell < n) (a : Fin (n - ell)) (s : Bool) :
    2 / (n : ℝ) * (∑ k : Fin (n - 1),
      Real.sin (Real.pi * ((k.val + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2 *
      windingConstant (((k.val + 1 : ℕ) : ℝ) / (n : ℝ)) *
      QAlgorithms.Papers.Independent.Information100.P37.quadratic (cosineMatrix n (k.val + 1) (n - 1))
        (fun j => (windingBlock n ell a.val s j : ℝ))) =
    -Real.log ((2 * (n : ℝ) * Real.sin (Real.pi * (ell : ℝ) / (n : ℝ))) ^ 2) := by
  obtain ⟨h1, h2⟩ := hell
  have hnr : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let g : Fin (n - 1) → ℝ := fun k => (1 - Real.cos (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * ell / n)) *
      (Real.eulerMascheroniConstant + psi (((k.val + 1 : ℕ) : ℝ) / n))
  have hterm : ∀ k : Fin (n - 1), Real.sin (Real.pi * ((k.val + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2 *
      windingConstant (((k.val + 1 : ℕ) : ℝ) / (n : ℝ)) *
      quadratic (cosineMatrix n (k.val + 1) (n - 1)) (fun j => (windingBlock n ell a.val s j : ℝ)) =
      (1 / 2) * (g k + g (Fin.revPerm k)) := by
    intro k
    have hk := k.isLt
    have hs := (sk_pos n k).ne'
    unfold sk at hs
    rw [block_quad h1 h2]
    have hv : (Fin.revPerm k).val + 1 = n - (k.val + 1) := by simp [Fin.val_rev]; omega
    have hc : (((Fin.revPerm k).val + 1 : ℕ) : ℝ) = n - ((k.val + 1 : ℕ) : ℝ) := by
      rw [hv, Nat.cast_sub (by omega)]
    have e1 : Real.cos (2 * Real.pi * (((Fin.revPerm k).val + 1 : ℕ) : ℝ) * ell / n) =
        Real.cos (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * ell / n) := by
      rw [hc, ← Real.cos_neg]
      rw [show -(2 * Real.pi * ((n : ℝ) - ((k.val + 1 : ℕ) : ℝ)) * ell / n) = 2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * ell / n - (ell : ℝ) * (2 * Real.pi) by
        field_simp; ring]
      exact Real.cos_sub_nat_mul_two_pi _ _
    have e2 : (((Fin.revPerm k).val + 1 : ℕ) : ℝ) / n = 1 - ((k.val + 1 : ℕ) : ℝ) / n := by
      rw [hc]; field_simp
    have e3 : 1 - Real.cos (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * ell / n) = 2 * Real.sin (Real.pi * ((k.val + 1 : ℕ) : ℝ) * ell / n) ^ 2 := by
      have := Real.cos_two_mul (Real.pi * ((k.val + 1 : ℕ) : ℝ) * ell / n)
      have h' := Real.sin_sq_add_cos_sq (Real.pi * ((k.val + 1 : ℕ) : ℝ) * ell / n)
      rw [show 2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * ell / n = 2 * (Real.pi * ((k.val + 1 : ℕ) : ℝ) * ell / n) by ring, this]
      linarith
    simp only [g]
    rw [e1, e2, e3]
    unfold windingConstant
    change _ * (2 * Real.eulerMascheroniConstant + psi _ + psi _) * _ = _
    field_simp
    ring
  have hsum : ∑ k : Fin (n - 1), g k = -(n : ℝ) * Real.log (2 * n * Real.sin (Real.pi * ell / n)) := by
    rw [← digamma_cos h1 h2]
    obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ]
    have : Real.cos (2 * Real.pi * ((d + 1 : ℕ) : ℝ) * ell / ((d + 1 : ℕ) : ℝ)) = 1 := by
      rw [show 2 * Real.pi * ((d + 1 : ℕ) : ℝ) * ell / ((d + 1 : ℕ) : ℝ) = (ell : ℝ) * (2 * Real.pi) by field_simp]
      exact Real.cos_nat_mul_two_pi _
    rw [this, sub_self, zero_mul, add_zero, Finset.sum_range]
    rfl
  rw [Finset.sum_congr rfl fun k _ => hterm k, ← Finset.mul_sum, Finset.sum_add_distrib,
    Equiv.sum_comp Fin.revPerm g, hsum, Real.log_pow]
  push_cast
  field_simp
  ring

/-- hypergeometric coefficients -/
def hco (y : ℝ) (j : ℕ) : ℝ :=
  (∏ a ∈ Finset.range j, (y + (a : ℝ)) * (1 - y + (a : ℝ))) / ((Nat.factorial j : ℝ) ^ 2)

def sig (y : ℝ) : ℝ := Real.sin (Real.pi * y) / Real.pi

theorem sig_gamma (y : ℝ) : (Real.Gamma y * Real.Gamma (1 - y))⁻¹ = sig y := by
  rw [Real.Gamma_mul_Gamma_one_sub, inv_div]; rfl

theorem sig_pos {y : ℝ} (hy : 0 < y ∧ y < 1) : 0 < sig y :=
  div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hy.1) (by nlinarith [Real.pi_pos, hy.2])) Real.pi_pos

theorem sig_le {y : ℝ} : sig y ≤ 1 := by
  unfold sig; rw [div_le_one Real.pi_pos]
  exact (Real.sin_le_one _).trans (by linarith [Real.pi_gt_three])

theorem hco_zero (y : ℝ) : hco y 0 = 1 := by simp [hco]

theorem hco_rec (y : ℝ) (j : ℕ) : ((j : ℝ) + 1) ^ 2 * hco y (j + 1) = ((y + j) * (1 - y + j)) * hco y j := by
  unfold hco
  rw [Finset.prod_range_succ, Nat.factorial_succ]
  push_cast
  have : ((Nat.factorial j : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

theorem hco_lim {y : ℝ} (hy : 0 < y ∧ y < 1) :
    Tendsto (fun i : ℕ => ((i : ℝ) + 1) * hco y (i + 1)) atTop (𝓝 (sig y)) := by
  have h1 := ((Real.GammaSeq_tendsto_Gamma y).mul (Real.GammaSeq_tendsto_Gamma (1 - y))).inv₀
    (mul_pos (Real.Gamma_pos_of_pos hy.1) (Real.Gamma_pos_of_pos (by linarith [hy.2]))).ne'
  rw [sig_gamma] at h1
  have h2 : Tendsto (fun i : ℕ => (i : ℝ) / ((i : ℝ) + 1)) atTop (𝓝 1) := tendsto_natCast_div_add_atTop 1
  have h3 := h2.mul h1
  rw [one_mul] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with i hi
  have hi0 : (0 : ℝ) < i := by exact_mod_cast hi
  unfold Real.GammaSeq hco
  rw [Finset.prod_mul_distrib]
  have e : (i : ℝ) ^ y * (i : ℝ) ^ (1 - y) = i := by rw [← Real.rpow_add hi0]; simp
  have hA : ∏ a ∈ Finset.range (i + 1), (y + (a : ℝ)) ≠ 0 :=
    (Finset.prod_pos fun a _ => by have := hy.1; positivity).ne'
  have hB : ∏ a ∈ Finset.range (i + 1), (1 - y + (a : ℝ)) ≠ 0 :=
    (Finset.prod_pos fun a _ => by have : 0 < 1 - y := by linarith [hy.2]
                                   positivity).ne'
  have hf : ((Nat.factorial i : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Nat.factorial_succ]
  push_cast
  generalize ∏ a ∈ Finset.range (i + 1), (y + (a : ℝ)) = A at *
  generalize ∏ a ∈ Finset.range (i + 1), (1 - y + (a : ℝ)) = B at *
  have h4 : (i : ℝ) ^ y ≠ 0 := (Real.rpow_pos_of_pos hi0 _).ne'
  have h5 : (i : ℝ) ^ (1 - y) ≠ 0 := (Real.rpow_pos_of_pos hi0 _).ne'
  have e2 : ((i : ℝ) ^ y * (Nat.factorial i : ℝ) / A * ((i : ℝ) ^ (1 - y) * (Nat.factorial i : ℝ) / B)) =
      i * (Nat.factorial i : ℝ) ^ 2 / (A * B) := by
    have : (i : ℝ) ^ y * (Nat.factorial i : ℝ) / A * ((i : ℝ) ^ (1 - y) * (Nat.factorial i : ℝ) / B) =
        ((i : ℝ) ^ y * (i : ℝ) ^ (1 - y)) * (Nat.factorial i : ℝ) ^ 2 / (A * B) := by field_simp
    rw [this, e]
  rw [e2]
  field_simp

theorem hco_pos {y : ℝ} (hy : 0 < y ∧ y < 1) (j : ℕ) : 0 < hco y j := hcoef_pos hy j

theorem hco_up {y : ℝ} (hy : 0 < y ∧ y < 1) (i : ℕ) : ((i : ℝ) + 1) * hco y (i + 1) ≤ sig y := by
  refine Monotone.ge_of_tendsto (monotone_nat_of_le_succ fun i => ?_) (hco_lim hy) i
  have h := hco_rec y (i + 1)
  have hp := hco_pos hy (i + 1)
  push_cast at h ⊢
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have h1 : ((i : ℝ) + 1 + 1) * ((i + 1) * hco y (i + 1)) ≤ ((i : ℝ) + 1 + 1) * ((i + 1 + 1) * hco y (i + 1 + 1)) := by
    have : ((i : ℝ) + 1 + 1) * ((i + 1 + 1) * hco y (i + 1 + 1)) = ((i : ℝ) + 1 + 1) ^ 2 * hco y (i + 1 + 1) := by ring
    rw [this, h]
    have h2 : ((i : ℝ) + 1 + 1) * (i + 1) ≤ (y + (i + 1)) * (1 - y + (i + 1)) := by nlinarith [mul_pos hy.1 (sub_pos.2 hy.2)]
    nlinarith
  exact le_of_mul_le_mul_left h1 (by positivity)

theorem hco_low {y : ℝ} (hy : 0 < y ∧ y < 1) (i : ℕ) :
    sig y ≤ ((i : ℝ) + 1) * hco y (i + 1) + y * (1 - y) * sig y / ((i : ℝ) + 1) := by
  have hl : Tendsto (fun i : ℕ => ((i : ℝ) + 1) * hco y (i + 1) + y * (1 - y) * sig y / ((i : ℝ) + 1)) atTop (𝓝 (sig y)) := by
    have h2 : Tendsto (fun i : ℕ => y * (1 - y) * sig y / ((i : ℝ) + 1)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (y * (1 - y) * sig y)
      rw [mul_zero] at this
      refine this.congr fun i => ?_
      rw [mul_one_div]
    simpa using (hco_lim hy).add h2
  refine Antitone.le_of_tendsto (antitone_nat_of_succ_le fun i => ?_) hl i
  have h := hco_rec y (i + 1)
  have hu := hco_up hy i
  push_cast at h ⊢
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hp : 0 < y * (1 - y) := mul_pos hy.1 (sub_pos.2 hy.2)
  have e : ((i : ℝ) + 1 + 1) * hco y (i + 1 + 1) = ((y + (i + 1)) * (1 - y + (i + 1))) * hco y (i + 1) / (i + 1 + 1) := by
    rw [← h]; field_simp
  rw [e]
  have e2 : ((i : ℝ) + 1) * hco y (i + 1) + y * (1 - y) * sig y / ((i : ℝ) + 1) -
      (((y + (i + 1)) * (1 - y + (i + 1))) * hco y (i + 1) / (i + 1 + 1) + y * (1 - y) * sig y / ((i : ℝ) + 1 + 1)) =
      y * (1 - y) * (sig y - ((i : ℝ) + 1) * hco y (i + 1)) / (((i : ℝ) + 1) * (i + 1 + 1)) := by
    field_simp; ring
  have : 0 ≤ y * (1 - y) * (sig y - ((i : ℝ) + 1) * hco y (i + 1)) / (((i : ℝ) + 1) * (i + 1 + 1)) := by
    have : 0 ≤ sig y - ((i : ℝ) + 1) * hco y (i + 1) := by linarith
    positivity
  linarith

/-- defect from the harmonic coefficient -/
def del (y : ℝ) (i : ℕ) : ℝ := hco y (i + 1) - sig y / ((i : ℝ) + 1)

theorem del_bd {y : ℝ} (hy : 0 < y ∧ y < 1) (i : ℕ) : |del y i| ≤ 1 / ((i : ℝ) + 1) ^ 2 := by
  have h1 := hco_up hy i
  have h2 := hco_low hy i
  have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hs := sig_pos hy
  have hp : y * (1 - y) * sig y ≤ 1 := by
    have h3 : y * (1 - y) ≤ 1 := by nlinarith [hy.1, hy.2]
    calc y * (1 - y) * sig y ≤ 1 * 1 := mul_le_mul h3 sig_le hs.le one_pos.le
      _ = 1 := one_mul 1
  have e1 : del y i = (((i : ℝ) + 1) * hco y (i + 1) - sig y) / ((i : ℝ) + 1) := by unfold del; field_simp
  rw [e1, abs_div, abs_of_pos hi, div_le_div_iff₀ hi (by positivity), abs_of_nonpos (by linarith)]
  have h4 : sig y - ((i : ℝ) + 1) * hco y (i + 1) ≤ 1 / ((i : ℝ) + 1) := by
    have : y * (1 - y) * sig y / ((i : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := by gcongr
    linarith
  calc -(((i : ℝ) + 1) * hco y (i + 1) - sig y) * ((i : ℝ) + 1) ^ 2 ≤ 1 / ((i : ℝ) + 1) * ((i : ℝ) + 1) ^ 2 := by
        gcongr; linarith
    _ = 1 * ((i : ℝ) + 1) := by field_simp

theorem inv_sq_sum : Summable (fun i : ℕ => 1 / ((i : ℝ) + 1) ^ 2) := by
  have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
  exact_mod_cast this

/-- `j! / (c)_j` -/
def RR (c : ℝ) (j : ℕ) : ℝ := (Nat.factorial j : ℝ) / ∏ a ∈ Finset.range j, (c + (a : ℝ))

theorem RR_pos {c : ℝ} (hc : 0 < c) (j : ℕ) : 0 < RR c j :=
  div_pos (by positivity) (Finset.prod_pos fun a _ => by positivity)

theorem RR_succ {c : ℝ} (hc : 0 < c) (j : ℕ) : RR c (j + 1) = RR c j * ((j + 1) / (c + j)) := by
  unfold RR
  rw [Finset.prod_range_succ, Nat.factorial_succ]
  have : ∏ a ∈ Finset.range j, (c + (a : ℝ)) ≠ 0 := (Finset.prod_pos fun a _ => by positivity).ne'
  have : c + (j : ℝ) ≠ 0 := by positivity
  push_cast; field_simp

theorem RR_zero (c : ℝ) : RR c 0 = 1 := by simp [RR]

theorem RR_le {c : ℝ} (hc : 1 ≤ c) (j : ℕ) : RR c j * (1 + (c - 1) * ∑ i ∈ Finset.range j, 1 / ((i : ℝ) + 1)) ≤ 1 := by
  induction j with
  | zero => simp [RR_zero]
  | succ j ih =>
    have hc0 : 0 < c := by linarith
    rw [RR_succ hc0, Finset.sum_range_succ]
    have hR := RR_pos hc0 j
    set H := ∑ i ∈ Finset.range j, 1 / ((i : ℝ) + 1) with hH
    have hH0 : 0 ≤ H := Finset.sum_nonneg fun i _ => by positivity
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h1 : (j + 1) / (c + j) * (1 + (c - 1) * (H + 1 / ((j : ℝ) + 1))) ≤ 1 + (c - 1) * H := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have : ((j : ℝ) + 1) * (1 + (c - 1) * (H + 1 / ((j : ℝ) + 1))) = (j + 1) * (1 + (c - 1) * H) + (c - 1) := by
        field_simp; ring
      rw [this]
      nlinarith [mul_nonneg (sub_nonneg.2 hc) (mul_nonneg (sub_nonneg.2 hc) hH0)]
    calc _ = RR c j * ((j + 1) / (c + j) * (1 + (c - 1) * (H + 1 / ((j : ℝ) + 1)))) := by ring
      _ ≤ RR c j * (1 + (c - 1) * H) := by gcongr
      _ ≤ 1 := ih

theorem RR_le_one {c : ℝ} (hc : 1 ≤ c) (j : ℕ) : RR c j ≤ 1 := by
  have h := RR_le hc j
  have hH0 : 0 ≤ ∑ i ∈ Finset.range j, 1 / ((i : ℝ) + 1) := Finset.sum_nonneg fun i _ => by positivity
  have hR := RR_pos (by linarith : 0 < c) j
  nlinarith [mul_nonneg hR.le (mul_nonneg (sub_nonneg.2 hc) hH0)]

theorem RR_lim {c : ℝ} (hc : 1 < c) : Tendsto (RR c) atTop (𝓝 0) := by
  have h1 : Tendsto (fun j : ℕ => 1 + (c - 1) * ∑ i ∈ Finset.range j, 1 / ((i : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop (by linarith))
  refine squeeze_zero (fun j => (RR_pos (by linarith) j).le) (fun j => ?_) h1.inv_tendsto_atTop
  have hH0 : 0 ≤ ∑ i ∈ Finset.range j, 1 / ((i : ℝ) + 1) := Finset.sum_nonneg fun i _ => by positivity
  have hp : 0 < 1 + (c - 1) * ∑ i ∈ Finset.range j, 1 / ((i : ℝ) + 1) := by
    have := mul_nonneg (sub_nonneg.2 hc.le) hH0; linarith
  simp only [Pi.inv_apply]
  rw [← one_div, le_div_iff₀ hp]; exact RR_le hc.le j

theorem RR_sum {c : ℝ} (hc : 1 < c) : HasSum (fun i : ℕ => RR c (i + 1) / ((i : ℝ) + 1)) (1 / (c - 1)) := by
  have hc0 : 0 < c := by linarith
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => div_nonneg (RR_pos hc0 _).le (by positivity))]
  have h : ∀ N : ℕ, ∑ i ∈ Finset.range N, RR c (i + 1) / ((i : ℝ) + 1) = (1 - RR c N) / (c - 1) := by
    intro N
    have hne : c - 1 ≠ 0 := by linarith
    induction N with
    | zero => simp [RR_zero]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, RR_succ hc0]
      have : c + (N : ℝ) ≠ 0 := by positivity
      field_simp; ring
  simp_rw [h]
  simpa using ((RR_lim hc).const_sub 1).div_const (c - 1)

/-- Gauss sum with third parameter `c` -/
def gg (y c : ℝ) : ℝ := ∑' j : ℕ, hco y j * RR c j

theorem hco_le {y : ℝ} (hy : 0 < y ∧ y < 1) (i : ℕ) : hco y (i + 1) ≤ 1 / ((i : ℝ) + 1) := by
  rw [le_div_iff₀ (by positivity), mul_comm]; exact (hco_up hy i).trans sig_le

theorem gg_summable_tail {y c : ℝ} (hy : 0 < y ∧ y < 1) (hc : 1 < c) :
    Summable (fun i : ℕ => hco y (i + 1) * RR c (i + 1)) := by
  refine (RR_sum hc).summable.of_nonneg_of_le (fun i => (mul_pos (hco_pos hy _) (RR_pos (by linarith) _)).le) fun i => ?_
  have := mul_le_mul_of_nonneg_right (hco_le hy i) (RR_pos (by linarith : 0 < c) (i + 1)).le
  refine this.trans (le_of_eq ?_); ring

theorem gg_summable {y c : ℝ} (hy : 0 < y ∧ y < 1) (hc : 1 < c) : Summable (fun j : ℕ => hco y j * RR c j) :=
  (summable_nat_add_iff 1).1 (gg_summable_tail hy hc)

theorem gg_eq {y c : ℝ} (hy : 0 < y ∧ y < 1) (hc : 1 < c) : gg y c = 1 + ∑' i : ℕ, hco y (i + 1) * RR c (i + 1) := by
  unfold gg; rw [(gg_summable hy hc).tsum_eq_zero_add, hco_zero, RR_zero, one_mul]

theorem gg_bd {y c : ℝ} (hy : 0 < y ∧ y < 1) (hc : 1 < c) : 1 ≤ gg y c ∧ gg y c ≤ 1 + 1 / (c - 1) := by
  rw [gg_eq hy hc]
  constructor
  · have : 0 ≤ ∑' i : ℕ, hco y (i + 1) * RR c (i + 1) :=
      tsum_nonneg fun i => (mul_pos (hco_pos hy _) (RR_pos (by linarith) _)).le
    linarith
  · rw [← (RR_sum hc).tsum_eq]
    have hle : ∀ i : ℕ, hco y (i + 1) * RR c (i + 1) ≤ RR c (i + 1) / ((i : ℝ) + 1) := fun i => by
      have := mul_le_mul_of_nonneg_right (hco_le hy i) (RR_pos (by linarith : 0 < c) (i + 1)).le
      refine this.trans (le_of_eq ?_); ring
    have := (gg_summable_tail hy hc).tsum_le_tsum hle (RR_sum hc).summable
    linarith

theorem RR_shift {c : ℝ} (hc : 0 < c) (j : ℕ) : RR (c + 1) j = RR c j * (c / (c + j)) := by
  induction j with
  | zero => simp [RR_zero, hc.ne']
  | succ j ih =>
    rw [RR_succ (by linarith), ih, RR_succ hc]
    have : c + (j : ℝ) ≠ 0 := by positivity
    have : c + 1 + (j : ℝ) ≠ 0 := by positivity
    have : c + ((j : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp; ring

theorem gg_rec {y c : ℝ} (hy : 0 < y ∧ y < 1) (hc : 1 < c) :
    c * (c - 1) * gg y c = (c - y) * (c - 1 + y) * gg y (c + 1) := by
  have hc0 : 0 < c := by linarith
  let u : ℕ → ℝ := fun j => -c * (j * (hco y j * RR c j))
  have hterm : ∀ j : ℕ, c * (c - 1) * (hco y j * RR c j) - (c - y) * (c - 1 + y) * (hco y j * RR (c + 1) j) = u (j + 1) - u j := by
    intro j
    have h := hco_rec y j
    simp only [u]
    rw [RR_shift hc0, RR_succ hc0]
    have h1 : c + (j : ℝ) ≠ 0 := by positivity
    have h2 : (j : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    have h3 : ((j : ℝ) + 1) * (hco y (j + 1) * (RR c j * ((j + 1) / (c + j)))) =
        ((y + j) * (1 - y + j)) * hco y j * RR c j / (c + j) := by
      rw [← h]; field_simp
    rw [h3]
    field_simp
    ring
  have hu : Tendsto u atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have h1 : Tendsto (fun i : ℕ => RR c (i + 1)) atTop (𝓝 0) := (RR_lim hc).comp (tendsto_add_atTop_nat 1)
    have h2 := ((hco_lim hy).mul h1).const_mul (-c)
    rw [mul_zero, mul_zero] at h2
    refine h2.congr fun i => ?_
    simp only [u]; push_cast; ring
  have s1 := (gg_summable hy hc).hasSum.mul_left (c * (c - 1))
  have s2 := (gg_summable hy (by linarith : 1 < c + 1)).hasSum.mul_left ((c - y) * (c - 1 + y))
  have s3 := (s1.sub s2).tendsto_sum_nat
  have h4 : ∀ N : ℕ, ∑ j ∈ Finset.range N, (c * (c - 1) * (hco y j * RR c j) - (c - y) * (c - 1 + y) * (hco y j * RR (c + 1) j)) = u N := by
    intro N
    rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_range_sub]
    simp [u]
  simp_rw [h4] at s3
  have := tendsto_nhds_unique s3 hu
  unfold gg; linarith

/-- Gauss' theorem for `a + b = 1` -/
theorem gauss_thm {y c : ℝ} (hy : 0 < y ∧ y < 1) (hc : 1 < c) :
    gg y c = Real.Gamma c * Real.Gamma (c - 1) / (Real.Gamma (c - y) * Real.Gamma (c - 1 + y)) := by
  have hc0 : 0 < c := by linarith
  have hiter : ∀ N : ℕ, gg y c * ((∏ m ∈ Finset.range N, (c + (m : ℝ))) * ∏ m ∈ Finset.range N, (c - 1 + (m : ℝ))) =
      ((∏ m ∈ Finset.range N, (c - y + (m : ℝ))) * ∏ m ∈ Finset.range N, (c - 1 + y + (m : ℝ))) * gg y (c + N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have h := gg_rec (c := c + N) hy (by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith)
      simp only [Finset.prod_range_succ]
      push_cast
      rw [← add_assoc]
      linear_combination (c + N) * (c - 1 + N) * ih + ((∏ m ∈ Finset.range N, (c - y + (m : ℝ))) * ∏ m ∈ Finset.range N, (c - 1 + y + (m : ℝ))) * h
  have hG : ∀ s : ℝ, 0 < s → ∀ n : ℕ, 1 ≤ n → ∏ m ∈ Finset.range (n + 1), (s + (m : ℝ)) = (n : ℝ) ^ s * Nat.factorial n / Real.GammaSeq s n := by
    intro s hs n hn
    unfold Real.GammaSeq
    have h1 : ∏ m ∈ Finset.range (n + 1), (s + (m : ℝ)) ≠ 0 := (Finset.prod_pos fun a _ => by positivity).ne'
    have h2 : (n : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos (by exact_mod_cast hn) _).ne'
    have h3 : ((Nat.factorial n : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have p1 : 0 < c - 1 := by linarith
  have p2 : 0 < c - y := by linarith [hy.2]
  have p3 : 0 < c - 1 + y := by linarith [hy.1]
  have hGp : ∀ s : ℝ, 0 < s → ∀ n : ℕ, 1 ≤ n → 0 < Real.GammaSeq s n := by
    intro s hs n hn
    unfold Real.GammaSeq
    have h1 : 0 < ∏ m ∈ Finset.range (n + 1), (s + (m : ℝ)) := (Finset.prod_pos fun a _ => by positivity)
    have h2 : 0 < (n : ℝ) ^ s := (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)
    positivity
  have hseq : ∀ n : ℕ, 1 ≤ n → gg y c = Real.GammaSeq c n * Real.GammaSeq (c - 1) n / (Real.GammaSeq (c - y) n * Real.GammaSeq (c - 1 + y) n) * gg y (c + ((n + 1 : ℕ) : ℝ)) := by
    intro n hn
    have h := hiter (n + 1)
    rw [hG c hc0 n hn, hG _ p1 n hn, hG _ p2 n hn, hG _ p3 n hn] at h
    have q1 := (hGp c hc0 n hn).ne'
    have q2 := (hGp _ p1 n hn).ne'
    have q3 := (hGp _ p2 n hn).ne'
    have q4 := (hGp _ p3 n hn).ne'
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have e : (n : ℝ) ^ c * (n : ℝ) ^ (c - 1) = (n : ℝ) ^ (c - y) * (n : ℝ) ^ (c - 1 + y) := by
      rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]; congr 1; ring
    have r1 : (n : ℝ) ^ c ≠ 0 := (Real.rpow_pos_of_pos hn0 _).ne'
    have r2 : (n : ℝ) ^ (c - 1) ≠ 0 := (Real.rpow_pos_of_pos hn0 _).ne'
    have h3 : ((Nat.factorial n : ℕ) : ℝ) ≠ 0 := by positivity
    generalize Real.GammaSeq c n = G1 at *
    generalize Real.GammaSeq (c - 1) n = G2 at *
    generalize Real.GammaSeq (c - y) n = G3 at *
    generalize Real.GammaSeq (c - 1 + y) n = G4 at *
    generalize gg y (c + ((n + 1 : ℕ) : ℝ)) = g at *
    generalize ((Nat.factorial n : ℕ) : ℝ) = f at *
    have e3 : (n : ℝ) ^ (c - y) * f / G3 * ((n : ℝ) ^ (c - 1 + y) * f / G4) = ((n : ℝ) ^ c * (n : ℝ) ^ (c - 1)) * f ^ 2 / (G3 * G4) := by
      rw [e]; field_simp
    rw [e3] at h
    field_simp at h ⊢
    linear_combination h
  have hg1 : Tendsto (fun n : ℕ => gg y (c + ((n + 1 : ℕ) : ℝ))) atTop (𝓝 1) := by
    have hl : Tendsto (fun n : ℕ => 1 + 1 / (c + ((n + 1 : ℕ) : ℝ) - 1)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ => c + ((n + 1 : ℕ) : ℝ) - 1) atTop atTop := by
        have h0 : Tendsto (fun n : ℕ => (n : ℝ) + c) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
        refine h0.congr fun n => ?_
        push_cast; ring
      simpa using (h1.inv_tendsto_atTop).const_add 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun n => ?_) (fun n => ?_)
    · exact (gg_bd hy (by push_cast; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)).1
    · exact (gg_bd hy (by push_cast; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)).2
  have hl := ((((Real.GammaSeq_tendsto_Gamma c).mul (Real.GammaSeq_tendsto_Gamma (c - 1))).div
    ((Real.GammaSeq_tendsto_Gamma (c - y)).mul (Real.GammaSeq_tendsto_Gamma (c - 1 + y)))
    (mul_pos (Real.Gamma_pos_of_pos p2) (Real.Gamma_pos_of_pos p3)).ne')).mul hg1
  rw [mul_one] at hl
  refine tendsto_nhds_unique (tendsto_const_nhds (x := gg y c) (f := (atTop : Filter ℕ))) (hl.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (hseq n hn).symm

theorem del_sum {y : ℝ} (hy : 0 < y ∧ y < 1) : Summable (del y) :=
  Summable.of_norm_bounded inv_sq_sum fun i => by rw [Real.norm_eq_abs]; exact del_bd hy i

/-- the constant of the logarithmic singularity -/
theorem const_val {y : ℝ} (hy : 0 < y ∧ y < 1) : 1 + ∑' i, del y i = -(sig y * windingConstant y) := by
  have hy1 : 0 < 1 - y := by linarith [hy.2]
  -- right-hand side as a derivative
  let Q : ℝ → ℝ := fun e => Real.exp (2 * Real.log (Real.Gamma (1 + e)) - Real.log (Real.Gamma (1 - y + e)) - Real.log (Real.Gamma (y + e)))
  have dl : ∀ z : ℝ, 0 < z → HasDerivAt (fun e : ℝ => Real.log (Real.Gamma (z + e))) (psi z) 0 := by
    intro z hz
    have h := lgam_diff hz
    have h2 : HasDerivAt (fun e : ℝ => z + e) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add z
    have h3 : HasDerivAt (fun t => Real.log (Real.Gamma t)) (psi z) (z + 0) := by rwa [add_zero]
    have h4 := h3.comp (0 : ℝ) h2
    rw [mul_one] at h4
    exact h4
  have hQ := (((dl 1 one_pos).const_mul 2).sub (dl (1 - y) hy1)).sub (dl y hy.1) |>.exp
  have hG : ∀ z : ℝ, 0 < z → Real.exp (Real.log (Real.Gamma z)) = Real.Gamma z := fun z hz => Real.exp_log (Real.Gamma_pos_of_pos hz)
  have hQ0 : Q 0 = sig y := by
    simp only [Q, add_zero]
    rw [Real.exp_sub, Real.exp_sub, hG _ hy1, hG _ hy.1, Real.Gamma_one, Real.log_one, mul_zero, Real.exp_zero, ← sig_gamma]
    have := (Real.Gamma_pos_of_pos hy.1).ne'; have := (Real.Gamma_pos_of_pos hy1).ne'
    field_simp
  have psi1 : psi 1 = -Real.eulerMascheroniConstant := by
    unfold psi; rw [logDeriv_apply, Real.Gamma_one, div_one, Real.eulerMascheroniConstant_eq_neg_deriv, neg_neg]
  have hlim1 := hQ.tendsto_slope_zero_right
  have hval : ∀ e : ℝ, 0 < e → e⁻¹ * (Q e - sig y) = 1 + ∑' i, del y i * RR (1 + e) (i + 1) := by
    intro e he
    have hc : 1 < 1 + e := by linarith
    have h1 : e * gg y (1 + e) = Q e := by
      rw [gauss_thm hy hc]
      simp only [Q]
      rw [Real.exp_sub, Real.exp_sub, hG _ (by linarith), hG _ (by linarith [hy.1]), two_mul, Real.exp_add, hG _ (by linarith),
        show 1 + e - y = 1 - y + e by ring, show 1 + e - 1 + y = y + e by ring, show 1 + e - 1 = e by ring]
      have : Real.Gamma (1 + e) = e * Real.Gamma e := by rw [add_comm]; exact Real.Gamma_add_one he.ne'
      rw [this]
      have := (Real.Gamma_pos_of_pos (by linarith : 0 < 1 - y + e)).ne'
      have := (Real.Gamma_pos_of_pos (by linarith [hy.1] : 0 < y + e)).ne'
      field_simp
    rw [← h1, gg_eq hy hc]
    have h2 := (RR_sum hc).mul_left (sig y)
    rw [show 1 + e - 1 = e by ring] at h2
    have h3 : ∑' i : ℕ, del y i * RR (1 + e) (i + 1) = ∑' i : ℕ, hco y (i + 1) * RR (1 + e) (i + 1) - sig y * (1 / e) := by
      rw [← h2.tsum_eq, ← (gg_summable_tail hy hc).tsum_sub h2.summable]
      refine tsum_congr fun i => ?_
      unfold del; ring
    rw [h3]; field_simp; ring
  have hlim2 : Tendsto (fun e : ℝ => 1 + ∑' i, del y i * RR (1 + e) (i + 1)) (nhdsWithin 0 (Ioi 0)) (𝓝 (1 + ∑' i, del y i)) := by
    refine Tendsto.const_add 1 ?_
    refine tendsto_tsum_of_dominated_convergence inv_sq_sum (fun i => ?_) ?_
    · have hcont : ContinuousAt (fun e : ℝ => RR (1 + e) (i + 1)) 0 := by
        unfold RR
        refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
        exact (Finset.prod_pos fun a _ => by positivity).ne'
      have h1 : RR (1 + 0) (i + 1) = 1 := by
        unfold RR
        rw [← Finset.prod_range_add_one_eq_factorial]; push_cast
        rw [div_eq_one_iff_eq]
        · exact Finset.prod_congr rfl fun a _ => by ring
        · exact (Finset.prod_pos fun a _ => by positivity).ne'
      have h2 := hcont.tendsto
      rw [h1] at h2
      simpa using (h2.mono_left nhdsWithin_le_nhds).const_mul (del y i)
    · filter_upwards [self_mem_nhdsWithin] with e he i
      have he0 : (0 : ℝ) < e := he
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (RR_pos (by linarith) _)]
      calc |del y i| * RR (1 + e) (i + 1) ≤ |del y i| * 1 := by gcongr; exact RR_le_one (by linarith) _
        _ ≤ _ := by rw [mul_one]; exact del_bd hy i
  have hlim3 := hlim2.congr' (f₂ := fun e => e⁻¹ * (Q e - sig y)) (by
    filter_upwards [self_mem_nhdsWithin] with e he using (hval e he).symm)
  have hlim4 : Tendsto (fun e => e⁻¹ * (Q e - sig y)) (nhdsWithin 0 (Ioi 0)) (𝓝 (Q 0 * (2 * psi 1 - psi (1 - y) - psi y))) := by
    refine hlim1.congr fun e => ?_
    rw [zero_add, smul_eq_mul, ← hQ0]
    rfl
  rw [tendsto_nhds_unique hlim3 hlim4, hQ0, psi1]
  unfold windingConstant
  change _ = -(sig y * (2 * Real.eulerMascheroniConstant + psi y + psi (1 - y)))
  ring

theorem F_log {y : ℝ} (hy : 0 < y ∧ y < 1) :
    Tendsto (fun x => hypergeometricF y (1 - x) + sig y * Real.log x) (nhdsWithin 0 (Ioi 0)) (𝓝 (-(sig y * windingConstant y))) := by
  rw [← const_val hy]
  have h4 : ∀ᶠ x : ℝ in nhdsWithin 0 (Ioi 0), x < 1 := nhdsWithin_le_nhds (eventually_lt_nhds one_pos)
  have hl : Tendsto (fun x : ℝ => 1 + ∑' i, del y i * (1 - x) ^ (i + 1)) (nhdsWithin 0 (Ioi 0)) (𝓝 (1 + ∑' i, del y i)) := by
    refine Tendsto.const_add 1 ?_
    refine tendsto_tsum_of_dominated_convergence inv_sq_sum (fun i => ?_) ?_
    · have hcont : Continuous (fun x : ℝ => del y i * (1 - x) ^ (i + 1)) := by fun_prop
      have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin, h4] with x h0 h1 i
      have h0' : (0 : ℝ) < x := h0
      have hx0 : 0 ≤ 1 - x := by linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx0 _)]
      have hx1 : 1 - x ≤ 1 := by linarith
      calc |del y i| * (1 - x) ^ (i + 1) ≤ |del y i| * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ hx0 hx1) (abs_nonneg _)
        _ ≤ _ := by rw [mul_one]; exact del_bd hy i
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin, h4] with x h0 h1
  have h0' : (0 : ℝ) < x := h0
  have hx1 : 0 < 1 - x ∧ 1 - x < 1 := ⟨by linarith, by linarith⟩
  have hs := hterm_summable hy hx1
  have hL := (Real.hasSum_pow_div_log_of_abs_lt_one (x := 1 - x) (by rw [abs_of_pos hx1.1]; exact hx1.2)).mul_left (sig y)
  rw [sub_sub_cancel] at hL
  unfold hypergeometricF
  rw [hs.tsum_eq_zero_add]
  have e0 : hypergeometricTerm y (1 - x) 0 = 1 := by simp [hypergeometricTerm]
  have hs1 := (summable_nat_add_iff 1).2 hs
  have e1 : ∑' i, del y i * (1 - x) ^ (i + 1) = ∑' i, hypergeometricTerm y (1 - x) (i + 1) - sig y * -Real.log x := by
    rw [← hL.tsum_eq, ← hs1.tsum_sub hL.summable]
    refine tsum_congr fun i => ?_
    unfold del hypergeometricTerm hco; ring
  rw [e0, e1]; ring

theorem ratio_log {y : ℝ} (hy : 0 < y ∧ y < 1) :
    Tendsto (fun x => hypergeometricRatio y x + sig y * Real.log x) (nhdsWithin 0 (Ioi 0)) (𝓝 (-(sig y * windingConstant y))) := by
  have h4 : ∀ᶠ x : ℝ in nhdsWithin 0 (Ioi 0), x < 1 / 2 := nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num))
  have hx0 : Tendsto (fun x : ℝ => x) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := nhdsWithin_le_nhds
  have hF : Tendsto (fun x => hypergeometricF y x) (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
    have hu : Tendsto (fun x : ℝ => (1 - x)⁻¹) (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
      have := (hx0.const_sub 1).inv₀ (by norm_num); simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, h4] with x h0 h1
      have h0' : (0 : ℝ) < x := h0
      have hs := hterm_summable hy ⟨h0', by linarith⟩
      have := hs.sum_le_tsum {0} (fun j _ => (hterm_nonneg hy h0' j).le)
      simpa [hypergeometricTerm, hypergeometricF] using this
    · filter_upwards [self_mem_nhdsWithin, h4] with x h0 h1
      exact hF_le hy ⟨h0, by linarith⟩
  have h5 : Tendsto (fun x => Real.log x * (1 - (hypergeometricF y x)⁻¹)) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    have hxl : Tendsto (fun x : ℝ => 2 * |Real.log x * x|) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
      have h := tendsto_log_mul_rpow_nhdsGT_zero one_pos
      simp only [Real.rpow_one] at h
      simpa using h.abs.const_mul 2
    refine squeeze_zero_norm' ?_ hxl
    filter_upwards [self_mem_nhdsWithin, h4] with x h0 h1
    have h0' : (0 : ℝ) < x := h0
    have hs := hterm_summable hy ⟨h0', by linarith⟩
    have hge : 1 ≤ hypergeometricF y x := by
      have := hs.sum_le_tsum {0} (fun j _ => (hterm_nonneg hy h0' j).le)
      simpa [hypergeometricTerm, hypergeometricF] using this
    have hle := hF_le hy ⟨h0', by linarith⟩
    have hle2 : hypergeometricF y x - 1 ≤ 2 * x := by
      have : (1 - x)⁻¹ ≤ 1 + 2 * x := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
      linarith
    have ha : |1 - (hypergeometricF y x)⁻¹| ≤ 2 * x := by
      have hp : 0 < hypergeometricF y x := by linarith
      have h1' : (hypergeometricF y x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge
      rw [abs_of_nonneg (by linarith)]
      have : 1 - (hypergeometricF y x)⁻¹ = (hypergeometricF y x - 1) / hypergeometricF y x := by field_simp
      rw [this]
      exact (div_le_self (by linarith) hge).trans hle2
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos h0']
    calc |Real.log x| * |1 - (hypergeometricF y x)⁻¹| ≤ |Real.log x| * (2 * x) := by gcongr
      _ = _ := by ring
  have h6 := ((F_log hy).div hF one_ne_zero).add (h5.const_mul (sig y))
  rw [div_one, mul_zero, add_zero] at h6
  refine h6.congr' ?_
  filter_upwards [self_mem_nhdsWithin, h4] with x h0 h1
  have h0' : (0 : ℝ) < x := h0
  have hp := hF_pos hy ⟨h0', by linarith⟩
  unfold hypergeometricRatio
  simp only [Pi.div_apply]
  field_simp
  ring

/-- squared Fourier modulus -/
def qk (n : ℕ) (k : Fin (n - 1)) (v : Fin (n - 1) → ℝ) : ℝ :=
  (∑ r : Fin (n - 1), v r * Real.cos (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) / (n : ℝ) * r.val)) ^ 2 +
  (∑ r : Fin (n - 1), v r * Real.sin (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) / (n : ℝ) * r.val)) ^ 2

theorem qk_nonneg (n k v) : 0 ≤ qk n k v := by unfold qk; positivity

theorem kq (n : ℕ) (w : ℕ → ℝ) (v : Fin (n - 1) → ℝ) :
    quadratic (periodKernel n (n - 1) w) v = 2 / (n : ℝ) * ∑ k : Fin (n - 1), sk n k * w (k.val + 1) * qk n k v :=
  kernel_quad w v

theorem cosq (n : ℕ) (k : Fin (n - 1)) (v : Fin (n - 1) → ℝ) :
    quadratic (cosineMatrix n (k.val + 1) (n - 1)) v = qk n k v := by
  unfold qk
  rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  unfold quadratic
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold cosineMatrix
  rw [mul_sub, Real.cos_sub]; ring

theorem energy_qk {n : ℕ} (hn : 2 ≤ n) (m : Fin (n - 1) → ℤ) :
    (windingEnergy n m : ℝ) = 2 / (n : ℝ) * ∑ k : Fin (n - 1), sk n k ^ 2 * qk n k (fun j => (m j : ℝ)) := by
  rw [← fourier_energy hn]
  unfold windingFourier
  simp_rw [cosq]; rfl

/-- exponential rate attached to a lattice vector -/
def WW (n : ℕ) (m : Fin (n - 1) → ℤ) : ℝ :=
  2 / (n : ℝ) * ∑ k : Fin (n - 1), sk n k ^ 2 * windingConstant (((k.val + 1 : ℕ) : ℝ) / (n : ℝ)) * qk n k (fun j => (m j : ℝ))

theorem WW_block {n ell : ℕ} (hn : 2 ≤ n) (hell : 1 ≤ ell ∧ ell < n) (a : Fin (n - ell)) (s : Bool) :
    WW n (windingBlock n ell a.val s) = -Real.log ((2 * (n : ℝ) * Real.sin (Real.pi * (ell : ℝ) / (n : ℝ))) ^ 2) := by
  rw [← winding_id n ell hn hell a s]
  unfold WW
  simp_rw [cosq]; rfl

def rho (n : ℕ) (x : ℝ) (k : Fin (n - 1)) : ℝ :=
  wt n x (k.val + 1) + sig (((k.val + 1 : ℕ) : ℝ) / (n : ℝ)) * Real.log x

theorem pi_sig (n : ℕ) (k : Fin (n - 1)) : Real.pi * sig (((k.val + 1 : ℕ) : ℝ) / (n : ℝ)) = sk n k := by
  unfold sig sk; rw [mul_div_cancel₀ _ Real.pi_pos.ne', mul_div_assoc]

def rr (n : ℕ) (x : ℝ) (m : Fin (n - 1) → ℤ) : ℝ :=
  2 / (n : ℝ) * ∑ k : Fin (n - 1), sk n k * (Real.pi * rho n x k) * qk n k (fun j => (m j : ℝ))

theorem term_eq {n : ℕ} (hn : 2 ≤ n) {a x : ℝ} (hx : 0 < x) (m : Fin (n - 1) → ℤ) :
    thetaTerm (a • gammaMatrix n x) m / x ^ a = Real.exp (a * ((windingEnergy n m : ℝ) - 1) * Real.log x - a * rr n x m) := by
  unfold thetaTerm
  rw [Real.rpow_def_of_pos hx, ← Real.exp_sub]
  congr 1
  have h1 : quadratic (a • gammaMatrix n x) (fun r => (m r : ℝ)) = a * quadratic (gammaMatrix n x) (fun r => (m r : ℝ)) := by
    simp only [quadratic, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : Real.pi * quadratic (gammaMatrix n x) (fun r => (m r : ℝ)) = rr n x m - windingEnergy n m * Real.log x := by
    rw [gamma_eq, kq, energy_qk hn]
    unfold rr
    rw [mul_assoc (2 / (n : ℝ)), ← mul_sub, Finset.sum_mul, ← Finset.sum_sub_distrib, mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold rho
    have := pi_sig n k
    linear_combination (-(sk n k * Real.log x * qk n k (fun j => (m j : ℝ)))) * this
  rw [h1]
  linear_combination (-a) * h2

theorem rho_lim {n : ℕ} (k : Fin (n - 1)) :
    Tendsto (fun x => rho n x k) (nhdsWithin 0 (Ioi 0))
      (𝓝 (-(sig (((k.val + 1 : ℕ) : ℝ) / (n : ℝ)) * windingConstant (((k.val + 1 : ℕ) : ℝ) / (n : ℝ))))) :=
  ratio_log (frac_mem (by omega) (by have := k.isLt; omega))

theorem rr_lim {n : ℕ} (m : Fin (n - 1) → ℤ) : Tendsto (fun x => rr n x m) (nhdsWithin 0 (Ioi 0)) (𝓝 (-WW n m)) := by
  have h := (tendsto_finsetSum (Finset.univ : Finset (Fin (n - 1))) (fun k _ =>
    (((rho_lim k).const_mul Real.pi).const_mul (sk n k)).mul_const (qk n k (fun j => (m j : ℝ))))).const_mul (2 / (n : ℝ))
  have e : -WW n m = 2 / (n : ℝ) * ∑ k : Fin (n - 1), sk n k * (Real.pi * -(sig (((k.val + 1 : ℕ) : ℝ) / (n : ℝ)) * windingConstant (((k.val + 1 : ℕ) : ℝ) / (n : ℝ)))) *
      qk n k (fun j => (m j : ℝ)) := by
    unfold WW
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have := pi_sig n k
    linear_combination (sk n k * windingConstant (((k.val + 1 : ℕ) : ℝ) / (n : ℝ)) * qk n k (fun j => (m j : ℝ))) * this
  rw [e]
  exact h

/-- all blocks -/
abbrev BI (n : ℕ) := Σ l : Fin (n - 1), Fin (n - (l.val + 1)) × Bool

def bmap (n : ℕ) (i : BI n) : Fin (n - 1) → ℤ := windingBlock n (i.1.val + 1) i.2.1.val i.2.2

theorem bmap_inj {n : ℕ} : Function.Injective (bmap n) := by
  rintro ⟨l, a, s⟩ ⟨l', a', s'⟩ h
  have hl := l.isLt; have hl' := l'.isLt
  have ha := a.isLt; have ha' := a'.isLt
  simp only [bmap] at h
  have ca : a.val + (l.val + 1) < n := by omega
  have cb : a'.val + (l'.val + 1) < n := by omega
  have key : ∀ i, (if a.val < i ∧ i ≤ a.val + (l.val + 1) then (if s then (1 : ℤ) else -1) else 0) =
      if a'.val < i ∧ i ≤ a'.val + (l'.val + 1) then (if s' then 1 else -1) else 0 := by
    intro i
    rw [← LL_block (l.val + 1) a.val s ca, ← LL_block (l'.val + 1) a'.val s' cb, h]
  have ns : (if s then (1 : ℤ) else -1) ≠ 0 := by cases s <;> simp
  have nt : (if s' then (1 : ℤ) else -1) ≠ 0 := by cases s' <;> simp
  generalize (if s then (1 : ℤ) else -1) = σ at *
  generalize (if s' then (1 : ℤ) else -1) = τ at *
  have k1 : ∀ i, (a.val < i ∧ i ≤ a.val + (l.val + 1)) ↔ (a'.val < i ∧ i ≤ a'.val + (l'.val + 1)) := by
    intro i
    have := key i
    by_cases c1 : a.val < i ∧ i ≤ a.val + (l.val + 1) <;> by_cases c2 : a'.val < i ∧ i ≤ a'.val + (l'.val + 1)
    · exact ⟨fun _ => c2, fun _ => c1⟩
    · rw [if_pos c1, if_neg c2] at this; exact absurd this ns
    · rw [if_neg c1, if_pos c2] at this; exact absurd this.symm nt
    · exact ⟨fun h => absurd h c1, fun h => absurd h c2⟩
  have e1 := k1 (a.val + 1)
  have e2 := k1 (a'.val + 1)
  have e3 := k1 (a.val + (l.val + 1))
  have e4 := k1 (a'.val + (l'.val + 1))
  have hll : l = l' := Fin.ext (by omega)
  subst hll
  have := block_inj (n := n) (ell := l.val + 1) (by omega) (a₁ := (a, s)) (a₂ := (a', s')) h
  rw [Prod.mk.injEq] at this
  obtain ⟨h5, h6⟩ := this
  subst h5; subst h6; rfl

theorem limit_sum {n : ℕ} (hn : 2 ≤ n) (a : ℝ) :
    ∑' m : Fin (n - 1) → ℤ, (if windingEnergy n m = 1 then Real.exp (a * WW n m) else 0) = windingCoefficient n a := by
  classical
  rw [← bmap_inj.tsum_eq (f := fun m : Fin (n - 1) → ℤ => if windingEnergy n m = 1 then Real.exp (a * WW n m) else 0)]
  · rw [tsum_fintype]
    have hb : ∀ i : BI n, (if windingEnergy n (bmap n i) = 1 then Real.exp (a * WW n (bmap n i)) else 0) =
        1 / (2 * (n : ℝ) * Real.sin (Real.pi * ((i.1.val + 1 : ℕ) : ℝ) / (n : ℝ))) ^ (2 * a) := by
      rintro ⟨l, p, s⟩
      have hl := l.isLt; have hp := p.isLt
      have hw : p.val + (l.val + 1) < n := by omega
      have hw1 : 1 ≤ l.val + 1 ∧ l.val + 1 < n := by omega
      have hE1 : windingEnergy n (bmap n ⟨l, (p, s)⟩) = 1 := energy_block (ell := l.val + 1) (a := p.val) hn hw1.1 hw s
      have hE2 : WW n (bmap n ⟨l, (p, s)⟩) = _ := WW_block (ell := l.val + 1) hn hw1 p s
      rw [if_pos hE1, hE2]
      have hB : 0 < 2 * (n : ℝ) * Real.sin (Real.pi * ((l.val + 1 : ℕ) : ℝ) / (n : ℝ)) := by
        have h1 := sk_pos n l
        have h2 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        unfold sk at h1; positivity
      rw [Real.log_pow, Real.rpow_def_of_pos hB, one_div, ← Real.exp_neg]
      congr 1; push_cast; ring
    rw [Finset.sum_congr rfl fun i _ => hb i]
    change ∑ i : (Σ l : Fin (n - 1), Fin (n - (l.val + 1)) × Bool), _ = _
    rw [Fintype.sum_sigma]
    unfold windingCoefficient
    refine Finset.sum_congr rfl fun l _ => ?_
    have hl := l.isLt
    simp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast; ring
  · intro m hm
    rw [Function.mem_support] at hm
    have h1 : windingEnergy n m = 1 := by by_contra h; rw [if_neg h] at hm; exact hm rfl
    obtain ⟨ell, h2, h3, p, s, rfl⟩ := energy_one hn m h1
    obtain ⟨l, rfl⟩ : ∃ l, ell = l + 1 := ⟨ell - 1, by omega⟩
    exact ⟨⟨⟨l, by omega⟩, (p, s)⟩, rfl⟩

theorem theta_first {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x => (theta0 (a • gammaMatrix n x) - 1) / x ^ a) (nhdsWithin 0 (Ioi 0)) (𝓝 (windingCoefficient n a)) := by
  classical
  have hs : SymW n (fun _ => 1) := fun _ _ _ => rfl
  have hp : ∀ k, 1 ≤ k → k < n → (0 : ℝ) < (fun _ : ℕ => (1 : ℝ)) k := fun _ _ _ => one_pos
  have hPD := kernel_PD hs hp
  let Q1 : (Fin (n - 1) → ℤ) → ℝ := fun m => quadratic (periodKernel n (n - 1) (fun _ => 1)) (fun j => (m j : ℝ))
  have hQ1 : ∀ m, Q1 m = 2 / (n : ℝ) * ∑ k : Fin (n - 1), sk n k * qk n k (fun j => (m j : ℝ)) := by
    intro m; simp only [Q1]; rw [kq]; simp only [mul_one]
  have hQ1n : ∀ m, 0 ≤ Q1 m := fun m => by
    rw [hQ1]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => mul_nonneg (sk_pos n k).le (qk_nonneg _ _ _))
  have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨k0, hk0⟩ := Finite.exists_min (sk n)
  set d := sk n k0 with hd
  have hd0 : 0 < d := sk_pos n k0
  have hE : ∀ m : Fin (n - 1) → ℤ, d * Q1 m ≤ windingEnergy n m := by
    intro m
    rw [hQ1, energy_qk hn, mul_left_comm, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hk0 k) (sk_pos n k).le) (qk_nonneg _ _ _)
  -- uniform bound of the regular parts
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi 0), ∀ k : Fin (n - 1), |Real.pi * rho n x k| ≤ M := by
    have h1 : ∀ k : Fin (n - 1), ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi 0), |Real.pi * rho n x k| ≤ B := by
      intro k
      have h := ((rho_lim k).const_mul Real.pi).abs
      refine ⟨_, ?_, h.eventually (eventually_le_nhds (lt_add_one _))⟩
      positivity
    choose B hB0 hB using h1
    refine ⟨∑ k, B k, Finset.sum_nonneg fun k _ => hB0 k, ?_⟩
    rw [Filter.eventually_all]
    intro k
    filter_upwards [hB k] with x hx
    exact hx.trans (Finset.single_le_sum (fun k _ => hB0 k) (Finset.mem_univ k))
  have hrr : ∀ x, (∀ k : Fin (n - 1), |Real.pi * rho n x k| ≤ M) → ∀ m, |rr n x m| ≤ M * Q1 m := by
    intro x hx m
    rw [hQ1]; unfold rr
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / n), mul_left_comm, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)) (by positivity)
    rw [abs_mul, abs_mul, abs_of_nonneg (qk_nonneg _ _ _), abs_of_pos (sk_pos n k)]
    calc sk n k * |Real.pi * rho n x k| * qk n k (fun j => (m j : ℝ)) ≤ sk n k * M * qk n k (fun j => (m j : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hx k) (sk_pos n k).le) (qk_nonneg _ _ _)
      _ = _ := by ring
  set C0 := (a * M + 1) / d with hC0
  have hlog := Real.tendsto_log_nhdsGT_zero
  have hbsum : Summable (fun m : Fin (n - 1) → ℤ => Real.exp C0 * Real.exp (-Q1 m)) := by
    refine Summable.mul_left _ ((hPD.smul (inv_pos.2 Real.pi_pos)).theta_summable.congr fun m => ?_)
    unfold thetaTerm
    congr 1
    have : quadratic (Real.pi⁻¹ • periodKernel n (n - 1) (fun _ => 1)) (fun r => (m r : ℝ)) = Real.pi⁻¹ * Q1 m := by
      simp only [Q1, quadratic, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [this]; have := Real.pi_pos.ne'; field_simp
  have hE0 : windingEnergy n 0 = 0 := by simp [windingEnergy]
  have main : Tendsto (fun x => ∑' m : Fin (n - 1) → ℤ, if m = 0 then 0 else thetaTerm (a • gammaMatrix n x) m / x ^ a)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (windingCoefficient n a)) := by
    rw [← limit_sum hn a]
    refine tendsto_tsum_of_dominated_convergence hbsum (fun m => ?_) ?_
    · by_cases hm : m = 0
      · subst hm; rw [hE0]; simp [tendsto_const_nhds]
      · simp only [if_neg hm]
        have hge := energy_ge hn m hm
        have hrl := (rr_lim m).const_mul a
        by_cases h1 : windingEnergy n m = 1
        · rw [if_pos h1]
          have h2 : Tendsto (fun x => Real.exp (-(a * rr n x m))) (nhdsWithin 0 (Ioi 0)) (𝓝 (Real.exp (a * WW n m))) := by
            have h3 := (Real.continuous_exp.tendsto _).comp hrl.neg
            rwa [show -(a * -WW n m) = a * WW n m by ring] at h3
          refine h2.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with x hx
          rw [term_eq hn hx, h1]; congr 1; push_cast; ring
        · rw [if_neg h1]
          have hE2 : (2 : ℝ) ≤ windingEnergy n m := by exact_mod_cast (by omega : (2 : ℤ) ≤ windingEnergy n m)
          have h2 : Tendsto (fun x => a * ((windingEnergy n m : ℝ) - 1) * Real.log x + -(a * rr n x m)) (nhdsWithin 0 (Ioi 0)) atBot :=
            (hlog.const_mul_atBot (mul_pos ha (by linarith))).atBot_add hrl.neg
          refine (Real.tendsto_exp_atBot.comp h2).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with x hx
          rw [term_eq hn hx]; rfl
    · have hL : ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi 0), Real.log x ≤ -(2 * (a * M + 1) / (a * d)) := hlog.eventually_le_atBot _
      filter_upwards [hM, hL, self_mem_nhdsWithin] with x hx1 hx2 hx3 m
      by_cases hm : m = 0
      · rw [if_pos hm, norm_zero]; positivity
      · rw [if_neg hm, term_eq hn hx3, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
        apply Real.exp_le_exp.2
        have hge := energy_ge hn m hm
        have h1 := hrr x hx1 m
        have h2 := neg_abs_le (rr n x m)
        have h3 : -(a * rr n x m) ≤ a * M * Q1 m := by nlinarith
        have h4 := hE m
        have hq := hQ1n m
        by_cases h5 : windingEnergy n m = 1
        · rw [h5] at h4 ⊢
          push_cast at h4 ⊢
          have h6 : Q1 m ≤ 1 / d := by rw [le_div_iff₀ hd0]; linarith
          have h7 : (a * M + 1) * Q1 m ≤ C0 := by
            rw [hC0, div_eq_mul_one_div]
            exact mul_le_mul_of_nonneg_left h6 (by positivity)
          linarith
        · have hE2 : (2 : ℝ) ≤ windingEnergy n m := by exact_mod_cast (by omega : (2 : ℤ) ≤ windingEnergy n m)
          have hC : 0 ≤ C0 := by positivity
          have h8 : a * ((windingEnergy n m : ℝ) - 1) * Real.log x ≤ a * (d * Q1 m / 2) * -(2 * (a * M + 1) / (a * d)) := by
            have h9 : d * Q1 m / 2 ≤ (windingEnergy n m : ℝ) - 1 := by linarith
            have h10 : 0 ≤ 2 * (a * M + 1) / (a * d) := by positivity
            calc a * ((windingEnergy n m : ℝ) - 1) * Real.log x ≤ a * ((windingEnergy n m : ℝ) - 1) * -(2 * (a * M + 1) / (a * d)) :=
                  mul_le_mul_of_nonneg_left hx2 (mul_nonneg ha.le (by linarith))
              _ ≤ _ := by
                have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h9 ha.le) h10
                linarith
          have h11 : a * (d * Q1 m / 2) * -(2 * (a * M + 1) / (a * d)) = -((a * M + 1) * Q1 m) := by field_simp
          rw [h11] at h8
          linarith
  refine main.congr' ?_
  have h4 : ∀ᶠ x : ℝ in nhdsWithin 0 (Ioi 0), x < 1 := nhdsWithin_le_nhds (eventually_lt_nhds one_pos)
  filter_upwards [self_mem_nhdsWithin, h4] with x h0 h1
  have hsum := ((gamma_PD n ⟨h0, h1⟩).smul ha).theta_summable
  have h1s : HasSum (fun m : Fin (n - 1) → ℤ => if m = 0 then (1 : ℝ) else 0) 1 := by
    simpa using hasSum_ite_eq (0 : Fin (n - 1) → ℤ) (1 : ℝ)
  have h2 := (hsum.hasSum.sub h1s).div_const (x ^ a)
  unfold theta0
  rw [← h2.tsum_eq]
  refine tsum_congr fun m => ?_
  by_cases hm : m = 0
  · subst hm; simp [thetaTerm, quadratic]
  · rw [if_neg hm, if_neg hm, sub_zero]

theorem theta_higher {n : ℕ} (hn : 2 ≤ n) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun x => (theta0 (b • gammaMatrix n x) - 1) / x ^ a) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  have h1 := theta_first hn (ha.trans hab)
  have h2 : Tendsto (fun x : ℝ => x ^ (b - a)) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (b - a) (Or.inr (by linarith))).tendsto
    rw [Real.zero_rpow (by linarith)] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h3 := h1.mul h2
  rw [mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : (0 : ℝ) < x := hx
  rw [Real.rpow_sub hx0]
  have := (Real.rpow_pos_of_pos hx0 a).ne'; have := (Real.rpow_pos_of_pos hx0 b).ne'
  field_simp

theorem coef_eq {n : ℕ} (hn : 2 ≤ n) (a : ℝ) : windingCoefficient n a =
      2 * (1 / (4 * (n : ℝ) ^ 2)) ^ a * (n : ℝ) * replicaP n a := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  unfold windingCoefficient replicaP
  rw [← Equiv.sum_comp Fin.revPerm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := k.isLt
  have hv : (Fin.revPerm k).val + 1 = n - (k.val + 1) := by simp [Fin.val_rev]; omega
  have hc : (((Fin.revPerm k).val + 1 : ℕ) : ℝ) = n - ((k.val + 1 : ℕ) : ℝ) := by
    rw [hv, Nat.cast_sub (by omega)]
  have hs := sk_pos n k
  have e1 : Real.sin (Real.pi * ((n : ℝ) - ((k.val + 1 : ℕ) : ℝ)) / (n : ℝ)) = sk n k := by
    unfold sk; rw [← Real.sin_pi_sub]; congr 1; field_simp; ring
  have e2 : Real.sin (Real.pi * (((k.val + 1 : ℕ) : ℝ) / n)) = sk n k := by unfold sk; rw [mul_div_assoc]
  rw [hc, e1]
  simp only
  rw [e2]
  have h2n : (0 : ℝ) < 2 * n := by positivity
  rw [Real.mul_rpow h2n.le hs.le, Real.rpow_mul h2n.le 2 a, show (2 * (n : ℝ)) ^ (2 : ℝ) = 4 * (n : ℝ) ^ 2 by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; push_cast; ring]
  rw [Real.div_rpow one_pos.le (by positivity), Real.one_rpow]
  have h3 : (0 : ℝ) < (4 * (n : ℝ) ^ 2) ^ a := Real.rpow_pos_of_pos (by positivity) _
  have h4 : 0 < sk n k ^ (2 * a) := Real.rpow_pos_of_pos hs _
  field_simp
  ring

theorem solution (n : ℕ) (hn : 2 ≤ n) (eta : ℝ)
    (heta : 0 < eta) (hne : eta ≠ 1) :
    let alpha := min eta eta⁻¹
    Tendsto (fun x : ℝ => (replicaFactor n eta x - 1) / x ^ alpha)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (windingCoefficient n alpha)) ∧
    windingCoefficient n alpha =
      2 * (1 / (4 * (n : ℝ) ^ 2)) ^ alpha * (n : ℝ) * replicaP n alpha := by
  intro al
  refine ⟨?_, coef_eq hn al⟩
  have hal : 0 < al ∧ al < 1 ∧ ∀ x, replicaFactor n eta x = replicaFactor n al x := by
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 : 1 < eta⁻¹ := (one_lt_inv₀ heta).2 h
      have : al = eta := min_eq_left (by linarith)
      rw [this]; exact ⟨heta, h, fun _ => rfl⟩
    · have h1 : eta⁻¹ < 1 := inv_lt_one_of_one_lt₀ h
      have : al = eta⁻¹ := min_eq_right (by linarith)
      rw [this]
      refine ⟨inv_pos.2 heta, h1, fun x => ?_⟩
      unfold replicaFactor; rw [inv_inv, mul_comm (theta0 (eta • _))]
  obtain ⟨h0, h1, hR⟩ := hal
  simp_rw [hR]
  have key : ∀ t : ℝ, 0 < t → Tendsto (fun z => theta0 (t • gammaMatrix n z)) (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
    intro t ht
    simp_rw [gamma_eq, kernel_smul]
    exact theta_tendsto_one n (fun z k => t * wt n z k) fun k h1 h2 =>
      (hratio_tendsto (frac_mem h1 h2)).const_mul_atTop ht
  have h2 : 1 < al⁻¹ := (one_lt_inv₀ h0).2 h1
  have l1 := theta_first hn h0
  have l2 := theta_higher hn h0 (h1.trans h2)
  have l3 := theta_higher hn h0 h1
  have k2 := key al⁻¹ (by linarith)
  have k3 := key 1 one_pos
  simp only [one_smul] at l3 k3
  have h := (((l1.mul k2).add l2).sub (l3.mul (k3.add_const 1))).div (k3.pow 2) (by norm_num)
  simp only [mul_one, add_zero, zero_mul, sub_zero, one_pow, div_one] at h
  refine h.congr' ?_
  have h4 : ∀ᶠ x : ℝ in nhdsWithin 0 (Ioi 0), x < 1 := nhdsWithin_le_nhds (eventually_lt_nhds one_pos)
  filter_upwards [self_mem_nhdsWithin, h4] with x hx0 hx1
  have hx0' : (0 : ℝ) < x := hx0
  have hp := (gamma_PD n ⟨hx0', hx1⟩).theta_pos
  have hxa := (Real.rpow_pos_of_pos hx0' al).ne'
  unfold replicaFactor
  simp only [Pi.div_apply, Pi.pow_apply]
  field_simp
  ring
