import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P21

noncomputable section

open scoped Matrix ComplexConjugate

open Filter

open QAlgorithms

open QAlgorithms.Papers.Independent.Intakethird100.P21

open QAlgorithms.Papers.Independent.Information100.P03
  (PureEnsemble convexRoof pureConcurrence concurrence SchmidtData schmidtVector)

attribute [local instance] Classical.propDecidable Classical.decEq

namespace Me9

/-! ### Scalar optimisation -/

/-- shorthand amplitudes -/
def U (F : ℝ) : ℝ := Real.sqrt F
def V (d : ℕ) (F : ℝ) : ℝ := Real.sqrt ((1 - F) / ((d : ℝ) - 1))

lemma dcast {d : ℕ} (hd : 2 ≤ d) : (2 : ℝ) ≤ d := by exact_mod_cast hd

lemma U_nonneg (F : ℝ) : 0 ≤ U F := Real.sqrt_nonneg _
lemma V_nonneg (d : ℕ) (F : ℝ) : 0 ≤ V d F := Real.sqrt_nonneg _

lemma U_sq {F : ℝ} (h : 0 ≤ F) : U F ^ 2 = F := Real.sq_sqrt h

lemma V_sq {d : ℕ} (hd : 2 ≤ d) {F : ℝ} (h : F ≤ 1) :
    ((d : ℝ) - 1) * V d F ^ 2 = 1 - F := by
  have := dcast hd
  have h1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  rw [V, Real.sq_sqrt (div_nonneg (by linarith) h1.le)]
  field_simp

lemma UV_one {d : ℕ} (hd : 2 ≤ d) {F : ℝ} (h0 : 0 ≤ F) (h : F ≤ 1) :
    U F ^ 2 + ((d : ℝ) - 1) * V d F ^ 2 = 1 := by
  rw [V_sq hd h, U_sq h0]; ring

lemma V_le_U {d : ℕ} (hd : 2 ≤ d) {F : ℝ} (h0 : 1 / (d : ℝ) ≤ F) : V d F ≤ U F := by
  have := dcast hd
  have h1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  apply Real.sqrt_le_sqrt
  rw [div_le_iff₀ h1]
  rw [div_le_iff₀ (by linarith)] at h0
  nlinarith

lemma V_lt_U {d : ℕ} (hd : 2 ≤ d) {F : ℝ} (h0 : 1 / (d : ℝ) < F) : V d F < U F := by
  have := dcast hd
  have h1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hF : 0 < F := lt_trans (by positivity) h0
  refine (Real.sqrt_lt_sqrt_iff_of_pos hF).2 ?_
  rw [div_lt_iff₀ h1]
  rw [div_lt_iff₀ (by linarith)] at h0
  nlinarith

lemma large_eq {d : ℕ} (hd : 2 ≤ d) {F : ℝ} :
    minimizingLargeAmplitude d F = (U F + ((d : ℝ) - 1) * V d F) / Real.sqrt d := by
  have := dcast hd
  have h1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have e : ((d : ℝ) - 1) * (1 - F) / d = ((d : ℝ) - 1) ^ 2 * ((1 - F) / ((d : ℝ) - 1)) / d := by
    field_simp
  rw [minimizingLargeAmplitude, e, Real.sqrt_div' _ (by linarith), Real.sqrt_div' _ (by linarith),
    Real.sqrt_mul (by positivity), Real.sqrt_sq h1.le, U, V]
  ring

lemma small_eq {d : ℕ} (hd : 2 ≤ d) {F : ℝ} :
    minimizingSmallAmplitude d F = (U F - V d F) / Real.sqrt d := by
  have := dcast hd
  have h1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have e : (1 - F) / ((d : ℝ) * ((d : ℝ) - 1)) = ((1 - F) / ((d : ℝ) - 1)) / d := by
    field_simp
  rw [minimizingSmallAmplitude, e, Real.sqrt_div' _ (by linarith), Real.sqrt_div' _ (by linarith),
    U, V]
  ring

lemma sqrtd4 (d : ℕ) : Real.sqrt d ^ 4 = (d : ℝ) ^ 2 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Nat.cast_nonneg d)]

lemma q_uv0 {d : ℕ} (hd : 2 ≤ d) (F : ℝ) :
    explicitQ d F = 2 * (1 - ((U F + ((d : ℝ) - 1) * V d F) ^ 4 +
      ((d : ℝ) - 1) * (U F - V d F) ^ 4) / (d : ℝ) ^ 2) := by
  have := dcast hd
  rw [explicitQ, large_eq hd, small_eq hd, div_pow, div_pow, sqrtd4]
  ring

/-- the factorised quartic form of the profile -/
def Qf (n u v : ℝ) : ℝ := 2 * n * (u - v) ^ 2 * (2 * n * v ^ 2 + u ^ 2 + 2 * u * v - v ^ 2) / (n + 1)

/-- its derivative along the ellipse -/
def Q1f (n u v : ℝ) : ℝ := 4 * (u - v) * (n * v + u) * (n * v + 2 * u - v) / (u * (n + 1))

def Q2f (n u v : ℝ) : ℝ :=
  -2 * (3 * (n - 1) * u ^ 4 + 2 * (n ^ 2 - 6 * n + 1) * u ^ 3 * v
    - 6 * n * (n - 1) * u ^ 2 * v ^ 2 - n ^ 2 * (n - 1) * v ^ 4) / (n * u ^ 3 * v * (n + 1))

def Q3f (n u v : ℝ) : ℝ := -3 * (n - 1) / (n ^ 2 * u ^ 5 * v ^ 3 * (n + 1))

lemma q_uv {d : ℕ} (hd : 2 ≤ d) {F : ℝ} (h0 : 0 ≤ F) (h1 : F ≤ 1) :
    explicitQ d F = Qf ((d : ℝ) - 1) (U F) (V d F) := by
  have := dcast hd
  have h := UV_one hd h0 h1
  rw [q_uv0 hd, Qf]
  generalize U F = u at *
  generalize V d F = v at *
  have hd' : (d : ℝ) = ((d : ℝ) - 1) + 1 := by ring
  generalize (d : ℝ) - 1 = n at *
  rw [hd'] at this ⊢
  have hn : n + 1 ≠ 0 := by linarith
  have : (1 : ℝ) = (u ^ 2 + n * v ^ 2) ^ 2 := by rw [h]; ring
  have e : 2 * (1 - ((u + n * v) ^ 4 + n * (u - v) ^ 4) / (n + 1) ^ 2)
     = 2 * ((u ^ 2 + n * v ^ 2) ^ 2 - ((u + n * v) ^ 4 + n * (u - v) ^ 4) / (n + 1) ^ 2) := by
    rw [← this]
  rw [e]
  field_simp
  ring

lemma U_pos {F : ℝ} (h : 0 < F) : 0 < U F := Real.sqrt_pos.2 h
lemma V_pos {d : ℕ} (hd : 2 ≤ d) {F : ℝ} (h : F < 1) : 0 < V d F := by
  have := dcast hd
  exact Real.sqrt_pos.2 (div_pos (by linarith) (by linarith))

lemma hasDerivAt_U {F : ℝ} (h : 0 < F) : HasDerivAt U (1 / (2 * U F)) F :=
  Real.hasDerivAt_sqrt h.ne'

lemma hasDerivAt_V {d : ℕ} (hd : 2 ≤ d) {F : ℝ} (h : F < 1) :
    HasDerivAt (V d) (-1 / (2 * ((d : ℝ) - 1) * V d F)) F := by
  have := dcast hd
  have h1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have h2 : HasDerivAt (fun x : ℝ => (1 - x) / ((d : ℝ) - 1)) (-1 / ((d : ℝ) - 1)) F := by
    simpa using ((hasDerivAt_id F).const_sub 1).div_const ((d : ℝ) - 1)
  have h3 := h2.sqrt (div_pos (by linarith) h1).ne'
  refine h3.congr_deriv ?_
  change -1 / ((d : ℝ) - 1) / (2 * V d F) = _
  rw [div_div]
  congr 1
  ring

lemma hasDerivAt_q {d : ℕ} (hd : 2 ≤ d) {F : ℝ} (h0 : 0 < F) (h1 : F < 1) :
    HasDerivAt (explicitQ d) (Q1f ((d : ℝ) - 1) (U F) (V d F)) F := by
  have hd2 := dcast hd
  have hU := hasDerivAt_U h0
  have hV := hasDerivAt_V hd h1
  have pU := U_pos h0
  have pV := V_pos hd h1
  have hd1 : (d : ℝ) ≠ 0 := by linarith
  have hn : (d : ℝ) - 1 ≠ 0 := by linarith
  have key := (((((hU.add (hV.const_mul ((d : ℝ) - 1))).pow 4).add
    (((hU.sub hV).pow 4).const_mul ((d : ℝ) - 1))).div_const ((d : ℝ) ^ 2)).const_sub 1).const_mul 2
  have hfun : explicitQ d = fun F => 2 * (1 - ((U F + ((d : ℝ) - 1) * V d F) ^ 4 +
      ((d : ℝ) - 1) * (U F - V d F) ^ 4) / (d : ℝ) ^ 2) := funext (q_uv0 hd)
  rw [hfun]
  refine HasDerivAt.congr_deriv key ?_
  simp only [Q1f, Pi.add_apply, Pi.sub_apply]
  generalize U F = u at *
  generalize V d F = v at *
  have hd' : (d : ℝ) = ((d : ℝ) - 1) + 1 := by ring
  generalize (d : ℝ) - 1 = n at *
  rw [hd'] at hd1 ⊢
  have := pU.ne'
  have := pV.ne'
  field_simp
  ring

lemma hasDerivAt_q1 {d : ℕ} (hd : 2 ≤ d) {F : ℝ} (h0 : 0 < F) (h1 : F < 1) :
    HasDerivAt (fun F => Q1f ((d : ℝ) - 1) (U F) (V d F)) (Q2f ((d : ℝ) - 1) (U F) (V d F)) F := by
  have hd2 := dcast hd
  have hU := hasDerivAt_U h0
  have hV := hasDerivAt_V hd h1
  have pU := U_pos h0
  have pV := V_pos hd h1
  have hd1 : (d : ℝ) - 1 + 1 ≠ 0 := by linarith
  have hn : (d : ℝ) - 1 ≠ 0 := by linarith
  have key := ((((hU.sub hV).const_mul 4).mul ((hV.const_mul ((d : ℝ) - 1)).add hU)).mul
    (((hV.const_mul ((d : ℝ) - 1)).add (hU.const_mul 2)).sub hV)).div
    (hU.mul_const ((d : ℝ) - 1 + 1)) (mul_ne_zero pU.ne' hd1)
  refine HasDerivAt.congr_deriv key ?_
  simp only [Q2f, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  generalize U F = u at *
  generalize V d F = v at *
  generalize (d : ℝ) - 1 = n at *
  have := pU.ne'
  have := pV.ne'
  field_simp
  ring

lemma hasDerivAt_q2 {d : ℕ} (hd : 2 ≤ d) {F : ℝ} (h0 : 0 < F) (h1 : F < 1) :
    HasDerivAt (fun F => Q2f ((d : ℝ) - 1) (U F) (V d F)) (Q3f ((d : ℝ) - 1) (U F) (V d F)) F := by
  have hd2 := dcast hd
  have hU := hasDerivAt_U h0
  have hV := hasDerivAt_V hd h1
  have pU := U_pos h0
  have pV := V_pos hd h1
  have h := UV_one hd h0.le h1.le
  have hd1 : (d : ℝ) - 1 + 1 ≠ 0 := by linarith
  have hn : (d : ℝ) - 1 ≠ 0 := by linarith
  set n := (d : ℝ) - 1 with hndef
  have key := (((((((hU.pow 4).const_mul (3 * (n - 1))).add
    (((hU.pow 3).const_mul (2 * (n ^ 2 - 6 * n + 1))).mul hV)).sub
    (((hU.pow 2).const_mul (6 * n * (n - 1))).mul (hV.pow 2))).sub
    ((hV.pow 4).const_mul (n ^ 2 * (n - 1))))).const_mul (-2)).div
    ((((hU.pow 3).const_mul n).mul hV).mul_const (n + 1))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hn (pow_ne_zero 3 pU.ne')) pV.ne') hd1)
  refine HasDerivAt.congr_deriv key ?_
  simp only [Q3f, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  clear_value n
  generalize U F = u at *
  generalize V d F = v at *
  have h1' : -3 * (n - 1) / (n ^ 2 * u ^ 5 * v ^ 3 * (n + 1)) =
    -3 * (n - 1) * (u ^ 2 + n * v ^ 2) ^ 3 / (n ^ 2 * u ^ 5 * v ^ 3 * (n + 1)) := by rw [h]; ring
  rw [h1']
  have := pU.ne'
  have := pV.ne'
  field_simp
  ring

/-- tangent line inequality before the breakpoint -/
lemma tangent_le {n u v u0 v0 : ℝ} (hn : 1 ≤ n) (hv : 0 ≤ v) (huv : v ≤ u) (hv0 : 0 ≤ v0)
    (huv0 : v0 ≤ u0) (hu0 : 0 < u0) (ht : (n - 1) * u0 ≤ 2 * n * v0)
    (h : u ^ 2 + n * v ^ 2 = 1) (h0 : u0 ^ 2 + n * v0 ^ 2 = 1) :
    Qf n u0 v0 + Q1f n u0 v0 * (u ^ 2 - u0 ^ 2) ≤ Qf n u v := by
  set R : ℝ := -2*n^3*v^2*v0^3 + n^2*u^2*u0*v0^2 - 2*n^2*u^2*v0^3 + 2*n^2*u*u0^2*v*v0
    - 4*n^2*u*u0*v*v0^2 + n^2*u0^3*v^2 - 6*n^2*u0^2*v^2*v0 + 2*n^2*v^2*v0^3 + 2*n*u^2*u0^2*v0
    - 6*n*u^2*u0*v0^2 + 2*n*u^2*v0^3 + 4*n*u*u0^3*v - 12*n*u*u0^2*v*v0 + 4*n*u*u0*v*v0^2
    - 6*n*u0^3*v^2 + 6*n*u0^2*v^2*v0 - 2*u^2*u0^2*v0 + u^2*u0*v0^2 - 4*u*u0^3*v
    + 2*u*u0^2*v*v0 + u0^3*v^2 with hR
  have hRle : R ≤ 0 := by
    obtain ⟨m, hm, rfl⟩ : ∃ m : ℝ, 0 ≤ m ∧ n = m + 1 := ⟨n - 1, by linarith, by ring⟩
    obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ u = v + r := ⟨u - v, by linarith, by ring⟩
    obtain ⟨x, y, hx, hy, rfl, rfl⟩ : ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ v0 = m * x + y ∧
        u0 = 2 * (m + 1) * x + y := by
      refine ⟨(u0 - v0) / (m + 2), v0 - m * ((u0 - v0) / (m + 2)), div_nonneg (by linarith)
        (by linarith), ?_, by ring, ?_⟩
      · have : (0:ℝ) < m + 2 := by linarith
        rw [sub_nonneg, mul_div_assoc', div_le_iff₀ this]
        nlinarith
      · have : m + 2 ≠ 0 := by linarith
        field_simp
        ring
    have : 0 ≤ -R := by
      rw [hR]
      ring_nf
      positivity
    linarith
  have key : Qf n u v - (Qf n u0 v0 + Q1f n u0 v0 * (u ^ 2 - u0 ^ 2)) =
      -2 * n * (u * v0 - u0 * v) ^ 2 * R / (u0 * (n + 1)) := by
    have e : Qf n u v - (Qf n u0 v0 + Q1f n u0 v0 * (u ^ 2 - u0 ^ 2)) =
       Qf n u v * (u0 ^ 2 + n * v0 ^ 2) ^ 2 - (Qf n u0 v0 * (u ^ 2 + n * v ^ 2) ^ 2 +
        Q1f n u0 v0 * (u ^ 2 * (u0 ^ 2 + n * v0 ^ 2) - u0 ^ 2 * (u ^ 2 + n * v ^ 2)) *
          (u ^ 2 + n * v ^ 2)) := by rw [h, h0]; ring
    rw [e, hR, Qf, Qf, Q1f]
    have : n + 1 ≠ 0 := by linarith
    field_simp
    ring
  have : 0 ≤ -2 * n * (u * v0 - u0 * v) ^ 2 * R / (u0 * (n + 1)) := by
    apply div_nonneg _ (by positivity)
    have : 0 ≤ 2 * n * (u * v0 - u0 * v) ^ 2 * (-R) := mul_nonneg (by positivity) (by linarith)
    linarith
  linarith

/-- chord inequality for the concurrence -/
lemma chord_le {n u v : ℝ} (hn : 1 ≤ n) (h : u ^ 2 + n * v ^ 2 = 1) :
    2 * (n + 1) / n * (u ^ 2 - 1 / (n + 1)) ^ 2 ≤ Qf n u v := by
  have hn1 : n + 1 ≠ 0 := by linarith
  have hn0 : n ≠ 0 := by linarith
  have e : u ^ 2 - 1 / (n + 1) = n * (u - v) * (u + v) / (n + 1) := by
    field_simp; linear_combination h
  have : Qf n u v - 2 * (n + 1) / n * (u ^ 2 - 1 / (n + 1)) ^ 2 =
      4 * n * (n - 1) * (u - v) ^ 2 * v ^ 2 / (n + 1) := by
    rw [e, Qf]; field_simp; ring
  have h2 : 0 ≤ 4 * n * (n - 1) * (u - v) ^ 2 * v ^ 2 / (n + 1) := by
    have : 0 ≤ n - 1 := by linarith
    positivity
  linarith

end Me9

namespace Me9

/-! ### The constrained fourth-moment maximum -/

/-- one large and `n` equal small amplitudes maximise the fourth moment -/
lemma fourth_moment_le {d : ℕ} {g e S : ℝ} (hd : 2 ≤ d)
    (he : 0 ≤ e) (hge : e ≤ g) (h1 : g + ((d : ℝ) - 1) * e = S)
    (h2 : g ^ 2 + ((d : ℝ) - 1) * e ^ 2 = 1) (x : Fin d → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hx1 : ∑ i, x i = S) (hx2 : ∑ i, x i ^ 2 = 1) :
    ∑ i, x i ^ 4 ≤ g ^ 4 + ((d : ℝ) - 1) * e ^ 4 := by
  have hd2 := dcast hd
  have hxg : ∀ i, x i ≤ g := by
    intro i
    have hcs : (∑ j ∈ Finset.univ.erase i, x j) ^ 2 ≤
        ((Finset.univ.erase i).card : ℝ) * ∑ j ∈ Finset.univ.erase i, x j ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hc : ((Finset.univ.erase i).card : ℝ) = (d : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by omega)]; simp
    have e1 : ∑ j ∈ Finset.univ.erase i, x j = S - x i := by
      rw [← hx1, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; ring
    have e2 : ∑ j ∈ Finset.univ.erase i, x j ^ 2 = 1 - x i ^ 2 := by
      rw [← hx2, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; ring
    rw [hc, e1, e2] at hcs
    by_contra hlt
    push Not at hlt
    have hh : (S - x i) ^ 2 - ((d : ℝ) - 1) * (1 - x i ^ 2) =
        (x i - g) * (d * (x i + g) - 2 * S) := by
      have : (S - g) ^ 2 = ((d : ℝ) - 1) * (1 - g ^ 2) := by
        rw [show 1 - g ^ 2 = ((d : ℝ) - 1) * e ^ 2 by linarith, ← h1]; ring
      linear_combination this
    have : 0 < (x i - g) * (d * (x i + g) - 2 * S) := by
      apply mul_pos (by linarith)
      have : S ≤ d * g := by rw [← h1]; nlinarith
      nlinarith
    linarith
  have hp : ∀ i, (x i - g) * (x i - e) ^ 2 * (x i + g + 2 * e) ≤ 0 := by
    intro i
    have a1 : x i - g ≤ 0 := by linarith [hxg i]
    have a2 : 0 ≤ (x i - e) ^ 2 * (x i + g + 2 * e) :=
      mul_nonneg (sq_nonneg _) (by linarith [hx i])
    have := mul_nonpos_of_nonpos_of_nonneg a1 a2
    linarith [this, mul_assoc (x i - g) ((x i - e) ^ 2) (x i + g + 2 * e)]
  have hs : ∑ i, (x i - g) * (x i - e) ^ 2 * (x i + g + 2 * e) ≤ 0 :=
    Finset.sum_nonpos fun i _ => hp i
  have hexp : ∑ i, (x i - g) * (x i - e) ^ 2 * (x i + g + 2 * e) =
      ∑ i, x i ^ 4 - (g ^ 2 + 2 * g * e + 3 * e ^ 2) * 1 +
        (2 * e ^ 3 + 2 * e * g ^ 2 + 4 * g * e ^ 2) * S - d * (e ^ 2 * (g ^ 2 + 2 * g * e)) := by
    rw [← hx2, ← hx1]
    have : (d : ℝ) * (e ^ 2 * (g ^ 2 + 2 * g * e)) =
        ∑ _i : Fin d, (e ^ 2 * (g ^ 2 + 2 * g * e)) := by simp
    rw [this, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hexp, ← h1] at hs
  nlinarith [h2, hs, congrArg (fun z => (g ^ 2 + 2 * g * e + 3 * e ^ 2) * z) h2]

lemma sum_fin_ite {d : ℕ} (hd : 2 ≤ d) (a b : ℝ) :
    ∑ i : Fin d, (if i.val = 0 then a else b) = a + ((d : ℝ) - 1) * b := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  rw [Fin.sum_univ_succ]
  simp

lemma small_nonneg {d : ℕ} (hd : 2 ≤ d) {F : ℝ} (h0 : 1 / (d : ℝ) ≤ F) :
    0 ≤ minimizingSmallAmplitude d F := by
  rw [small_eq hd]
  exact div_nonneg (by linarith [V_le_U hd h0]) (Real.sqrt_nonneg _)

lemma small_le_large {d : ℕ} (hd : 2 ≤ d) {F : ℝ} :
    minimizingSmallAmplitude d F ≤ minimizingLargeAmplitude d F := by
  have := dcast hd
  rw [small_eq hd, large_eq hd]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  nlinarith [V_nonneg d F]

lemma amp_sum {d : ℕ} (hd : 2 ≤ d) {F : ℝ} :
    minimizingLargeAmplitude d F + ((d : ℝ) - 1) * minimizingSmallAmplitude d F =
      Real.sqrt ((d : ℝ) * F) := by
  have h2 := dcast hd
  have h3 : (0:ℝ) < Real.sqrt d := Real.sqrt_pos.2 (by linarith)
  have h4 := Real.mul_self_sqrt (show (0:ℝ) ≤ d by linarith)
  rw [small_eq hd, large_eq hd, Real.sqrt_mul (by linarith)]
  change _ = Real.sqrt d * U F
  rw [div_add' _ _ _ h3.ne', div_eq_iff h3.ne']
  field_simp
  linear_combination (-U F) * h4

lemma amp_sq {d : ℕ} (hd : 2 ≤ d) {F : ℝ} (h0 : 0 ≤ F) (h1 : F ≤ 1) :
    minimizingLargeAmplitude d F ^ 2 + ((d : ℝ) - 1) * minimizingSmallAmplitude d F ^ 2 = 1 := by
  have h2 := dcast hd
  have h := UV_one hd h0 h1
  rw [small_eq hd, large_eq hd, div_pow, div_pow, Real.sq_sqrt (by linarith)]
  field_simp
  linear_combination (d : ℝ) * h

lemma inv_le {d : ℕ} (hd : 2 ≤ d) : (0:ℝ) < 1 / (d : ℝ) := by
  have := dcast hd
  positivity

/-- the minimizing probabilities as Schmidt data -/
def minMu {d : ℕ} (hd : 2 ≤ d) {F : ℝ} (hF : F ∈ Set.Icc (1 / (d : ℝ)) 1) :
    SchmidtProbabilities d where
  probability := minimizingProbabilities d F
  nonnegative := by
    intro i; unfold minimizingProbabilities; split_ifs <;> positivity
  total := by
    unfold minimizingProbabilities
    rw [sum_fin_ite hd, amp_sq hd ((inv_le hd).le.trans hF.1) hF.2]

lemma minMu_sqrt {d : ℕ} (hd : 2 ≤ d) {F : ℝ} (hF : F ∈ Set.Icc (1 / (d : ℝ)) 1) :
    ∑ k, Real.sqrt ((minMu hd hF).probability k) = Real.sqrt ((d : ℝ) * F) := by
  have : ∀ k : Fin d, Real.sqrt ((minMu hd hF).probability k) =
      if k.val = 0 then minimizingLargeAmplitude d F else minimizingSmallAmplitude d F := by
    intro k
    change Real.sqrt (minimizingProbabilities d F k) = _
    unfold minimizingProbabilities
    split_ifs
    · exact Real.sqrt_sq ((small_nonneg hd hF.1).trans (small_le_large hd))
    · exact Real.sqrt_sq (small_nonneg hd hF.1)
  simp only [this]
  rw [sum_fin_ite hd, amp_sum hd]

lemma minMu_cost {d : ℕ} (hd : 2 ≤ d) {F : ℝ} (hF : F ∈ Set.Icc (1 / (d : ℝ)) 1) :
    schmidtCost (minMu hd hF).probability = explicitQ d F := by
  change schmidtCost (minimizingProbabilities d F) = _
  unfold schmidtCost minimizingProbabilities explicitQ
  have : ∀ i : Fin d, (if i.val = 0 then minimizingLargeAmplitude d F ^ 2 else
      minimizingSmallAmplitude d F ^ 2) ^ 2 = if i.val = 0 then minimizingLargeAmplitude d F ^ 4
        else minimizingSmallAmplitude d F ^ 4 := by
    intro i; split_ifs <;> ring
  simp only [this]
  rw [sum_fin_ite hd]
  ring

lemma q_le_cost {d : ℕ} (hd : 2 ≤ d) {F : ℝ} (hF : F ∈ Set.Icc (1 / (d : ℝ)) 1)
    (mu : SchmidtProbabilities d)
    (h : ∑ k, Real.sqrt (mu.probability k) = Real.sqrt ((d : ℝ) * F)) :
    explicitQ d F ≤ schmidtCost mu.probability := by
  have := fourth_moment_le hd (small_nonneg hd hF.1) (small_le_large hd) (amp_sum hd)
    (amp_sq hd ((inv_le hd).le.trans hF.1) hF.2) (fun k => Real.sqrt (mu.probability k))
    (fun k => Real.sqrt_nonneg _) h
    (by simp only [Real.sq_sqrt (mu.nonnegative _)]; exact mu.total)
  have e : ∀ k, Real.sqrt (mu.probability k) ^ 4 = mu.probability k ^ 2 := by
    intro k
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (mu.nonnegative k)]
  simp only [e] at this
  unfold schmidtCost explicitQ
  linarith

lemma profile_isLeast {d : ℕ} (hd : 2 ≤ d) {F : ℝ} (hF : F ∈ Set.Icc (1 / (d : ℝ)) 1) :
    IsLeast (profileValues d F) (explicitQ d F) := by
  refine ⟨⟨minMu hd hF, minMu_sqrt hd hF, (minMu_cost hd hF).symm⟩, ?_⟩
  rintro v ⟨mu, h, rfl⟩
  exact q_le_cost hd hF mu h

lemma cst_eq {d : ℕ} (hd : 2 ≤ d) {F : ℝ} (hF : F ∈ Set.Icc (1 / (d : ℝ)) 1) :
    constrainedSchmidtTangle d F = explicitQ d F := (profile_isLeast hd hF).csInf_eq

end Me9

namespace Me9
open scoped ComplexOrder

/-! ### Singular value (Schmidt) decomposition -/

lemma inner_eq_sum {J : Type*} [Fintype J] (x y : EuclideanSpace ℂ J) :
    inner ℂ x y = ∑ j, (starRingEnd ℂ) (x j) * y j := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [RCLike.inner_apply, mul_comm]

/-- singular value decomposition of a wide matrix -/
lemma svd_le {a b : ℕ} (hab : a ≤ b) (M : Matrix (Fin a) (Fin b) ℂ) :
    ∃ (σ : Fin a → ℝ) (l : Fin a → EuclideanSpace ℂ (Fin a)) (r : Fin a → EuclideanSpace ℂ (Fin b)),
      (∀ k, 0 ≤ σ k) ∧ Orthonormal ℂ l ∧ Orthonormal ℂ r ∧
      ∀ i j, M i j = ∑ k, (σ k : ℂ) * (l k i * r k j) := by
  have hP : (M * Mᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose M
  set v := hP.isHermitian.eigenvectorBasis with hv
  set lam := hP.isHermitian.eigenvalues with hlam
  have hl0 : ∀ k, 0 ≤ lam k := hP.eigenvalues_nonneg
  let w : Fin a → EuclideanSpace ℂ (Fin b) := fun k => WithLp.toLp 2 fun j => ∑ i, (starRingEnd ℂ) (v k i) * M i j
  have hmul : ∀ k i, ∑ i', (M * Mᴴ) i i' * v k i' = lam k * v k i := by
    intro k i
    have := congrFun (hP.isHermitian.mulVec_eigenvectorBasis k) i
    simpa [Matrix.mulVec, dotProduct] using this
  have hww : ∀ k k', inner ℂ (w k) (w k') = if k = k' then (lam k : ℂ) else 0 := by
    intro k k'
    have h1 : inner ℂ (w k) (w k') = ∑ i', (starRingEnd ℂ) (v k' i') * ∑ i, (M * Mᴴ) i' i * v k i := by
      rw [inner_eq_sum]
      simp only [w, map_sum, map_mul, Complex.conj_conj, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [RCLike.star_def]
      ring
    have h2 := (orthonormal_iff_ite.1 v.orthonormal) k' k
    rw [h1]
    simp only [hmul]
    have h3 : ∑ i', (starRingEnd ℂ) (v k' i') * ((lam k : ℂ) * v k i') = lam k * inner ℂ (v k') (v k) := by
      rw [inner_eq_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h3, h2]
    by_cases hk : k = k'
    · simp [hk]
    · simp [hk, Ne.symm hk]
  have hcompl : ∀ i j, M i j = ∑ k, v k i * w k j := by
    intro i j
    have h1 : ∀ i', ∑ k, v k i * (starRingEnd ℂ) (v k i') = if i = i' then 1 else 0 := by
      intro i'
      have := v.sum_repr (EuclideanSpace.single i' (1 : ℂ))
      have := congrArg (fun z : EuclideanSpace ℂ (Fin a) => z i) this
      simp only [OrthonormalBasis.repr_apply_apply, inner_eq_sum] at this
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        EuclideanSpace.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true] at this
      rw [← this]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [w, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← Finset.sum_mul, h1]
    simp
  let r0 : Fin b → EuclideanSpace ℂ (Fin b) := fun j =>
    if h : j.val < a then ((Real.sqrt (lam ⟨j, h⟩) : ℂ)⁻¹) • w ⟨j, h⟩ else 0
  let s : Set (Fin b) := {j | ∃ h : j.val < a, lam ⟨j, h⟩ ≠ 0}
  have hr0 : Orthonormal ℂ (s.restrict r0) := by
    rw [orthonormal_iff_ite]
    rintro ⟨j, hj, hj'⟩ ⟨k, hk, hk'⟩
    change inner ℂ (r0 j) (r0 k) = _
    simp only [r0, hj, hk, dif_pos, inner_smul_left, inner_smul_right, hww,
      Subtype.mk.injEq, Fin.mk.injEq, Fin.val_inj]
    by_cases hjk : j = k
    · subst hjk
      simp only [if_true]
      have hp : Real.sqrt (lam ⟨j, hj⟩) ≠ 0 := (Real.sqrt_pos.2 (lt_of_le_of_ne (hl0 _) hj'.symm)).ne'
      have hq : ((lam ⟨j, hj⟩ : ℝ) : ℂ) = (Real.sqrt (lam ⟨j, hj⟩) : ℂ) * Real.sqrt (lam ⟨j, hj⟩) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hl0 _)]
      rw [map_inv₀, Complex.conj_ofReal]
      have hp' : ((Real.sqrt (lam ⟨j, hj⟩) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp
      generalize ((Real.sqrt (lam ⟨j, hj⟩) : ℝ) : ℂ) = z at *
      rw [hq]
      field_simp
    · simp [hjk]
  obtain ⟨B, hB⟩ := hr0.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨fun k => Real.sqrt (lam k), fun k => v k, fun k => B (Fin.castLE hab k),
    fun k => Real.sqrt_nonneg _, v.orthonormal,
    B.orthonormal.comp _ (Fin.castLE_injective hab), ?_⟩
  intro i j
  rw [hcompl]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hwk : w k = (Real.sqrt (lam k) : ℂ) • B (Fin.castLE hab k) := by
    by_cases hk : lam k = 0
    · have : inner ℂ (w k) (w k) = 0 := by rw [hww]; simp [hk]
      rw [inner_self_eq_zero.1 this, hk]; simp
    · have hmem : Fin.castLE hab k ∈ s := ⟨k.isLt, hk⟩
      rw [hB _ hmem]
      have hp : Real.sqrt (lam k) ≠ 0 := (Real.sqrt_pos.2 (lt_of_le_of_ne (hl0 _) (Ne.symm hk))).ne'
      have hp' : ((Real.sqrt (lam k) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp
      simp only [r0, Fin.val_castLE, k.isLt, dif_pos, Fin.eta]
      rw [smul_smul, mul_inv_cancel₀ hp', one_smul]
  rw [hwk]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- the coefficient matrix of a bipartite vector -/
def mat {I J : Type*} (psi : EuclideanSpace ℂ (I × J)) : Matrix I J ℂ :=
  Matrix.of fun i j => psi (i, j)

lemma traceRight_pure {I J : Type*} [Fintype I] [Fintype J] (psi : EuclideanSpace ℂ (I × J)) :
    traceRight (pureDensity psi) = mat psi * (mat psi)ᴴ := by
  ext i j
  simp [traceRight, pureDensity, mat, Matrix.mul_apply]

lemma pureTangle_eq {I J : Type*} [Fintype I] [Fintype J] (psi : EuclideanSpace ℂ (I × J)) :
    pureTangle psi = 2 * (1 - (mat psi * (mat psi)ᴴ * (mat psi * (mat psi)ᴴ)).trace.re) := by
  rw [pureTangle, marginalTangle, traceRight_pure]

lemma pureConcurrence_eq {I J : Type*} [Fintype I] [Fintype J] (psi : EuclideanSpace ℂ (I × J)) :
    pureConcurrence psi = Real.sqrt (pureTangle psi) := rfl

lemma isState_iff_sum {I : Type*} [Fintype I] (psi : EuclideanSpace ℂ I) :
    IsState psi ↔ ∑ i, ‖psi i‖ ^ 2 = 1 := by
  rw [IsState, EuclideanSpace.norm_eq, Real.sqrt_eq_one]

lemma trace_pure {I : Type*} [Fintype I] {psi : EuclideanSpace ℂ I} (h : IsState psi) :
    (pureDensity psi).trace = 1 := by
  rw [isState_iff_sum] at h
  simp only [Matrix.trace, Matrix.diag, pureDensity, Matrix.of_apply, Complex.mul_conj]
  rw [← Complex.ofReal_sum]
  simp only [Complex.normSq_eq_norm_sq, h, Complex.ofReal_one]

/-- purity of a vector with a Schmidt expansion over an arbitrary finite index -/
lemma purity_schmidt {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] [DecidableEq K]
    (σ : K → ℝ) (l : K → EuclideanSpace ℂ I) (r : K → EuclideanSpace ℂ J)
    (hl : Orthonormal ℂ l) (hr : Orthonormal ℂ r) (M : Matrix I J ℂ)
    (hM : ∀ i j, M i j = ∑ k, (σ k : ℂ) * (l k i * r k j)) :
    (M * Mᴴ).trace.re = ∑ k, σ k ^ 2 ∧ (M * Mᴴ * (M * Mᴴ)).trace.re = ∑ k, σ k ^ 4 := by
  let L : Matrix I K ℂ := Matrix.of fun i k => l k i
  let R : Matrix K J ℂ := Matrix.of fun k j => r k j
  let D : Matrix K K ℂ := Matrix.diagonal fun k => (σ k : ℂ)
  have hL : Lᴴ * L = 1 := by
    ext k k'
    have := (orthonormal_iff_ite.1 hl) k k'
    rw [inner_eq_sum] at this
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, L, Matrix.of_apply, Matrix.one_apply,
      RCLike.star_def]
    exact this
  have hR : R * Rᴴ = 1 := by
    ext k k'
    have := (orthonormal_iff_ite.1 hr) k' k
    rw [inner_eq_sum] at this
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, R, Matrix.of_apply, Matrix.one_apply,
      RCLike.star_def, eq_comm (a := k)]
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hMe : M = L * D * R := by
    ext i j
    rw [hM, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [D, Matrix.mul_diagonal, L, R, Matrix.of_apply]
    ring
  have hD : Dᴴ = D := by
    ext k k'
    simp only [D, Matrix.diagonal_conjTranspose]
    congr 1
    ext k; simp
  have h1 : M * Mᴴ = L * (D * D) * Lᴴ := by
    rw [hMe, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hD]
    calc L * D * R * (Rᴴ * (D * Lᴴ)) = L * D * (R * Rᴴ) * (D * Lᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hR]; simp only [Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one]
  constructor
  · rw [h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hL, Matrix.one_mul]
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_re, sq]
  · have : M * Mᴴ * (M * Mᴴ) = L * (D * D * (D * D)) * Lᴴ := by
      rw [h1]
      calc L * (D * D) * Lᴴ * (L * (D * D) * Lᴴ) = L * (D * D) * (Lᴴ * L) * ((D * D) * Lᴴ) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hL]; simp only [Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one]
    rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hL, Matrix.one_mul]
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring

lemma trace_mat {I J : Type*} [Fintype I] [Fintype J] (psi : EuclideanSpace ℂ (I × J)) :
    (mat psi * (mat psi)ᴴ).trace = (pureDensity psi).trace := by
  rw [← traceRight_pure]
  simp only [Matrix.trace, Matrix.diag, traceRight, Matrix.of_apply, Fintype.sum_prod_type]

lemma mat_act {I J : Type*} [Fintype I] [Fintype J] (A : Matrix I I ℂ) (B : Matrix J J ℂ)
    (psi : EuclideanSpace ℂ (I × J)) :
    mat (act (Matrix.kronecker A B) psi) = A * mat psi * Bᵀ := by
  ext i j
  simp only [mat, act, Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.transpose_apply, Fintype.sum_prod_type, Matrix.kronecker, Matrix.kroneckerMap_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma pureTangle_act {a b : ℕ} (U : Matrix.unitaryGroup (Fin a) ℂ) (V : Matrix.unitaryGroup (Fin b) ℂ)
    (psi : EuclideanSpace ℂ (Fin a × Fin b)) :
    pureTangle (act (Matrix.kronecker (U : Matrix (Fin a) (Fin a) ℂ)
      (V : Matrix (Fin b) (Fin b) ℂ)) psi) = pureTangle psi := by
  have hU : (U : Matrix (Fin a) (Fin a) ℂ)ᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.1 U.2
  have hV : (V : Matrix (Fin b) (Fin b) ℂ)ᵀ * ((V : Matrix (Fin b) (Fin b) ℂ)ᵀ)ᴴ = 1 := by
    have : (V : Matrix (Fin b) (Fin b) ℂ)ᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.1 V.2
    have := congrArg Matrix.transpose this
    rw [Matrix.transpose_mul, Matrix.transpose_one] at this
    rw [← this]; rfl
  rw [pureTangle_eq, pureTangle_eq, mat_act]
  generalize mat psi = M
  generalize (U : Matrix (Fin a) (Fin a) ℂ) = A at *
  generalize (V : Matrix (Fin b) (Fin b) ℂ)ᵀ = B at *
  have h1 : A * M * B * (A * M * B)ᴴ = A * (M * Mᴴ) * Aᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc A * M * B * (Bᴴ * (Mᴴ * Aᴴ)) = A * M * (B * Bᴴ) * (Mᴴ * Aᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV]; simp only [Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one]
  have h2 : A * (M * Mᴴ) * Aᴴ * (A * (M * Mᴴ) * Aᴴ) = A * (M * Mᴴ * (M * Mᴴ)) * Aᴴ := by
    calc _ = A * (M * Mᴴ) * (Aᴴ * A) * ((M * Mᴴ) * Aᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU]; simp only [Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one]
  rw [h1, h2, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

/-! ### Overlap with the reference vector -/

lemma ref_apply {d : ℕ} (hd : 0 < d) (p : Fin d × Fin d) :
    isotropicReferenceVector d p = if p.1 = p.2 then ((Real.sqrt d)⁻¹ : ℂ) else 0 := by
  simp [isotropicReferenceVector, hd, finiteMaxEntangled]

lemma sqrt_inv_sq (d : ℕ) : ((Real.sqrt d : ℂ))⁻¹ * ((Real.sqrt d : ℂ))⁻¹ = (d : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg d)]
  simp

lemma overlap_eq {d : ℕ} (hd : 0 < d) (rho : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    maximallyEntangledOverlap rho = (∑ i, ∑ j, rho (i, i) (j, j)).re / d := by
  have h1 : (pureDensity (isotropicReferenceVector d) * rho).trace =
      (d : ℂ)⁻¹ * ∑ i, ∑ j, rho (i, i) (j, j) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureDensity, Matrix.of_apply,
      ref_apply hd, Fintype.sum_prod_type, apply_ite conj, map_zero, map_inv₀, Complex.conj_ofReal,
      ite_mul, mul_ite, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      sqrt_inv_sq]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
    rw [Finset.mul_sum, Finset.sum_comm]
    simp only [Finset.mul_sum]
  rw [maximallyEntangledOverlap, effectProb, h1]
  rw [show ((d : ℂ)⁻¹) = (((d : ℝ)⁻¹ : ℝ) : ℂ) by simp, Complex.re_ofReal_mul]
  ring

lemma overlap_pure {d : ℕ} (hd : 0 < d) (psi : EuclideanSpace ℂ (Fin d × Fin d)) :
    maximallyEntangledOverlap (pureDensity psi) = ‖∑ i, psi (i, i)‖ ^ 2 / d := by
  rw [overlap_eq hd]
  congr 1
  simp only [pureDensity, Matrix.of_apply]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rw [← map_sum, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- every pure state has Schmidt probabilities controlling its tangle and its overlap -/
lemma exists_mu {d : ℕ} (hd : 0 < d) {psi : EuclideanSpace ℂ (Fin d × Fin d)} (hpsi : IsState psi) :
    ∃ mu : SchmidtProbabilities d, pureTangle psi = schmidtCost mu.probability ∧
      maximallyEntangledOverlap (pureDensity psi) ≤ (∑ k, Real.sqrt (mu.probability k)) ^ 2 / d := by
  obtain ⟨σ, l, r, hσ, hl, hr, hM⟩ := svd_le le_rfl (mat psi)
  obtain ⟨h2, h4⟩ := purity_schmidt σ l r hl hr _ hM
  have ht : ∑ k, σ k ^ 2 = 1 := by
    rw [← h2, trace_mat, trace_pure hpsi, Complex.one_re]
  refine ⟨⟨fun k => σ k ^ 2, fun k => sq_nonneg _, ht⟩, ?_, ?_⟩
  · rw [pureTangle_eq, h4, schmidtCost]
    congr 2
    exact Finset.sum_congr rfl fun k _ => by ring
  · rw [overlap_pure hd]
    simp only [Real.sqrt_sq (hσ _)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
    apply pow_le_pow_left₀ (norm_nonneg _)
    have h1 : ∑ i, psi (i, i) = ∑ k, (σ k : ℂ) * ∑ i, l k i * r k i := by
      have : ∀ i, psi (i, i) = ∑ k, (σ k : ℂ) * (l k i * r k i) := fun i => hM i i
      simp only [this, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [h1]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hσ k)]
    refine mul_le_of_le_one_right (hσ k) ?_
    let lc : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 fun i => conj (l k i)
    have h3 : ∑ i, l k i * r k i = inner ℂ lc (r k) := by
      rw [inner_eq_sum]; simp [lc]
    have h5 : ‖lc‖ = 1 := by
      rw [← hl.1 k, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      simp [lc]
    rw [h3]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [h5, hr.1 k, one_mul]

end Me9

namespace Me9

/-! ### The commutant of `U ⊗ conj U` -/

/-- `U ⊗ conj U` -/
def KK {d : ℕ} (W : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.kronecker W (fun i j => conj (W i j))

lemma KK_apply {d : ℕ} (W : Matrix (Fin d) (Fin d) ℂ) (p q : Fin d × Fin d) :
    KK W p q = W p.1 q.1 * conj (W p.2 q.2) := rfl

lemma KK_mul {d : ℕ} (W W' : Matrix (Fin d) (Fin d) ℂ) : KK (W * W') = KK W * KK W' := by
  ext p q
  rw [Matrix.mul_apply]
  simp only [KK_apply, Matrix.mul_apply, map_sum, map_mul, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma KK_one {d : ℕ} : KK (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [KK_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : i = k <;> by_cases h2 : j = l <;> simp [h1, h2]

lemma KK_conjTranspose {d : ℕ} (W : Matrix (Fin d) (Fin d) ℂ) : (KK W)ᴴ = KK Wᴴ := by
  ext p q
  simp [KK_apply, Matrix.conjTranspose_apply]

lemma KK_unitary {d : ℕ} {W : Matrix (Fin d) (Fin d) ℂ} (h : W * Wᴴ = 1) :
    KK W * (KK W)ᴴ = 1 := by rw [KK_conjTranspose, ← KK_mul, h, KK_one]

lemma KK_unitary' {d : ℕ} {W : Matrix (Fin d) (Fin d) ℂ} (h : Wᴴ * W = 1) :
    (KK W)ᴴ * KK W = 1 := by rw [KK_conjTranspose, ← KK_mul, h, KK_one]

/-- unnormalised maximally entangled projector -/
def JJ (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun p q => if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0

/-- step one: phases force the support -/
lemma support_of_phases {d : ℕ} {T : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (h : ∀ W : Matrix (Fin d) (Fin d) ℂ, W * Wᴴ = 1 → Wᴴ * W = 1 → KK W * T = T * KK W)
    (i j k l : Fin d) (hne : ¬ (i = k ∧ j = l)) (hne' : ¬ (i = j ∧ k = l)) : T (i, j) (k, l) = 0 := by
  have key : ∀ m : Fin d,
      (let z : Fin d → ℂ := fun x => if x = m then Complex.I else 1
       z i * conj (z j) * T (i, j) (k, l) = T (i, j) (k, l) * (z k * conj (z l))) := by
    intro m z
    have hz : ∀ x, z x * conj (z x) = 1 := by
      intro x; simp only [z]; split_ifs <;> simp
    have hW : Matrix.diagonal z * (Matrix.diagonal z)ᴴ = 1 := by
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext x; simpa using hz x
    have hW' : (Matrix.diagonal z)ᴴ * Matrix.diagonal z = 1 := by
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext x; rw [mul_comm]; simpa using hz x
    have hK : KK (Matrix.diagonal z) = Matrix.diagonal fun p : Fin d × Fin d => z p.1 * conj (z p.2) := by
      ext p q
      rw [KK_apply]
      by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;>
        simp [Matrix.diagonal_apply, Prod.ext_iff, h1, h2]
    have := congrFun (congrFun (h _ hW hW') (i, j)) (k, l)
    rw [hK, Matrix.diagonal_mul, Matrix.mul_diagonal] at this
    exact this
  by_contra hT
  have key2 : ∀ m : Fin d,
      (if i = m then Complex.I else 1) * conj (if j = m then Complex.I else 1) =
        (if k = m then Complex.I else 1) * conj (if l = m then Complex.I else (1:ℂ)) := by
    intro m
    have := key m
    simp only at this
    rw [mul_comm (T _ _)] at this
    exact mul_right_cancel₀ hT this
  have hI1 : Complex.I ≠ 1 := by intro h; simpa using congrArg Complex.re h
  have hI2 : -Complex.I ≠ 1 := by intro h; simpa using congrArg Complex.re h
  have hI3 : Complex.I ≠ -Complex.I := by intro h; have := congrArg Complex.im h; norm_num at this
  have a1 := key2 i
  have a2 := key2 j
  have a3 := key2 k
  have a4 := key2 l
  by_cases hij : i = j
  · subst hij
    by_cases hkl : k = l
    · exact hne' ⟨rfl, hkl⟩
    · simp [hkl, Ne.symm hkl] at a3
      split_ifs at a3 <;> simp [hI1, hI2, hI1.symm, hI2.symm] at a3
  · by_cases hik : i = k
    · subst hik
      by_cases hjl : j = l
      · exact hne ⟨rfl, hjl⟩
      · simp [hij, Ne.symm hij, hjl, Ne.symm hjl] at a2
        exact hI2 a2
    · by_cases hil : i = l
      · subst hil
        simp [hij, Ne.symm hij, hik, Ne.symm hik] at a1
        exact hI3 a1
      · simp [hij, Ne.symm hij, hik, Ne.symm hik, hil, Ne.symm hil] at a1
        exact hI1 a1

/-- the generic unitary with no vanishing entry -/
def GW (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => (if i = j then 1 else 0) + (Complex.I - 1) / d

lemma GW_unitary {d : ℕ} (hd : 2 ≤ d) : GW d * (GW d)ᴴ = 1 ∧ (GW d)ᴴ * GW d = 1 := by
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have aux : ∀ i k : Fin d, ∀ z w : ℂ, z + w + d * (z * w) = 0 →
      ∑ j : Fin d, ((if i = j then (1:ℂ) else 0) + z) * ((if k = j then 1 else 0) + w) =
        if i = k then 1 else 0 := by
    intro i k z w hzw
    simp only [add_mul, mul_add, Finset.sum_add_distrib, ite_mul, mul_ite, zero_mul, mul_zero,
      one_mul, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, eq_comm (a := k)]
    linear_combination hzw
  have hI := Complex.I_mul_I
  constructor
  · ext i k
    rw [Matrix.mul_apply, Matrix.one_apply, ← aux i k ((Complex.I - 1) / d) ((-Complex.I - 1) / d)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [GW, Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def, map_add,
        apply_ite conj, map_one, map_zero, map_div₀, map_sub, Complex.conj_I, map_natCast]
    · field_simp
      linear_combination (-1 : ℂ) * hI
  · ext i k
    rw [Matrix.mul_apply, Matrix.one_apply, ← aux i k ((-Complex.I - 1) / d) ((Complex.I - 1) / d)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [GW, Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def, map_add,
        apply_ite conj, map_one, map_zero, map_div₀, map_sub, Complex.conj_I, map_natCast,
        eq_comm (a := j)]
    · field_simp
      linear_combination (-1 : ℂ) * hI

lemma GW_ne {d : ℕ} (hd : 2 ≤ d) (i j : Fin d) : GW d i j ≠ 0 := by
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  intro h
  simp only [GW, Matrix.of_apply] at h
  split_ifs at h
  · have h2 : (d : ℂ) + (Complex.I - 1) = 0 := by
      field_simp at h; linear_combination h
    have := congrArg Complex.im h2
    simp at this
  · rw [zero_add, div_eq_zero_iff] at h
    rcases h with h | h
    · have := congrArg Complex.im h
      simp at this
    · exact hd0 h

lemma commutant {d : ℕ} (hd : 2 ≤ d) {T : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (h : ∀ W : Matrix (Fin d) (Fin d) ℂ, W * Wᴴ = 1 → Wᴴ * W = 1 → KK W * T = T * KK W) :
    ∃ g c : ℂ, T = g • 1 + c • JJ d := by
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hsup := support_of_phases h
  obtain ⟨hW1, hW2⟩ := GW_unitary hd
  have hE : ∀ i j k l, ∑ x, ∑ y, GW d i x * conj (GW d j y) * T (x, y) (k, l) =
      ∑ x, ∑ y, T (i, j) (x, y) * (GW d x k * conj (GW d y l)) := by
    intro i j k l
    have := congrFun (congrFun (h _ hW1 hW2) (i, j)) (k, l)
    simpa only [Matrix.mul_apply, KK_apply, Fintype.sum_prod_type] using this
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1]
  set g : ℂ := T (i0, i1) (i0, i1) with hg
  -- left and right sums when the fixed pair is off-diagonal
  have hL : ∀ i j k l, k ≠ l → ∑ x, ∑ y, GW d i x * conj (GW d j y) * T (x, y) (k, l) =
      GW d i k * conj (GW d j l) * T (k, l) (k, l) := by
    intro i j k l hkl
    rw [Finset.sum_eq_single k, Finset.sum_eq_single l]
    · intro y _ hy
      rw [hsup k y k l (fun h => hy h.2) (fun h => hkl h.2), mul_zero]
    · simp
    · intro x _ hx
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [hsup x y k l (fun h => hx h.1) (fun h => hkl h.2), mul_zero]
    · simp
  have hR : ∀ i j k l, i ≠ j → ∑ x, ∑ y, T (i, j) (x, y) * (GW d x k * conj (GW d y l)) =
      T (i, j) (i, j) * (GW d i k * conj (GW d j l)) := by
    intro i j k l hkl
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · intro y _ hy
      rw [hsup i j i y (fun h => hy h.2.symm) (fun h => hkl h.1), zero_mul]
    · simp
    · intro x _ hx
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [hsup i j x y (fun h => hx h.1.symm) (fun h => hkl h.1), zero_mul]
    · simp
  have hgc : ∀ i j, i ≠ j → T (i, j) (i, j) = g := by
    intro i j hij
    have := hE i j i0 i1
    rw [hL i j i0 i1 h01, hR i j i0 i1 hij, mul_comm] at this
    have hne : GW d i i0 * conj (GW d j i1) ≠ 0 :=
      mul_ne_zero (GW_ne hd _ _) ((map_ne_zero _).2 (GW_ne hd _ _))
    exact (mul_right_cancel₀ hne this).symm
  -- diagonal block sums
  have hR' : ∀ i k l, ∑ x, ∑ y, T (i, i) (x, y) * (GW d x k * conj (GW d y l)) =
      ∑ x, T (i, i) (x, x) * (GW d x k * conj (GW d x l)) := by
    intro i k l
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x]
    · intro y _ hy
      rw [hsup i i x y (fun h => hy (h.2.symm.trans h.1)) (fun h => hy h.2.symm), zero_mul]
    · simp
  have hL' : ∀ i j k, ∑ x, ∑ y, GW d i x * conj (GW d j y) * T (x, y) (k, k) =
      ∑ x, GW d i x * conj (GW d j x) * T (x, x) (k, k) := by
    intro i j k
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x]
    · intro y _ hy
      rw [hsup x y k k (fun h => hy (h.2.trans h.1.symm)) (fun h => hy h.1.symm), mul_zero]
    · simp
  let b : Fin d → Fin d → ℂ := fun i x => T (i, i) (x, x) - if i = x then g else 0
  have horth : ∀ k l, ∑ x, GW d x k * conj (GW d x l) = if k = l then 1 else 0 := by
    intro k l
    have := congrFun (congrFun hW2 l) k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, RCLike.star_def] at this
    rw [show (if k = l then (1:ℂ) else 0) = if l = k then 1 else 0 by simp only [eq_comm], ← this]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  have horth' : ∀ k l, ∑ x, GW d k x * conj (GW d l x) = if k = l then 1 else 0 := by
    intro k l
    have := congrFun (congrFun hW1 k) l
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, RCLike.star_def] using this
  have hbT : ∀ i x, T (i, i) (x, x) = b i x + if i = x then g else 0 := by intro i x; simp [b]
  -- rows of b annihilate off-diagonal columns
  have hb1 : ∀ i k l, k ≠ l → ∑ x, b i x * (GW d x k * conj (GW d x l)) = 0 := by
    intro i k l hkl
    have := hE i i k l
    rw [hL i i k l hkl, hR' i k l, hgc k l hkl] at this
    simp only [hbT, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true] at this
    linear_combination -this
  set B : ℂ := (Complex.I - 1) / d with hB
  have hconjB : conj B = (-Complex.I - 1) / d := by simp [hB]
  have hexp : ∀ i k l, k ≠ l → b i k * conj B + b i l * B + (∑ x, b i x) * (B * conj B) = 0 := by
    intro i k l hkl
    rw [← hb1 i k l hkl]
    have : ∀ x, b i x * (GW d x k * conj (GW d x l)) =
        (if x = k then b i x * conj B else 0) + (if x = l then b i x * B else 0) +
          b i x * (B * conj B) := by
      intro x
      simp only [GW, Matrix.of_apply, ← hB, map_add, apply_ite conj, map_one, map_zero]
      by_cases h1 : x = k
      · have h2 : x ≠ l := fun h => hkl (h1.symm.trans h)
        simp [h1, hkl]; ring
      · by_cases h2 : x = l
        · simp [h2, Ne.symm hkl]; ring
        · simp [h1, h2]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_mul]
  have hconst : ∀ i k l, b i k = b i l := by
    intro i k l
    by_cases hkl : k = l
    · rw [hkl]
    have h1 := hexp i k l hkl
    have h2 := hexp i l k (Ne.symm hkl)
    have h3 : (b i k - b i l) * (conj B - B) = 0 := by linear_combination h1 - h2
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact sub_eq_zero.1 h4
    · exfalso
      rw [hconjB, hB] at h4
      field_simp at h4
      have := congrArg Complex.im h4
      norm_num at this
  let cc : Fin d → ℂ := fun i => b i i0
  have hbc : ∀ i x, b i x = cc i := fun i x => hconst i x i0
  have hcc : ∀ i _k : Fin d, ∑ x, GW d i x * conj (GW d i x) * cc x = cc i := by
    intro i k
    have := hE i i k k
    rw [hL' i i k, hR' i k k] at this
    simp only [hbT, hbc, add_mul, mul_add, Finset.sum_add_distrib, ite_mul, zero_mul, mul_ite,
      mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    rw [← Finset.mul_sum, horth k k, if_pos rfl, mul_one] at this
    linear_combination this
  have hccs : ∀ i, cc i * (d * (B * conj B)) = B * conj B * ∑ x, cc x := by
    intro i
    have h1 := hcc i i
    have h2 : ∀ x, GW d i x * conj (GW d i x) * cc x =
        (if i = x then (1 + B + conj B) * cc x else 0) + B * conj B * cc x := by
      intro x
      simp only [GW, Matrix.of_apply, ← hB, map_add, apply_ite conj, map_one, map_zero]
      by_cases h1 : i = x
      · simp [h1]; ring
      · simp [h1]
    simp only [h2, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h1
    rw [← Finset.mul_sum] at h1
    have h3 : B + conj B + d * (B * conj B) = 0 := by
      rw [hconjB, hB]
      have hI := Complex.I_mul_I
      field_simp
      linear_combination (-1 : ℂ) * hI
    linear_combination -h1 + cc i * h3
  have hBne : (d : ℂ) * (B * conj B) ≠ 0 := by
    have hBn : B ≠ 0 := by
      intro h
      rw [hB, div_eq_zero_iff] at h
      rcases h with h | h
      · have := congrArg Complex.im h
        simp at this
      · exact hd0 h
    exact mul_ne_zero hd0 (mul_ne_zero hBn ((map_ne_zero _).2 hBn))
  have hcce : ∀ i, cc i = cc i0 := by
    intro i
    exact mul_right_cancel₀ hBne ((hccs i).trans (hccs i0).symm)
  refine ⟨g, cc i0, ?_⟩
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, JJ, Matrix.of_apply,
    smul_eq_mul, Prod.mk.injEq, mul_ite, mul_one, mul_zero]
  by_cases hij : i = j
  · by_cases hkl : k = l
    · subst hij; subst hkl
      rw [hbT, hbc, hcce]
      simp [add_comm]
    · rw [hsup i j k l (fun h => hkl (h.1.symm.trans (hij.trans h.2))) (fun h => hkl h.2)]
      have : ¬ (i = k ∧ j = l) := fun h => hkl (h.1.symm.trans (hij.trans h.2))
      simp [hkl, this]
  · by_cases h2 : i = k ∧ j = l
    · obtain ⟨rfl, rfl⟩ := h2
      rw [hgc i j hij]
      simp [hij]
    · rw [hsup i j k l h2 (fun h => hij h.1)]
      simp [hij, h2]

end Me9

namespace Me9
section
open MeasureTheory Metric Set

lemma aux_mgl_isCompact_convexHull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · simp
  set d := Module.finrank ℝ E
  let Φ : (Fin (d+1) → ℝ) × (Fin (d+1) → E) → E := fun p => ∑ i, p.1 i • p.2 i
  have hΦ : Continuous Φ := by
    unfold Φ
    fun_prop
  have hD : IsCompact (stdSimplex ℝ (Fin (d+1)) ×ˢ Set.pi univ (fun _ : Fin (d+1) => s)) :=
    (isCompact_stdSimplex ℝ _).prod (isCompact_univ_pi (fun _ => hs))
  suffices h : convexHull ℝ s = Φ '' (stdSimplex ℝ (Fin (d+1)) ×ˢ Set.pi univ (fun _ : Fin (d+1) => s)) by
    rw [h]; exact hD.image hΦ
  apply Subset.antisymm
  · intro x hx
    rw [convexHull_eq_union] at hx
    simp only [mem_iUnion] at hx
    obtain ⟨t, hts, hai, hxt⟩ := hx
    have hcard : Fintype.card t ≤ Fintype.card (Fin (d+1)) := by
      have h1 := hai.card_le_finrank_succ
      have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : t → E))) ≤ d :=
        Submodule.finrank_le _
      simp only [Fintype.card_fin]
      omega
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
    let e' : E → Fin (d+1) := fun y => if h : y ∈ t then e ⟨y, h⟩ else 0
    have he' : InjOn e' t := by
      intro a ha b hb hab
      have ha' : a ∈ t := ha
      have hb' : b ∈ t := hb
      simp only [e', dif_pos ha', dif_pos hb'] at hab
      exact congrArg Subtype.val (e.injective hab)
    rw [Finset.mem_convexHull'] at hxt
    obtain ⟨w, hw0, hw1, hwx⟩ := hxt
    let P : Fin (d+1) → E := fun j => if j ∈ e' '' t then Function.invFunOn e' t j else y₀
    let W : Fin (d+1) → ℝ := fun j => if j ∈ e' '' t then w (Function.invFunOn e' t j) else 0
    have hinv : ∀ y ∈ t, Function.invFunOn e' t (e' y) = y := fun y hy =>
      he'.leftInvOn_invFunOn (by exact hy)
    have hmemim : ∀ y ∈ t, e' y ∈ e' '' (t : Set E) := fun y hy => mem_image_of_mem e' hy
    refine ⟨(W, P), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro j
      simp only [W]
      split_ifs with hj
      · exact hw0 _ (Function.invFunOn_mem hj)
      · exact le_rfl
    · rw [← hw1]; symm
      apply Finset.sum_of_injOn e' he' (by intro a _; simp)
      · intro j _ hj; simp only [W, if_neg hj]
      · intro y hy; simp only [W, if_pos (hmemim y hy), hinv y hy]
    · intro j _
      simp only [P]
      split_ifs with hj
      · exact hts (Function.invFunOn_mem hj)
      · exact hy₀
    · show ∑ i, W i • P i = x
      rw [← hwx]; symm
      apply Finset.sum_of_injOn e' he' (by intro a _; simp)
      · intro j _ hj; simp only [W, if_neg hj, zero_smul]
      · intro y hy; simp only [W, P, if_pos (hmemim y hy), hinv y hy]
  · rintro _ ⟨⟨w, p⟩, ⟨⟨hw0, hw1⟩, hp⟩, rfl⟩
    exact (convex_convexHull ℝ s).sum_mem (fun i _ => hw0 i) hw1
      (fun i _ => subset_convexHull ℝ s (hp i (mem_univ i)))

end
end Me9

namespace Me9
open scoped ComplexOrder

lemma pure_act {I : Type*} [Fintype I] (A : Matrix I I ℂ) (psi : EuclideanSpace ℂ I) :
    pureDensity (act A psi) = A * pureDensity psi * Aᴴ := by
  ext a b
  simp only [pureDensity, act, Matrix.of_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, map_sum, map_mul, RCLike.star_def]
  rw [Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

lemma isState_of_trace {I : Type*} [Fintype I] {psi : EuclideanSpace ℂ I}
    (h : (pureDensity psi).trace = 1) : IsState psi := by
  rw [isState_iff_sum]
  simp only [Matrix.trace, Matrix.diag, pureDensity, Matrix.of_apply, Complex.mul_conj] at h
  rw [← Complex.ofReal_sum] at h
  simp only [Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h

lemma isState_act {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ} (hA : Aᴴ * A = 1)
    {psi : EuclideanSpace ℂ I} (h : IsState psi) : IsState (act A psi) := by
  apply isState_of_trace
  rw [pure_act, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hA, Matrix.one_mul, trace_pure h]

lemma pure_density {I : Type*} [Fintype I] {psi : EuclideanSpace ℂ I} (h : IsState psi) :
    IsDensityMatrix (pureDensity psi) := by
  refine ⟨?_, trace_pure h⟩
  have : pureDensity psi = Matrix.vecMulVec (fun i => psi i) (star fun i => psi i) := rfl
  rw [this]
  exact Matrix.posSemidef_vecMulVec_self_star _

/-- concatenation of two ensembles -/
def mixE {I : Type*} [Fintype I] (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (e1 e2 : PureEnsemble I) :
    PureEnsemble I where
  count := e1.count + e2.count
  weight := Fin.addCases (fun k => (1 - t) * e1.weight k) (fun k => t * e2.weight k)
  vector := Fin.addCases (fun k => e1.vector k) (fun k => e2.vector k)
  nonnegative := by
    intro k
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · rw [Fin.addCases_left]; exact mul_nonneg (by linarith) (e1.nonnegative k)
    · rw [Fin.addCases_right]; exact mul_nonneg h0 (e2.nonnegative k)
  total := by
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, ← Finset.mul_sum, e1.total, e2.total]
    ring
  normalized := by
    intro k
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · rw [Fin.addCases_left]; exact e1.normalized k
    · rw [Fin.addCases_right]; exact e2.normalized k

lemma mixE_sum {I : Type*} [Fintype I] {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (e1 e2 : PureEnsemble I)
    (f : EuclideanSpace ℂ I → ℝ) :
    ∑ k, (mixE t h0 h1 e1 e2).weight k * f ((mixE t h0 h1 e1 e2).vector k) =
      (1 - t) * ∑ k, e1.weight k * f (e1.vector k) + t * ∑ k, e2.weight k * f (e2.vector k) := by
  change ∑ k : Fin (e1.count + e2.count), _ = _
  rw [Fin.sum_univ_add]
  simp only [mixE, Fin.addCases_left, Fin.addCases_right, Finset.mul_sum, mul_assoc]

lemma mixE_density {I : Type*} [Fintype I] {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (e1 e2 : PureEnsemble I) :
    ensembleDensity (mixE t h0 h1 e1 e2).weight (mixE t h0 h1 e1 e2).vector =
      ((1 - t : ℝ) : ℂ) • ensembleDensity e1.weight e1.vector +
        (t : ℂ) • ensembleDensity e2.weight e2.vector := by
  unfold ensembleDensity
  change ∑ k : Fin (e1.count + e2.count), _ = _
  rw [Fin.sum_univ_add]
  simp only [mixE, Fin.addCases_left, Fin.addCases_right, Finset.smul_sum, smul_smul,
    Complex.ofReal_mul]

lemma mixE_prop {I : Type*} [Fintype I] {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (e1 e2 : PureEnsemble I)
    (P : ℝ → EuclideanSpace ℂ I → Prop)
    (H1 : ∀ k, P ((1 - t) * e1.weight k) (e1.vector k)) (H2 : ∀ k, P (t * e2.weight k) (e2.vector k)) :
    ∀ k, P ((mixE t h0 h1 e1 e2).weight k) ((mixE t h0 h1 e1 e2).vector k) := by
  intro k
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simpa only [mixE, Fin.addCases_left] using H1 k
  · simpa only [mixE, Fin.addCases_right] using H2 k

end Me9

namespace Me9
open scoped ComplexOrder
open MeasureTheory

/-! ### The Haar twirl -/

abbrev UG (d : ℕ) := Matrix.unitaryGroup (Fin d) ℂ

lemma UG_mul {d : ℕ} (W : UG d) : (W : Matrix (Fin d) (Fin d) ℂ) * (W : Matrix (Fin d) (Fin d) ℂ)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.1 W.2

lemma UG_mul' {d : ℕ} (W : UG d) : (W : Matrix (Fin d) (Fin d) ℂ)ᴴ * (W : Matrix (Fin d) (Fin d) ℂ) = 1 :=
  Matrix.mem_unitaryGroup_iff'.1 W.2

lemma cont_KK (d : ℕ) : Continuous fun W : UG d => KK (W : Matrix (Fin d) (Fin d) ℂ) := by
  refine continuous_matrix fun p q => ?_
  have h : ∀ i j, Continuous fun W : UG d => (W : Matrix (Fin d) (Fin d) ℂ) i j := fun i j =>
    (continuous_apply_apply i j).comp continuous_subtype_val
  exact (h _ _).mul (Complex.continuous_conj.comp (h _ _))

lemma cont_orbit {d : ℕ} (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Continuous fun W : UG d => KK (W : Matrix (Fin d) (Fin d) ℂ) * X * (KK (W : Matrix (Fin d) (Fin d) ℂ))ᴴ :=
  ((cont_KK d).matrix_mul continuous_const).matrix_mul (cont_KK d).matrix_conjTranspose

instance haarProb (d : ℕ) : IsProbabilityMeasure (Schur.unitaryHaar d) :=
  ⟨Measure.haarMeasure_self⟩

instance haarInv (d : ℕ) : (Schur.unitaryHaar d).IsMulLeftInvariant := by
  unfold Schur.unitaryHaar; infer_instance

/-- entrywise integral of a matrix valued function -/
def intM {d : ℕ} (f : UG d → Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  fun a b => ∫ W, f W a b ∂Schur.unitaryHaar d

lemma cont_entry {d : ℕ} {f : UG d → Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hf : Continuous f)
    (a b : Fin d × Fin d) : Continuous fun W => f W a b := (continuous_apply_apply a b).comp hf

lemma integrable_cont {d : ℕ} {f : UG d → ℂ} (hf : Continuous f) :
    Integrable f (Schur.unitaryHaar d) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

lemma intM_mul_left {d : ℕ} {f : UG d → Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hf : Continuous f)
    (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : A * intM f = intM fun W => A * f W := by
  ext a b
  simp only [intM, Matrix.mul_apply]
  rw [integral_finset_sum _ fun c _ => (integrable_cont (cont_entry hf c b)).const_mul _]
  exact Finset.sum_congr rfl fun c _ => (integral_const_mul _ _).symm

lemma intM_mul_right {d : ℕ} {f : UG d → Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hf : Continuous f)
    (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : intM f * A = intM fun W => f W * A := by
  ext a b
  simp only [intM, Matrix.mul_apply]
  rw [integral_finset_sum _ fun c _ => (integrable_cont (cont_entry hf a c)).mul_const _]
  exact Finset.sum_congr rfl fun c _ => (integral_mul_const _ _).symm

lemma intM_trace {d : ℕ} {f : UG d → Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hf : Continuous f)
    {z : ℂ} (hz : ∀ W, (f W).trace = z) : (intM f).trace = z := by
  have : (intM f).trace = ∫ W, (f W).trace ∂Schur.unitaryHaar d := by
    simp only [Matrix.trace, Matrix.diag, intM]
    rw [integral_finset_sum _ fun c _ => integrable_cont (cont_entry hf c c)]
  rw [this]
  simp [hz]

lemma twirl_eq {d : ℕ} (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Papers.Independent.Bridge50.P37.bipartiteHaarTwirl d true X =
      intM fun W : UG d => KK (W : Matrix (Fin d) (Fin d) ℂ) * X * (KK (W : Matrix (Fin d) (Fin d) ℂ))ᴴ := by
  ext a b
  simp only [Papers.Independent.Bridge50.P37.bipartiteHaarTwirl, if_true, intM]
  rfl

lemma KK_JJ {d : ℕ} {W : Matrix (Fin d) (Fin d) ℂ} (h : W * Wᴴ = 1) (h' : Wᴴ * W = 1) :
    KK W * JJ d = JJ d * KK W := by
  ext ⟨i, j⟩ ⟨k, l⟩
  have h1 := congrFun (congrFun h i) j
  have h2 := congrFun (congrFun h' l) k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Matrix.one_apply] at h1 h2
  simp only [Matrix.mul_apply, KK_apply, JJ, Matrix.of_apply, Fintype.sum_prod_type, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul]
  by_cases hij : i = j <;> by_cases hkl : k = l
  · simp only [hkl, hij, and_true, true_and, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h1 h2 ⊢
    rw [h1]; simp only [mul_comm (W _ _)]; rw [h2]
  · simp only [hkl, hij, and_true, true_and, Finset.sum_ite_eq, Finset.mem_univ, if_true, and_false,
      if_false, Finset.sum_const_zero] at h1 h2 ⊢
    simp only [mul_comm (W _ _)]; rw [h2]; simp [Ne.symm hkl]
  · simp only [hkl, hij, and_true, false_and, Finset.sum_ite_eq, Finset.mem_univ, if_true, if_false,
      Finset.sum_const_zero] at h1 h2 ⊢
    exact h1
  · simp [hij, hkl]

lemma JJ_trace {d : ℕ} (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    (JJ d * X).trace = ∑ i, ∑ j, X (i, i) (j, j) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, JJ, Matrix.of_apply, Fintype.sum_prod_type,
    ite_mul, one_mul, zero_mul]
  simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  rw [Finset.sum_comm]

lemma normEnt_eq {d : ℕ} (hd : 0 < d) :
    letI : NeZero d := ⟨Nat.ne_of_gt hd⟩
    Papers.Independent.Bridge50.P37.normalizedEntangledProjection (Fin d) = (d : ℂ)⁻¹ • JJ d := by
  ext p q
  simp only [Papers.Independent.Bridge50.P37.normalizedEntangledProjection, pureDensity,
    finiteMaxEntangled, Matrix.of_apply, Matrix.smul_apply, JJ, smul_eq_mul, Fintype.card_fin,
    apply_ite conj, map_zero, map_inv₀, Complex.conj_ofReal]
  by_cases h1 : p.1 = p.2 <;> by_cases h2 : q.1 = q.2 <;> simp [h1, h2, sqrt_inv_sq]

lemma iso_eq {d : ℕ} (hd : 2 ≤ d) (F : ℝ) {g c : ℂ} (h1 : g * d ^ 2 + c * d = 1) (h2 : g + c * d = F) :
    isotropicDensityAtFidelity d F = g • 1 + c • JJ d := by
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hd1 : ((d : ℂ) ^ 2 - 1) ≠ 0 := by
    have : ((d : ℝ) ^ 2 - 1) ≠ 0 := by
      have := dcast hd; nlinarith
    exact_mod_cast this
  have hg : g = (1 - F) / ((d : ℂ) ^ 2 - 1) := by
    rw [eq_div_iff hd1]; linear_combination h1 - h2
  have hc : c = (F - (1 - F) / ((d : ℂ) ^ 2 - 1)) * (d : ℂ)⁻¹ := by
    rw [← hg, ← h2]; field_simp; ring
  rw [isotropicDensityAtFidelity, dif_pos (by omega : 0 < d)]
  simp only [Papers.Independent.Bridge50.P37.isotropicState]
  rw [normEnt_eq (by omega : 0 < d), hc, hg]
  push_cast
  module

lemma twirl_iso {d : ℕ} (hd : 2 ≤ d) {X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hX : IsDensityMatrix X) :
    Papers.Independent.Bridge50.P37.bipartiteHaarTwirl d true X =
      isotropicDensityAtFidelity d (maximallyEntangledOverlap X) := by
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  rw [twirl_eq]
  set T := intM fun W : UG d => KK (W : Matrix (Fin d) (Fin d) ℂ) * X *
    (KK (W : Matrix (Fin d) (Fin d) ℂ))ᴴ with hT
  have hinv : ∀ W : Matrix (Fin d) (Fin d) ℂ, W * Wᴴ = 1 → Wᴴ * W = 1 → KK W * T = T * KK W := by
    intro W h h'
    let W0 : UG d := ⟨W, Matrix.mem_unitaryGroup_iff.2 h⟩
    have h1 : KK W * T * (KK W)ᴴ = T := by
      rw [hT, intM_mul_left (cont_orbit X), intM_mul_right (continuous_const.matrix_mul (cont_orbit X))]
      ext a b
      simp only [intM]
      rw [← integral_mul_left_eq_self (μ := Schur.unitaryHaar d) (fun W' : UG d =>
        (KK (W' : Matrix (Fin d) (Fin d) ℂ) * X * (KK (W' : Matrix (Fin d) (Fin d) ℂ))ᴴ) a b) W0]
      congr 1
      ext W'
      have : KK ((W0 * W' : UG d) : Matrix (Fin d) (Fin d) ℂ) = KK W * KK (W' : Matrix (Fin d) (Fin d) ℂ) :=
        KK_mul _ _
      rw [this, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    calc KK W * T = KK W * T * ((KK W)ᴴ * KK W) := by rw [KK_unitary' h', Matrix.mul_one]
      _ = KK W * T * (KK W)ᴴ * KK W := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1]
  obtain ⟨g, c, hgc⟩ := commutant hd hinv
  have ht : T.trace = 1 := by
    refine intM_trace (cont_orbit X) fun W => ?_
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, KK_unitary' (UG_mul' W), Matrix.one_mul, hX.2]
  have hj : (JJ d * T).trace = (JJ d * X).trace := by
    rw [hT, intM_mul_left (cont_orbit X)]
    refine intM_trace (continuous_const.matrix_mul (cont_orbit X)) fun W => ?_
    calc (JJ d * (KK (W : Matrix (Fin d) (Fin d) ℂ) * X * (KK (W : Matrix (Fin d) (Fin d) ℂ))ᴴ)).trace
        = (KK (W : Matrix (Fin d) (Fin d) ℂ) * (JJ d * X) * (KK (W : Matrix (Fin d) (Fin d) ℂ))ᴴ).trace := by
          congr 1
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← KK_JJ (UG_mul W) (UG_mul' W)]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, KK_unitary' (UG_mul' W), Matrix.one_mul]
  have hJt : (JJ d).trace = d := by
    have := JJ_trace (d := d) (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    rw [Matrix.mul_one] at this
    rw [this]
    simp [Matrix.one_apply]
  have hJJt : (JJ d * JJ d).trace = (d : ℂ) ^ 2 := by
    rw [JJ_trace]; simp [JJ]; ring
  have hreal : (JJ d * X).trace = ((d * maximallyEntangledOverlap X : ℝ) : ℂ) := by
    have him : (JJ d * X).trace.im = 0 := by
      have hh : star (JJ d * X).trace = (JJ d * X).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hX.1.isHermitian.eq,
          Matrix.trace_mul_comm]
        congr 2
        ext p q
        simp [JJ, and_comm]
      exact Complex.conj_eq_iff_im.1 hh
    rw [overlap_eq (by omega), ← JJ_trace]
    apply Complex.ext
    · rw [Complex.ofReal_re]
      have : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      field_simp
    · rw [Complex.ofReal_im, him]
  rw [hgc]
  symm
  apply iso_eq hd
  · rw [hgc] at ht
    simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, hJt, Fintype.card_prod,
      Fintype.card_fin, smul_eq_mul, Nat.cast_mul] at ht
    linear_combination ht
  · rw [hreal, hgc] at hj
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul,
      hJt, hJJt, smul_eq_mul] at hj
    push_cast at hj
    have : (d : ℂ) * (g + c * d) = d * (maximallyEntangledOverlap X : ℂ) := by linear_combination hj
    exact mul_left_cancel₀ hd0 this

/-! ### Finite ensembles for the twirl -/

/-- elements of the convex hull of pure densities come from finite ensembles -/
lemma ens_of_hull {I : Type*} [Fintype I] {S : Set (EuclideanSpace ℂ I)} (hS : ∀ v ∈ S, IsState v)
    {X : I → I → ℂ} (hX : X ∈ convexHull ℝ ((fun v => (pureDensity v : I → I → ℂ)) '' S)) :
    ∃ e : PureEnsemble I, ensembleDensity e.weight e.vector = X ∧ ∀ k, e.vector k ∈ S := by
  obtain ⟨ι, _, w, z, hw0, hw1, hz, hX⟩ := mem_convexHull_iff_exists_fintype.1 hX
  choose v hvS hv using hz
  let en := Fintype.equivFin ι
  refine ⟨⟨Fintype.card ι, fun k => w (en.symm k), fun k => v (en.symm k), fun k => hw0 _, ?_,
    fun k => hS _ (hvS _)⟩, ?_, fun k => hvS _⟩
  · rw [← hw1]; exact en.symm.sum_comp w
  · rw [← hX, ensembleDensity]
    have : ∀ i, w i • z i = (w i : ℂ) • (pureDensity (v i)) := by
      intro i; rw [← hv i]; ext a b; exact Complex.real_smul
    refine Eq.trans (en.symm.sum_comp fun i => (w i : ℂ) • (pureDensity (v i))) ?_
    exact Finset.sum_congr rfl fun i _ => (this i).symm

lemma twirl_ens {d : ℕ} (hd : 2 ≤ d) {psi : EuclideanSpace ℂ (Fin d × Fin d)} (hpsi : IsState psi) :
    ∃ e : PureEnsemble (Fin d × Fin d),
      ensembleDensity e.weight e.vector =
        isotropicDensityAtFidelity d (maximallyEntangledOverlap (pureDensity psi)) ∧
      ∀ k, ∃ W : UG d, e.vector k = act (KK (W : Matrix (Fin d) (Fin d) ℂ)) psi := by
  let S : Set (EuclideanSpace ℂ (Fin d × Fin d)) :=
    Set.range fun W : UG d => act (KK (W : Matrix (Fin d) (Fin d) ℂ)) psi
  let f : UG d → (Fin d × Fin d) → (Fin d × Fin d) → ℂ := fun W =>
    KK (W : Matrix (Fin d) (Fin d) ℂ) * pureDensity psi * (KK (W : Matrix (Fin d) (Fin d) ℂ))ᴴ
  have hfc : Continuous f := cont_orbit _
  have himg : (fun v => (pureDensity v : (Fin d × Fin d) → (Fin d × Fin d) → ℂ)) '' S = Set.range f := by
    rw [← Set.range_comp]
    congr 1
    ext W : 1
    exact pure_act _ _
  have hcl : IsClosed (convexHull ℝ (Set.range f)) :=
    (aux_mgl_isCompact_convexHull (isCompact_range hfc)).isClosed
  have hint : Integrable f (Schur.unitaryHaar d) :=
    hfc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hmem : (∫ W, f W ∂Schur.unitaryHaar d) ∈ convexHull ℝ (Set.range f) :=
    (convex_convexHull ℝ _).integral_mem hcl
      (Filter.Eventually.of_forall fun W => subset_convexHull ℝ _ ⟨W, rfl⟩) hint
  have heq : (∫ W, f W ∂Schur.unitaryHaar d) =
      isotropicDensityAtFidelity d (maximallyEntangledOverlap (pureDensity psi)) := by
    rw [← twirl_iso hd (pure_density hpsi), twirl_eq]
    funext a b
    have h1 : ∀ a, Integrable (fun W => f W a) (Schur.unitaryHaar d) := fun a =>
      ((continuous_apply a).comp hfc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h2 : ∀ b, Integrable (fun W => f W a b) (Schur.unitaryHaar d) := fun b =>
      integrable_cont (cont_entry (f := f) hfc a b)
    rw [eval_integral h1, eval_integral h2]
    rfl
  rw [heq, ← himg] at hmem
  obtain ⟨e, he, heS⟩ := ens_of_hull (S := S) (by
    rintro v ⟨W, rfl⟩; exact isState_act (KK_unitary' (UG_mul' W)) hpsi) hmem
  exact ⟨e, he, fun k => by obtain ⟨W, hW⟩ := heS k; exact ⟨W, hW.symm⟩⟩

end Me9

namespace Me9
open scoped ComplexOrder

/-! ### Supporting lines -/

lemma tp_cond {d : ℕ} (hd : 2 ≤ d) {F : ℝ} (h0 : 0 ≤ F) (h1 : F ≤ 1) :
    ((d : ℝ) - 1 - 1) * U F ≤ 2 * ((d : ℝ) - 1) * V d F ↔ F ≤ tangentPoint d := by
  have hd2 := dcast hd
  have hu := U_nonneg F
  have hv := V_nonneg d F
  have e1 : 0 ≤ ((d : ℝ) - 1 - 1) * U F := mul_nonneg (by linarith) hu
  have e2 : 0 ≤ 2 * ((d : ℝ) - 1) * V d F := mul_nonneg (by linarith) hv
  rw [← pow_le_pow_iff_left₀ e1 e2 two_ne_zero, tangentPoint, le_div_iff₀ (by positivity)]
  have s1 := U_sq h0
  have s2 := V_sq hd h1
  have e3 : (((d : ℝ) - 1 - 1) * U F) ^ 2 = ((d : ℝ) - 1 - 1) ^ 2 * F := by rw [mul_pow, s1]
  have e4 : (2 * ((d : ℝ) - 1) * V d F) ^ 2 = 4 * ((d : ℝ) - 1) * (1 - F) := by rw [← s2]; ring
  rw [e3, e4]
  constructor <;> intro h <;> nlinarith

lemma tp_mem {d : ℕ} (hd : 2 ≤ d) : tangentPoint d ∈ Set.Icc (1 / (d : ℝ)) 1 := by
  have hd2 := dcast hd
  rw [tangentPoint]
  constructor
  · rw [div_le_div_iff₀ (by linarith) (by positivity)]; nlinarith
  · rw [div_le_one (by positivity)]; nlinarith [sq_nonneg ((d : ℝ) - 2)]

lemma tp_gt {d : ℕ} (hd : 2 ≤ d) : 1 / (d : ℝ) < tangentPoint d := by
  have hd2 := dcast hd
  rw [tangentPoint, div_lt_div_iff₀ (by linarith) (by positivity)]; nlinarith

lemma tp_lt {d : ℕ} (hd : 3 ≤ d) : tangentPoint d < 1 := by
  have hd2 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  rw [tangentPoint, div_lt_one (by positivity)]; nlinarith

lemma tp_rel {d : ℕ} (hd : 2 ≤ d) :
    ((d : ℝ) - 1 - 1) * U (tangentPoint d) = 2 * ((d : ℝ) - 1) * V d (tangentPoint d) := by
  have hd2 := dcast hd
  have hm := tp_mem hd
  have h0 : 0 ≤ tangentPoint d := (inv_le hd).le.trans hm.1
  have e1 : 0 ≤ ((d : ℝ) - 1 - 1) * U (tangentPoint d) := mul_nonneg (by linarith) (U_nonneg _)
  have e2 : 0 ≤ 2 * ((d : ℝ) - 1) * V d (tangentPoint d) := mul_nonneg (by linarith) (V_nonneg _ _)
  rw [← pow_left_inj₀ e1 e2 two_ne_zero]
  have s1 := U_sq h0
  have s2 := V_sq hd hm.2
  have e3 : (((d : ℝ) - 1 - 1) * U (tangentPoint d)) ^ 2 = ((d : ℝ) - 1 - 1) ^ 2 * tangentPoint d := by
    rw [mul_pow, s1]
  have e4 : (2 * ((d : ℝ) - 1) * V d (tangentPoint d)) ^ 2 = 4 * ((d : ℝ) - 1) * (1 - tangentPoint d) := by
    rw [← s2]; ring
  rw [e3, e4, tangentPoint]
  have : (d : ℝ) ≠ 0 := by linarith
  field_simp
  ring

lemma tp_vals {n u v : ℝ} (hn : 1 ≤ n) (hu : 0 < u) (hr : (n - 1) * u = 2 * n * v)
    (h : u ^ 2 + n * v ^ 2 = 1) :
    Qf n u v = 2 * (2 * n - 1) / (n * (n + 1)) ∧ Q1f n u v = 2 * (n + 1) / n := by
  have hn0 : n ≠ 0 := by linarith
  have hn1 : n + 1 ≠ 0 := by linarith
  have hv : v = (n - 1) / (2 * n) * u := by field_simp; linarith
  have hu2 : u ^ 2 = 4 * n / (n + 1) ^ 2 := by
    rw [hv] at h
    field_simp at h ⊢
    nlinarith
  have hune := hu.ne'
  constructor
  · have : Qf n u v = (u ^ 2) ^ 2 * ((2 * n - 1) * (n + 1) ^ 3 / (8 * n ^ 3)) := by
      rw [Qf, hv]; field_simp; ring
    rw [this, hu2]; field_simp; ring
  · have : Q1f n u v = (u ^ 2) * ((n + 1) ^ 3 / (2 * n ^ 2)) := by
      rw [Q1f, hv]; field_simp; ring
    rw [this, hu2]; field_simp; ring

lemma q_one {d : ℕ} (hd : 2 ≤ d) : explicitQ d 1 = 2 * ((d : ℝ) - 1) / d := by
  have hd2 := dcast hd
  rw [q_uv hd zero_le_one le_rfl]
  simp [U, V, Qf]

lemma q_inv {d : ℕ} (hd : 2 ≤ d) : explicitQ d (1 / (d : ℝ)) = 0 := by
  have hd2 := dcast hd
  have h1 : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  rw [q_uv hd (inv_le hd).le h1]
  have : V d (1 / (d : ℝ)) = U (1 / (d : ℝ)) := by
    unfold U V; congr 1
    have : (d : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  rw [this, Qf]; simp

lemma Q1f_nonneg {n u v : ℝ} (hn : 1 ≤ n) (hv : 0 ≤ v) (huv : v ≤ u) : 0 ≤ Q1f n u v := by
  unfold Q1f
  have h1 : 0 ≤ u - v := by linarith
  have h2 : 0 ≤ n * v + 2 * u - v := by nlinarith
  have h3 : 0 ≤ n := by linarith
  have h4 : 0 ≤ u := by linarith
  positivity

lemma tangent_line {d : ℕ} (hd : 2 ≤ d) {F0 : ℝ} (hF0 : F0 ∈ Set.Icc (1 / (d : ℝ)) 1)
    (ht : F0 ≤ tangentPoint d) {x : ℝ} (hx : x ∈ Set.Icc (1 / (d : ℝ)) 1) :
    explicitQ d F0 + Q1f ((d : ℝ) - 1) (U F0) (V d F0) * (x - F0) ≤ explicitQ d x := by
  have hd2 := dcast hd
  have h0 : 0 < F0 := (inv_le hd).trans_le hF0.1
  have hx0 : 0 < x := (inv_le hd).trans_le hx.1
  have := tangent_le (n := (d : ℝ) - 1) (by linarith) (V_nonneg d x) (V_le_U hd hx.1) (V_nonneg d F0)
    (V_le_U hd hF0.1) (U_pos h0) ((tp_cond hd h0.le hF0.2).2 ht) (UV_one hd hx0.le hx.2)
    (UV_one hd h0.le hF0.2)
  rw [U_sq h0.le, U_sq hx0.le] at this
  rw [q_uv hd h0.le hF0.2, q_uv hd hx0.le hx.2]
  exact this

lemma q_nonneg {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : x ∈ Set.Icc (1 / (d : ℝ)) 1) : 0 ≤ explicitQ d x := by
  have hd2 := dcast hd
  have hx0 : 0 < x := (inv_le hd).trans_le hx.1
  have := chord_le (n := (d : ℝ) - 1) (by linarith) (UV_one hd hx0.le hx.2)
  rw [q_uv hd hx0.le hx.2]
  refine le_trans ?_ this
  have : 0 < (d : ℝ) - 1 := by linarith
  positivity

lemma tp_q {d : ℕ} (hd : 2 ≤ d) :
    explicitQ d (tangentPoint d) = 2 * (2 * (d : ℝ) - 3) / ((d : ℝ) * ((d : ℝ) - 1)) ∧
      Q1f ((d : ℝ) - 1) (U (tangentPoint d)) (V d (tangentPoint d)) = 2 * d / ((d : ℝ) - 1) := by
  have hd2 := dcast hd
  have hm := tp_mem hd
  have h0 : 0 < tangentPoint d := (inv_le hd).trans_le hm.1
  obtain ⟨h1, h2⟩ := tp_vals (n := (d : ℝ) - 1) (by linarith) (U_pos h0) (tp_rel hd)
    (UV_one hd h0.le hm.2)
  rw [q_uv hd h0.le hm.2, h1, h2]
  constructor
  · congr 1 <;> ring
  · congr 1; ring

/-- the three-branch formula is the value of a supporting line of nonnegative slope -/
lemma line_tangle {d : ℕ} (hd : 2 ≤ d) {F0 : ℝ} (hF : F0 ∈ Set.Icc (0 : ℝ) 1) :
    ∃ a b : ℝ, 0 ≤ a ∧ (∀ x ∈ Set.Icc (1 / (d : ℝ)) 1, a * x + b ≤ explicitQ d x) ∧
      a * F0 + b = tangleFormula d F0 := by
  have hd2 := dcast hd
  by_cases h1 : F0 ≤ 1 / (d : ℝ)
  · refine ⟨0, 0, le_rfl, fun x hx => by simpa using q_nonneg hd hx, by rw [tangleFormula, if_pos h1]; ring⟩
  have hF0 : F0 ∈ Set.Icc (1 / (d : ℝ)) 1 := ⟨(not_le.1 h1).le, hF.2⟩
  by_cases h2 : F0 ≤ tangentPoint d
  · refine ⟨Q1f ((d : ℝ) - 1) (U F0) (V d F0),
      explicitQ d F0 - Q1f ((d : ℝ) - 1) (U F0) (V d F0) * F0,
      Q1f_nonneg (by linarith) (V_nonneg _ _) (V_le_U hd hF0.1), fun x hx => ?_, ?_⟩
    · have := tangent_line hd hF0 h2 hx
      linarith
    · simp only [tangleFormula, h1, h2, if_false, if_true]; ring
  · obtain ⟨h3, h4⟩ := tp_q hd
    have hn : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    refine ⟨2 * d / ((d : ℝ) - 1), 2 * ((d : ℝ) - 1) / d - 2 * d / ((d : ℝ) - 1), by positivity,
      fun x hx => ?_, ?_⟩
    · have := tangent_line hd (tp_mem hd) le_rfl hx
      rw [h3, h4, tangentPoint] at this
      refine le_trans (le_of_eq ?_) this
      have : (d : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    · simp only [tangleFormula, h1, h2, if_false]
      ring

lemma line_conc {d : ℕ} (hd : 2 ≤ d) {F0 : ℝ} (hF : F0 ∈ Set.Icc (0 : ℝ) 1) :
    ∃ a b : ℝ, 0 ≤ a ∧ (∀ x ∈ Set.Icc (1 / (d : ℝ)) 1, a * x + b ≤ Real.sqrt (explicitQ d x)) ∧
      a * F0 + b = concurrenceFormula d F0 := by
  have hd2 := dcast hd
  by_cases h1 : F0 ≤ 1 / (d : ℝ)
  · refine ⟨0, 0, le_rfl, fun x hx => by simpa using Real.sqrt_nonneg _, by rw [concurrenceFormula, if_pos h1]; ring⟩
  refine ⟨Real.sqrt (2 * d / ((d : ℝ) - 1)), - (Real.sqrt (2 * d / ((d : ℝ) - 1)) * (1 / d)),
    Real.sqrt_nonneg _, fun x hx => ?_, ?_⟩
  · have hx0 : 0 < x := (inv_le hd).trans_le hx.1
    have hn : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have := chord_le (n := (d : ℝ) - 1) (by linarith) (UV_one hd hx0.le hx.2)
    rw [U_sq hx0.le, sub_add_cancel] at this
    rw [q_uv hd hx0.le hx.2]
    have e : Real.sqrt (2 * d / ((d : ℝ) - 1)) * x + -(Real.sqrt (2 * d / ((d : ℝ) - 1)) * (1 / d)) =
        Real.sqrt (2 * d / ((d : ℝ) - 1) * (x - 1 / d) ^ 2) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith [hx.1])]; ring
    rw [e]
    exact Real.sqrt_le_sqrt this
  · simp only [concurrenceFormula, h1, if_false]; ring

end Me9

namespace Me9
open scoped ComplexOrder

/-! ### Lower bounds -/

lemma pure_lower {d : ℕ} (hd : 2 ≤ d) {psi : EuclideanSpace ℂ (Fin d × Fin d)} (hpsi : IsState psi) :
    ∃ x ∈ Set.Icc (1 / (d : ℝ)) 1, maximallyEntangledOverlap (pureDensity psi) ≤ x ∧
      explicitQ d x ≤ pureTangle psi := by
  have hd2 := dcast hd
  have hd0 : (0 : ℝ) < d := by linarith
  obtain ⟨mu, h1, h2⟩ := exists_mu (by omega) hpsi
  have hs0 : 0 ≤ ∑ k, Real.sqrt (mu.probability k) := Finset.sum_nonneg fun k _ => Real.sqrt_nonneg _
  have hmem : (∑ k, Real.sqrt (mu.probability k)) ^ 2 / d ∈ Set.Icc (1 / (d : ℝ)) 1 := by
    constructor
    · apply div_le_div_of_nonneg_right _ hd0.le
      have : ∑ k, Real.sqrt (mu.probability k) ^ 2 ≤ (∑ k, Real.sqrt (mu.probability k)) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun k _ => Real.sqrt_nonneg _
      simpa only [Real.sq_sqrt (mu.nonnegative _), mu.total] using this
    · rw [div_le_one hd0]
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k => Real.sqrt (mu.probability k))
      simpa [Real.sq_sqrt (mu.nonnegative _), mu.total] using this
  refine ⟨_, hmem, h2, ?_⟩
  rw [h1]
  apply q_le_cost hd hmem mu
  rw [mul_div_cancel₀ _ hd0.ne', Real.sqrt_sq hs0]

lemma pure_line {d : ℕ} (hd : 2 ≤ d) {a b : ℝ} (ha : 0 ≤ a) {f : ℝ → ℝ} (hf : Monotone f)
    (h : ∀ x ∈ Set.Icc (1 / (d : ℝ)) 1, a * x + b ≤ f (explicitQ d x))
    {psi : EuclideanSpace ℂ (Fin d × Fin d)} (hpsi : IsState psi) :
    a * maximallyEntangledOverlap (pureDensity psi) + b ≤ f (pureTangle psi) := by
  obtain ⟨x, hx, h1, h2⟩ := pure_lower hd hpsi
  calc _ ≤ a * x + b := by nlinarith
    _ ≤ f (explicitQ d x) := h x hx
    _ ≤ _ := hf h2

lemma ens_line {d : ℕ} (hd : 2 ≤ d) {a b : ℝ} (ha : 0 ≤ a) {f : ℝ → ℝ} (hf : Monotone f)
    (h : ∀ x ∈ Set.Icc (1 / (d : ℝ)) 1, a * x + b ≤ f (explicitQ d x))
    (e : PureEnsemble (Fin d × Fin d)) :
    a * (∑ k, e.weight k * maximallyEntangledOverlap (pureDensity (e.vector k))) + b ≤
      ∑ k, e.weight k * f (pureTangle (e.vector k)) := by
  have h1 : a * (∑ k, e.weight k * maximallyEntangledOverlap (pureDensity (e.vector k))) + b =
      ∑ k, e.weight k * (a * maximallyEntangledOverlap (pureDensity (e.vector k)) + b) := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, e.total, one_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h1]
  exact Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (pure_line hd ha hf h (e.normalized k)) (e.nonnegative k)

lemma overlap_ens {d : ℕ} (hd : 0 < d) (e : PureEnsemble (Fin d × Fin d)) :
    maximallyEntangledOverlap (ensembleDensity e.weight e.vector) =
      ∑ k, e.weight k * maximallyEntangledOverlap (pureDensity (e.vector k)) := by
  rw [overlap_eq hd]
  simp only [overlap_eq hd, ensembleDensity, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have : ∑ i, ∑ j, ∑ k, (e.weight k : ℂ) * pureDensity (e.vector k) (i, i) (j, j) =
      ∑ k, (e.weight k : ℂ) * ∑ i, ∑ j, pureDensity (e.vector k) (i, i) (j, j) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  rw [this, Complex.re_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.re_ofReal_mul, mul_div_assoc]

lemma overlap_iso {d : ℕ} (hd : 2 ≤ d) (F : ℝ) :
    maximallyEntangledOverlap (isotropicDensityAtFidelity d F) = F := by
  have hd2 := dcast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hd1 : ((d : ℝ) ^ 2 - 1) ≠ 0 := by nlinarith
  set g : ℝ := (1 - F) / ((d : ℝ) ^ 2 - 1) with hg
  set c : ℝ := (F - g) / d with hc
  have e1 : g * d ^ 2 + c * d = 1 := by rw [hc, hg]; field_simp; ring
  have e2 : g + c * d = F := by rw [hc]; field_simp; ring
  rw [iso_eq hd F (g := (g : ℂ)) (c := (c : ℂ)) (by exact_mod_cast e1) (by exact_mod_cast e2),
    overlap_eq (by omega)]
  have : ∑ i : Fin d, ∑ j : Fin d, ((g : ℂ) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) +
      (c : ℂ) • JJ d) (i, i) (j, j) = ((g * d + c * d ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, JJ, Matrix.of_apply,
      Prod.mk.injEq, and_self, if_true, smul_eq_mul, mul_one, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast; ring
  rw [this, Complex.ofReal_re]
  field_simp
  linear_combination e2

/-! ### Attaining ensembles -/

lemma roof_eq {I : Type*} [Fintype I] {cost : EuclideanSpace ℂ I → ℝ} {rho : Matrix I I ℂ} {v : ℝ}
    (e : PureEnsemble I) (he : ensembleDensity e.weight e.vector = rho)
    (hv : ∑ k, e.weight k * cost (e.vector k) = v)
    (hl : ∀ e' : PureEnsemble I, ensembleDensity e'.weight e'.vector = rho →
      v ≤ ∑ k, e'.weight k * cost (e'.vector k)) : convexRoof cost rho = v := by
  have : IsLeast {a : ℝ | ∃ e : PureEnsemble I, ensembleDensity e.weight e.vector = rho ∧
      a = ∑ k, e.weight k * cost (e.vector k)} v := by
    refine ⟨⟨e, he, hv.symm⟩, ?_⟩
    rintro a ⟨e', he', rfl⟩
    exact hl e' he'
  exact this.csInf_eq

/-- invariance under all local unitaries -/
def LInv {d : ℕ} {α : Type*} (g : EuclideanSpace ℂ (Fin d × Fin d) → α) : Prop :=
  ∀ (A B : UG d) (psi : EuclideanSpace ℂ (Fin d × Fin d)),
    g (act (Matrix.kronecker (A : Matrix (Fin d) (Fin d) ℂ) (B : Matrix (Fin d) (Fin d) ℂ)) psi) = g psi

/-- the entrywise conjugate unitary -/
def cU {d : ℕ} (W : UG d) : UG d :=
  ⟨fun i j => conj ((W : Matrix (Fin d) (Fin d) ℂ) i j), by
    refine Matrix.mem_unitaryGroup_iff.2 ?_
    ext i j
    have := congrArg conj (congrFun (congrFun (UG_mul W) i) j)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum, map_mul, RCLike.star_def,
      Matrix.one_apply, apply_ite conj, map_one, map_zero] at this
    simp only [Matrix.mul_apply, Matrix.star_apply, RCLike.star_def, Matrix.one_apply]
    exact this⟩

lemma LInv.KK {d : ℕ} {α : Type*} {g : EuclideanSpace ℂ (Fin d × Fin d) → α} (hg : LInv g) (W : UG d)
    (psi : EuclideanSpace ℂ (Fin d × Fin d)) :
    g (act (Me9.KK (W : Matrix (Fin d) (Fin d) ℂ)) psi) = g psi := hg W (cU W) psi

lemma iso_mix {d : ℕ} (hd : 2 ≤ d) (t x y : ℝ) :
    ((1 - t : ℝ) : ℂ) • isotropicDensityAtFidelity d x + (t : ℂ) • isotropicDensityAtFidelity d y =
      isotropicDensityAtFidelity d ((1 - t) * x + t * y) := by
  simp only [isotropicDensityAtFidelity, dif_pos (show 0 < d by omega),
    Papers.Independent.Bridge50.P37.isotropicState]
  have hd1 : ((d : ℂ) ^ 2 - 1) ≠ 0 := by
    have : ((d : ℝ) ^ 2 - 1) ≠ 0 := by
      have := dcast hd; nlinarith
    exact_mod_cast this
  push_cast
  match_scalars
  · field_simp
    ring
  · field_simp
    ring

lemma two_ens {d : ℕ} (hd : 2 ≤ d) {psi1 psi2 : EuclideanSpace ℂ (Fin d × Fin d)} (h1 : IsState psi1)
    (h2 : IsState psi2) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ e : PureEnsemble (Fin d × Fin d),
      ensembleDensity e.weight e.vector = isotropicDensityAtFidelity d
        ((1 - t) * maximallyEntangledOverlap (pureDensity psi1) +
          t * maximallyEntangledOverlap (pureDensity psi2)) ∧
      (∀ g : EuclideanSpace ℂ (Fin d × Fin d) → ℝ, LInv g →
        ∑ k, e.weight k * g (e.vector k) = (1 - t) * g psi1 + t * g psi2) ∧
      ∀ P : EuclideanSpace ℂ (Fin d × Fin d) → Prop, LInv P →
        ∀ k, 0 < e.weight k → ((t < 1 ∧ (P (e.vector k) ↔ P psi1)) ∨ (0 < t ∧ (P (e.vector k) ↔ P psi2))) := by
  obtain ⟨e1, he1, hv1⟩ := twirl_ens hd h1
  obtain ⟨e2, he2, hv2⟩ := twirl_ens hd h2
  refine ⟨mixE t ht.1 ht.2 e1 e2, ?_, ?_, ?_⟩
  · rw [mixE_density, he1, he2, iso_mix hd]
  · intro g hg
    rw [mixE_sum]
    have e1g : ∀ k, g (e1.vector k) = g psi1 := by
      intro k; obtain ⟨W, hW⟩ := hv1 k; rw [hW, hg.KK]
    have e2g : ∀ k, g (e2.vector k) = g psi2 := by
      intro k; obtain ⟨W, hW⟩ := hv2 k; rw [hW, hg.KK]
    simp only [e1g, e2g, ← Finset.sum_mul, e1.total, e2.total, one_mul]
  · intro P hP
    refine mixE_prop ht.1 ht.2 e1 e2 (fun w v => 0 < w →
      ((t < 1 ∧ (P v ↔ P psi1)) ∨ (0 < t ∧ (P v ↔ P psi2)))) ?_ ?_
    · intro k hk
      left
      obtain ⟨W, hW⟩ := hv1 k
      refine ⟨?_, by rw [hW, hP.KK]⟩
      by_contra hc
      have : 1 - t = 0 := by linarith [ht.2, not_lt.1 hc]
      rw [this, zero_mul] at hk
      exact lt_irrefl _ hk
    · intro k hk
      right
      obtain ⟨W, hW⟩ := hv2 k
      refine ⟨?_, by rw [hW, hP.KK]⟩
      by_contra hc
      have : t = 0 := le_antisymm (not_lt.1 hc) ht.1
      rw [this, zero_mul] at hk
      exact lt_irrefl _ hk

/-! ### Explicit states -/

lemma canon_expand {d : ℕ} (mu : SchmidtProbabilities d) (i j : Fin d) :
    mat (canonicalVector mu) i j = ∑ k, (Real.sqrt (mu.probability k) : ℂ) *
      ((EuclideanSpace.basisFun (Fin d) ℂ k) i * (EuclideanSpace.basisFun (Fin d) ℂ k) j) := by
  simp only [mat, canonicalVector, Matrix.of_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.single_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h, eq_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : i = k
    · subst h1; simp [Ne.symm h]
    · simp [h1]

lemma canon_state {d : ℕ} (mu : SchmidtProbabilities d) : IsState (canonicalVector mu) := by
  apply isState_of_trace
  have hreal : (pureDensity (canonicalVector mu)).trace.im = 0 := by
    simp only [Matrix.trace, Matrix.diag, pureDensity, Matrix.of_apply, Complex.mul_conj]
    rw [← Complex.ofReal_sum, Complex.ofReal_im]
  apply Complex.ext
  · rw [← trace_mat, (purity_schmidt _ _ _ (EuclideanSpace.basisFun (Fin d) ℂ).orthonormal
      (EuclideanSpace.basisFun (Fin d) ℂ).orthonormal _ (canon_expand mu)).1]
    simp only [Real.sq_sqrt (mu.nonnegative _), mu.total, Complex.one_re]
  · rw [hreal, Complex.one_im]

lemma canon_tangle {d : ℕ} (mu : SchmidtProbabilities d) :
    pureTangle (canonicalVector mu) = schmidtCost mu.probability := by
  rw [pureTangle_eq, (purity_schmidt _ _ _ (EuclideanSpace.basisFun (Fin d) ℂ).orthonormal
      (EuclideanSpace.basisFun (Fin d) ℂ).orthonormal _ (canon_expand mu)).2, schmidtCost]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (mu.nonnegative k)]

lemma canon_overlap {d : ℕ} (hd : 0 < d) (mu : SchmidtProbabilities d) :
    maximallyEntangledOverlap (pureDensity (canonicalVector mu)) =
      (∑ k, Real.sqrt (mu.probability k)) ^ 2 / d := by
  rw [overlap_pure hd]
  simp only [canonicalVector, if_true]
  rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- a minimiser at every feasible fidelity -/
lemma exists_min {d : ℕ} (hd : 2 ≤ d) {F : ℝ} (hF : F ∈ Set.Icc (1 / (d : ℝ)) 1) :
    ∃ psi : EuclideanSpace ℂ (Fin d × Fin d), IsState psi ∧
      maximallyEntangledOverlap (pureDensity psi) = F ∧ pureTangle psi = explicitQ d F := by
  have hd2 := dcast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have h0 : 0 < F := (inv_le hd).trans_le hF.1
  refine ⟨canonicalVector (minMu hd hF), canon_state _, ?_, ?_⟩
  · rw [canon_overlap (by omega), minMu_sqrt hd hF, Real.sq_sqrt (by positivity)]
    field_simp
  · rw [canon_tangle, minMu_cost hd hF]

lemma isState_tensor {I J : Type*} [Fintype I] [Fintype J] {a : EuclideanSpace ℂ I}
    {b : EuclideanSpace ℂ J} (ha : IsState a) (hb : IsState b) : IsState (tensorVec a b) := by
  rw [isState_iff_sum] at *
  simp only [tensorVec, Fintype.sum_prod_type, norm_mul, mul_pow, ← Finset.mul_sum, hb, mul_one, ha]

lemma tangle_tensor {I J : Type*} [Fintype I] [Fintype J] {a : EuclideanSpace ℂ I}
    {b : EuclideanSpace ℂ J} (ha : IsState a) (hb : IsState b) : pureTangle (tensorVec a b) = 0 := by
  have h := (purity_schmidt (K := Unit) (fun _ => 1) (fun _ => a) (fun _ => b)
    ⟨fun _ => ha, fun i j h => absurd (Subsingleton.elim i j) h⟩
    ⟨fun _ => hb, fun i j h => absurd (Subsingleton.elim i j) h⟩ (mat (tensorVec a b))
    (by intro i j; simp [mat, tensorVec])).2
  rw [pureTangle_eq, h]; simp

/-- product states reach every fidelity up to `1/d` -/
lemma exists_prod {d : ℕ} (hd : 2 ≤ d) {F : ℝ} (hF : F ∈ Set.Icc (0 : ℝ) (1 / (d : ℝ))) :
    ∃ psi : EuclideanSpace ℂ (Fin d × Fin d), IsState psi ∧ IsPureProductState psi ∧
      maximallyEntangledOverlap (pureDensity psi) = F ∧ pureTangle psi = 0 := by
  have hd2 := dcast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have h1 : (d : ℝ) * F ≤ 1 := by
    have := hF.2; rw [le_div_iff₀ hd0] at this; linarith
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1]
  let a : EuclideanSpace ℂ (Fin d) := EuclideanSpace.single i0 1
  let b : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 fun i =>
    if i = i0 then (Real.sqrt (d * F) : ℂ) else if i = i1 then (Real.sqrt (1 - d * F) : ℂ) else 0
  have ha : IsState a := by simp [a, IsState]
  have hb : IsState b := by
    rw [isState_iff_sum]
    have : ∀ i, ‖b i‖ ^ 2 = (if i = i0 then d * F else 0) + (if i = i1 then 1 - d * F else 0) := by
      intro i
      simp only [b]
      by_cases h2 : i = i0
      · simp only [h2, if_true, h01, if_false, add_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        exact Real.sq_sqrt (mul_nonneg hd0.le hF.1)
      · by_cases h3 : i = i1
        · simp only [h3, if_true, Ne.symm h01, if_false, zero_add, Complex.norm_real, Real.norm_eq_abs,
            sq_abs]
          exact Real.sq_sqrt (by linarith)
        · simp [h2, h3]
    simp [this, Finset.sum_add_distrib]
  refine ⟨tensorVec a b, isState_tensor ha hb, ⟨a, b, ha, hb, rfl⟩, ?_, tangle_tensor ha hb⟩
  rw [overlap_pure (by omega)]
  have : ∑ i, tensorVec a b (i, i) = (Real.sqrt (d * F) : ℂ) := by
    rw [Finset.sum_eq_single i0]
    · simp [tensorVec, a, b, -Complex.ofReal_mul, -Real.sqrt_mul]
    · intro x _ hx; simp [tensorVec, a, hx]
    · simp
  rw [this, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (mul_nonneg hd0.le hF.1)]
  field_simp

lemma LInv_tangle {d : ℕ} : LInv (pureTangle (I := Fin d) (J := Fin d)) :=
  fun A B psi => pureTangle_act A B psi

lemma LInv_conc {d : ℕ} : LInv (pureConcurrence (I := Fin d) (J := Fin d)) := fun A B psi => by
  rw [pureConcurrence_eq, pureConcurrence_eq, pureTangle_act]

lemma tangle_lower {d : ℕ} (hd : 2 ≤ d) {F : ℝ} (hF : F ∈ Set.Icc (0 : ℝ) 1)
    (e : PureEnsemble (Fin d × Fin d))
    (he : ∑ k, e.weight k * maximallyEntangledOverlap (pureDensity (e.vector k)) = F) :
    tangleFormula d F ≤ ∑ k, e.weight k * pureTangle (e.vector k) := by
  obtain ⟨a, b, ha, h, hv⟩ := line_tangle hd hF
  have := ens_line hd ha (f := id) monotone_id h e
  rw [he, hv] at this
  exact this

lemma conc_lower {d : ℕ} (hd : 2 ≤ d) {F : ℝ} (hF : F ∈ Set.Icc (0 : ℝ) 1)
    (e : PureEnsemble (Fin d × Fin d))
    (he : ∑ k, e.weight k * maximallyEntangledOverlap (pureDensity (e.vector k)) = F) :
    concurrenceFormula d F ≤ ∑ k, e.weight k * pureConcurrence (e.vector k) := by
  obtain ⟨a, b, ha, h, hv⟩ := line_conc hd hF
  have := ens_line hd ha (f := Real.sqrt) (fun _ _ => Real.sqrt_le_sqrt) h e
  rw [he, hv] at this
  exact this

/-- two states and a mixing weight realising the tangle formula -/
lemma tangle_pair {d : ℕ} (hd : 2 ≤ d) {F : ℝ} (hF : F ∈ Set.Icc (0 : ℝ) 1) :
    ∃ psi1 psi2 : EuclideanSpace ℂ (Fin d × Fin d), ∃ t ∈ Set.Icc (0 : ℝ) 1,
      IsState psi1 ∧ IsState psi2 ∧
      (1 - t) * maximallyEntangledOverlap (pureDensity psi1) +
        t * maximallyEntangledOverlap (pureDensity psi2) = F ∧
      (1 - t) * pureTangle psi1 + t * pureTangle psi2 = tangleFormula d F ∧
      (F ≤ tangentPoint d → pureTangle psi1 = tangleFormula d F ∧ t = 0) ∧
      (tangentPoint d < F → pureTangle psi1 = 2 * (2 * (d : ℝ) - 3) / ((d : ℝ) * ((d : ℝ) - 1)) ∧
        pureTangle psi2 = 2 * ((d : ℝ) - 1) / d ∧ t = (F - tangentPoint d) / (1 - tangentPoint d)) := by
  have hd2 := dcast hd
  by_cases h1 : F ≤ 1 / (d : ℝ)
  · obtain ⟨psi, hs, _, ho, ht⟩ := exists_prod hd ⟨hF.1, h1⟩
    have hv : tangleFormula d F = 0 := by rw [tangleFormula, if_pos h1]
    refine ⟨psi, psi, 0, by simp, hs, hs, by simp [ho], by simp [ht, hv], fun _ => ⟨by rw [ht, hv], rfl⟩,
      fun h => absurd (h1.trans_lt (tp_gt hd)) (not_lt.2 h.le)⟩
  have hF0 : F ∈ Set.Icc (1 / (d : ℝ)) 1 := ⟨(not_le.1 h1).le, hF.2⟩
  by_cases h2 : F ≤ tangentPoint d
  · obtain ⟨psi, hs, ho, ht⟩ := exists_min hd hF0
    have hv : tangleFormula d F = explicitQ d F := by rw [tangleFormula, if_neg h1, if_pos h2]
    exact ⟨psi, psi, 0, by simp, hs, hs, by simp [ho], by simp [ht, hv], fun _ => ⟨by rw [ht, hv], rfl⟩,
      fun h => absurd h2 (not_le.2 h)⟩
  · push Not at h2
    obtain ⟨psi1, hs1, ho1, ht1⟩ := exists_min hd (tp_mem hd)
    obtain ⟨psi2, hs2, ho2, ht2⟩ := exists_min hd (F := 1) ⟨hF0.1.trans hF.2, le_rfl⟩
    have hp : 0 < 1 - tangentPoint d := by linarith [hF.2]
    refine ⟨psi1, psi2, (F - tangentPoint d) / (1 - tangentPoint d),
      ⟨div_nonneg (by linarith) hp.le, (div_le_one hp).2 (by linarith [hF.2])⟩, hs1, hs2, ?_, ?_,
      fun h => absurd h2 (not_lt.2 h), fun _ => ⟨by rw [ht1, (tp_q hd).1], by rw [ht2, q_one hd], rfl⟩⟩
    · rw [ho1, ho2]; field_simp; ring
    · rw [ht1, ht2, (tp_q hd).1, q_one hd, tangleFormula, if_neg h1, if_neg (not_le.2 h2)]
      have hp' := hp.ne'
      have hd0 : (d : ℝ) ≠ 0 := by linarith
      have hn0 : (d : ℝ) - 1 ≠ 0 := by linarith
      have hpe : 1 - tangentPoint d = ((d : ℝ) - 2) ^ 2 / d ^ 2 := by
        rw [tangentPoint]; field_simp; ring
      have hd3 : (d : ℝ) - 2 ≠ 0 := by
        intro h; rw [hpe, h] at hp; simp at hp
      rw [hpe, tangentPoint]
      field_simp
      ring

lemma conc_pair {d : ℕ} (hd : 2 ≤ d) {F : ℝ} (hF : F ∈ Set.Icc (0 : ℝ) 1) :
    ∃ psi1 psi2 : EuclideanSpace ℂ (Fin d × Fin d), ∃ t ∈ Set.Icc (0 : ℝ) 1,
      IsState psi1 ∧ IsState psi2 ∧
      (1 - t) * maximallyEntangledOverlap (pureDensity psi1) +
        t * maximallyEntangledOverlap (pureDensity psi2) = F ∧
      (1 - t) * pureConcurrence psi1 + t * pureConcurrence psi2 = concurrenceFormula d F ∧
      IsPureProductState psi1 ∧ pureTangle psi2 = 2 * ((d : ℝ) - 1) / d ∧
      t = if F ≤ 1 / (d : ℝ) then 0 else ((d : ℝ) * F - 1) / ((d : ℝ) - 1) := by
  have hd2 := dcast hd
  have h1d : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  obtain ⟨psi2, hs2, ho2, ht2⟩ := exists_min hd (F := 1) ⟨h1d, le_rfl⟩
  rw [q_one hd] at ht2
  by_cases h1 : F ≤ 1 / (d : ℝ)
  · obtain ⟨psi, hs, hp, ho, ht⟩ := exists_prod hd ⟨hF.1, h1⟩
    exact ⟨psi, psi2, 0, by simp, hs, hs2, by simp [ho],
      by rw [pureConcurrence_eq, ht, concurrenceFormula, if_pos h1]; simp, hp, ht2, by rw [if_pos h1]⟩
  · obtain ⟨psi, hs, hp, ho, ht⟩ := exists_prod hd ⟨(inv_le hd).le, le_rfl⟩
    have hn : (0:ℝ) < (d : ℝ) - 1 := by linarith
    have hd0 : (d : ℝ) ≠ 0 := by linarith
    push Not at h1
    have h1' : 1 < (d : ℝ) * F := by rw [div_lt_iff₀ (by linarith)] at h1; linarith
    refine ⟨psi, psi2, ((d : ℝ) * F - 1) / ((d : ℝ) - 1),
      ⟨div_nonneg (by linarith) hn.le, (div_le_one hn).2 (by nlinarith [hF.2])⟩, hs, hs2, ?_, ?_, hp, ht2,
      by rw [if_neg (not_le.2 h1)]⟩
    · rw [ho, ho2]; field_simp; ring
    · rw [pureConcurrence_eq, pureConcurrence_eq, ht, ht2, Real.sqrt_zero, mul_zero, zero_add,
        concurrenceFormula, if_neg (not_le.2 h1)]
      have : 2 * ((d : ℝ) - 1) / d = (2 * d / ((d : ℝ) - 1)) * (((d : ℝ) - 1) / d) ^ 2 := by
        field_simp
      rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      field_simp

lemma iso_density {d : ℕ} (hd : 2 ≤ d) {F : ℝ} (hF : F ∈ Set.Icc (0 : ℝ) 1) :
    IsDensityMatrix (isotropicDensityAtFidelity d F) := by
  obtain ⟨p1, p2, t, ht, hs1, hs2, ho, _⟩ := tangle_pair hd hF
  obtain ⟨e, he, _⟩ := two_ens hd hs1 hs2 ht
  rw [ho] at he
  rw [← he]
  constructor
  · unfold ensembleDensity
    refine Matrix.posSemidef_sum _ fun k _ => ?_
    exact (pure_density (e.normalized k)).1.smul (by exact_mod_cast e.nonnegative k)
  · unfold ensembleDensity
    rw [Matrix.trace_sum]
    simp only [Matrix.trace_smul, trace_pure (e.normalized _), smul_eq_mul, mul_one]
    exact_mod_cast e.total

lemma tangle_iso {d : ℕ} (hd : 2 ≤ d) {F : ℝ} (hF : F ∈ Set.Icc (0 : ℝ) 1) :
    tangle (isotropicDensityAtFidelity d F) = tangleFormula d F := by
  obtain ⟨p1, p2, t, ht, hs1, hs2, ho, hv, _⟩ := tangle_pair hd hF
  obtain ⟨e, he, hg, _⟩ := two_ens hd hs1 hs2 ht
  rw [ho] at he
  refine roof_eq e he ((hg _ LInv_tangle).trans hv) fun e' he' => tangle_lower hd hF e' ?_
  rw [← overlap_ens (by omega), he', overlap_iso hd]

lemma conc_iso {d : ℕ} (hd : 2 ≤ d) {F : ℝ} (hF : F ∈ Set.Icc (0 : ℝ) 1) :
    concurrence (isotropicDensityAtFidelity d F) = concurrenceFormula d F := by
  obtain ⟨p1, p2, t, ht, hs1, hs2, ho, hv, _⟩ := conc_pair hd hF
  obtain ⟨e, he, hg, _⟩ := two_ens hd hs1 hs2 ht
  rw [ho] at he
  refine roof_eq e he ((hg _ LInv_conc).trans hv) fun e' he' => conc_lower hd hF e' ?_
  rw [← overlap_ens (by omega), he', overlap_iso hd]

end Me9

namespace Me9
open scoped ComplexOrder

/-! ### Schmidt data of pure states -/

lemma schmidt_apply {a b : ℕ} (s : SchmidtData a b) (i : Fin a) (j : Fin b) :
    mat (schmidtVector s) i j =
      ∑ k, (Real.sqrt (s.probability k) : ℂ) * (s.left k i * s.right k j) := by
  simp only [mat, schmidtVector, Matrix.of_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, tensorVec]

lemma schmidt_state {a b : ℕ} (s : SchmidtData a b) : IsState (schmidtVector s) := by
  apply isState_of_trace
  apply Complex.ext
  · rw [← trace_mat, (purity_schmidt _ _ _ s.leftOrthonormal s.rightOrthonormal _ (schmidt_apply s)).1]
    simp only [Real.sq_sqrt (s.nonnegative _), s.total, Complex.one_re]
  · simp only [Matrix.trace, Matrix.diag, pureDensity, Matrix.of_apply, Complex.mul_conj]
    rw [← Complex.ofReal_sum, Complex.ofReal_im, Complex.one_im]

lemma schmidt_tangle {a b : ℕ} (s : SchmidtData a b) :
    pureTangle (schmidtVector s) = schmidtCost s.probability := by
  rw [pureTangle_eq, (purity_schmidt _ _ _ s.leftOrthonormal s.rightOrthonormal _ (schmidt_apply s)).2,
    schmidtCost]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (s.nonnegative k)]

lemma exists_schmidt {a b : ℕ} {psi : EuclideanSpace ℂ (Fin a × Fin b)} (hpsi : IsState psi) :
    ∃ s : SchmidtData a b, psi = schmidtVector s := by
  have hext : ∀ s : SchmidtData a b, (∀ i j, mat psi i j = mat (schmidtVector s) i j) →
      psi = schmidtVector s := by
    intro s h; ext ⟨i, j⟩; exact h i j
  rcases le_total a b with hab | hab
  · obtain ⟨σ, l, r, hσ, hl, hr, hM⟩ := svd_le hab (mat psi)
    have ht : ∑ k, σ k ^ 2 = 1 := by
      rw [← (purity_schmidt σ l r hl hr _ hM).1, trace_mat, trace_pure hpsi, Complex.one_re]
    have hm : min a b = a := min_eq_left hab
    let c := finCongr hm
    refine ⟨⟨fun k => σ (c k) ^ 2, fun k => sq_nonneg _, (c.sum_comp fun k => σ k ^ 2).trans ht,
      fun k => l (c k), fun k => r (c k), hl.comp _ c.injective, hr.comp _ c.injective⟩, hext _ ?_⟩
    intro i j
    rw [schmidt_apply, hM]
    simp only [Real.sqrt_sq (hσ _)]
    exact (c.sum_comp fun k => (σ k : ℂ) * (l k i * r k j)).symm
  · obtain ⟨σ, l, r, hσ, hl, hr, hM⟩ := svd_le hab (mat psi)ᵀ
    have hM' : ∀ i j, mat psi i j = ∑ k, (σ k : ℂ) * (r k i * l k j) := by
      intro i j
      refine (hM j i).trans (Finset.sum_congr rfl fun k _ => by ring)
    have ht : ∑ k, σ k ^ 2 = 1 := by
      rw [← (purity_schmidt σ r l hr hl _ hM').1, trace_mat, trace_pure hpsi, Complex.one_re]
    have hm : min a b = b := min_eq_right hab
    let c := finCongr hm
    refine ⟨⟨fun k => σ (c k) ^ 2, fun k => sq_nonneg _, (c.sum_comp fun k => σ k ^ 2).trans ht,
      fun k => r (c k), fun k => l (c k), hr.comp _ c.injective, hl.comp _ c.injective⟩, hext _ ?_⟩
    intro i j
    rw [schmidt_apply, hM']
    simp only [Real.sqrt_sq (hσ _)]
    exact (c.sum_comp fun k => (σ k : ℂ) * (r k i * l k j)).symm

lemma prob_le_one {m : ℕ} {p : Fin m → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (i : Fin m) :
    p i ≤ 1 := by
  rw [← h1]; exact Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)

lemma cost_nonneg {m : ℕ} {p : Fin m → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) :
    0 ≤ schmidtCost p := by
  have : ∑ i, p i ^ 2 ≤ ∑ i, p i := Finset.sum_le_sum fun i _ => by
    nlinarith [h0 i, prob_le_one h0 h1 i]
  rw [h1] at this
  unfold schmidtCost
  linarith

lemma cost_gap {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ} (h1 : ∑ i, p i = 1) :
    2 * ((m : ℝ) - 1) / m - schmidtCost p = 2 * ∑ i, (p i - 1 / m) ^ 2 := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have : ∑ i, (p i - 1 / (m : ℝ)) ^ 2 = ∑ i, p i ^ 2 - 1 / m := by
    have : ∀ i, (p i - 1 / (m : ℝ)) ^ 2 = p i ^ 2 - 2 / m * p i + 1 / (m : ℝ) ^ 2 := by intro i; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  rw [this, schmidtCost]
  field_simp
  ring

lemma tangle_nonneg {a b : ℕ} {psi : EuclideanSpace ℂ (Fin a × Fin b)} (h : IsState psi) :
    0 ≤ pureTangle psi := by
  obtain ⟨s, rfl⟩ := exists_schmidt h
  rw [schmidt_tangle]
  exact cost_nonneg s.nonnegative s.total

lemma tangle_zero_iff {a b : ℕ} {psi : EuclideanSpace ℂ (Fin a × Fin b)} (h : IsState psi) :
    pureTangle psi = 0 ↔ IsPureProductState psi := by
  constructor
  · intro ht
    obtain ⟨s, rfl⟩ := exists_schmidt h
    rw [schmidt_tangle, schmidtCost] at ht
    have hle : ∀ i, 0 ≤ s.probability i - s.probability i ^ 2 := fun i => by
      nlinarith [s.nonnegative i, prob_le_one s.nonnegative s.total i]
    have hsum : ∑ i, (s.probability i - s.probability i ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, s.total]; linarith
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hle i).1 hsum
    have h01 : ∀ i, s.probability i = 0 ∨ s.probability i = 1 := by
      intro i
      have := hz i (Finset.mem_univ i)
      have h2 : s.probability i * (1 - s.probability i) = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (by linarith)
    obtain ⟨k, hk⟩ : ∃ k, s.probability k = 1 := by
      by_contra hc
      push Not at hc
      have : ∑ i, s.probability i = 0 :=
        Finset.sum_eq_zero fun i _ => (h01 i).resolve_right (hc i)
      rw [s.total] at this
      exact one_ne_zero this
    have hother : ∀ i, i ≠ k → s.probability i = 0 := by
      intro i hik
      refine (h01 i).resolve_right fun hi => ?_
      have : s.probability i + s.probability k ≤ ∑ j, s.probability j := by
        rw [← Finset.sum_pair hik]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => s.nonnegative j
      rw [s.total, hi, hk] at this
      norm_num at this
    refine ⟨s.left k, s.right k, s.leftOrthonormal.1 k, s.rightOrthonormal.1 k, ?_⟩
    rw [schmidtVector, Finset.sum_eq_single k]
    · rw [hk]; simp
    · intro i _ hik; rw [hother i hik]; simp
    · simp
  · rintro ⟨u, v, hu, hv, rfl⟩
    exact tangle_tensor hu hv

lemma max_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {psi : EuclideanSpace ℂ (Fin a × Fin b)}
    (h : IsState psi) :
    pureTangle psi ≤ 2 * ((min a b : ℝ) - 1) / min a b ∧
    (pureTangle psi = 2 * ((min a b : ℝ) - 1) / min a b ↔ IsMaximallyEntangled psi) := by
  have hm : 0 < min a b := lt_min ha hb
  have hc : (min a b : ℝ) = ((min a b : ℕ) : ℝ) := by push_cast; rfl
  constructor
  · obtain ⟨s, rfl⟩ := exists_schmidt h
    have := cost_gap hm s.total
    have h2 : 0 ≤ ∑ i, (s.probability i - 1 / ((min a b : ℕ) : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [schmidt_tangle, hc]
    linarith
  · constructor
    · intro ht
      obtain ⟨s, rfl⟩ := exists_schmidt h
      have := cost_gap hm s.total
      rw [schmidt_tangle, hc] at ht
      have h2 : ∑ i, (s.probability i - 1 / ((min a b : ℕ) : ℝ)) ^ 2 = 0 := by linarith
      refine ⟨s, rfl, fun i => ?_⟩
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h2 i (Finset.mem_univ i)
      rw [hc]
      linarith [pow_eq_zero_iff (two_ne_zero) |>.1 this]
    · rintro ⟨s, rfl, hs⟩
      have := cost_gap hm s.total
      rw [schmidt_tangle, hc]
      have h2 : ∑ i, (s.probability i - 1 / ((min a b : ℕ) : ℝ)) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hs i, hc]; ring
      linarith

lemma max_iff_sq {d : ℕ} (hd : 0 < d) {psi : EuclideanSpace ℂ (Fin d × Fin d)} (h : IsState psi) :
    IsMaximallyEntangled psi ↔ pureTangle psi = 2 * ((d : ℝ) - 1) / d := by
  have := (max_iff hd hd h).2
  simp only [min_self] at this
  exact this.symm

lemma cost_pairs {m : ℕ} {p : Fin m → ℝ} (h1 : ∑ i, p i = 1) :
    schmidtCost p = 4 * ∑ i, ∑ j, (if i < j then p i * p j else 0) := by
  have h2 : ∑ i, ∑ j, p i * p j = 1 := by
    simp only [← Finset.mul_sum, h1, mul_one]
  have h3 : ∀ i j, p i * p j = (if i < j then p i * p j else 0) + (if j < i then p j * p i else 0) +
      (if i = j then p i ^ 2 else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.not_gt, h.ne]
    · subst h; simp; ring
    · simp [h, h.not_gt, h.ne']; ring
  have h4 : ∑ i, ∑ j, (if j < i then p j * p i else 0) = ∑ i, ∑ j, (if i < j then p i * p j else 0) :=
    Finset.sum_comm
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h3 i j] at h2
  simp only [Finset.sum_add_distrib] at h2
  rw [h4] at h2
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true] at h2
  unfold schmidtCost
  linarith

/-- members of an ensemble for a pure density agree with it -/
lemma ens_pure {I : Type*} [Fintype I] {psi : EuclideanSpace ℂ I} (h : IsState psi) (e : PureEnsemble I)
    (he : ensembleDensity e.weight e.vector = pureDensity psi) (k : Fin e.count) (hk : 0 < e.weight k) :
    pureDensity (e.vector k) = pureDensity psi := by
  have hq : ∀ phi : EuclideanSpace ℂ I, ∑ i, ∑ j, (starRingEnd ℂ) (psi i) * pureDensity phi i j * psi j =
      ((‖inner ℂ psi phi‖ ^ 2 : ℝ) : ℂ) := by
    intro phi
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, inner_eq_sum, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [pureDensity, Matrix.of_apply, map_mul, Complex.conj_conj]
    ring
  have hself : ‖inner ℂ psi psi‖ ^ 2 = 1 := by
    rw [inner_self_eq_norm_sq_to_K, show ‖psi‖ = 1 from h]; simp
  have hsum : ∑ k, e.weight k * ‖inner ℂ psi (e.vector k)‖ ^ 2 = 1 := by
    have h1 : ∑ i, ∑ j, (starRingEnd ℂ) (psi i) * ensembleDensity e.weight e.vector i j * psi j =
        ((∑ k, e.weight k * ‖inner ℂ psi (e.vector k)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      simp only [Complex.ofReal_mul, ← hq, ensembleDensity, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [he, hq, hself] at h1
    exact_mod_cast h1.symm
  have hle : ∀ k, ‖inner ℂ psi (e.vector k)‖ ≤ 1 := by
    intro k
    refine (norm_inner_le_norm _ _).trans ?_
    rw [show ‖psi‖ = 1 from h, show ‖e.vector k‖ = 1 from e.normalized k, one_mul]
  have hterm : ∀ k, 0 ≤ e.weight k - e.weight k * ‖inner ℂ psi (e.vector k)‖ ^ 2 := by
    intro k
    have : ‖inner ℂ psi (e.vector k)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hle k)
    nlinarith [e.nonnegative k]
  have hz : ∑ k, (e.weight k - e.weight k * ‖inner ℂ psi (e.vector k)‖ ^ 2) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, e.total, sub_self]
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hterm k).1 hz k (Finset.mem_univ k)
  have h3 : ‖inner ℂ psi (e.vector k)‖ ^ 2 = 1 := by
    have : e.weight k * (1 - ‖inner ℂ psi (e.vector k)‖ ^ 2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h4 | h4
    · exact absurd h4 hk.ne'
    · linarith
  have h4 : ‖inner ℂ psi (e.vector k)‖ = ‖psi‖ * ‖e.vector k‖ := by
    rw [show ‖psi‖ = 1 from h, show ‖e.vector k‖ = 1 from e.normalized k, one_mul]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3
  have hpsi0 : psi ≠ 0 := by
    intro h0
    have h' : ‖psi‖ = 1 := h
    rw [h0, norm_zero] at h'
    exact zero_ne_one h'
  have hv0 : e.vector k ≠ 0 := by
    intro h0
    have h' : ‖e.vector k‖ = 1 := e.normalized k
    rw [h0, norm_zero] at h'
    exact zero_ne_one h'
  obtain ⟨r, hr0, hr⟩ := (norm_inner_eq_norm_iff hpsi0 hv0).1 h4
  have hr1 : ‖r‖ = 1 := by
    have h' : ‖e.vector k‖ = 1 := e.normalized k
    rw [hr, norm_smul, show ‖psi‖ = 1 from h, mul_one] at h'
    exact h'
  have hrr : r * (starRingEnd ℂ) r = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hr1]; simp
  ext i j
  rw [hr]
  simp only [pureDensity, Matrix.of_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, map_mul]
  linear_combination (psi i * (starRingEnd ℂ) (psi j)) * hrr

/-- the convex roof of a cost depending only on the density agrees with it on pure states -/
lemma roof_pure {I : Type*} [Fintype I] {cost : EuclideanSpace ℂ I → ℝ}
    (hc : ∀ x y : EuclideanSpace ℂ I, pureDensity x = pureDensity y → cost x = cost y)
    {psi : EuclideanSpace ℂ I} (h : IsState psi) : convexRoof cost (pureDensity psi) = cost psi := by
  have hv : ∀ e : PureEnsemble I, ensembleDensity e.weight e.vector = pureDensity psi →
      ∑ k, e.weight k * cost (e.vector k) = cost psi := by
    intro e he
    have : ∀ k, e.weight k * cost (e.vector k) = e.weight k * cost psi := by
      intro k
      rcases (e.nonnegative k).eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · rw [hc _ _ (ens_pure h e he k h0)]
    simp only [this, ← Finset.sum_mul, e.total, one_mul]
  refine roof_eq (Papers.Independent.Information100.P03.singletonEnsemble psi h) ?_ (hv _ ?_)
    fun e' he' => (hv e' he').ge
  all_goals
    change (∑ _ : Fin 1, ((1 : ℝ) : ℂ) • pureDensity psi) = pureDensity psi
    simp

lemma tangle_congr {I J : Type*} [Fintype I] [Fintype J] (x y : EuclideanSpace ℂ (I × J))
    (h : pureDensity x = pureDensity y) : pureTangle x = pureTangle y := by
  rw [pureTangle, pureTangle, h]

lemma conc_congr {I J : Type*} [Fintype I] [Fintype J] (x y : EuclideanSpace ℂ (I × J))
    (h : pureDensity x = pureDensity y) : pureConcurrence x = pureConcurrence y := by
  rw [pureConcurrence_eq, pureConcurrence_eq, tangle_congr x y h]

set_option maxHeartbeats 2000000 in
lemma contDiff_tangle {I J : Type*} [Fintype I] [Fintype J] :
    ContDiff ℝ ⊤ (pureTangle (I := I) (J := J)) := by
  have hc : ∀ p : I × J, ContDiff ℝ ⊤ fun psi : EuclideanSpace ℂ (I × J) => psi p := fun p =>
    (((EuclideanSpace.proj p : EuclideanSpace ℂ (I × J) →L[ℂ] ℂ)).restrictScalars ℝ).contDiff
  have hcc : ∀ p : I × J, ContDiff ℝ ⊤ fun psi : EuclideanSpace ℂ (I × J) => (starRingEnd ℂ) (psi p) :=
    fun p => Complex.conjCLE.contDiff.comp (hc p)
  have e : pureTangle (I := I) (J := J) = fun psi => 2 * (1 - Complex.reCLM
      (∑ i, ∑ k, (∑ j, psi (i, j) * (starRingEnd ℂ) (psi (k, j))) *
        (∑ j, psi (k, j) * (starRingEnd ℂ) (psi (i, j))))) := by
    funext psi
    simp only [pureTangle, marginalTangle, Matrix.trace, Matrix.diag, Matrix.mul_apply, traceRight,
      pureDensity, Matrix.of_apply, Complex.reCLM_apply]
  rw [e]
  have hg : ∀ i k : I, ContDiff ℝ ⊤ fun psi : EuclideanSpace ℂ (I × J) =>
      ∑ j, psi (i, j) * (starRingEnd ℂ) (psi (k, j)) := fun i k =>
    ContDiff.sum fun j _ => (hc (i, j)).mul (hcc (k, j))
  have hs : ContDiff ℝ ⊤ fun psi : EuclideanSpace ℂ (I × J) =>
      ∑ i, ∑ k, (∑ j, psi (i, j) * (starRingEnd ℂ) (psi (k, j))) *
        (∑ j, psi (k, j) * (starRingEnd ℂ) (psi (i, j))) :=
    ContDiff.sum fun i _ => ContDiff.sum fun k _ => (hg i k).mul (hg k i)
  exact contDiff_const.mul (contDiff_const.sub (Complex.reCLM.contDiff.comp hs))

end Me9

namespace Me9
open scoped ComplexOrder

/-! ### Spectral expansions -/

section spec
variable {I : Type*} [Fintype I] [DecidableEq I]

lemma onb_complete (v : OrthonormalBasis I ℂ (EuclideanSpace ℂ I)) (i i' : I) :
    ∑ k, v k i * (starRingEnd ℂ) (v k i') = if i = i' then 1 else 0 := by
  have := v.sum_repr (EuclideanSpace.single i' (1 : ℂ))
  have := congrArg (fun z : EuclideanSpace ℂ I => z i) this
  simp only [OrthonormalBasis.repr_apply_apply, inner_eq_sum] at this
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    EuclideanSpace.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at this
  rw [← this]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma spec_entry {A : Matrix I I ℂ} (hA : A.IsHermitian) (i j : I) :
    A i j = ∑ k, (hA.eigenvalues k : ℂ) *
      (hA.eigenvectorBasis k i * (starRingEnd ℂ) (hA.eigenvectorBasis k j)) := by
  have hmul : ∀ k, ∑ i', A i i' * hA.eigenvectorBasis k i' =
      hA.eigenvalues k * hA.eigenvectorBasis k i := by
    intro k
    have := congrFun (hA.mulVec_eigenvectorBasis k) i
    simpa [Matrix.mulVec, dotProduct] using this
  calc A i j = ∑ i', A i i' * (if i' = j then 1 else 0) := by simp
    _ = ∑ i', A i i' * ∑ k, hA.eigenvectorBasis k i' * (starRingEnd ℂ) (hA.eigenvectorBasis k j) := by
        simp only [onb_complete]
    _ = ∑ k, (∑ i', A i i' * hA.eigenvectorBasis k i') * (starRingEnd ℂ) (hA.eigenvectorBasis k j) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        simp only [hmul]
        exact Finset.sum_congr rfl fun _ _ => by ring

/-- quadratic form -/
def qf (A : Matrix I I ℂ) (x : EuclideanSpace ℂ I) : ℂ :=
  ∑ i, ∑ j, (starRingEnd ℂ) (x i) * A i j * x j

lemma qf_spec {A : Matrix I I ℂ} (hA : A.IsHermitian) (x : EuclideanSpace ℂ I) :
    qf A x = ((∑ k, ‖inner ℂ (hA.eigenvectorBasis k) x‖ ^ 2 * hA.eigenvalues k : ℝ) : ℂ) := by
  have h1 : ∀ k, ((‖inner ℂ (hA.eigenvectorBasis k) x‖ ^ 2 * hA.eigenvalues k : ℝ) : ℂ) =
      ∑ i, ∑ j, (starRingEnd ℂ) (x i) * ((hA.eigenvalues k : ℂ) * (hA.eigenvectorBasis k i *
        (starRingEnd ℂ) (hA.eigenvectorBasis k j))) * x j := by
    intro k
    rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm (inner ℂ _ x),
      inner_eq_sum, map_sum, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, Complex.conj_conj]
    ring
  rw [Complex.ofReal_sum]
  simp only [h1, qf]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [spec_entry hA i j, Finset.mul_sum, Finset.sum_mul]

lemma qf_eig {A : Matrix I I ℂ} (hA : A.IsHermitian) (i : I) :
    qf A (hA.eigenvectorBasis i) = (hA.eigenvalues i : ℂ) := by
  rw [qf_spec hA]
  congr 1
  simp only [orthonormal_iff_ite.1 hA.eigenvectorBasis.orthonormal]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [hk]
  · simp

lemma dens_herm {A : Matrix I I ℂ} (hA : IsDensityMatrix A) : A.IsHermitian := hA.1.isHermitian

lemma eig_sum {A : Matrix I I ℂ} (hA : IsDensityMatrix A) : ∑ k, hA.1.isHermitian.eigenvalues k = 1 := by
  have h := hA.1.isHermitian.trace_eq_sum_eigenvalues
  have h2 : ((∑ k, hA.1.isHermitian.eigenvalues k : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_sum]; exact h.symm.trans hA.2
  exact_mod_cast h2

lemma eig_nonneg {A : Matrix I I ℂ} (hA : IsDensityMatrix A) (k : I) :
    0 ≤ hA.1.isHermitian.eigenvalues k := hA.1.eigenvalues_nonneg k

lemma eig_mem {A : Matrix I I ℂ} (hA : IsDensityMatrix A) (k : I) :
    hA.1.isHermitian.eigenvalues k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨eig_nonneg hA k, by
    rw [← eig_sum hA]
    exact Finset.single_le_sum (fun j _ => eig_nonneg hA j) (Finset.mem_univ k)⟩

end spec

lemma spectralTrace_eq {d : ℕ} (f : ℝ → ℝ) {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    spectralTrace f A = ∑ k, f (hA.eigenvalues k) := by
  have : (cfc f A).trace = ∑ k, ((f (hA.eigenvalues k) : ℝ) : ℂ) := by
    rw [hA.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm,
      ← mul_assoc, Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
    rfl
  rw [spectralTrace, this, ← Complex.ofReal_sum, Complex.ofReal_re]

/-- the marginal tangle in terms of the Frobenius norm -/
lemma trace_sq {I : Type*} [Fintype I] {A : Matrix I I ℂ} (hA : A.IsHermitian) :
    (A * A).trace.re = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  have : (A * A).trace = ((∑ i, ∑ j, ‖A i j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← hA.apply j i, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    rfl
  rw [this, Complex.ofReal_re]

lemma norm_convex_sq (z w : ℂ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ‖(p : ℂ) * z + ((1 - p : ℝ) : ℂ) * w‖ ^ 2 ≤ p * ‖z‖ ^ 2 + (1 - p) * ‖w‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  have : 0 ≤ p * (1 - p) := mul_nonneg h0 (by linarith)
  nlinarith [mul_nonneg this (sq_nonneg (z.re - w.re)), mul_nonneg this (sq_nonneg (z.im - w.im))]

lemma mix_herm {I : Type*} [Fintype I] {A B : Matrix I I ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (p : ℝ) : ((p : ℂ) • A + ((1 - p : ℝ) : ℂ) • B).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, hA.eq, hB.eq]
  simp only [RCLike.star_def, Complex.conj_ofReal]

lemma mix_density {I : Type*} [Fintype I] {A B : Matrix I I ℂ} (hA : IsDensityMatrix A)
    (hB : IsDensityMatrix B) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsDensityMatrix ((p : ℂ) • A + ((1 - p : ℝ) : ℂ) • B) := by
  constructor
  · exact (hA.1.smul (by exact_mod_cast h0)).add (hB.1.smul (by exact_mod_cast sub_nonneg.2 h1))
  · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hA.2, hB.2]
    push_cast
    simp

lemma marg_concave {I : Type*} [Fintype I] {A B : Matrix I I ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    p * marginalTangle A + (1 - p) * marginalTangle B ≤
      marginalTangle ((p : ℂ) • A + ((1 - p : ℝ) : ℂ) • B) := by
  unfold marginalTangle
  rw [trace_sq hA, trace_sq hB, trace_sq (mix_herm hA hB p)]
  have : ∑ i, ∑ j, ‖((p : ℂ) • A + ((1 - p : ℝ) : ℂ) • B) i j‖ ^ 2 ≤
      p * (∑ i, ∑ j, ‖A i j‖ ^ 2) + (1 - p) * ∑ i, ∑ j, ‖B i j‖ ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => norm_convex_sq _ _ h0 h1
  linarith

lemma marg_nonneg {I : Type*} [Fintype I] {A : Matrix I I ℂ} (hA : IsDensityMatrix A) :
    0 ≤ marginalTangle A := by
  classical
  have h : (A * A).trace.re ≤ 1 := by
    have h1 : (A * A).trace = ∑ k, ((hA.1.isHermitian.eigenvalues k ^ 2 : ℝ) : ℂ) := by
      set v := hA.1.isHermitian.eigenvectorBasis with hv
      set lam := hA.1.isHermitian.eigenvalues with hlam
      have hmul : ∀ k i, ∑ i', A i i' * v k i' = lam k * v k i := by
        intro k i
        have := congrFun (hA.1.isHermitian.mulVec_eigenvectorBasis k) i
        simpa [Matrix.mulVec, dotProduct] using this
      calc (A * A).trace = ∑ i, ∑ j, A i j * ∑ k, (lam k : ℂ) * (v k j * (starRingEnd ℂ) (v k i)) := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
              rw [← spec_entry hA.1.isHermitian j i]
        _ = ∑ k, ∑ i, (lam k : ℂ) * (starRingEnd ℂ) (v k i) * ∑ j, A i j * v k j := by
            simp only [Finset.mul_sum]
            conv_rhs => rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ k, (lam k : ℂ) ^ 2 * inner ℂ (v k) (v k) := by
            simp only [hmul, inner_eq_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by
            simp only [orthonormal_iff_ite.1 v.orthonormal, if_true, mul_one]
            exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
    rw [h1, ← Complex.ofReal_sum, Complex.ofReal_re, ← eig_sum hA]
    refine Finset.sum_le_sum fun k _ => ?_
    have := eig_mem hA k
    nlinarith [this.1, this.2]
  unfold marginalTangle
  linarith

lemma sqrt_concave_step {a b c p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (h : p * a + (1 - p) * b ≤ c) :
    p * Real.sqrt a + (1 - p) * Real.sqrt b ≤ Real.sqrt c := by
  apply Real.le_sqrt_of_sq_le
  refine le_trans ?_ h
  have h2 := Real.sq_sqrt ha
  have h3 := Real.sq_sqrt hb
  have : 0 ≤ p * (1 - p) := mul_nonneg h0 (by linarith)
  nlinarith [mul_nonneg this (sq_nonneg (Real.sqrt a - Real.sqrt b))]

lemma spectral_concave {d : ℕ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) f)
    {rho sigma : Matrix (Fin d) (Fin d) ℂ} (hrho : IsDensityMatrix rho) (hsigma : IsDensityMatrix sigma)
    {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    p * spectralTrace f rho + (1 - p) * spectralTrace f sigma ≤
      spectralTrace f ((p : ℂ) • rho + ((1 - p : ℝ) : ℂ) • sigma) := by
  have hX := mix_density hrho hsigma h0 h1
  set X := (p : ℂ) • rho + ((1 - p : ℝ) : ℂ) • sigma with hXdef
  rw [spectralTrace_eq f hrho.1.isHermitian, spectralTrace_eq f hsigma.1.isHermitian,
    spectralTrace_eq f hX.1.isHermitian]
  set e := hX.1.isHermitian.eigenvectorBasis
  -- Jensen for each density
  have jensen : ∀ {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsDensityMatrix A),
      (∀ i, (∑ k, ‖inner ℂ (hA.1.isHermitian.eigenvectorBasis k) (e i)‖ ^ 2 *
        hA.1.isHermitian.eigenvalues k) ∈ Set.Icc (0 : ℝ) 1) ∧
      ∑ k, f (hA.1.isHermitian.eigenvalues k) ≤
        ∑ i, f (∑ k, ‖inner ℂ (hA.1.isHermitian.eigenvectorBasis k) (e i)‖ ^ 2 *
          hA.1.isHermitian.eigenvalues k) := by
    intro A hA
    have hr : ∀ i, ∑ k, ‖inner ℂ (hA.1.isHermitian.eigenvectorBasis k) (e i)‖ ^ 2 = 1 := by
      intro i
      rw [OrthonormalBasis.sum_sq_norm_inner_right, e.orthonormal.1 i, one_pow]
    have hc : ∀ k, ∑ i, ‖inner ℂ (hA.1.isHermitian.eigenvectorBasis k) (e i)‖ ^ 2 = 1 := by
      intro k
      rw [OrthonormalBasis.sum_sq_norm_inner_left, hA.1.isHermitian.eigenvectorBasis.orthonormal.1 k,
        one_pow]
    refine ⟨fun i => ?_, ?_⟩
    · have := (convex_Icc (0 : ℝ) 1).sum_mem (t := Finset.univ)
        (fun k _ => sq_nonneg ‖inner ℂ (hA.1.isHermitian.eigenvectorBasis k) (e i)‖) (hr i)
        (fun k _ => eig_mem hA k)
      simpa only [smul_eq_mul] using this
    · calc ∑ k, f (hA.1.isHermitian.eigenvalues k)
          = ∑ k, (∑ i, ‖inner ℂ (hA.1.isHermitian.eigenvectorBasis k) (e i)‖ ^ 2) *
              f (hA.1.isHermitian.eigenvalues k) := by simp only [hc, one_mul]
        _ = ∑ i, ∑ k, ‖inner ℂ (hA.1.isHermitian.eigenvectorBasis k) (e i)‖ ^ 2 *
              f (hA.1.isHermitian.eigenvalues k) := by
            simp only [Finset.sum_mul]; rw [Finset.sum_comm]
        _ ≤ _ := Finset.sum_le_sum fun i _ => by
            have := hf.le_map_sum (t := Finset.univ)
              (fun k _ => sq_nonneg ‖inner ℂ (hA.1.isHermitian.eigenvectorBasis k) (e i)‖) (hr i)
              (fun k _ => eig_mem hA k)
            simpa only [smul_eq_mul] using this
  obtain ⟨hr1, hr2⟩ := jensen hrho
  obtain ⟨hs1, hs2⟩ := jensen hsigma
  have hval : ∀ i, hX.1.isHermitian.eigenvalues i =
      p * (∑ k, ‖inner ℂ (hrho.1.isHermitian.eigenvectorBasis k) (e i)‖ ^ 2 *
          hrho.1.isHermitian.eigenvalues k) +
      (1 - p) * (∑ k, ‖inner ℂ (hsigma.1.isHermitian.eigenvectorBasis k) (e i)‖ ^ 2 *
          hsigma.1.isHermitian.eigenvalues k) := by
    intro i
    have h2 := qf_eig hX.1.isHermitian i
    have h3 : qf X (e i) = (p : ℂ) * qf rho (e i) + ((1 - p : ℝ) : ℂ) * qf sigma (e i) := by
      simp only [qf, hXdef, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h3, qf_spec hrho.1.isHermitian, qf_spec hsigma.1.isHermitian] at h2
    exact_mod_cast h2.symm
  calc _ ≤ p * _ + (1 - p) * _ :=
        add_le_add (mul_le_mul_of_nonneg_left hr2 h0) (mul_le_mul_of_nonneg_left hs2 (by linarith))
    _ ≤ _ := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hval i]
        have := hf.2 (hr1 i) (hs1 i) h0 (sub_nonneg.2 h1) (by ring)
        simpa only [smul_eq_mul] using this

end Me9

namespace Me9
open scoped ComplexOrder

/-! ### Attainment and convexity of roofs -/

/-- an ensemble indexed by an arbitrary finite type -/
def mkE {I ι : Type*} [Fintype I] [Fintype ι] (w : ι → ℝ) (v : ι → EuclideanSpace ℂ I)
    (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (hv : ∀ i, IsState (v i)) : PureEnsemble I where
  count := Fintype.card ι
  weight := fun k => w ((Fintype.equivFin ι).symm k)
  vector := fun k => v ((Fintype.equivFin ι).symm k)
  nonnegative := fun _ => h0 _
  total := ((Fintype.equivFin ι).symm.sum_comp w).trans h1
  normalized := fun _ => hv _

lemma mkE_sum {I ι : Type*} [Fintype I] [Fintype ι] {w : ι → ℝ} {v : ι → EuclideanSpace ℂ I}
    (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (hv : ∀ i, IsState (v i)) (g : EuclideanSpace ℂ I → ℝ) :
    ∑ k, (mkE w v h0 h1 hv).weight k * g ((mkE w v h0 h1 hv).vector k) = ∑ i, w i * g (v i) :=
  (Fintype.equivFin ι).symm.sum_comp fun i => w i * g (v i)

lemma mkE_density {I ι : Type*} [Fintype I] [Fintype ι] {w : ι → ℝ} {v : ι → EuclideanSpace ℂ I}
    (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (hv : ∀ i, IsState (v i)) :
    ensembleDensity (mkE w v h0 h1 hv).weight (mkE w v h0 h1 hv).vector =
      ∑ i, (w i : ℂ) • pureDensity (v i) :=
  (Fintype.equivFin ι).symm.sum_comp fun i => (w i : ℂ) • pureDensity (v i)

lemma ens_density {I : Type*} [Fintype I] (e : PureEnsemble I) :
    IsDensityMatrix (ensembleDensity e.weight e.vector) := by
  constructor
  · unfold ensembleDensity
    refine Matrix.posSemidef_sum _ fun k _ => ?_
    exact (pure_density (e.normalized k)).1.smul (by exact_mod_cast e.nonnegative k)
  · unfold ensembleDensity
    rw [Matrix.trace_sum]
    simp only [Matrix.trace_smul, trace_pure (e.normalized _), smul_eq_mul, mul_one]
    exact_mod_cast e.total

lemma spec_sum {I : Type*} [Fintype I] [DecidableEq I] {rho : Matrix I I ℂ} (h : IsDensityMatrix rho) :
    rho = ∑ k, (h.1.isHermitian.eigenvalues k : ℂ) • pureDensity (h.1.isHermitian.eigenvectorBasis k) := by
  ext i j
  rw [spec_entry h.1.isHermitian i j, Matrix.sum_apply]
  rfl

lemma exists_ens {I : Type*} [Fintype I] {rho : Matrix I I ℂ} (h : IsDensityMatrix rho) :
    ∃ e : PureEnsemble I, ensembleDensity e.weight e.vector = rho := by
  classical
  refine ⟨mkE h.1.isHermitian.eigenvalues (fun k => h.1.isHermitian.eigenvectorBasis k)
    (eig_nonneg h) (eig_sum h) (fun k => h.1.isHermitian.eigenvectorBasis.orthonormal.1 k), ?_⟩
  exact (mkE_density _ _ _).trans (spec_sum h).symm

/-- the values whose infimum is the roof -/
def roofValues {I : Type*} [Fintype I] (cost : EuclideanSpace ℂ I → ℝ) (rho : Matrix I I ℂ) : Set ℝ :=
  {a : ℝ | ∃ e : PureEnsemble I, ensembleDensity e.weight e.vector = rho ∧
    a = ∑ k, e.weight k * cost (e.vector k)}

lemma cont_pure {I : Type*} [Fintype I] :
    Continuous fun psi : EuclideanSpace ℂ I => (pureDensity psi : I → I → ℂ) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  have h : ∀ a, Continuous fun psi : EuclideanSpace ℂ I => psi a := fun a =>
    (EuclideanSpace.proj a : EuclideanSpace ℂ I →L[ℂ] ℂ).continuous
  exact (h a).mul (Complex.continuous_conj.comp (h b))

lemma roof_least {I : Type*} [Fintype I] {cost : EuclideanSpace ℂ I → ℝ} (hc : Continuous cost)
    {rho : Matrix I I ℂ} (h : IsDensityMatrix rho) :
    IsLeast (roofValues cost rho) (convexRoof cost rho) := by
  let G : EuclideanSpace ℂ I → (I → I → ℂ) × ℝ := fun psi => (pureDensity psi, cost psi)
  have hG : Continuous G := cont_pure.prodMk hc
  let S : Set (EuclideanSpace ℂ I) := Metric.sphere 0 1
  have hS : ∀ v, v ∈ S ↔ IsState v := fun v => by
    simp only [S, mem_sphere_iff_norm, sub_zero, IsState]
  have hK : IsCompact (convexHull ℝ (G '' S)) :=
    aux_mgl_isCompact_convexHull ((isCompact_sphere _ _).image hG)
  have hset : roofValues cost rho = Prod.snd '' (convexHull ℝ (G '' S) ∩ {p | p.1 = rho}) := by
    ext c
    constructor
    · rintro ⟨e, he, rfl⟩
      refine ⟨((rho : I → I → ℂ), _), ⟨?_, rfl⟩, rfl⟩
      have h1 : ∑ k, e.weight k • G (e.vector k) ∈ convexHull ℝ (G '' S) :=
        (convex_convexHull ℝ _).sum_mem (fun k _ => e.nonnegative k) e.total
          fun k _ => subset_convexHull ℝ _ ⟨_, (hS _).2 (e.normalized k), rfl⟩
      convert h1 using 1
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum, ← he]
        unfold ensembleDensity
        dsimp only
        exact Finset.sum_congr rfl fun k _ => by ext a b; exact Complex.real_smul.symm
      · rw [Prod.snd_sum]; rfl
    · rintro ⟨⟨r, c⟩, ⟨hx, hr⟩, rfl⟩
      obtain ⟨ι, _, w, z, hw0, hw1, hz, hX⟩ := mem_convexHull_iff_exists_fintype.1 hx
      choose v hvS hv using hz
      refine ⟨mkE w v hw0 hw1 fun i => (hS _).1 (hvS i), ?_, ?_⟩
      · rw [mkE_density]
        have h1 := congrArg Prod.fst hX
        rw [Prod.fst_sum] at h1
        rw [← show r = rho from hr, ← show _ = r from h1]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hv i]
        ext a b; exact Complex.real_smul.symm
      · rw [mkE_sum]
        have h1 := congrArg Prod.snd hX
        rw [Prod.snd_sum] at h1
        rw [← show _ = c from h1]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hv i]; rfl
  have hcl : IsClosed {p : (I → I → ℂ) × ℝ | p.1 = rho} := isClosed_eq continuous_fst continuous_const
  have hcomp : IsCompact (roofValues cost rho) := by
    rw [hset]; exact (hK.inter_right hcl).image continuous_snd
  have hne : (roofValues cost rho).Nonempty := by
    obtain ⟨e, he⟩ := exists_ens h
    exact ⟨_, e, he, rfl⟩
  obtain ⟨m, hm⟩ := hcomp.exists_isLeast hne
  have : convexRoof cost rho = m := hm.csInf_eq
  rw [this]; exact hm

lemma roof_attained {I : Type*} [Fintype I] {cost : EuclideanSpace ℂ I → ℝ} (hc : Continuous cost)
    {rho : Matrix I I ℂ} (h : IsDensityMatrix rho) :
    ∃ e : PureEnsemble I, IsOptimalPureEnsemble cost rho e := by
  obtain ⟨e, he, hv⟩ := (roof_least hc h).1
  exact ⟨e, he, hv.symm⟩

lemma roof_le {I : Type*} [Fintype I] {cost : EuclideanSpace ℂ I → ℝ} (hc : Continuous cost)
    (e : PureEnsemble I) :
    convexRoof cost (ensembleDensity e.weight e.vector) ≤ ∑ k, e.weight k * cost (e.vector k) :=
  (roof_least hc (ens_density e)).2 ⟨e, rfl, rfl⟩

lemma roof_convex {I : Type*} [Fintype I] {cost : EuclideanSpace ℂ I → ℝ} (hc : Continuous cost)
    {rho sigma : Matrix I I ℂ} (h1 : IsDensityMatrix rho) (h2 : IsDensityMatrix sigma)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    convexRoof cost ((p : ℂ) • rho + ((1 - p : ℝ) : ℂ) • sigma) ≤
      p * convexRoof cost rho + (1 - p) * convexRoof cost sigma := by
  obtain ⟨e1, he1, hv1⟩ := roof_attained hc h1
  obtain ⟨e2, he2, hv2⟩ := roof_attained hc h2
  have h := roof_le hc (mixE (1 - p) (by linarith) (by linarith) e1 e2)
  rw [mixE_density, mixE_sum, he1, he2, hv1, hv2, sub_sub_cancel] at h
  exact h

lemma cont_tangle {I J : Type*} [Fintype I] [Fintype J] :
    Continuous (pureTangle (I := I) (J := J)) := by
  exact contDiff_tangle.continuous

lemma cont_conc {I J : Type*} [Fintype I] [Fintype J] :
    Continuous (pureConcurrence (I := I) (J := J)) := cont_tangle.sqrt

lemma conc_nonneg {I J : Type*} [Fintype I] [Fintype J] (rho : Matrix (I × J) (I × J) ℂ) :
    0 ≤ concurrence rho := by
  apply Real.sInf_nonneg
  rintro a ⟨e, _, rfl⟩
  exact Finset.sum_nonneg fun k _ => mul_nonneg (e.nonnegative k) (Real.sqrt_nonneg _)

lemma tangle_state_nonneg {I J : Type*} [Fintype I] [Fintype J] {psi : EuclideanSpace ℂ (I × J)}
    (h : IsState psi) : 0 ≤ pureTangle psi := by
  refine marg_nonneg ⟨?_, ?_⟩
  · rw [traceRight_pure]; exact Matrix.posSemidef_self_mul_conjTranspose _
  · rw [traceRight_pure, trace_mat, trace_pure h]

lemma tangle_mixed_nonneg {I J : Type*} [Fintype I] [Fintype J] (rho : Matrix (I × J) (I × J) ℂ) :
    0 ≤ tangle rho := by
  apply Real.sInf_nonneg
  rintro a ⟨e, _, rfl⟩
  exact Finset.sum_nonneg fun k _ => mul_nonneg (e.nonnegative k) (tangle_state_nonneg (e.normalized k))

lemma conc_sq_le {I J : Type*} [Fintype I] [Fintype J] {rho : Matrix (I × J) (I × J) ℂ}
    (h : IsDensityMatrix rho) : concurrence rho ^ 2 ≤ tangle rho := by
  obtain ⟨e, he, hv⟩ := roof_attained (cont_tangle (I := I) (J := J)) h
  have h1 : concurrence rho ≤ ∑ k, e.weight k * pureConcurrence (e.vector k) := by
    rw [← he]; exact roof_le cont_conc e
  have h2 : (∑ k, e.weight k * pureConcurrence (e.vector k)) ^ 2 ≤
      ∑ k, e.weight k * pureTangle (e.vector k) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => Real.sqrt (e.weight k))
      (fun k => Real.sqrt (e.weight k) * pureConcurrence (e.vector k))
    have e1 : ∀ k, Real.sqrt (e.weight k) * (Real.sqrt (e.weight k) * pureConcurrence (e.vector k)) =
        e.weight k * pureConcurrence (e.vector k) := fun k => by
      rw [← mul_assoc, Real.mul_self_sqrt (e.nonnegative k)]
    have e2 : ∀ k, (Real.sqrt (e.weight k) * pureConcurrence (e.vector k)) ^ 2 =
        e.weight k * pureTangle (e.vector k) := fun k => by
      rw [mul_pow, Real.sq_sqrt (e.nonnegative k), pureConcurrence_eq,
        Real.sq_sqrt (tangle_state_nonneg (e.normalized k))]
    simpa only [e1, e2, Real.sq_sqrt (e.nonnegative _), e.total, one_mul] using hcs
  calc _ ≤ (∑ k, e.weight k * pureConcurrence (e.vector k)) ^ 2 :=
        pow_le_pow_left₀ (conc_nonneg rho) h1 2
    _ ≤ _ := h2
    _ = _ := hv

end Me9

namespace Me9
open scoped ComplexOrder

/-! ### Local instruments -/

/-- rectangular action -/
def ract {I K : Type*} [Fintype I] (A : Matrix K I ℂ) (psi : EuclideanSpace ℂ I) : EuclideanSpace ℂ K :=
  WithLp.toLp 2 (Matrix.mulVec A (WithLp.ofLp psi))

lemma ract_pure {I K : Type*} [Fintype I] (A : Matrix K I ℂ) (psi : EuclideanSpace ℂ I) :
    pureDensity (ract A psi) = A * pureDensity psi * Aᴴ := by
  ext a b
  simp only [pureDensity, ract, Matrix.of_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, map_sum, map_mul, RCLike.star_def]
  rw [Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

lemma mat_ract {I J K L : Type*} [Fintype I] [Fintype J] (A : Matrix K I ℂ) (B : Matrix L J ℂ)
    (psi : EuclideanSpace ℂ (I × J)) :
    mat (ract (Matrix.kronecker A B) psi) = A * mat psi * Bᵀ := by
  ext i j
  simp only [mat, ract, Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.transpose_apply, Fintype.sum_prod_type, Matrix.kronecker, Matrix.kroneckerMap_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma trace_pure_gen {I : Type*} [Fintype I] (psi : EuclideanSpace ℂ I) :
    (pureDensity psi).trace = ((‖psi‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Matrix.trace, Matrix.diag, pureDensity, Matrix.of_apply, Complex.mul_conj]
  rw [← Complex.ofReal_sum]
  simp only [Complex.normSq_eq_norm_sq]

/-- normalisation -/
def nrm {I : Type*} [Fintype I] (psi : EuclideanSpace ℂ I) : EuclideanSpace ℂ I :=
  ((‖psi‖⁻¹ : ℝ) : ℂ) • psi

lemma nrm_state {I : Type*} [Fintype I] {psi : EuclideanSpace ℂ I} (h : psi ≠ 0) : IsState (nrm psi) := by
  change ‖nrm psi‖ = 1
  rw [nrm, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

lemma pure_smul {I : Type*} [Fintype I] (c : ℝ) (psi : EuclideanSpace ℂ I) :
    pureDensity ((c : ℂ) • psi) = ((c ^ 2 : ℝ) : ℂ) • pureDensity psi := by
  ext i j
  simp only [pureDensity, Matrix.of_apply, Matrix.smul_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    map_mul, Complex.conj_ofReal]
  push_cast
  ring

lemma nrm_pure {I : Type*} [Fintype I] {psi : EuclideanSpace ℂ I} (h : psi ≠ 0) :
    ((‖psi‖ ^ 2 : ℝ) : ℂ) • pureDensity (nrm psi) = pureDensity psi := by
  rw [nrm, pure_smul, smul_smul, ← Complex.ofReal_mul]
  have : ‖psi‖ ^ 2 * ‖psi‖⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_pow]
  rw [this, Complex.ofReal_one, one_smul]

/-- roof of a normalised positive combination of unnormalised pure projections -/
lemma homog_le {I ι : Type*} [Fintype I] [Fintype ι] {cost : EuclideanSpace ℂ I → ℝ} (hc : Continuous cost)
    {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k) (phi : ι → EuclideanSpace ℂ I) {X : Matrix I I ℂ}
    (hX : X = ∑ k, (w k : ℂ) • pureDensity (phi k)) (hP : 0 < X.trace.re) :
    X.trace.re * convexRoof cost (((X.trace.re)⁻¹ : ℝ) • X) ≤
      ∑ k, w k * (‖phi k‖ ^ 2 * cost (nrm (phi k))) := by
  have htr : X.trace.re = ∑ k, w k * ‖phi k‖ ^ 2 := by
    rw [hX, Matrix.trace_sum]
    simp only [Matrix.trace_smul, trace_pure_gen, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
      Complex.ofReal_re]
  set P := X.trace.re with hPdef
  obtain ⟨k0, hk0⟩ : ∃ k0, phi k0 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [htr] at hP
    simp [hcon] at hP
  have h0 : ∀ k, 0 ≤ P⁻¹ * (w k * ‖phi k‖ ^ 2) := fun k =>
    mul_nonneg (inv_nonneg.2 hP.le) (mul_nonneg (hw k) (sq_nonneg _))
  have h1 : ∑ k, P⁻¹ * (w k * ‖phi k‖ ^ 2) = 1 := by
    rw [← Finset.mul_sum, ← htr, inv_mul_cancel₀ hP.ne']
  let v : ι → EuclideanSpace ℂ I := fun k => if phi k = 0 then nrm (phi k0) else nrm (phi k)
  have hv : ∀ k, IsState (v k) := by
    intro k
    by_cases h : phi k = 0
    · simp only [v, if_pos h]; exact nrm_state hk0
    · simp only [v, if_neg h]; exact nrm_state h
  have hvp : ∀ k, ((‖phi k‖ ^ 2 : ℝ) : ℂ) • pureDensity (v k) = pureDensity (phi k) := by
    intro k
    by_cases h : phi k = 0
    · ext i j; simp [h, pureDensity]
    · simp only [v, if_neg h]; exact nrm_pure h
  have hvc : ∀ k, ‖phi k‖ ^ 2 * cost (v k) = ‖phi k‖ ^ 2 * cost (nrm (phi k)) := by
    intro k
    by_cases h : phi k = 0
    · simp [h]
    · simp only [v, if_neg h]
  have hle := roof_le hc (mkE _ v h0 h1 hv)
  rw [mkE_density, mkE_sum] at hle
  have hden : ∑ k, ((P⁻¹ * (w k * ‖phi k‖ ^ 2) : ℝ) : ℂ) • pureDensity (v k) = (P⁻¹ : ℝ) • X := by
    rw [hX, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hvp k]
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    push_cast
    ring
  rw [hden] at hle
  calc P * convexRoof cost ((P⁻¹ : ℝ) • X) ≤ P * ∑ k, P⁻¹ * (w k * ‖phi k‖ ^ 2) * cost (v k) :=
        mul_le_mul_of_nonneg_left hle hP.le
    _ = ∑ k, w k * (‖phi k‖ ^ 2 * cost (v k)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have := hP.ne'
        field_simp
    _ = _ := by simp only [hvc]

/-- concavity of a marginal cost -/
def MConc (g : ℝ → ℝ) : Prop := ∀ m : ℕ,
  ConcaveOn ℝ {X : Matrix (Fin m) (Fin m) ℂ | IsDensityMatrix X} (fun X => g (marginalTangle X))

lemma real_smul_mat {I J : Type*} (r : ℝ) (X : Matrix I J ℂ) : (r : ℂ) • X = r • X := by
  ext i j; exact Complex.real_smul.symm

lemma mconc_of {g : ℝ → ℝ} (h : ∀ (m : ℕ) (A B : Matrix (Fin m) (Fin m) ℂ), IsDensityMatrix A → IsDensityMatrix B →
    ∀ p : ℝ, 0 ≤ p → p ≤ 1 → p * g (marginalTangle A) + (1 - p) * g (marginalTangle B) ≤
      g (marginalTangle ((p : ℂ) • A + ((1 - p : ℝ) : ℂ) • B))) : MConc g := by
  intro m
  constructor
  · intro A hA B hB a b ha hb hab
    have hb' : b = 1 - a := by linarith
    subst hb'
    have := mix_density hA hB ha (by linarith)
    rw [real_smul_mat, real_smul_mat] at this
    exact this
  · intro A hA B hB a b ha hb hab
    have hb' : b = 1 - a := by linarith
    subst hb'
    have := h m A B hA hB a ha (by linarith)
    rw [real_smul_mat, real_smul_mat] at this
    exact this

lemma mconc_id : MConc fun t => t :=
  mconc_of fun _ _ _ hA hB _ h0 h1 => marg_concave (dens_herm hA) (dens_herm hB) h0 h1

lemma mconc_sqrt : MConc Real.sqrt :=
  mconc_of fun _ _ _ hA hB _ h0 h1 => sqrt_concave_step (marg_nonneg hA) (marg_nonneg hB) h0 h1
    (marg_concave (dens_herm hA) (dens_herm hB) h0 h1)

lemma branch_jensen {g : ℝ → ℝ} (hg : MConc g) {m : ℕ} {ι : Type*} [Fintype ι]
    (G : ι → Matrix (Fin m) (Fin m) ℂ) (hG : ∀ i, (G i).PosSemidef) {S : Matrix (Fin m) (Fin m) ℂ}
    (hS : IsDensityMatrix S) (hsum : ∑ i, G i = S) :
    ∑ i, (G i).trace.re * g (marginalTangle (((G i).trace.re)⁻¹ • G i)) ≤ g (marginalTangle S) := by
  have htr : ∀ i, (((G i).trace.re : ℝ) : ℂ) = (G i).trace ∧ 0 ≤ (G i).trace.re := by
    intro i
    have h := (hG i).trace_nonneg
    rw [Complex.le_def] at h
    exact ⟨Complex.ext rfl h.2, h.1⟩
  let Q : ι → Matrix (Fin m) (Fin m) ℂ := fun i =>
    if 0 < (G i).trace.re then ((G i).trace.re)⁻¹ • G i else S
  have hQ : ∀ i, IsDensityMatrix (Q i) := by
    intro i
    by_cases h : 0 < (G i).trace.re
    · simp only [Q, if_pos h]
      rw [← real_smul_mat]
      refine ⟨(hG i).smul (by exact_mod_cast (inv_pos.2 h).le), ?_⟩
      rw [Matrix.trace_smul, ← (htr i).1, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re,
        inv_mul_cancel₀ h.ne', Complex.ofReal_one]
    · simp only [Q, if_neg h]; exact hS
  have hQw : ∀ i, (G i).trace.re • Q i = G i := by
    intro i
    by_cases h : 0 < (G i).trace.re
    · simp only [Q, if_pos h]
      rw [smul_smul, mul_inv_cancel₀ h.ne', one_smul]
    · have h0 : (G i).trace.re = 0 := le_antisymm (not_lt.1 h) (htr i).2
      have h1 : (G i).trace = 0 := by rw [← (htr i).1, h0, Complex.ofReal_zero]
      rw [(hG i).trace_eq_zero_iff.1 h1]
      simp
  have hQg : ∀ i, (G i).trace.re * g (marginalTangle (((G i).trace.re)⁻¹ • G i)) =
      (G i).trace.re • g (marginalTangle (Q i)) := by
    intro i
    by_cases h : 0 < (G i).trace.re
    · simp only [Q, if_pos h, smul_eq_mul]
    · have h0 : (G i).trace.re = 0 := le_antisymm (not_lt.1 h) (htr i).2
      rw [h0]; simp
  have h1 : ∑ i, (G i).trace.re = 1 := by
    have : (((∑ i, (G i).trace.re : ℝ)) : ℂ) = 1 := by
      rw [Complex.ofReal_sum]
      simp only [(htr _).1]
      rw [← Matrix.trace_sum, hsum, hS.2]
    exact_mod_cast this
  have := (hg m).le_map_sum (t := Finset.univ) (fun i _ => (htr i).2) h1 (fun i _ => hQ i)
  simp only [hQw, hsum] at this
  simp only [hQg]
  exact this

lemma tangle_gramL {I J : Type*} [Fintype I] [Fintype J] (psi : EuclideanSpace ℂ (I × J)) :
    pureTangle psi = marginalTangle (mat psi * (mat psi)ᴴ) := by
  rw [pureTangle, traceRight_pure]

lemma tangle_gramR {I J : Type*} [Fintype I] [Fintype J] (psi : EuclideanSpace ℂ (I × J)) :
    pureTangle psi = marginalTangle ((mat psi)ᴴ * mat psi) := by
  rw [tangle_gramL, marginalTangle, marginalTangle]
  have : (mat psi * (mat psi)ᴴ * (mat psi * (mat psi)ᴴ)).trace =
      ((mat psi)ᴴ * mat psi * ((mat psi)ᴴ * mat psi)).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [this]

lemma mat_nrm {I J : Type*} [Fintype I] [Fintype J] (psi : EuclideanSpace ℂ (I × J)) :
    mat (nrm psi) = ((‖psi‖⁻¹ : ℝ) : ℂ) • mat psi := by
  ext i j; rfl

lemma gramL_nrm {I J : Type*} [Fintype I] [Fintype J] (psi : EuclideanSpace ℂ (I × J)) :
    mat (nrm psi) * (mat (nrm psi))ᴴ = (‖psi‖ ^ 2)⁻¹ • (mat psi * (mat psi)ᴴ) := by
  rw [mat_nrm, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← real_smul_mat]
  congr 1
  simp only [RCLike.star_def, Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, ← sq, inv_pow]

lemma gramR_nrm {I J : Type*} [Fintype I] [Fintype J] (psi : EuclideanSpace ℂ (I × J)) :
    (mat (nrm psi))ᴴ * mat (nrm psi) = (‖psi‖ ^ 2)⁻¹ • ((mat psi)ᴴ * mat psi) := by
  rw [mat_nrm, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← real_smul_mat]
  congr 1
  simp only [RCLike.star_def, Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, ← sq, inv_pow]

lemma gramL_trace {I J : Type*} [Fintype I] [Fintype J] (psi : EuclideanSpace ℂ (I × J)) :
    (mat psi * (mat psi)ᴴ).trace = ((‖psi‖ ^ 2 : ℝ) : ℂ) := (trace_mat psi).trans (trace_pure_gen psi)

lemma gramR_trace {I J : Type*} [Fintype I] [Fintype J] (psi : EuclideanSpace ℂ (I × J)) :
    ((mat psi)ᴴ * mat psi).trace = ((‖psi‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.trace_mul_comm, gramL_trace]

lemma state_sq {I : Type*} [Fintype I] {psi : EuclideanSpace ℂ I} (h : IsState psi) : ‖psi‖ ^ 2 = 1 := by
  rw [show ‖psi‖ = 1 from h, one_pow]

lemma pure_alice {g : ℝ → ℝ} (hg : MConc g) {a b h k : ℕ} (K : Fin k → Matrix (Fin h) (Fin a) ℂ)
    (hK : ∑ i, (K i)ᴴ * K i = 1) {psi : EuclideanSpace ℂ (Fin a × Fin b)} (hpsi : IsState psi) :
    ∑ i, ‖ract (Matrix.kronecker (K i) (1 : Matrix (Fin b) (Fin b) ℂ)) psi‖ ^ 2 *
      g (pureTangle (nrm (ract (Matrix.kronecker (K i) (1 : Matrix (Fin b) (Fin b) ℂ)) psi))) ≤
      g (pureTangle psi) := by
  have h := branch_jensen hg
    (fun i => (mat (ract (Matrix.kronecker (K i) (1 : Matrix (Fin b) (Fin b) ℂ)) psi))ᴴ *
      mat (ract (Matrix.kronecker (K i) (1 : Matrix (Fin b) (Fin b) ℂ)) psi))
    (fun i => Matrix.posSemidef_conjTranspose_mul_self _) (S := (mat psi)ᴴ * mat psi)
    ⟨Matrix.posSemidef_conjTranspose_mul_self _, by rw [gramR_trace, state_sq hpsi, Complex.ofReal_one]⟩
    (by
      simp only [mat_ract, Matrix.transpose_one, Matrix.mul_one, Matrix.conjTranspose_mul]
      calc ∑ i, (mat psi)ᴴ * (K i)ᴴ * (K i * mat psi) = (mat psi)ᴴ * (∑ i, (K i)ᴴ * K i) * mat psi := by
            rw [Matrix.mul_sum, Matrix.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hK, Matrix.mul_one])
  simp only [gramR_trace, Complex.ofReal_re, ← gramR_nrm, ← tangle_gramR] at h
  exact h

lemma pure_bob {g : ℝ → ℝ} (hg : MConc g) {a b h k : ℕ} (K : Fin k → Matrix (Fin h) (Fin b) ℂ)
    (hK : ∑ i, (K i)ᴴ * K i = 1) {psi : EuclideanSpace ℂ (Fin a × Fin b)} (hpsi : IsState psi) :
    ∑ i, ‖ract (Matrix.kronecker (1 : Matrix (Fin a) (Fin a) ℂ) (K i)) psi‖ ^ 2 *
      g (pureTangle (nrm (ract (Matrix.kronecker (1 : Matrix (Fin a) (Fin a) ℂ) (K i)) psi))) ≤
      g (pureTangle psi) := by
  have hKT : ∑ i, (K i)ᵀ * ((K i)ᵀ)ᴴ = 1 := by
    have := congrArg Matrix.transpose hK
    rw [Matrix.transpose_sum, Matrix.transpose_one] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.transpose_mul]
    rfl
  have h := branch_jensen hg
    (fun i => mat (ract (Matrix.kronecker (1 : Matrix (Fin a) (Fin a) ℂ) (K i)) psi) *
      (mat (ract (Matrix.kronecker (1 : Matrix (Fin a) (Fin a) ℂ) (K i)) psi))ᴴ)
    (fun i => Matrix.posSemidef_self_mul_conjTranspose _) (S := mat psi * (mat psi)ᴴ)
    ⟨Matrix.posSemidef_self_mul_conjTranspose _, by rw [gramL_trace, state_sq hpsi, Complex.ofReal_one]⟩
    (by
      simp only [mat_ract, Matrix.one_mul, Matrix.conjTranspose_mul]
      calc ∑ i, mat psi * (K i)ᵀ * (((K i)ᵀ)ᴴ * (mat psi)ᴴ) =
            mat psi * (∑ i, (K i)ᵀ * ((K i)ᵀ)ᴴ) * (mat psi)ᴴ := by
            rw [Matrix.mul_sum, Matrix.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hKT, Matrix.mul_one])
  simp only [gramL_trace, Complex.ofReal_re, ← gramL_nrm, ← tangle_gramL] at h
  exact h

lemma instr_mono {g : ℝ → ℝ} (hcont : Continuous g) (hg0 : ∀ t, 0 ≤ t → 0 ≤ g t) {a b a' b' k : ℕ}
    (L : Fin k → Matrix (Fin a' × Fin b') (Fin a × Fin b) ℂ)
    (hL : ∀ psi : EuclideanSpace ℂ (Fin a × Fin b), IsState psi →
      ∑ i, ‖ract (L i) psi‖ ^ 2 * g (pureTangle (nrm (ract (L i) psi))) ≤ g (pureTangle psi))
    {rho : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ} (hrho : IsDensityMatrix rho) :
    (∑ i, if 0 < (L i * rho * (L i)ᴴ).trace.re then (L i * rho * (L i)ᴴ).trace.re *
      convexRoof (fun psi => g (pureTangle psi))
        (((((L i * rho * (L i)ᴴ).trace.re)⁻¹ : ℝ) : ℂ) • (L i * rho * (L i)ᴴ)) else 0) ≤
      convexRoof (fun psi => g (pureTangle psi)) rho := by
  have hc : ∀ {x y : ℕ}, Continuous fun psi : EuclideanSpace ℂ (Fin x × Fin y) => g (pureTangle psi) :=
    fun {x y} => hcont.comp cont_tangle
  obtain ⟨e, he, hv⟩ := roof_attained hc hrho
  rw [← hv]
  have hbr : ∀ i, (if 0 < (L i * rho * (L i)ᴴ).trace.re then (L i * rho * (L i)ᴴ).trace.re *
      convexRoof (fun psi => g (pureTangle psi))
        (((((L i * rho * (L i)ᴴ).trace.re)⁻¹ : ℝ) : ℂ) • (L i * rho * (L i)ᴴ)) else 0) ≤
      ∑ j, e.weight j * (‖ract (L i) (e.vector j)‖ ^ 2 *
        g (pureTangle (nrm (ract (L i) (e.vector j))))) := by
    intro i
    split_ifs with hp
    · rw [real_smul_mat]
      refine homog_le hc e.nonnegative (fun j => ract (L i) (e.vector j)) ?_ hp
      rw [← he]
      unfold ensembleDensity
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ract_pure, Matrix.mul_smul, Matrix.smul_mul]
    · refine Finset.sum_nonneg fun j _ => mul_nonneg (e.nonnegative j) ?_
      by_cases h : ract (L i) (e.vector j) = 0
      · rw [h, norm_zero]; simp
      · exact mul_nonneg (sq_nonneg _) (hg0 _ (tangle_state_nonneg (nrm_state h)))
  refine (Finset.sum_le_sum fun i _ => hbr i).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hL _ (e.normalized j)) (e.nonnegative j)

/-! ### Separability and local unitaries -/

lemma tensor_pure {I J : Type*} (x : EuclideanSpace ℂ I) (y : EuclideanSpace ℂ J) :
    pureDensity (tensorVec x y) = Matrix.kronecker (pureDensity x) (pureDensity y) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [pureDensity, tensorVec, Matrix.of_apply, Matrix.kronecker, Matrix.kroneckerMap_apply, map_mul]
  ring

lemma roof_zero_sep {g : ℝ → ℝ} (hcont : Continuous g) (hg0 : ∀ t, 0 ≤ t → 0 ≤ g t)
    (hgz : ∀ t, 0 ≤ t → g t = 0 → t = 0) (hz : g 0 = 0) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {rho : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ} (hrho : IsDensityMatrix rho) :
    convexRoof (fun psi => g (pureTangle psi)) rho = 0 ↔
      ∃ q : ℕ, ∃ w : Fin q → ℝ, ∃ A : Fin q → Matrix (Fin a) (Fin a) ℂ,
        ∃ B : Fin q → Matrix (Fin b) (Fin b) ℂ,
        (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
        (∀ j, IsDensityMatrix (A j) ∧ IsDensityMatrix (B j)) ∧
        rho = ∑ j, (w j : ℂ) • Matrix.kronecker (A j) (B j) := by
  have hc : Continuous fun psi : EuclideanSpace ℂ (Fin a × Fin b) => g (pureTangle psi) :=
    hcont.comp cont_tangle
  constructor
  · intro h
    obtain ⟨e, he, hv⟩ := roof_attained hc hrho
    rw [h] at hv
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (e.nonnegative k)
      (hg0 _ (tangle_state_nonneg (e.normalized k)))).1 hv
    have hAB : ∀ k, ∃ A : Matrix (Fin a) (Fin a) ℂ, ∃ B : Matrix (Fin b) (Fin b) ℂ,
        IsDensityMatrix A ∧ IsDensityMatrix B ∧
        (e.weight k : ℂ) • pureDensity (e.vector k) = (e.weight k : ℂ) • Matrix.kronecker A B := by
      intro k
      rcases (e.nonnegative k).eq_or_lt with h0 | h0
      · have hs : ∀ {m : ℕ} (hm : 0 < m), IsState (EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℂ)) := by
          intro m hm
          change ‖_‖ = 1
          simp
        refine ⟨_, _, pure_density (hs ha), pure_density (hs hb), ?_⟩
        rw [← h0]; simp
      · have ht : pureTangle (e.vector k) = 0 := by
          rcases mul_eq_zero.1 (hterm k (Finset.mem_univ k)) with h1 | h1
          · exact absurd h1 h0.ne'
          · exact hgz _ (tangle_state_nonneg (e.normalized k)) h1
        obtain ⟨x, y, hx, hy, hxy⟩ := (tangle_zero_iff (e.normalized k)).1 ht
        exact ⟨_, _, pure_density hx, pure_density hy, by rw [hxy, tensor_pure]⟩
    choose A B hA hB hAB using hAB
    refine ⟨e.count, e.weight, A, B, e.nonnegative, e.total, fun j => ⟨hA j, hB j⟩, ?_⟩
    rw [← he]
    exact Finset.sum_congr rfl fun k _ => hAB k
  · rintro ⟨q, w, A, B, hw0, hw1, hAB, hX⟩
    let ι := Fin q × (Fin a × Fin b)
    let lA := fun j => (dens_herm (hAB j).1).eigenvalues
    let lB := fun j => (dens_herm (hAB j).2).eigenvalues
    let vA := fun j => (dens_herm (hAB j).1).eigenvectorBasis
    let vB := fun j => (dens_herm (hAB j).2).eigenvectorBasis
    have h0 : ∀ x : ι, 0 ≤ w x.1 * (lA x.1 x.2.1 * lB x.1 x.2.2) := fun x =>
      mul_nonneg (hw0 _) (mul_nonneg (eig_nonneg (hAB x.1).1 _) (eig_nonneg (hAB x.1).2 _))
    have hsA : ∀ j, ∑ x, lA j x = 1 := fun j => eig_sum (hAB j).1
    have hsB : ∀ j, ∑ x, lB j x = 1 := fun j => eig_sum (hAB j).2
    have h1 : ∑ x : ι, w x.1 * (lA x.1 x.2.1 * lB x.1 x.2.2) = 1 := by
      simp only [ι, Fintype.sum_prod_type, ← Finset.mul_sum, hsB, mul_one, hsA, hw1]
    have hsa : ∀ j x, IsState (vA j x) := fun j x => (vA j).orthonormal.1 x
    have hsb : ∀ j x, IsState (vB j x) := fun j x => (vB j).orthonormal.1 x
    have hs : ∀ x : ι, IsState (tensorVec (vA x.1 x.2.1) (vB x.1 x.2.2)) := fun x =>
      isState_tensor (hsa _ _) (hsb _ _)
    have hle := roof_le hc (mkE _ _ h0 h1 hs)
    rw [mkE_density] at hle
    replace hle := hle.trans (mkE_sum h0 h1 hs (fun psi => g (pureTangle psi))).le
    beta_reduce at hle
    have hden : ∑ x : ι, ((w x.1 * (lA x.1 x.2.1 * lB x.1 x.2.2) : ℝ) : ℂ) •
        pureDensity (tensorVec (vA x.1 x.2.1) (vB x.1 x.2.2)) = rho := by
      rw [hX]
      simp only [ι, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      ext ⟨i, k⟩ ⟨i', k'⟩
      have eA := spec_entry (dens_herm (hAB j).1) i i'
      have eB := spec_entry (dens_herm (hAB j).2) k k'
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kronecker,
        Matrix.kroneckerMap_apply, tensor_pure]
      rw [eA, eB, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [pureDensity, Matrix.of_apply, lA, lB, vA, vB]
      push_cast
      ring
    rw [hden] at hle
    refine le_antisymm (hle.trans (le_of_eq ?_)) ?_
    · refine Finset.sum_eq_zero fun x _ => ?_
      rw [tangle_tensor (hsa _ _) (hsb _ _), hz, mul_zero]
    · obtain ⟨e, _, hv⟩ := roof_attained hc hrho
      rw [← hv]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (e.nonnegative k)
        (hg0 _ (tangle_state_nonneg (e.normalized k)))

lemma kron_star {a b : ℕ} (A : Matrix (Fin a) (Fin a) ℂ) (B : Matrix (Fin b) (Fin b) ℂ) :
    (Matrix.kronecker A B)ᴴ = Matrix.kronecker Aᴴ Bᴴ := Matrix.conjTranspose_kronecker A B

lemma kron_isom {a b : ℕ} (U : Matrix.unitaryGroup (Fin a) ℂ) (V : Matrix.unitaryGroup (Fin b) ℂ) :
    (Matrix.kronecker (U : Matrix (Fin a) (Fin a) ℂ) (V : Matrix (Fin b) (Fin b) ℂ))ᴴ *
      Matrix.kronecker (U : Matrix (Fin a) (Fin a) ℂ) (V : Matrix (Fin b) (Fin b) ℂ) = 1 := by
  have hU : (U : Matrix (Fin a) (Fin a) ℂ)ᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.1 U.2
  have hV : (V : Matrix (Fin b) (Fin b) ℂ)ᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.1 V.2
  rw [kron_star]
  refine (Matrix.mul_kronecker_mul _ _ _ _).symm.trans ?_
  rw [hU, hV]
  exact Matrix.one_kronecker_one

lemma roof_unitary_le {g : ℝ → ℝ} (hcont : Continuous g) {a b : ℕ}
    (U : Matrix.unitaryGroup (Fin a) ℂ) (V : Matrix.unitaryGroup (Fin b) ℂ)
    {rho : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ} (hrho : IsDensityMatrix rho) :
    convexRoof (fun psi => g (pureTangle psi))
      (Matrix.kronecker (U : Matrix (Fin a) (Fin a) ℂ) (V : Matrix (Fin b) (Fin b) ℂ) * rho *
        (Matrix.kronecker (U : Matrix (Fin a) (Fin a) ℂ) (V : Matrix (Fin b) (Fin b) ℂ))ᴴ) ≤
      convexRoof (fun psi => g (pureTangle psi)) rho := by
  have hc : Continuous fun psi : EuclideanSpace ℂ (Fin a × Fin b) => g (pureTangle psi) :=
    hcont.comp cont_tangle
  obtain ⟨e, he, hv⟩ := roof_attained hc hrho
  have hs : ∀ k, IsState (act (Matrix.kronecker (U : Matrix (Fin a) (Fin a) ℂ)
      (V : Matrix (Fin b) (Fin b) ℂ)) (e.vector k)) := fun k => isState_act (kron_isom U V) (e.normalized k)
  have hle := roof_le hc (mkE _ _ e.nonnegative e.total hs)
  rw [mkE_density] at hle
  replace hle := hle.trans (mkE_sum e.nonnegative e.total hs (fun psi => g (pureTangle psi))).le
  simp only [pureTangle_act] at hle
  have hden : ∑ k, (e.weight k : ℂ) • pureDensity (act (Matrix.kronecker (U : Matrix (Fin a) (Fin a) ℂ)
      (V : Matrix (Fin b) (Fin b) ℂ)) (e.vector k)) =
      Matrix.kronecker (U : Matrix (Fin a) (Fin a) ℂ) (V : Matrix (Fin b) (Fin b) ℂ) * rho *
        (Matrix.kronecker (U : Matrix (Fin a) (Fin a) ℂ) (V : Matrix (Fin b) (Fin b) ℂ))ᴴ := by
    rw [← he]
    unfold ensembleDensity
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pure_act, Matrix.mul_smul, Matrix.smul_mul]
  rw [hden] at hle
  exact hle.trans hv.le

lemma roof_unitary {g : ℝ → ℝ} (hcont : Continuous g) {a b : ℕ}
    (U : Matrix.unitaryGroup (Fin a) ℂ) (V : Matrix.unitaryGroup (Fin b) ℂ)
    {rho : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ} (hrho : IsDensityMatrix rho) :
    convexRoof (fun psi => g (pureTangle psi))
      (Matrix.kronecker (U : Matrix (Fin a) (Fin a) ℂ) (V : Matrix (Fin b) (Fin b) ℂ) * rho *
        (Matrix.kronecker (U : Matrix (Fin a) (Fin a) ℂ) (V : Matrix (Fin b) (Fin b) ℂ))ᴴ) =
      convexRoof (fun psi => g (pureTangle psi)) rho := by
  refine le_antisymm (roof_unitary_le hcont U V hrho) ?_
  set L := Matrix.kronecker (U : Matrix (Fin a) (Fin a) ℂ) (V : Matrix (Fin b) (Fin b) ℂ) with hL
  have hiso : Lᴴ * L = 1 := kron_isom U V
  have hd : IsDensityMatrix (L * rho * Lᴴ) := by
    refine ⟨hrho.1.mul_mul_conjTranspose_same L, ?_⟩
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hiso, Matrix.one_mul, hrho.2]
  have h := roof_unitary_le hcont (star U) (star V) hd
  have hstar : Matrix.kronecker ((star U : Matrix.unitaryGroup (Fin a) ℂ) : Matrix (Fin a) (Fin a) ℂ)
      ((star V : Matrix.unitaryGroup (Fin b) ℂ) : Matrix (Fin b) (Fin b) ℂ) = Lᴴ := (kron_star _ _).symm
  rw [hstar, Matrix.conjTranspose_conjTranspose] at h
  have : Lᴴ * (L * rho * Lᴴ) * L = rho := by
    calc _ = (Lᴴ * L) * rho * (Lᴴ * L) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hiso, Matrix.one_mul, Matrix.mul_one]
  rwa [this] at h

end Me9

theorem solution :
    QAlgorithms.Papers.Independent.Frontier30.P30.IsLOCCMonotone (fun _ _ rho => tangle rho) ∧
    QAlgorithms.Papers.Independent.Frontier30.P30.IsLOCCMonotone (fun _ _ rho => concurrence rho) ∧
    ∀ a b : ℕ, ∀ ha : 0 < a, ∀ hb : 0 < b,
      ∀ rho : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ, IsDensityMatrix rho →
        letI : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
        letI : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
        (tangle rho = 0 ↔ Entanglement.IsSeparableDensity rho) ∧
        (concurrence rho = 0 ↔ Entanglement.IsSeparableDensity rho) ∧
        ∀ U : Matrix.unitaryGroup (Fin a) ℂ, ∀ V : Matrix.unitaryGroup (Fin b) ℂ,
          let L := Matrix.kronecker (U : Matrix (Fin a) (Fin a) ℂ)
            (V : Matrix (Fin b) (Fin b) ℂ)
          tangle (L * rho * Lᴴ) = tangle rho ∧
          concurrence (L * rho * Lᴴ) = concurrence rho := by
  have hid : Continuous fun t : ℝ => t := continuous_id
  refine ⟨⟨fun a b _ _ rho _ => Me9.tangle_mixed_nonneg rho, fun a b h k _ _ _ K hK rho hrho => ?_,
      fun a b h k _ _ _ K hK rho hrho => ?_⟩,
    ⟨fun a b _ _ rho _ => Me9.conc_nonneg rho, fun a b h k _ _ _ K hK rho hrho => ?_,
      fun a b h k _ _ _ K hK rho hrho => ?_⟩, fun a b ha hb rho hrho => ?_⟩
  · have hK' : ∑ i, (K i)ᴴ * K i = 1 := by convert! hK
    have := Me9.instr_mono hid (fun _ h => h) (fun i => Matrix.kronecker (K i) (1 : Matrix (Fin b) (Fin b) ℂ))
      (fun psi hpsi => Me9.pure_alice Me9.mconc_id K hK' hpsi) hrho
    convert! this
  · have hK' : ∑ i, (K i)ᴴ * K i = 1 := by convert! hK
    have := Me9.instr_mono hid (fun _ h => h) (fun i => Matrix.kronecker (1 : Matrix (Fin a) (Fin a) ℂ) (K i))
      (fun psi hpsi => Me9.pure_bob Me9.mconc_id K hK' hpsi) hrho
    convert! this
  · have hK' : ∑ i, (K i)ᴴ * K i = 1 := by convert! hK
    have := Me9.instr_mono Real.continuous_sqrt (fun _ _ => Real.sqrt_nonneg _)
      (fun i => Matrix.kronecker (K i) (1 : Matrix (Fin b) (Fin b) ℂ))
      (fun psi hpsi => Me9.pure_alice Me9.mconc_sqrt K hK' hpsi) hrho
    convert! this
  · have hK' : ∑ i, (K i)ᴴ * K i = 1 := by convert! hK
    have := Me9.instr_mono Real.continuous_sqrt (fun _ _ => Real.sqrt_nonneg _)
      (fun i => Matrix.kronecker (1 : Matrix (Fin a) (Fin a) ℂ) (K i))
      (fun psi hpsi => Me9.pure_bob Me9.mconc_sqrt K hK' hpsi) hrho
    convert! this
  · exact ⟨Me9.roof_zero_sep hid (fun _ h => h) (fun _ _ h => h) rfl ha hb hrho,
      Me9.roof_zero_sep Real.continuous_sqrt (fun _ _ => Real.sqrt_nonneg _)
        (fun t h0 h => (Real.sqrt_eq_zero h0).1 h) Real.sqrt_zero ha hb hrho,
      fun U V => ⟨Me9.roof_unitary hid U V hrho, Me9.roof_unitary Real.continuous_sqrt U V hrho⟩⟩
