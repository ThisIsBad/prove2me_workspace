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

theorem solution (d : ℕ) (hd : 2 ≤ d) (mu : SchmidtProbabilities d)
    (UA UB : Matrix.unitaryGroup (Fin d) ℂ) :
    let V := (UA : Matrix (Fin d) (Fin d) ℂ)ᵀ * (UB : Matrix (Fin d) (Fin d) ℂ)
    maximallyEntangledOverlap (pureDensity (act (Matrix.kronecker (UA : Matrix (Fin d) (Fin d) ℂ)
      (UB : Matrix (Fin d) (Fin d) ℂ)) (canonicalVector mu))) = fidelityProfile mu V ∧
    fidelityProfile mu V ≤ fidelityProfile mu 1 ∧
    (fidelityProfile mu V = fidelityProfile mu 1 ↔
      ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ k, 0 < mu.probability k → V k k = z) := by
  intro V
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set S : ℝ := ∑ k, Real.sqrt (mu.probability k) with hS
  have hs0 : ∀ k, 0 ≤ Real.sqrt (mu.probability k) := fun k => Real.sqrt_nonneg _
  have hSpos : 0 < S := by
    have h1 : ∑ k, Real.sqrt (mu.probability k) ^ 2 ≤ S ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun k _ => hs0 k
    simp only [Real.sq_sqrt (mu.nonnegative _), mu.total] at h1
    have h2 : 0 ≤ S := Finset.sum_nonneg fun k _ => hs0 k
    rcases h2.eq_or_lt with h3 | h3
    · rw [← h3] at h1; norm_num at h1
    · exact h3
  have hone : fidelityProfile mu 1 = S ^ 2 / d := by
    simp only [fidelityProfile, Matrix.one_apply_eq, mul_one]
    rw [← Complex.ofReal_sum, Complex.normSq_ofReal, ← hS]; ring
  have hprof : fidelityProfile mu V = ‖∑ k, (Real.sqrt (mu.probability k) : ℂ) * V k k‖ ^ 2 / d := by
    rw [fidelityProfile, Complex.normSq_eq_norm_sq]
  have hVV : V * Vᴴ = 1 := by
    have hA : (UA : Matrix (Fin d) (Fin d) ℂ)ᵀ * ((UA : Matrix (Fin d) (Fin d) ℂ)ᵀ)ᴴ = 1 := by
      have := congrArg Matrix.transpose (Matrix.mem_unitaryGroup_iff'.1 UA.2)
      rw [Matrix.star_eq_conjTranspose, Matrix.transpose_mul, Matrix.transpose_one] at this
      rw [← this]; rfl
    have hB : (UB : Matrix (Fin d) (Fin d) ℂ) * (UB : Matrix (Fin d) (Fin d) ℂ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.1 UB.2
    calc V * Vᴴ = (UA : Matrix (Fin d) (Fin d) ℂ)ᵀ * ((UB : Matrix (Fin d) (Fin d) ℂ) *
          (UB : Matrix (Fin d) (Fin d) ℂ)ᴴ) * ((UA : Matrix (Fin d) (Fin d) ℂ)ᵀ)ᴴ := by
          simp only [V, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hB, Matrix.mul_one, hA]
  have hVle : ∀ k, ‖V k k‖ ≤ 1 := fun k =>
    entry_norm_bound_of_unitary (Matrix.mem_unitaryGroup_iff.2 hVV) k k
  have hWle : ‖∑ k, (Real.sqrt (mu.probability k) : ℂ) * V k k‖ ≤ S := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs0 k)]
    exact mul_le_of_le_one_right (hs0 k) (hVle k)
  refine ⟨?_, ?_, ?_⟩
  · rw [Me9.overlap_pure (by omega), hprof]
    congr 3
    have h1 := Me9.mat_act (UA : Matrix (Fin d) (Fin d) ℂ) (UB : Matrix (Fin d) (Fin d) ℂ) (canonicalVector mu)
    have h2 : Me9.mat (canonicalVector mu) = Matrix.diagonal fun k => (Real.sqrt (mu.probability k) : ℂ) := by
      ext i j
      simp only [Me9.mat, canonicalVector, Matrix.of_apply, Matrix.diagonal_apply]
    have h3 : ∑ i, act (Matrix.kronecker (UA : Matrix (Fin d) (Fin d) ℂ)
      (UB : Matrix (Fin d) (Fin d) ℂ)) (canonicalVector mu) (i, i) =
        ((UA : Matrix (Fin d) (Fin d) ℂ) * Me9.mat (canonicalVector mu) *
          (UB : Matrix (Fin d) (Fin d) ℂ)ᵀ).trace := by rw [← h1]; rfl
    rw [h3, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h2, Matrix.trace]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_diagonal, mul_comm]
    congr 1
    simp only [V, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · rw [hprof, hone]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hWle 2) hd0.le
  · rw [hprof, hone, div_left_inj' hd0.ne']
    constructor
    · intro h
      have hW : ‖∑ k, (Real.sqrt (mu.probability k) : ℂ) * V k k‖ = S :=
        (pow_left_inj₀ (norm_nonneg _) hSpos.le two_ne_zero).1 h
      set W := ∑ k, (Real.sqrt (mu.probability k) : ℂ) * V k k with hWdef
      have hSc : (S : ℂ) ≠ 0 := by exact_mod_cast hSpos.ne'
      let z : ℂ := W / S
      have hz : ‖z‖ = 1 := by
        simp only [z, norm_div, hW, Complex.norm_real, Real.norm_of_nonneg hSpos.le]
        exact div_self hSpos.ne'
      have hzz : (starRingEnd ℂ) z * z = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
      refine ⟨z, hz, ?_⟩
      have hre : ∀ k, ((starRingEnd ℂ) z * V k k).re ≤ 1 := by
        intro k
        refine (Complex.re_le_norm _).trans ?_
        rw [norm_mul, RCLike.norm_conj, hz, one_mul]; exact hVle k
      have hsum : ∑ k, (Real.sqrt (mu.probability k) - Real.sqrt (mu.probability k) *
          ((starRingEnd ℂ) z * V k k).re) = 0 := by
        rw [Finset.sum_sub_distrib, ← hS, sub_eq_zero]
        have h1 : (starRingEnd ℂ) z * W = S := by
          have : W = z * S := by simp only [z]; field_simp
          rw [this, ← mul_assoc, hzz, one_mul]
        have h2 := congrArg Complex.re h1
        rw [Complex.ofReal_re, hWdef, Finset.mul_sum, Complex.re_sum] at h2
        rw [← h2]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Complex.re_ofReal_mul]
        congr 1; ring
      intro k hk
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => by
        nlinarith [hs0 k, hre k]).1 hsum k (Finset.mem_univ k)
      have hsk := Real.sqrt_pos.2 hk
      have h4 : ((starRingEnd ℂ) z * V k k).re = 1 := by
        have : Real.sqrt (mu.probability k) * (1 - ((starRingEnd ℂ) z * V k k).re) = 0 := by linarith
        rcases mul_eq_zero.1 this with h5 | h5
        · exact absurd h5 hsk.ne'
        · linarith
      have h5 : ‖(starRingEnd ℂ) z * V k k‖ ≤ 1 := by
        rw [norm_mul, RCLike.norm_conj, hz, one_mul]; exact hVle k
      have h6 : (starRingEnd ℂ) z * V k k = 1 := by
        have h7 := Complex.normSq_eq_norm_sq ((starRingEnd ℂ) z * V k k)
        rw [Complex.normSq_apply, h4] at h7
        have h8 : ((starRingEnd ℂ) z * V k k).im = 0 := by
          have : ‖(starRingEnd ℂ) z * V k k‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h5
          nlinarith [sq_nonneg ((starRingEnd ℂ) z * V k k).im]
        exact Complex.ext h4 h8
      calc V k k = ((starRingEnd ℂ) z * z) * V k k := by rw [hzz, one_mul]
        _ = z * ((starRingEnd ℂ) z * V k k) := by ring
        _ = z := by rw [h6, mul_one]
    · rintro ⟨z, hz, h⟩
      have : ∑ k, (Real.sqrt (mu.probability k) : ℂ) * V k k = (S : ℂ) * z := by
        rw [hS, Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rcases (mu.nonnegative k).eq_or_lt with h0 | h0
        · rw [← h0]; simp
        · rw [h k h0]
      rw [this, norm_mul, hz, mul_one, Complex.norm_real, Real.norm_of_nonneg hSpos.le]
