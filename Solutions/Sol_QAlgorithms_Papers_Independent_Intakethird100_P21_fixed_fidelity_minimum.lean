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

theorem solution (d : ℕ) (hd : 2 ≤ d) (F : ℝ)
    (hF : F ∈ Set.Icc (1 / (d : ℝ)) 1) :
    constrainedSchmidtTangle d F = explicitQ d F ∧
    IsLeast (profileValues d F) (explicitQ d F) ∧
    (∃ mu : SchmidtProbabilities d,
      mu.probability = minimizingProbabilities d F ∧
      (∑ k, Real.sqrt (mu.probability k)) = Real.sqrt ((d : ℝ) * F) ∧
      schmidtCost mu.probability = explicitQ d F) :=
  ⟨Me9.cst_eq hd hF, Me9.profile_isLeast hd hF, Me9.minMu hd hF, rfl, Me9.minMu_sqrt hd hF,
    Me9.minMu_cost hd hF⟩
