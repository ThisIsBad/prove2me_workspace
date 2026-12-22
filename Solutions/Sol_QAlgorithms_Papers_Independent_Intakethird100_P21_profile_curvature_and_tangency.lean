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

/-! ### Calculus of the profile -/

lemma cont_q (d : ℕ) : Continuous (explicitQ d) := by
  unfold explicitQ minimizingLargeAmplitude minimizingSmallAmplitude
  fun_prop

lemma Ioo_pos {d : ℕ} (hd : 2 ≤ d) {F : ℝ} (hF : F ∈ Set.Ioo (1 / (d : ℝ)) 1) : 0 < F :=
  (inv_le hd).trans hF.1

lemma cst_eventually {d : ℕ} (hd : 2 ≤ d) {F : ℝ} (hF : F ∈ Set.Ioo (1 / (d : ℝ)) 1) :
    constrainedSchmidtTangle d =ᶠ[nhds F] explicitQ d := by
  filter_upwards [Ioo_mem_nhds hF.1 hF.2] with x hx
  exact cst_eq hd ⟨hx.1.le, hx.2.le⟩

lemma Q1f_pos {n u v : ℝ} (hn : 1 ≤ n) (hv : 0 < v) (huv : v < u) : 0 < Q1f n u v := by
  unfold Q1f
  have h1 : 0 < u - v := by linarith
  have h2 : 0 < n * v + 2 * u - v := by nlinarith
  have h3 : 0 < u := hv.trans huv
  positivity

lemma monoQ {d : ℕ} (hd : 2 ≤ d) : MonotoneOn (explicitQ d) (Set.Icc (1 / (d : ℝ)) 1) := by
  have hd2 := dcast hd
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (cont_q d).continuousOn ?_ ?_
  · rw [interior_Icc]
    intro x hx
    exact (hasDerivAt_q hd (Ioo_pos hd hx) hx.2).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    rw [(hasDerivAt_q hd (Ioo_pos hd hx) hx.2).deriv]
    exact Q1f_nonneg (by linarith) (V_nonneg _ _) (V_le_U hd hx.1.le)

lemma deriv_form {d : ℕ} (hd : 2 ≤ d) {F : ℝ} (hF : F ∈ Set.Ioo (1 / (d : ℝ)) 1) :
    4 * Real.sqrt ((d : ℝ) / F) * minimizingLargeAmplitude d F * minimizingSmallAmplitude d F *
      (minimizingLargeAmplitude d F + minimizingSmallAmplitude d F) =
    Q1f ((d : ℝ) - 1) (U F) (V d F) := by
  have hd2 := dcast hd
  have h0 := Ioo_pos hd hF
  have hu := U_pos h0
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 (by linarith)
  have hs2 : (d : ℝ) = Real.sqrt d ^ 2 := (Real.sq_sqrt (by linarith)).symm
  rw [large_eq hd, small_eq hd, Real.sqrt_div (by linarith), Q1f, sub_add_cancel]
  change 4 * (Real.sqrt d / U F) * _ * _ * _ = _
  have hu' := hu.ne'
  have hs' := hs.ne'
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have : 4 * (U F - V d F) * (((d : ℝ) - 1) * V d F + U F) * (((d : ℝ) - 1) * V d F + 2 * U F - V d F) /
      (U F * d) = 4 * (U F - V d F) * (((d : ℝ) - 1) * V d F + U F) *
        (((d : ℝ) - 1) * V d F + 2 * U F - V d F) / (U F * Real.sqrt d ^ 2) := by rw [← hs2]
  rw [this]
  field_simp
  ring

lemma deriv_q_ev {d : ℕ} (hd : 2 ≤ d) {F : ℝ} (hF : F ∈ Set.Ioo (1 / (d : ℝ)) 1) :
    deriv (explicitQ d) =ᶠ[nhds F] fun F => Q1f ((d : ℝ) - 1) (U F) (V d F) := by
  filter_upwards [Ioo_mem_nhds hF.1 hF.2] with x hx
  exact (hasDerivAt_q hd (Ioo_pos hd hx) hx.2).deriv

lemma hasDerivAt_dq {d : ℕ} (hd : 2 ≤ d) {F : ℝ} (hF : F ∈ Set.Ioo (1 / (d : ℝ)) 1) :
    HasDerivAt (deriv (explicitQ d)) (Q2f ((d : ℝ) - 1) (U F) (V d F)) F :=
  (hasDerivAt_q1 hd (Ioo_pos hd hF) hF.2).congr_of_eventuallyEq (deriv_q_ev hd hF)

lemma q2_anti {d : ℕ} (hd : 3 ≤ d) :
    StrictAntiOn (fun F => Q2f ((d : ℝ) - 1) (U F) (V d F)) (Set.Ioo (1 / (d : ℝ)) 1) := by
  have hd' : 2 ≤ d := by omega
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) ?_ ?_
  · intro x hx
    exact (hasDerivAt_q2 hd' (Ioo_pos hd' hx) hx.2).continuousAt.continuousWithinAt
  · rw [interior_Ioo]
    intro x hx
    rw [(hasDerivAt_q2 hd' (Ioo_pos hd' hx) hx.2).deriv, Q3f]
    have hu := U_pos (Ioo_pos hd' hx)
    have hv := V_pos hd' hx.2
    have hn : 0 < (d : ℝ) - 1 := by linarith
    have hn' : 0 < (d : ℝ) - 1 - 1 := by linarith
    have : 0 < 3 * ((d : ℝ) - 1 - 1) / (((d : ℝ) - 1) ^ 2 * U x ^ 5 * V d x ^ 3 * ((d : ℝ) - 1 + 1)) := by
      positivity
    have e : -3 * ((d : ℝ) - 1 - 1) / (((d : ℝ) - 1) ^ 2 * U x ^ 5 * V d x ^ 3 * ((d : ℝ) - 1 + 1)) =
      -(3 * ((d : ℝ) - 1 - 1) / (((d : ℝ) - 1) ^ 2 * U x ^ 5 * V d x ^ 3 * ((d : ℝ) - 1 + 1))) := by ring
    linarith

lemma q2_tp {d : ℕ} (hd : 3 ≤ d) :
    0 < Q2f ((d : ℝ) - 1) (U (tangentPoint d)) (V d (tangentPoint d)) := by
  have hd' : 2 ≤ d := by omega
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hr := tp_rel hd'
  have hu := U_pos ((inv_le hd').trans_le (tp_mem hd').1)
  generalize U (tangentPoint d) = u at *
  generalize V d (tangentPoint d) = v at *
  obtain ⟨n, hn⟩ : ∃ n : ℝ, (d : ℝ) = n + 1 := ⟨(d : ℝ) - 1, by ring⟩
  rw [hn, add_sub_cancel_right] at hr ⊢
  have hn2 : 2 ≤ n := by linarith
  have hn0 : n ≠ 0 := by linarith
  have hn1 : n - 1 ≠ 0 := by linarith
  have hn3 : n + 1 ≠ 0 := by linarith
  have hv : v = (n - 1) / (2 * n) * u := by field_simp; linarith
  have hu0 := hu.ne'
  have : Q2f n u v = (n + 1) ^ 3 / (4 * n ^ 2) := by
    rw [Q2f, hv]; field_simp; ring
  rw [this]; positivity

lemma q2_neg {d : ℕ} (hd : 3 ≤ d) :
    ∃ p ∈ Set.Ioo (1 / (d : ℝ)) 1, Q2f ((d : ℝ) - 1) (U p) (V d p) < 0 := by
  have hd' : 2 ≤ d := by omega
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (d : ℝ) - 1 := ⟨_, rfl⟩
  have hn2 : 2 ≤ n := by linarith
  have hdn : (d : ℝ) = n + 1 := by linarith
  have hp : 16 * n / (16 * n + 1) ∈ Set.Ioo (1 / (d : ℝ)) 1 := by
    constructor
    · rw [hdn, div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
    · rw [div_lt_one (by linarith)]; linarith
  refine ⟨_, hp, ?_⟩
  have hv := V_pos hd' hp.2
  have huv : U (16 * n / (16 * n + 1)) = 4 * n * V d (16 * n / (16 * n + 1)) := by
    unfold U V
    rw [← hn, ← Real.sqrt_sq (show 0 ≤ 4 * n by linarith), ← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    have : 16 * n + 1 ≠ 0 := by linarith
    have : n ≠ 0 := by linarith
    field_simp
    ring
  rw [huv, ← hn]
  generalize V d (16 * n / (16 * n + 1)) = v at *
  have hn0 : n ≠ 0 := by linarith
  have hn3 : n + 1 ≠ 0 := by linarith
  have hv0 := hv.ne'
  have : Q2f n (4 * n * v) v = -((896 * n ^ 3 - 1632 * n ^ 2 + 223 * n + 1) / (32 * n ^ 2 * (n + 1))) := by
    rw [Q2f]; field_simp; ring
  rw [this, neg_lt_zero]
  apply div_pos _ (by positivity)
  nlinarith [mul_nonneg (sq_nonneg n) (show 0 ≤ n - 2 by linarith)]

lemma Qf_pos {n u v : ℝ} (hn : 1 ≤ n) (hv : 0 < v) (huv : v < u) : 0 < Qf n u v := by
  unfold Qf
  have h1 : 0 < u - v := by linarith
  have h2 : 0 < 2 * n * v ^ 2 + u ^ 2 + 2 * u * v - v ^ 2 := by
    nlinarith [mul_pos hv hv, mul_pos (hv.trans huv) hv]
  positivity

lemma disc_nonneg {n u v : ℝ} (hn : 1 ≤ n) (hv : 0 < v) (huv : v < u) (h : u ^ 2 + n * v ^ 2 = 1) :
    2 * Qf n u v * Q2f n u v ≤ Q1f n u v ^ 2 := by
  have hu : 0 < u := hv.trans huv
  have hn0 : n ≠ 0 := by linarith
  have hn3 : n + 1 ≠ 0 := by linarith
  have hu0 := hu.ne'
  have hv0 := hv.ne'
  have key : Q1f n u v ^ 2 - 2 * Qf n u v * Q2f n u v =
      8 * (n - 1) * (u - v) ^ 3 * (2 * n * v + 3 * u - v) / (u ^ 3 * v * (n + 1) ^ 2) := by
    have : 8 * (n - 1) * (u - v) ^ 3 * (2 * n * v + 3 * u - v) / (u ^ 3 * v * (n + 1) ^ 2) =
      8 * (n - 1) * (u - v) ^ 3 * (2 * n * v + 3 * u - v) * (u ^ 2 + n * v ^ 2) ^ 2 /
        (u ^ 3 * v * (n + 1) ^ 2) := by rw [h]; ring
    rw [this, Q1f, Qf, Q2f]
    field_simp
    ring
  have : 0 ≤ 8 * (n - 1) * (u - v) ^ 3 * (2 * n * v + 3 * u - v) / (u ^ 3 * v * (n + 1) ^ 2) := by
    have h1 : 0 < u - v := by linarith
    have h2 : 0 ≤ n - 1 := by linarith
    have h3 : 0 ≤ 2 * n * v + 3 * u - v := by nlinarith
    positivity
  linarith

lemma rawC_concave {d : ℕ} (hd : 2 ≤ d) : ConcaveOn ℝ (Set.Icc (1 / (d : ℝ)) 1) (rawC d) := by
  have hd2 := dcast hd
  have hn : 1 ≤ (d : ℝ) - 1 := by linarith
  have h : ConcaveOn ℝ (Set.Icc (1 / (d : ℝ)) 1) fun x => Real.sqrt (explicitQ d x) := by
    have hqpos : ∀ x ∈ Set.Ioo (1 / (d : ℝ)) 1, 0 < explicitQ d x := by
      intro x hx
      rw [q_uv hd (Ioo_pos hd hx).le hx.2.le]
      exact Qf_pos hn (V_pos hd hx.2) (V_lt_U hd hx.1)
    have hd1 : ∀ x ∈ Set.Ioo (1 / (d : ℝ)) 1, HasDerivAt (fun x => Real.sqrt (explicitQ d x))
        (Q1f ((d : ℝ) - 1) (U x) (V d x) / (2 * Real.sqrt (explicitQ d x))) x := fun x hx =>
      (hasDerivAt_q hd (Ioo_pos hd hx) hx.2).sqrt (hqpos x hx).ne'
    refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
      (f' := fun x => Q1f ((d : ℝ) - 1) (U x) (V d x) / (2 * Real.sqrt (explicitQ d x)))
      (f'' := fun x => (Q2f ((d : ℝ) - 1) (U x) (V d x) * (2 * Real.sqrt (explicitQ d x)) -
        Q1f ((d : ℝ) - 1) (U x) (V d x) * (2 * (Q1f ((d : ℝ) - 1) (U x) (V d x) /
          (2 * Real.sqrt (explicitQ d x))))) / (2 * Real.sqrt (explicitQ d x)) ^ 2)
      ((cont_q d).sqrt.continuousOn) ?_ ?_ ?_
    · rw [interior_Icc]; intro x hx; exact (hd1 x hx).hasDerivWithinAt
    · rw [interior_Icc]; intro x hx
      exact ((hasDerivAt_q1 hd (Ioo_pos hd hx) hx.2).div ((hd1 x hx).const_mul 2)
        (mul_ne_zero two_ne_zero (Real.sqrt_pos.2 (hqpos x hx)).ne')).hasDerivWithinAt
    · rw [interior_Icc]; intro x hx
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      have hD := disc_nonneg hn (V_pos hd hx.2) (V_lt_U hd hx.1) (UV_one hd (Ioo_pos hd hx).le hx.2.le)
      have hs := Real.sqrt_pos.2 (hqpos x hx)
      have hs2 := Real.sq_sqrt (hqpos x hx).le
      rw [← q_uv hd (Ioo_pos hd hx).le hx.2.le, ← hs2] at hD
      generalize Real.sqrt (explicitQ d x) = s at *
      have : Q2f ((d : ℝ) - 1) (U x) (V d x) * (2 * s) -
        Q1f ((d : ℝ) - 1) (U x) (V d x) * (2 * (Q1f ((d : ℝ) - 1) (U x) (V d x) / (2 * s))) =
          (2 * s ^ 2 * Q2f ((d : ℝ) - 1) (U x) (V d x) - Q1f ((d : ℝ) - 1) (U x) (V d x) ^ 2) / s := by
        field_simp
      rw [this]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le
  refine h.congr fun x hx => ?_
  simp only [rawC, cst_eq hd hx]

lemma tangency_iff {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : x ∈ Set.Ioo (1 / (d : ℝ)) 1) :
    (deriv (explicitQ d) x = (2 * ((d : ℝ) - 1) / d - explicitQ d x) / (1 - x) ↔
      x = tangentPoint d) := by
  have hd2 := dcast hd
  have h0 := Ioo_pos hd hx
  have h1 : 0 < 1 - x := by linarith [hx.2]
  have hu := U_pos h0
  have hv := V_pos hd hx.2
  have huv := V_lt_U hd hx.1
  have h := UV_one hd h0.le hx.2.le
  rw [(hasDerivAt_q hd h0 hx.2).deriv, eq_div_iff h1.ne', q_uv hd h0.le hx.2.le, ← V_sq hd hx.2.le]
  constructor
  · intro he
    have h3 : ((d : ℝ) - 1 - 1) * U x = 2 * ((d : ℝ) - 1) * V d x := by
      obtain ⟨n, hdn⟩ : ∃ n : ℝ, (d : ℝ) = n + 1 := ⟨(d : ℝ) - 1, by ring⟩
      simp only [hdn, add_sub_cancel_right] at h he hd2 ⊢
      generalize U x = u at *
      generalize V d x = v at *
      have hu0 := hu.ne'
      have hn3 : n + 1 ≠ 0 := by linarith
      have key : 2 * n / (n + 1) - Qf n u v - Q1f n u v * (n * v ^ 2) =
          -2 * n * v ^ 3 * ((n - 1) * u - 2 * n * v) * (n * v + 2 * u - v) / (u * (n + 1)) := by
        have : 2 * n / (n + 1) = 2 * n / (n + 1) * (u ^ 2 + n * v ^ 2) ^ 2 := by rw [h]; ring
        rw [this, Qf, Q1f]
        field_simp
        ring
      have hz : 2 * n / (n + 1) - Qf n u v - Q1f n u v * (n * v ^ 2) = 0 := by linarith
      rw [key, div_eq_zero_iff] at hz
      rcases hz with hz | hz
      · have h2 : 0 < n * v + 2 * u - v := by nlinarith
        have h4 : -2 * n * v ^ 3 ≠ 0 := by
          have : 0 < 2 * n * v ^ 3 := by have : 0 < n := by linarith
                                         positivity
          linarith
        rcases mul_eq_zero.1 hz with hz | hz
        · rcases mul_eq_zero.1 hz with hz | hz
          · exact absurd hz h4
          · linarith
        · exact absurd hz h2.ne'
      · exact absurd hz (mul_ne_zero hu0 hn3)
    have h4 := congrArg (fun z => z ^ 2) h3
    simp only [mul_pow] at h4
    rw [U_sq h0.le] at h4
    have h5 := V_sq hd hx.2.le
    rw [tangentPoint, eq_div_iff (by positivity)]
    linear_combination h4 + 4 * ((d : ℝ) - 1) * h5
  · rintro rfl
    obtain ⟨h3, h4⟩ := tp_q hd
    rw [h4, V_sq hd hx.2.le, ← q_uv hd h0.le hx.2.le, h3, tangentPoint]
    have : (d : ℝ) ≠ 0 := by linarith
    have : (d : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring

end Me9

theorem solution (d : ℕ) (hd : 3 ≤ d) :
    (∀ x ∈ Set.Ioo (1 / (d : ℝ)) 1,
      DifferentiableAt ℝ (explicitQ d) x ∧ DifferentiableAt ℝ (deriv (explicitQ d)) x) ∧
    (∃ b ∈ Set.Ioo (1 / (d : ℝ)) 1,
      deriv (deriv (explicitQ d)) b = 0 ∧
      (∀ x ∈ Set.Ioo (1 / (d : ℝ)) b, 0 < deriv (deriv (explicitQ d)) x) ∧
      (∀ x ∈ Set.Ioo b 1, deriv (deriv (explicitQ d)) x < 0)) ∧
    ConcaveOn ℝ (Set.Icc (1 / (d : ℝ)) 1) (rawC d) ∧
    explicitQ d (tangentPoint d) = 2 * (2*(d : ℝ)-3) / ((d : ℝ)*((d : ℝ)-1)) ∧
    deriv (explicitQ d) (tangentPoint d) = 2*d / ((d : ℝ)-1) ∧
    (∀ x ∈ Set.Ioo (1 / (d : ℝ)) 1,
      (deriv (explicitQ d) x =
        (2*((d : ℝ)-1)/d - explicitQ d x) / (1-x) ↔ x = tangentPoint d)) ∧
    (∀ F ∈ Set.Icc (1 / (d : ℝ)) 1,
      explicitQ d (tangentPoint d) + (2*d/((d : ℝ)-1))*(F-tangentPoint d) ≤
        explicitQ d F) := by
  have hd' : 2 ≤ d := by omega
  have ht : tangentPoint d ∈ Set.Ioo (1 / (d : ℝ)) 1 := ⟨Me9.tp_gt hd', Me9.tp_lt hd⟩
  have hdq : ∀ x ∈ Set.Ioo (1 / (d : ℝ)) 1, deriv (deriv (explicitQ d)) x =
      Me9.Q2f ((d : ℝ) - 1) (Me9.U x) (Me9.V d x) := fun x hx => (Me9.hasDerivAt_dq hd' hx).deriv
  refine ⟨fun x hx => ⟨(Me9.hasDerivAt_q hd' (Me9.Ioo_pos hd' hx) hx.2).differentiableAt,
    (Me9.hasDerivAt_dq hd' hx).differentiableAt⟩, ?_, Me9.rawC_concave hd', (Me9.tp_q hd').1, ?_,
    fun x hx => Me9.tangency_iff hd' hx, fun F hF => ?_⟩
  · obtain ⟨p, hp, hpn⟩ := Me9.q2_neg hd
    have hanti := Me9.q2_anti hd
    have htp := Me9.q2_tp hd
    have hlt : tangentPoint d ≤ p := by
      by_contra hc
      have := hanti hp ht (not_le.1 hc)
      simp only at this
      linarith
    have hcont : ContinuousOn (fun F => Me9.Q2f ((d : ℝ) - 1) (Me9.U F) (Me9.V d F))
        (Set.Icc (tangentPoint d) p) := by
      intro x hx
      have hx' : x ∈ Set.Ioo (1 / (d : ℝ)) 1 := ⟨ht.1.trans_le hx.1, hx.2.trans_lt hp.2⟩
      exact (Me9.hasDerivAt_q2 hd' (Me9.Ioo_pos hd' hx') hx'.2).continuousAt.continuousWithinAt
    obtain ⟨b, hb, hb0⟩ := intermediate_value_Icc' hlt hcont ⟨hpn.le, htp.le⟩
    have hb' : b ∈ Set.Ioo (1 / (d : ℝ)) 1 := ⟨ht.1.trans_le hb.1, hb.2.trans_lt hp.2⟩
    simp only at hb0
    refine ⟨b, hb', by rw [hdq b hb', hb0], fun x hx => ?_, fun x hx => ?_⟩
    · have hx' : x ∈ Set.Ioo (1 / (d : ℝ)) 1 := ⟨hx.1, hx.2.trans hb'.2⟩
      have := hanti hx' hb' hx.2
      simp only at this
      rw [hdq x hx']; linarith
    · have hx' : x ∈ Set.Ioo (1 / (d : ℝ)) 1 := ⟨hb'.1.trans hx.1, hx.2⟩
      have := hanti hb' hx' hx.1
      simp only at this
      rw [hdq x hx']; linarith
  · rw [(Me9.hasDerivAt_q hd' (Me9.Ioo_pos hd' ht) ht.2).deriv, (Me9.tp_q hd').2]
  · have := Me9.tangent_line hd' (Me9.tp_mem hd') le_rfl hF
    rwa [(Me9.tp_q hd').2] at this
