import Mathlib
import Definitions.Def_TriangleMagic_Witness
import Definitions.Def_TriangleMagic_RandomState
import Definitions.Def_TriangleMagic_TriangleCriterion
import Definitions.Def_TriangleMagic_Basic

section
set_option autoImplicit false

open scoped Kronecker ComplexOrder Pointwise
open MeasureTheory TriangleMagic


lemma exp_le_one_add {x : ℝ} (hx : -(1/2) ≤ x) : Real.exp (x - x^2) ≤ 1 + x := by
  have hpos : 0 < 1 + x := by linarith
  rw [← Real.le_log_iff_exp_le hpos]
  rcases le_or_gt 0 x with h | h
  · refine le_trans ?_ (Real.le_log_one_add_of_nonneg h)
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg h h, mul_nonneg h (mul_nonneg h h)]
  · set y := -x with hy
    have h1 := Real.abs_log_sub_add_sum_range_le (x := y) (by rw [abs_lt]; constructor <;> linarith) 4
    have hya : |y| = y := abs_of_pos (by linarith)
    rw [hya] at h1
    have h2 := (abs_le.mp h1).1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
    norm_num at h2
    have h3 : y ^ 5 / (1 - y) ≤ 2 * y^5 := by
      rw [div_le_iff₀ (by linarith)]
      have : 0 < y^5 := by have : 0 < y := by linarith
                           positivity
      nlinarith
    have hxy : x = -y := by simp [hy]
    have hy0 : 0 < y := by linarith
    have hy1 : y ≤ 1/2 := by linarith
    have e1 : (1:ℝ) + x = 1 - y := by rw [hxy]; ring
    rw [e1, hxy]
    have a3 : y^3 ≤ y^2 * (1/2) := by nlinarith [sq_nonneg y]
    have a4 : y^4 ≤ y^2 * (1/4) := by nlinarith [sq_nonneg y, mul_pos hy0 hy0]
    have a5 : y^5 ≤ y^2 * (1/8) := by nlinarith [sq_nonneg y, mul_pos hy0 hy0, pow_pos hy0 3]
    nlinarith

lemma det_bound {ι : Type} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℂ) (hW : W.IsHermitian)
    (t : ℝ) (ht : t^2 * purity W ≤ 1/4) :
    (∃ B : Matrix ι ι ℂ, B.conjTranspose * B = 1 + (t:ℂ) • W) ∧
    Real.exp (t * W.trace.re - t^2 * purity W) ≤ ‖(1 + (t:ℂ) • W).det‖ := by
  set A := 1 + (t:ℂ) • W with hA
  have hAh : A.IsHermitian := by
    refine Matrix.IsHermitian.add Matrix.isHermitian_one ?_
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, hW.eq]; simp
  have htr : ∑ i, hAh.eigenvalues i = Fintype.card ι + t * W.trace.re := by
    have := hAh.trace_eq_sum_eigenvalues
    have h2 := congrArg Complex.re this
    simp [hA, Matrix.trace_add, Matrix.trace_smul] at h2
    linarith
  have hsq : ∑ i, (hAh.eigenvalues i)^2 = (A * A).trace.re := by
    have h := hAh.spectral_theorem
    set U := hAh.eigenvectorUnitary
    set Dg : Matrix ι ι ℂ := Matrix.diagonal (RCLike.ofReal ∘ hAh.eigenvalues) with hDg
    have h' : A = (U : Matrix ι ι ℂ) * Dg * star (U : Matrix ι ι ℂ) := by
      simpa [Unitary.conjStarAlgAut_apply] using h
    have hU : star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) = 1 := Unitary.coe_star_mul_self U
    have : A * A = (U : Matrix ι ι ℂ) * (Dg * Dg) * star (U : Matrix ι ι ℂ) := by
      calc A * A = ((U : Matrix ι ι ℂ) * Dg * star (U : Matrix ι ι ℂ)) * ((U : Matrix ι ι ℂ) * Dg * star (U : Matrix ι ι ℂ)) := by rw [← h']
        _ = (U : Matrix ι ι ℂ) * Dg * (star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)) * Dg * star (U : Matrix ι ι ℂ) := by
              simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_cycle, hU, Matrix.one_mul, hDg, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal]
    simp [pow_two]
  have hsq' : ∑ i, (hAh.eigenvalues i - 1)^2 = t^2 * purity W := by
    have e : ∑ i, (hAh.eigenvalues i - 1)^2 = ∑ i, (hAh.eigenvalues i)^2 - 2 * ∑ i, hAh.eigenvalues i + Fintype.card ι := by
      have : ∀ i, (hAh.eigenvalues i - 1)^2 = (hAh.eigenvalues i)^2 - 2 * hAh.eigenvalues i + 1 := fun i => by ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp
    rw [e, hsq, htr]
    have e2 : A * A = 1 + (2 * (t:ℂ)) • W + ((t:ℂ)^2) • (W * W) := by
      simp only [hA, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul]
      module
    rw [e2]
    simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, purity, ovl]
    have : ((t:ℂ)^2) = ((t^2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this]
    have : (2 * (t:ℂ)) = ((2 * t : ℝ) : ℂ) := by push_cast; rfl
    rw [this]
    simp only [smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.natCast_re]
    ring
  have hge : ∀ i, -(1/2) ≤ hAh.eigenvalues i - 1 := by
    intro i
    have : (hAh.eigenvalues i - 1)^2 ≤ 1/4 := by
      rw [← hsq'] at ht
      exact le_trans (Finset.single_le_sum (f := fun i => (hAh.eigenvalues i - 1)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) ht
    nlinarith
  refine ⟨?_, ?_⟩
  · have h := hAh.spectral_theorem
    set U := hAh.eigenvectorUnitary
    refine ⟨Matrix.diagonal (fun i => ((Real.sqrt (hAh.eigenvalues i) : ℝ) : ℂ)) * star (U : Matrix ι ι ℂ), ?_⟩
    have h' : A = (U : Matrix ι ι ℂ) * Matrix.diagonal (RCLike.ofReal ∘ hAh.eigenvalues) * star (U : Matrix ι ι ℂ) := by
      simpa [Unitary.conjStarAlgAut_apply] using h
    rw [Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _),
      Matrix.diagonal_mul_diagonal, ← Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc]
    conv_rhs => rw [h']
    congr 2
    congr 1
    funext i
    have := hge i
    simp only [Pi.star_apply, Function.comp, RCLike.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
    rfl
  rw [hAh.det_eq_prod_eigenvalues, norm_prod]
  have : t * W.trace.re - t^2 * purity W = ∑ i, ((hAh.eigenvalues i - 1) - (hAh.eigenvalues i - 1)^2) := by
    rw [Finset.sum_sub_distrib, hsq', Finset.sum_sub_distrib, htr]; simp
  rw [this, Real.exp_sum]
  refine Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun i _ => ?_
  refine (exp_le_one_add (hge i)).trans ?_
  have : 1 + (hAh.eigenvalues i - 1) = hAh.eigenvalues i := by ring
  rw [this]
  simpa using le_abs_self (hAh.eigenvalues i)

lemma haar_bound {D : ℕ} (hD : 0 < D) (C : Matrix (Fin D) (Fin D) ℂ) (hC : C.det ≠ 0)
    (A : Set (DesignTest.PureVec D))
    (hA : ∀ s ∈ A, ‖Matrix.toEuclideanLin C (s : EuclideanSpace ℂ (Fin D))‖ < 1) 
    (hm : MeasurableSet A) :
    DesignTest.haarState D A ≤ ENNReal.ofReal (‖C.det‖ ^ 2)⁻¹ := by
  haveI : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  set E := EuclideanSpace ℂ (Fin D)
  set μ : Measure E := Measure.addHaar
  unfold DesignTest.haarState
  rw [Measure.smul_apply, smul_eq_mul, Measure.toSphere_apply' _ hm, Measure.toSphere_apply_univ]
  set f : E →ₗ[ℝ] E := (Matrix.toEuclideanLin C).restrictScalars ℝ with hf
  have hdet : LinearMap.det f = ‖C.det‖ ^ 2 := by
    have h1 : LinearMap.det f = Algebra.norm ℝ (LinearMap.det (Matrix.toEuclideanLin C)) :=
      LinearMap.det_restrictScalars
    have h2 : LinearMap.det (Matrix.toEuclideanLin C) = C.det := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
    rw [h1, h2, Algebra.norm_complex_eq]
    simp [Complex.normSq_eq_norm_sq]
  have hdne : LinearMap.det f ≠ 0 := by
    rw [hdet]; positivity
  have hsub : (Set.Ioo (0:ℝ) 1 • ((↑) '' A : Set E)) ⊆ f ⁻¹' (Metric.ball 0 1) := by
    rintro x ⟨r, hr, _, ⟨s, hs, rfl⟩, rfl⟩
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, map_smul, norm_smul]
    have := hA s hs
    have h0 : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hr.1]; exact hr.2
    have h3 : ‖f (s:E)‖ < 1 := this
    nlinarith [norm_nonneg r, norm_nonneg (f (s:E))]
  have hle := measure_mono (μ := μ) hsub
  rw [Measure.addHaar_preimage_linearMap μ hdne, hdet] at hle
  have hb0 : μ (Metric.ball 0 1) ≠ 0 := (Metric.measure_ball_pos μ 0 one_pos).ne'
  have hbt : μ (Metric.ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hd0 : ((Module.finrank ℝ E : ℕ) : ENNReal) ≠ 0 := by
    have : 0 < Module.finrank ℝ E := Module.finrank_pos
    exact_mod_cast this.ne'
  have hdt : ((Module.finrank ℝ E : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [mul_comm, ← div_eq_mul_inv]
  refine ENNReal.div_le_of_le_mul ?_
  calc _ ≤ ((Module.finrank ℝ E : ℕ) : ENNReal) * (ENNReal.ofReal |(‖C.det‖ ^ 2)⁻¹| * μ (Metric.ball 0 1)) := by gcongr
    _ = _ := by rw [abs_of_nonneg (by positivity)]; ring

lemma ovl_reduced {n k : ℕ} (W : Mat n) (s : EuclideanSpace ℂ (Fin (2 ^ n * k))) :
    ovl W (reducedState s) = ∑ a : Fin k,
      (star (fun y => s (prodBasisEquiv n k (y, a))) ⬝ᵥ (W.mulVec fun y => s (prodBasisEquiv n k (y, a)))).re := by
  unfold ovl reducedState WildeQIT.partialTraceRight proj
  rw [← Complex.re_sum]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm' (s := (Finset.univ : Finset (Fin k))) (t := fun _ => Finset.univ) (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => ?_
  ring

lemma norm_sq_eq {n k : ℕ} (s : EuclideanSpace ℂ (Fin (2 ^ n * k))) :
    ‖s‖ ^ 2 = ∑ a : Fin k, (star (fun y => s (prodBasisEquiv n k (y, a))) ⬝ᵥ (fun y => s (prodBasisEquiv n k (y, a)))).re := by
  rw [EuclideanSpace.norm_sq_eq, ← (prodBasisEquiv n k).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

lemma key (n k : ℕ) (hk : 1 ≤ k) (W : Mat n) (hW : W.IsHermitian) (t : ℝ) (ht0 : 0 < t)
    (ht : t^2 * purity W ≤ 1/4) :
    piProb n k {ρ | ovl W ρ < 0} ≤
      ENNReal.ofReal (Real.exp (-((k:ℝ) * (t * W.trace.re - t^2 * purity W)))) := by
  obtain ⟨⟨B, hB⟩, hdet⟩ := det_bound W hW t ht
  set e := prodBasisEquiv n k
  set C : Matrix (Fin (2^n*k)) (Fin (2^n*k)) ℂ := Matrix.reindex e e (B ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) with hC
  have hCdet : C.det = B.det ^ k := by
    rw [hC, Matrix.det_reindex_self, Matrix.det_kronecker]; simp
  have hBd : ‖B.det‖ ^ 2 = ‖(1 + (t:ℂ) • W).det‖ := by
    rw [← hB, Matrix.det_mul, Matrix.det_conjTranspose, norm_mul, norm_star, pow_two]
  have hpos : 0 < ‖B.det‖ ^ 2 := by rw [hBd]; exact lt_of_lt_of_le (Real.exp_pos _) hdet
  have hBne : B.det ≠ 0 := by
    intro h; rw [h] at hpos; simp at hpos
  have hCv : ∀ (s : EuclideanSpace ℂ (Fin (2^n*k))) (a : Fin k), 
      (fun x => (Matrix.toEuclideanLin C s) (e (x, a))) = B.mulVec (fun y => s (e (y, a))) := by
    intro s a
    funext x
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [hC, Matrix.one_apply]
  have hnorm : ∀ s : EuclideanSpace ℂ (Fin (2^n*k)),
      ‖Matrix.toEuclideanLin C s‖^2 = ‖s‖^2 + t * ovl W (reducedState s) := by
    intro s
    rw [norm_sq_eq, norm_sq_eq, ovl_reduced, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hCv s a]
    set v := fun y => s (e (y, a))
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hB, Matrix.add_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, Complex.add_re, smul_eq_mul,
      Complex.re_ofReal_mul]
  refine (haar_bound (by positivity) C (by rw [hCdet]; exact pow_ne_zero _ hBne) _ ?_ ?_).trans ?_
  · intro s hs
    have h1 : ovl W (reducedState (s : EuclideanSpace ℂ (Fin (2^n*k)))) < 0 := hs
    have h2 := hnorm s
    have h3 : ‖(s : EuclideanSpace ℂ (Fin (2^n*k)))‖ = 1 := by simpa using s.2
    rw [h3] at h2
    have : ‖Matrix.toEuclideanLin C (s : EuclideanSpace ℂ (Fin (2^n*k)))‖^2 < 1 := by nlinarith
    nlinarith [norm_nonneg (Matrix.toEuclideanLin C (s : EuclideanSpace ℂ (Fin (2^n*k))))]
  · have hc : Continuous fun s : DesignTest.PureVec (2^n*k) => ovl W (reducedState (s : EuclideanSpace ℂ (Fin (2^n*k)))) := by
      simp only [ovl_reduced, dotProduct, Matrix.mulVec, Pi.star_apply]
      fun_prop
    exact (isOpen_lt hc continuous_const).measurableSet
  · refine ENNReal.ofReal_le_ofReal ?_
    rw [hCdet, norm_pow, ← pow_mul, mul_comm k 2, pow_mul, hBd, Real.exp_neg]
    refine inv_anti₀ (Real.exp_pos _) ?_
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hdet k
end

section
set_option autoImplicit false

open scoped Kronecker ComplexOrder Pointwise
open MeasureTheory TriangleMagic

lemma grid1 (R : ℝ) (hR : 0 ≤ R) (m : ℕ) (hm : 1 ≤ m) (c : ℝ) (hc : |c| ≤ R) :
    ∃ j : Fin m, |c - (-R + (2 * (j:ℝ) + 1) * (R / m))| ≤ R / m := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨h1, h2⟩ := abs_le.mp hc
  rcases eq_or_lt_of_le hR with h | hRp
  · refine ⟨⟨0, hm⟩, ?_⟩
    have : c = 0 := by linarith
    rw [← h, this]; simp
  set h := R / m with hh
  have hhp : 0 < h := div_pos hRp hm0
  have hRm : R = m * h := by rw [hh]; field_simp
  by_cases hlt : c < R
  · have hx0 : 0 ≤ (c + R) / (2 * h) := div_nonneg (by linarith) (by linarith)
    refine ⟨⟨⌊(c + R) / (2 * h)⌋₊, ?_⟩, ?_⟩
    · rw [Nat.floor_lt hx0, div_lt_iff₀ (by linarith)]
      nlinarith
    · have a1 := Nat.floor_le hx0
      have a2 := Nat.lt_floor_add_one ((c + R) / (2 * h))
      rw [le_div_iff₀ (by linarith)] at a1
      rw [div_lt_iff₀ (by linarith)] at a2
      simp only
      rw [abs_le]; constructor <;> nlinarith
  · have hcR : c = R := le_antisymm h2 (not_lt.mp hlt)
    refine ⟨⟨m - 1, by omega⟩, ?_⟩
    have : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub hm]; simp
    simp only [this]
    rw [hcR, abs_le]
    constructor <;> nlinarith

lemma net {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (M : ℕ) (hM : 1 ≤ M) (hV : Module.finrank ℝ V ≤ M) (R δ : ℝ) (hR : 0 ≤ R) (hδ : 0 < δ) :
    ∃ N : Finset V, (N.card : ℝ) ≤ (R * Real.sqrt M / δ + 1) ^ M ∧
      ∀ v : V, ‖v‖ ≤ R → ∃ u ∈ N, ‖v - u‖ ≤ δ := by
  classical
  set b := stdOrthonormalBasis ℝ V
  set r := Module.finrank ℝ V
  set x := R * Real.sqrt M / δ with hx
  have hx0 : 0 ≤ x := by positivity
  set m := ⌊x⌋₊ + 1 with hm
  have hm1 : 1 ≤ m := by omega
  have hmle : (m : ℝ) ≤ x + 1 := by
    rw [hm]; push_cast; linarith [Nat.floor_le hx0]
  have hmgt : x < m := by rw [hm]; push_cast; exact Nat.lt_floor_add_one x
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm1
  refine ⟨Finset.univ.image (fun J : Fin r → Fin m => ∑ i, (-R + (2 * (J i:ℝ) + 1) * (R / m)) • b i), ?_, ?_⟩
  · refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    push_cast
    calc (m:ℝ)^r ≤ (m:ℝ)^M := pow_le_pow_right₀ (by exact_mod_cast hm1) hV
      _ ≤ _ := pow_le_pow_left₀ hm0.le hmle M
  · intro v hv
    have hc : ∀ i, |inner ℝ (b i) v| ≤ R := fun i => by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [b.orthonormal.1 i, one_mul]; exact hv
    choose J hJ using fun i => grid1 R hR m hm1 _ (hc i)
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ J), ?_⟩
    have e : v - ∑ i, (-R + (2 * (J i:ℝ) + 1) * (R / m)) • b i = 
        ∑ i, (inner ℝ (b i) v - (-R + (2 * (J i:ℝ) + 1) * (R / m))) • b i := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [b.sum_repr' v]
    rw [e]
    refine le_of_sq_le_sq ?_ hδ.le
    rw [← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum]
    simp only [conj_trivial]
    have hsq : ∀ i, (inner ℝ (b i) v - (-R + (2 * (J i:ℝ) + 1) * (R / m))) * (inner ℝ (b i) v - (-R + (2 * (J i:ℝ) + 1) * (R / m))) ≤ (R/m)^2 := fun i => by
      rw [← pow_two, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hJ i) 2
    refine (Finset.sum_le_sum fun i _ => hsq i).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hrM : (r:ℝ) ≤ M := by exact_mod_cast hV
    have h1 : R * Real.sqrt M ≤ m * δ := by
      rw [hx, div_lt_iff₀ hδ] at hmgt; exact hmgt.le
    have h2 : (R * Real.sqrt M)^2 ≤ (m * δ)^2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg M)] at h2
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg R]

/-- Hilbert–Schmidt coordinates -/
noncomputable def toE {n : ℕ} : Mat n →ₗ[ℝ] EuclideanSpace ℂ ((Fin n → Bool) × (Fin n → Bool)) where
  toFun A := WithLp.toLp 2 fun p => A p.1 p.2
  map_add' A B := by ext p; simp
  map_smul' c A := by ext p; simp

lemma ovl_eq_inner {n : ℕ} (A B : Mat n) (hB : B.IsHermitian) : ovl A B = inner ℝ (toE B) (toE A) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  unfold ovl
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, toE, LinearMap.coe_mk, AddHom.coe_mk, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Complex.inner, ← hB.apply y x]
  simp

lemma purity_eq {n : ℕ} (A : Mat n) (hA : A.IsHermitian) : purity A = ‖toE A‖^2 := by
  rw [purity, ovl_eq_inner A A hA, real_inner_self_eq_norm_sq]

lemma red_herm {n k : ℕ} (s : EuclideanSpace ℂ (Fin (2 ^ n * k))) : (reducedState s).IsHermitian := by
  ext x y
  simp [reducedState, WildeQIT.partialTraceRight, proj, Matrix.vecMulVec_apply, mul_comm]

lemma red_trace {n k : ℕ} (s : EuclideanSpace ℂ (Fin (2 ^ n * k))) (hs : ‖s‖ = 1) :
    (reducedState s).trace = 1 := by
  have h := ovl_reduced (k := k) (1 : Mat n) s
  simp only [Matrix.one_mulVec] at h
  rw [← norm_sq_eq, hs] at h
  have h2 : (reducedState s).trace.re = 1 := by simpa [ovl] using h
  refine Complex.ext (by simpa using h2) ?_
  have h3 := (red_herm s)
  have h4 : star (reducedState s).trace = (reducedState s).trace := by
    rw [← Matrix.trace_conjTranspose, h3.eq]
  have := Complex.conj_eq_iff_im.mp h4
  simpa using this

lemma red_norm {n k : ℕ} (s : EuclideanSpace ℂ (Fin (2 ^ n * k))) (hs : ‖s‖ = 1) :
    ‖toE (reducedState s)‖ ≤ 1 := by
  refine le_of_sq_le_sq ?_ zero_le_one
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  set g : (Fin n → Bool) → ℝ := fun x => ∑ a : Fin k, ‖s (prodBasisEquiv n k (x, a))‖^2 with hg
  have hsum : ∑ x, g x = 1 := by
    rw [hg, ← Fintype.sum_prod_type (f := fun p : (Fin n → Bool) × Fin k => ‖s (prodBasisEquiv n k p)‖^2),
      (prodBasisEquiv n k).sum_comp (fun i => ‖s i‖^2), ← EuclideanSpace.norm_sq_eq, hs]; norm_num
  have hb : ∀ x y, ‖toE (reducedState s) (x, y)‖^2 ≤ g x * g y := by
    intro x y
    have : ‖toE (reducedState s) (x, y)‖ ≤ ∑ a : Fin k, ‖s (prodBasisEquiv n k (x, a))‖ * ‖s (prodBasisEquiv n k (y, a))‖ := by
      simp only [toE, reducedState, WildeQIT.partialTraceRight, proj, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.vecMulVec_apply]
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      simp
    exact (pow_le_pow_left₀ (norm_nonneg _) this 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  calc _ ≤ ∑ x, ∑ y, g x * g y := Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hb x y
    _ = 1 := by rw [← Finset.sum_mul_sum, hsum]; norm_num
    _ = 1^2 := by norm_num
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open scoped Kronecker ComplexOrder
open TriangleMagic QThermalClassical QThermalClassical.Supplement

namespace PA

variable {Q : Type} [Fintype Q] [DecidableEq Q]

def pph (a b : Fin 4) : ℕ :=
  if a = 0 ∨ b = 0 ∨ a = b then 0
  else if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then 1 else 3

def pw (a b : Fin 4) : Fin 4 := 
  if a = 0 then b else if b = 0 then a else if a = b then 0 else
    if a ≠ 1 ∧ b ≠ 1 then 1 else if a ≠ 2 ∧ b ≠ 2 then 2 else 3

lemma pauli1_mul (a b : Fin 4) : pauli1 a * pauli1 b = (Complex.I ^ pph a b) • pauli1 (pw a b) := by
  fin_cases a <;> fin_cases b <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauli1, pph, pw, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.mul_apply, pow_succ])

lemma pauli1_herm (a : Fin 4) : (pauli1 a).conjTranspose = pauli1 a := by
  fin_cases a <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.conjTranspose_apply])

lemma pauli1_trace (a : Fin 4) : (pauli1 a).trace = if a = 0 then 2 else 0 := by
  fin_cases a <;>
      simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.trace]

lemma tensorOp_mul (M N : Q → Matrix Bool Bool ℂ) :
    tensorOp M * tensorOp N = tensorOp fun q => M q * N q := by
  ext a b
  simp only [tensorOp, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum]
  rw [Fintype.piFinset_univ]

lemma tensorOp_smul (c : Q → ℂ) (M : Q → Matrix Bool Bool ℂ) :
    tensorOp (fun q => c q • M q) = (∏ q, c q) • tensorOp M := by
  ext a b
  simp [tensorOp, Finset.prod_mul_distrib]

lemma tensorOp_one : tensorOp (fun _ : Q => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext a b
  simp only [tensorOp, Matrix.of_apply, Matrix.one_apply, Finset.prod_ite_zero, funext_iff]
  simp

lemma tensorOp_trace (M : Q → Matrix Bool Bool ℂ) : (tensorOp M).trace = ∏ q, (M q).trace := by
  simp only [Matrix.trace, Matrix.diag, tensorOp, Matrix.of_apply]
  rw [Finset.prod_univ_sum]
  rw [Fintype.piFinset_univ]

lemma pauliOp_mul (P P' : PauliWord Q) : pauliOp P * pauliOp P' =
    (Complex.I ^ (∑ q, pph (P q) (P' q))) • pauliOp (fun q => pw (P q) (P' q)) := by
  unfold pauliOp
  rw [tensorOp_mul]
  simp only [pauli1_mul]
  rw [tensorOp_smul, Finset.prod_pow_eq_pow_sum]

lemma pauliOp_one : pauliOp (fun _ : Q => (0 : Fin 4)) = 1 := by
  unfold pauliOp
  simp only [pauli1, if_true]
  exact tensorOp_one

lemma pauliOp_sq (P : PauliWord Q) : pauliOp P * pauliOp P = 1 := by
  rw [pauliOp_mul]
  have h1 : ∀ a, pph a a = 0 := by decide
  have h2 : ∀ a, pw a a = 0 := by decide
  simp [h1, h2, pauliOp_one]

lemma pauliOp_herm (P : PauliWord Q) : (pauliOp P).conjTranspose = pauliOp P := by
  ext a b
  simp only [pauliOp, tensorOp, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]
  refine Finset.prod_congr rfl fun q _ => ?_
  conv_rhs => rw [← pauli1_herm]
  rfl

lemma pauliOp_trace (P : PauliWord Q) (hP : P ≠ fun _ => 0) : (pauliOp P).trace = 0 := by
  unfold pauliOp
  rw [tensorOp_trace]
  obtain ⟨q, hq⟩ := Function.ne_iff.mp hP
  refine Finset.prod_eq_zero (Finset.mem_univ q) ?_
  rw [pauli1_trace, if_neg hq]

lemma I_pow_mod (k : ℕ) : ∃ j : Fin 4, Complex.I ^ k = Complex.I ^ (j : ℕ) :=
  ⟨⟨k % 4, Nat.mod_lt _ (by norm_num)⟩, (Complex.I_pow_eq_pow_mod k)⟩

lemma mem_pg (k : ℕ) (P : PauliWord Q) : (Complex.I ^ k) • pauliOp P ∈ pauliGroup Q := by
  obtain ⟨j, hj⟩ := I_pow_mod k
  exact ⟨j, P, by rw [hj]⟩

lemma pg_mul {g h : Op Q} (hg : g ∈ pauliGroup Q) (hh : h ∈ pauliGroup Q) : g * h ∈ pauliGroup Q := by
  obtain ⟨j, P, rfl⟩ := hg
  obtain ⟨k, P', rfl⟩ := hh
  rw [Matrix.smul_mul, Matrix.mul_smul, pauliOp_mul, smul_smul, smul_smul, ← pow_add, ← pow_add]
  exact mem_pg _ _

lemma pg_one : (1 : Op Q) ∈ pauliGroup Q := by
  have := mem_pg (Q := Q) 0 (fun _ => 0)
  simpa [pauliOp_one] using this

lemma pg_neg {g : Op Q} (hg : g ∈ pauliGroup Q) : -g ∈ pauliGroup Q := by
  obtain ⟨j, P, rfl⟩ := hg
  have := mem_pg (Q := Q) (j + 2) P
  rw [pow_add, Complex.I_sq] at this
  simpa using this

lemma pg_smulI {g : Op Q} (hg : g ∈ pauliGroup Q) (k : ℕ) : (Complex.I^k) • g ∈ pauliGroup Q := by
  obtain ⟨j, P, rfl⟩ := hg
  rw [smul_smul, ← pow_add]
  exact mem_pg _ P

lemma one_ne_neg_one : (1 : Op Q) ≠ -1 := by
  intro h
  have := congrFun (congrFun h (fun _ => false)) (fun _ => false)
  simp at this
  norm_num at this

/-- square of an element -/
lemma pg_sq {g : Op Q} (hg : g ∈ pauliGroup Q) : (g * g = 1 ∧ g.conjTranspose = g) ∨ (g * g = -1 ∧ g.conjTranspose = -g) := by
  obtain ⟨j, P, rfl⟩ := hg
  rw [Matrix.smul_mul, Matrix.mul_smul, pauliOp_sq, smul_smul, Matrix.conjTranspose_smul, pauliOp_herm]
  fin_cases j <;> simp [pow_succ]

lemma pg_trace {g : Op Q} (hg : g ∈ pauliGroup Q) (h1 : ∀ k : ℕ, g ≠ (Complex.I^k) • 1) : g.trace = 0 := by
  obtain ⟨j, P, rfl⟩ := hg
  by_cases hP : P = fun _ => 0
  · subst hP
    rw [pauliOp_one] at h1
    exact absurd rfl (h1 j)
  · rw [Matrix.trace_smul, pauliOp_trace P hP, smul_zero]

/-- stabilizer group predicate (without cardinality) -/
structure IsSG (S : Set (Op Q)) : Prop where
  sub : S ⊆ pauliGroup Q
  one : (1 : Op Q) ∈ S
  mul : ∀ g ∈ S, ∀ h ∈ S, g * h ∈ S
  comm : ∀ g ∈ S, ∀ h ∈ S, Commute g h
  neg : (-1 : Op Q) ∉ S

lemma IsSG.sq {S : Set (Op Q)} (h : IsSG S) {g : Op Q} (hg : g ∈ S) : g * g = 1 := by
  rcases pg_sq (h.sub hg) with h1 | h1
  · exact h1.1
  · exact absurd (h1.1 ▸ h.mul g hg g hg) h.neg

lemma IsSG.herm {S : Set (Op Q)} (h : IsSG S) {g : Op Q} (hg : g ∈ S) : g.conjTranspose = g := by
  rcases pg_sq (h.sub hg) with h1 | h1
  · exact h1.2
  · exact absurd (h1.1 ▸ h.mul g hg g hg) h.neg

lemma IsSG.trace {S : Set (Op Q)} (h : IsSG S) {g : Op Q} (hg : g ∈ S) (h1 : g ≠ 1) : g.trace = 0 := by
  refine pg_trace (h.sub hg) fun k hk => ?_
  have h2 := h.sq hg
  obtain ⟨j, hj⟩ := I_pow_mod k
  rw [hj] at hk
  rw [hk, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul] at h2
  have hn := h.neg
  fin_cases j
  · simp at hk; exact h1 hk
  · simp at h2; exact one_ne_neg_one h2.symm
  · simp at hk; exact hn (hk ▸ hg)
  · simp [pow_succ] at h2; exact one_ne_neg_one h2.symm

lemma pg_finite : (pauliGroup Q).Finite := by
  refine (Set.finite_range (fun p : Fin 4 × PauliWord Q => (Complex.I ^ (p.1 : ℕ)) • pauliOp p.2)).subset ?_
  rintro M ⟨j, P, rfl⟩
  exact ⟨(j, P), rfl⟩

lemma IsSG.finite {S : Set (Op Q)} (h : IsSG S) : S.Finite := pg_finite.subset h.sub

lemma proj_mul_proj {ι : Type} [Fintype ι] (ψ : ι → ℂ) (h : ∑ a, ‖ψ a‖^2 = 1) : proj ψ * proj ψ = proj ψ := by
  unfold proj
  rw [Matrix.vecMulVec_mul_vecMulVec]
  have : star ψ ⬝ᵥ ψ = 1 := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
    exact_mod_cast h
  rw [this, one_smul]

lemma proj_trace {ι : Type} [Fintype ι] (ψ : ι → ℂ) (h : ∑ a, ‖ψ a‖^2 = 1) : (proj ψ).trace = 1 := by
  unfold proj
  rw [Matrix.trace_vecMulVec]
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.mul_conj']
  exact_mod_cast h

lemma proj_herm {ι : Type} (ψ : ι → ℂ) : (proj ψ).conjTranspose = proj ψ := by
  ext; simp [proj, Matrix.vecMulVec_apply, mul_comm]

/-- The projector on a stabilizer state is the normalised group sum. -/
lemma proj_eq_sum (ψ : (Q → Bool) → ℂ) (hψ : ∑ a, ‖ψ a‖^2 = 1) (S : Set (Op Q)) (hS : IsSG S)
    (hc : S.ncard = 2 ^ Fintype.card Q) (hst : ∀ g ∈ S, Matrix.mulVec g ψ = ψ) :
    proj ψ = ((2:ℂ) ^ Fintype.card Q)⁻¹ • ∑ g ∈ hS.finite.toFinset, g := by
  classical
  set T := hS.finite.toFinset with hT
  have hmem : ∀ g, g ∈ T ↔ g ∈ S := fun g => by simp [hT]
  have hcT : (T.card : ℂ) = (2:ℂ) ^ Fintype.card Q := by
    rw [hT, ← Set.ncard_eq_toFinset_card S hS.finite, hc]; push_cast; rfl
  have hne : ((2:ℂ) ^ Fintype.card Q) ≠ 0 := by positivity
  set c := ((2:ℂ) ^ Fintype.card Q)⁻¹ with hcdef
  have hcc : c * (2:ℂ) ^ Fintype.card Q = 1 := inv_mul_cancel₀ hne
  set Sg := ∑ g ∈ T, g with hSgd
  have hgS : ∀ g ∈ T, g * Sg = Sg := by
    intro g hg
    rw [hSgd, Finset.mul_sum]
    refine Finset.sum_bij' (fun x _ => g * x) (fun x _ => g * x) ?_ ?_ ?_ ?_ ?_
    · intro x hx; exact (hmem _).2 (hS.mul _ ((hmem _).1 hg) _ ((hmem _).1 hx))
    · intro x hx; exact (hmem _).2 (hS.mul _ ((hmem _).1 hg) _ ((hmem _).1 hx))
    · intro x _; rw [← Matrix.mul_assoc, hS.sq ((hmem _).1 hg), Matrix.one_mul]
    · intro x _; rw [← Matrix.mul_assoc, hS.sq ((hmem _).1 hg), Matrix.one_mul]
    · intro x _; rfl
  have hSS : Sg * Sg = ((2:ℂ) ^ Fintype.card Q) • Sg := by
    conv_lhs => rw [hSgd, Finset.sum_mul]
    rw [Finset.sum_congr rfl hgS, Finset.sum_const, ← hcT, Nat.cast_smul_eq_nsmul]
  set Pr := c • Sg with hPrd
  have hPP : Pr * Pr = Pr := by
    rw [hPrd, Matrix.smul_mul, Matrix.mul_smul, hSS, smul_smul c ((2:ℂ) ^ Fintype.card Q), hcc, one_smul]
  have hSh : Sg.conjTranspose = Sg := by
    rw [hSgd, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun g hg => hS.herm ((hmem _).1 hg)
  have hPh : Pr.conjTranspose = Pr := by
    rw [hPrd, Matrix.conjTranspose_smul, hSh]; simp [hcdef]
  have hPt : Pr.trace = 1 := by
    rw [hPrd, Matrix.trace_smul, hSgd, Matrix.trace_sum, Finset.sum_eq_single 1]
    · rw [Matrix.trace_one]; simp [hcdef, hne]
    · intro g hg h1; exact hS.trace ((hmem _).1 hg) h1
    · intro h; exact absurd ((hmem _).2 hS.one) h
  have hPψ : Pr.mulVec ψ = ψ := by
    rw [hPrd, Matrix.smul_mulVec, hSgd, Matrix.sum_mulVec, Finset.sum_congr rfl fun g hg => hst g ((hmem _).1 hg),
      Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, hcT, smul_smul, hcc, one_smul]
  have h1 : Pr * proj ψ = proj ψ := by
    unfold proj; rw [Matrix.mul_vecMulVec, hPψ]
  have h2 : proj ψ * Pr = proj ψ := by
    have := congrArg Matrix.conjTranspose h1
    rwa [Matrix.conjTranspose_mul, proj_herm, hPh] at this
  have h3 : (Pr - proj ψ).conjTranspose * (Pr - proj ψ) = Pr - proj ψ := by
    rw [Matrix.conjTranspose_sub, proj_herm, hPh, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPP, h1, h2,
      proj_mul_proj ψ hψ]; abel
  have h4 : ((Pr - proj ψ).conjTranspose * (Pr - proj ψ)).trace = 0 := by
    rw [h3, Matrix.trace_sub, hPt, proj_trace ψ hψ, sub_self]
  have h5 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h4
  exact (sub_eq_zero.mp h5).symm

def pidx (p : Fin 4 × PauliWord Q) : Op Q := (Complex.I ^ (p.1 : ℕ)) • pauliOp p.2

lemma exists_gen {S : Set (Op Q)} (hS : IsSG S) (hc : S.ncard = 2 ^ Fintype.card Q) :
    ∀ j ≤ Fintype.card Q, ∃ w : Fin j → Fin 4 × PauliWord Q,
      ((Submonoid.closure (Set.range (pidx ∘ w)) : Submonoid (Op Q)) : Set (Op Q)) ⊆ S ∧
      2 ^ j ≤ ((Submonoid.closure (Set.range (pidx ∘ w)) : Submonoid (Op Q)) : Set (Op Q)).ncard := by
  intro j
  let SM : Submonoid (Op Q) := { carrier := S, mul_mem' := fun ha hb => hS.mul _ ha _ hb, one_mem' := hS.one }
  induction j with
  | zero =>
    intro _
    refine ⟨Fin.elim0, ?_, ?_⟩
    · have : Set.range (pidx (Q := Q) ∘ (Fin.elim0 : Fin 0 → Fin 4 × PauliWord Q)) = ∅ := Set.range_eq_empty _
      rw [this, Submonoid.closure_empty]
      intro x hx
      have : x = 1 := hx
      rw [this]; exact hS.one
    · have : Set.range (pidx (Q := Q) ∘ (Fin.elim0 : Fin 0 → Fin 4 × PauliWord Q)) = ∅ := Set.range_eq_empty _
      rw [this, Submonoid.closure_empty]
      simp
  | succ j ih =>
    intro hj
    obtain ⟨w, hw1, hw2⟩ := ih (by omega)
    set H := (Submonoid.closure (Set.range (pidx ∘ w)) : Submonoid (Op Q)) with hH
    have key : ∀ g ∈ S, ∃ p, pidx p = g := by
      intro g hg
      obtain ⟨j, P, rfl⟩ := hS.sub hg
      exact ⟨(j, P), rfl⟩
    have hsubS : ∀ p, pidx p ∈ S → ((Submonoid.closure (Set.range (pidx ∘ (Fin.cons p w : Fin (j+1) → _))) : Submonoid (Op Q)) : Set (Op Q)) ⊆ S := by
      intro p hp
      change Submonoid.closure _ ≤ SM
      rw [Submonoid.closure_le]
      rintro _ ⟨i, rfl⟩
      refine Fin.cases ?_ (fun i => ?_) i
      · exact hp
      · simp only [Function.comp, Fin.cons_succ]
        exact hw1 (Submonoid.subset_closure ⟨i, rfl⟩)
    have hsubH : ∀ p, H ≤ Submonoid.closure (Set.range (pidx ∘ (Fin.cons p w : Fin (j+1) → _))) := by
      intro p
      refine Submonoid.closure_mono ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨i.succ, by simp⟩
    by_cases hHS : S ⊆ (H : Set (Op Q))
    · obtain ⟨p, hp⟩ := key 1 hS.one
      refine ⟨Fin.cons p w, hsubS p (hp ▸ hS.one), ?_⟩
      calc 2^(j+1) ≤ 2 ^ Fintype.card Q := Nat.pow_le_pow_right (by norm_num) hj
        _ = S.ncard := hc.symm
        _ ≤ _ := Set.ncard_le_ncard (hHS.trans (hsubH p)) (hS.finite.subset (hsubS p (hp ▸ hS.one)))
    · obtain ⟨g, hgS, hgH⟩ := Set.not_subset.mp hHS
      obtain ⟨p, hp⟩ := key g hgS
      have hpS : pidx p ∈ S := hp ▸ hgS
      refine ⟨Fin.cons p w, hsubS p hpS, ?_⟩
      have hHf : (H : Set (Op Q)).Finite := hS.finite.subset hw1
      have hgin : g ∈ Submonoid.closure (Set.range (pidx ∘ (Fin.cons p w : Fin (j+1) → _))) :=
        Submonoid.subset_closure ⟨0, by simp [hp]⟩
      have hinj : Function.Injective (fun x : Op Q => g * x) := by
        intro x y hxy
        have := congrArg (fun z => g * z) hxy
        simpa [← Matrix.mul_assoc, hS.sq hgS] using this
      have hun : (H : Set (Op Q)) ∪ (fun x => g * x) '' (H : Set (Op Q)) ⊆
          (Submonoid.closure (Set.range (pidx ∘ (Fin.cons p w : Fin (j+1) → _))) : Submonoid (Op Q)) := by
        refine Set.union_subset (hsubH p) ?_
        rintro _ ⟨x, hx, rfl⟩
        exact Submonoid.mul_mem _ hgin (hsubH p hx)
      have hdis : Disjoint (H : Set (Op Q)) ((fun x => g * x) '' (H : Set (Op Q))) := by
        rw [Set.disjoint_left]
        rintro x hx ⟨y, hy, rfl⟩
        apply hgH
        have : g = (g * y) * y := by rw [Matrix.mul_assoc, hS.sq (hw1 hy), Matrix.mul_one]
        rw [this]
        exact Submonoid.mul_mem _ hx hy
      have := Set.ncard_le_ncard hun (hS.finite.subset (hsubS p hpS))
      rw [Set.ncard_union_eq hdis hHf (hHf.image _), Set.ncard_image_of_injective _ hinj] at this
      rw [pow_succ]
      have hw2' : 2 ^ j ≤ (H : Set (Op Q)).ncard := hw2
      omega

lemma isSG_of_stab {S : Set (Op Q)} (h2 : S ⊆ pauliGroup Q) (h3 : (1 : Op Q) ∈ S) 
    (h4 : ∀ g ∈ S, ∀ h ∈ S, g * h ∈ S) (h5 : ∀ g ∈ S, ∀ h ∈ S, Commute g h) (h6 : (-1 : Op Q) ∉ S) : IsSG S :=
  ⟨h2, h3, h4, h5, h6⟩

open Classical in
noncomputable def genProj (n : ℕ) (w : Fin n → Fin 4 × PauliWord (Fin n)) : Mat n :=
  ((2:ℂ) ^ n)⁻¹ • ∑ᶠ g ∈ ((Submonoid.closure (Set.range (pidx ∘ w)) : Submonoid (Mat n)) : Set (Mat n)), g

lemma stabProj_sub (n : ℕ) : stabProj n ⊆ Set.range (genProj n) := by
  rintro _ ⟨ψ, ⟨h1, S, h2, h3, h4, h5, h6, h7, h8⟩, rfl⟩
  have hS := isSG_of_stab h2 h3 h4 h5 h6
  obtain ⟨w, hw1, hw2⟩ := exists_gen hS h7 n (by simp)
  have hcn : S.ncard = 2 ^ n := by rw [h7, Fintype.card_fin]
  rw [← hcn] at hw2
  have he := Set.eq_of_subset_of_ncard_le hw1 hw2 hS.finite
  have h9 := proj_eq_sum ψ h1 S hS h7 h8
  rw [Fintype.card_fin] at h9
  refine ⟨w, ?_⟩
  rw [h9, genProj, he, finsum_mem_eq_finite_toFinset_sum _ hS.finite]

lemma stabProj_finite (n : ℕ) : (stabProj n).Finite := (Set.finite_range _).subset (stabProj_sub n)

lemma stabProj_card (n : ℕ) (hn : 1 ≤ n) : (stabProj n).ncard ≤ 2 ^ (4 * n ^ 2) := by
  classical
  refine (Set.ncard_le_ncard (stabProj_sub n) (Set.finite_range _)).trans ?_
  rw [← Set.image_univ]
  refine (Set.ncard_image_le Set.finite_univ).trans ?_
  rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
  have h4 : 4 = 2^2 := by norm_num
  calc (4 * 4^n)^n = 2^((2+2*n)*n) := by
        rw [pow_mul]; congr 1; rw [pow_add, pow_mul]; norm_num
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

end PA
end

section
/- Proof of TriangleMagic.lemma_5, reproduced from the accepted public Prove2Me submission
db0e02b6-1466-4e50-ad26-742deb69859e by user wurtle (Apache 2.0). -/

set_option autoImplicit false

open scoped Kronecker ComplexOrder

open QThermalClassical.Supplement

open TriangleMagic

namespace L5

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma trace_mul_self_re (B : Matrix ι ι ℂ) (hB : B.IsHermitian) :
    (B * B).trace.re = ∑ i, ∑ j, ‖B i j‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have h : B j i = star (B i j) := (hB.apply j i).symm
  rw [h, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma cs_bound (B : Matrix ι ι ℂ) (v : ι → ℂ) :
    (star v ⬝ᵥ (B *ᵥ v)).re ≤
      Real.sqrt (∑ i, ∑ j, ‖B i j‖ ^ 2) * ∑ i, ‖v i‖ ^ 2 := by
  have h1 : (star v ⬝ᵥ (B *ᵥ v)).re ≤ ∑ i, ∑ j, ‖B i j‖ * (‖v i‖ * ‖v j‖) := by
    calc (star v ⬝ᵥ (B *ᵥ v)).re ≤ ‖star v ⬝ᵥ (B *ᵥ v)‖ := Complex.re_le_norm _
      _ = ‖∑ i, ∑ j, star (v i) * (B i j * v j)‖ := by
          simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply]
      _ ≤ ∑ i, ‖∑ j, star (v i) * (B i j * v j)‖ := norm_sum_le _ _
      _ ≤ ∑ i, ∑ j, ‖star (v i) * (B i j * v j)‖ := by
          apply Finset.sum_le_sum; intro i _; exact norm_sum_le _ _
      _ = ∑ i, ∑ j, ‖B i j‖ * (‖v i‖ * ‖v j‖) := by
          apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
          rw [norm_mul, norm_mul, norm_star]; ring
  have h2 : ∑ i, ∑ j, ‖B i j‖ * (‖v i‖ * ‖v j‖) ≤
      Real.sqrt (∑ i, ∑ j, ‖B i j‖ ^ 2) * ∑ i, ‖v i‖ ^ 2 := by
    rw [← Fintype.sum_prod_type' (fun i j => ‖B i j‖ * (‖v i‖ * ‖v j‖)),
      ← Fintype.sum_prod_type' (fun i j => ‖B i j‖ ^ 2)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
      (fun p => ‖B p.1 p.2‖) (fun p => ‖v p.1‖ * ‖v p.2‖)
    have hg : ∑ p : ι × ι, (‖v p.1‖ * ‖v p.2‖) ^ 2 = (∑ i, ‖v i‖ ^ 2) ^ 2 := by
      rw [Fintype.sum_prod_type' (fun i j => (‖v i‖ * ‖v j‖) ^ 2), sq (∑ i, ‖v i‖ ^ 2),
        Finset.sum_mul_sum]
      apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
    rw [hg] at hcs
    have hnn : 0 ≤ ∑ i, ‖v i‖ ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hA : 0 ≤ ∑ p : ι × ι, ‖B p.1 p.2‖ ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    calc ∑ p : ι × ι, ‖B p.1 p.2‖ * (‖v p.1‖ * ‖v p.2‖)
        ≤ |∑ p : ι × ι, ‖B p.1 p.2‖ * (‖v p.1‖ * ‖v p.2‖)| := le_abs_self _
      _ ≤ Real.sqrt ((∑ p : ι × ι, ‖B p.1 p.2‖ ^ 2) * (∑ i, ‖v i‖ ^ 2) ^ 2) :=
          Real.abs_le_sqrt hcs
      _ = Real.sqrt (∑ p : ι × ι, ‖B p.1 p.2‖ ^ 2) * ∑ i, ‖v i‖ ^ 2 := by
          rw [Real.sqrt_mul hA, Real.sqrt_sq hnn]
  linarith

lemma psd_of (ρ : Matrix ι ι ℂ) (hρ : ρ.IsHermitian)
    (h : ∀ v : ι → ℂ, 0 ≤ (star v ⬝ᵥ (ρ *ᵥ v)).re) : ρ.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hρ (fun v => ?_)
  have him := hρ.im_star_dotProduct_mulVec_self v
  rw [Complex.nonneg_iff]
  exact ⟨h v, by simpa using him.symm⟩

lemma star_dot_self (v : ι → ℂ) : star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; ring


lemma alg1 (d τ r s : ℝ) (hd : 0 < d) (hr : 0 < r) (hs1 : s ≤ 1 / d) :
    s / r * (τ / d + r) ≤ (1 + s / r * τ) / d := by
  have e : s / r * (τ / d + r) = s / r * τ / d + s := by
    field_simp
  have e2 : (1 + s / r * τ) / d = 1 / d + s / r * τ / d := by ring
  rw [e, e2]; linarith

lemma alg2 (d τ r s : ℝ) (hd : 0 < d) :
    (1 + s / r * τ) / d * d - s / r * τ = 1 := by
  field_simp; ring

lemma alg3 (d τ r s : ℝ) (hd : 0 < d) (hr : 0 < r) :
    ((1 + s / r * τ) / d) ^ 2 * d - 2 * ((1 + s / r * τ) / d) *
      (s / r) * τ + (s / r) ^ 2 * (r ^ 2 + τ ^ 2 / d) = 1 / d + s ^ 2 := by
  field_simp
  ring

lemma alg4 (d τ r s : ℝ) (hd : 0 < d) (hr : 0 < r) :
    (1 + s / r * τ) / d * τ - s / r * (r ^ 2 + τ ^ 2 / d) = τ / d - s * r := by
  field_simp
  ring

lemma alg5 (d : ℝ) (hd1 : 2 ≤ d) : 1 / d + 1 / (d * (2 * d - 1)) = 1 / (d - 1 / 2) := by
  have h1 : 2 * d - 1 ≠ 0 := by linarith
  have h2 : d ≠ 0 := by linarith
  have h3 : d - 1 / 2 ≠ 0 := by linarith
  have h4 : d * (2 * d - 1) ≠ 0 := mul_ne_zero h2 h1
  rw [div_add_div _ _ h2 h4, div_eq_div_iff (mul_ne_zero h2 h4) h3]
  ring

lemma real_key (d τ q : ℝ) (hd1 : 2 ≤ d) (hτ : 0 ≤ τ) (hq : 0 ≤ q)
    (H : ∀ s : ℝ, 0 < s → s ≤ 1 / d → s ^ 2 < 1 / (d * (2 * d - 1)) →
      s * Real.sqrt q ≤ τ / d) :
    q ≤ (2 * d - 1) * τ ^ 2 / d := by
  have hdpos : 0 < d := by linarith
  have h2d1 : 0 < 2 * d - 1 := by linarith
  have h2d : 0 < d * (2 * d - 1) := mul_pos hdpos h2d1
  by_contra hlt
  push_neg at hlt
  have hq_pos : 0 < q :=
    lt_of_le_of_lt (div_nonneg (mul_nonneg h2d1.le (sq_nonneg _)) hdpos.le) hlt
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  set smax : ℝ := 1 / Real.sqrt (d * (2 * d - 1)) with hsmax_def
  set s0 : ℝ := τ / (d * Real.sqrt q) with hs0_def
  have hsmax_pos : 0 < smax := by positivity
  have hs0_nn : 0 ≤ s0 := by positivity
  have hsmax_sq : smax ^ 2 = 1 / (d * (2 * d - 1)) := by
    rw [hsmax_def, div_pow, Real.sq_sqrt h2d.le, one_pow]
  have hs0_sq : s0 ^ 2 = τ ^ 2 / (d ^ 2 * q) := by
    rw [hs0_def, div_pow, mul_pow, Real.sq_sqrt hq_pos.le]
  have hs0_lt : s0 < smax := by
    have : s0 ^ 2 < smax ^ 2 := by
      rw [hs0_sq, hsmax_sq, div_lt_div_iff₀ (by positivity) h2d]
      have h' : (2 * d - 1) * τ ^ 2 < q * d := by
        rw [div_lt_iff₀ hdpos] at hlt; linarith
      have e : τ ^ 2 * (d * (2 * d - 1)) = d * ((2 * d - 1) * τ ^ 2) := by ring
      have e2 : 1 * (d ^ 2 * q) = d * (q * d) := by ring
      rw [e, e2]
      exact mul_lt_mul_of_pos_left h' hdpos
    exact (pow_lt_pow_iff_left₀ hs0_nn hsmax_pos.le (by norm_num)).mp this
  have hsmax_le : smax ≤ 1 / d := by
    rw [hsmax_def]
    apply one_div_le_one_div_of_le hdpos
    have := mul_nonneg hdpos.le (by linarith : (0:ℝ) ≤ d - 1)
    calc d = Real.sqrt (d ^ 2) := (Real.sqrt_sq hdpos.le).symm
      _ ≤ Real.sqrt (d * (2 * d - 1)) := Real.sqrt_le_sqrt (by nlinarith)
  set s : ℝ := (s0 + smax) / 2 with hs_def
  have hs_gt : s0 < s := by rw [hs_def]; linarith
  have hs_lt : s < smax := by rw [hs_def]; linarith
  have hs_pos : 0 < s := by linarith
  have hs2 : s ^ 2 < 1 / (d * (2 * d - 1)) := by
    rw [← hsmax_sq]
    exact pow_lt_pow_left₀ hs_lt hs_pos.le (by norm_num)
  have h := H s hs_pos (by linarith) hs2
  have : s ≤ s0 := by
    rw [hs0_def, le_div_iff₀ (by positivity)]
    have e : s * (d * Real.sqrt q) = (s * Real.sqrt q) * d := by ring
    rw [e]
    have := (le_div_iff₀ hdpos).mp h
    linarith
  linarith

lemma real_final (d τ q P : ℝ) (hd1 : 2 ≤ d) (hτ : 0 ≤ τ) (hPq : P = q + τ ^ 2 / d)
    (hkey : q ≤ (2 * d - 1) * τ ^ 2 / d) (hP : 0 < P) :
    1 / Real.sqrt 2 ≤ τ / Real.sqrt P := by
  have hdpos : 0 < d := by linarith
  have hP_le : P ≤ 2 * τ ^ 2 := by
    rw [hPq]
    have : (2 * d - 1) * τ ^ 2 / d + τ ^ 2 / d = 2 * τ ^ 2 := by field_simp; ring
    linarith
  have hτ_pos : 0 < τ := by
    rcases lt_or_eq_of_le hτ with h | h
    · exact h
    · exfalso; rw [← h] at hP_le; linarith
  rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hP), one_mul]
  calc Real.sqrt P ≤ Real.sqrt (2 * τ ^ 2) := Real.sqrt_le_sqrt hP_le
    _ = τ * Real.sqrt 2 := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hτ_pos.le, mul_comm]

end L5

open L5 Matrix

theorem TriangleMagic.lemma_5 (n : ℕ) (hn : 1 ≤ n) (hr : minMagicPurity n = 1 / ((2 : ℝ) ^ n - 1 / 2))
    (W : Mat n) (hW : IsMagicWitness W) (hW0 : W ≠ 0) :
    1 / Real.sqrt 2 ≤ W.trace.re / Real.sqrt (purity W) := by
  classical
  obtain ⟨hWH, hWS⟩ := hW
  obtain ⟨d, hd_def⟩ : ∃ d : ℝ, d = (2 : ℝ) ^ n := ⟨_, rfl⟩
  rw [← hd_def] at hr
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = d := by
    rw [hd_def]; simp
  have hd1 : 2 ≤ d := by
    rw [hd_def]
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hdpos : 0 < d := by linarith
  obtain ⟨τ, hτ_def⟩ : ∃ τ : ℝ, τ = W.trace.re := ⟨_, rfl⟩
  obtain ⟨P, hP_def⟩ : ∃ P : ℝ, P = purity W := ⟨_, rfl⟩
  rw [← hτ_def, ← hP_def]
  have hWW : (W * W).trace.re = P := by rw [hP_def, purity, ovl]
  -- the trace of `W` is real
  have htrW : W.trace = (τ : ℂ) := by
    apply Complex.ext
    · simp [hτ_def]
    · simp only [Complex.ofReal_im, Matrix.trace, Matrix.diag, Complex.im_sum]
      apply Finset.sum_eq_zero
      intro i _
      have := hWH.apply i i
      have h2 : (starRingEnd ℂ) (W i i) = W i i := this
      exact Complex.conj_eq_iff_im.mp h2
  have hP_sum : P = ∑ i, ∑ j, ‖W i j‖ ^ 2 := by
    rw [← hWW, trace_mul_self_re W hWH]
  have hP_pos : 0 < P := by
    rw [hP_sum]
    by_contra hle
    push_neg at hle
    apply hW0
    ext i j
    have hnn : ∀ i j, 0 ≤ ‖W i j‖ ^ 2 := fun i j => sq_nonneg _
    have hzero : ∑ i, ∑ j, ‖W i j‖ ^ 2 = 0 :=
      le_antisymm hle (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hnn i j)))
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      Finset.sum_nonneg (fun j _ => hnn i j))).mp hzero i (Finset.mem_univ _)
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn i j)).mp this j (Finset.mem_univ _)
    simpa using this
  -- the traceless part `W₀`
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = τ / d := ⟨_, rfl⟩
  obtain ⟨W₀, hW₀_def⟩ : ∃ W₀ : Mat n, W₀ = W - (c : ℂ) • (1 : Mat n) := ⟨_, rfl⟩
  have hW₀H : W₀.IsHermitian := by
    rw [hW₀_def]
    apply hWH.sub
    simp [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  obtain ⟨q, hq_def⟩ : ∃ q : ℝ, q = P - τ ^ 2 / d := ⟨_, rfl⟩
  have hq_eq : ∑ i, ∑ j, ‖W₀ i j‖ ^ 2 = q := by
    rw [← trace_mul_self_re W₀ hW₀H]
    have hexp : W₀ * W₀ = W * W - ((2 * c : ℝ) : ℂ) • W + ((c ^ 2 : ℝ) : ℂ) • (1 : Mat n) := by
      rw [hW₀_def]
      simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, smul_smul]
      push_cast
      module
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_one, htrW]
    simp only [Complex.add_re, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul,
      Complex.natCast_re, Complex.ofReal_re]
    rw [hcard, hWW, hq_def, hc_def]
    field_simp
    ring
  have hq_nn : 0 ≤ q := by
    rw [← hq_eq]
    exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
  have hPq : P = q + τ ^ 2 / d := by rw [hq_def]; ring
  -- key quadratic-form bound
  have hbound : ∀ v : (Fin n → Bool) → ℂ,
      (star v ⬝ᵥ (W *ᵥ v)).re ≤ (c + Real.sqrt q) * ∑ i, ‖v i‖ ^ 2 := by
    intro v
    have h1 : W = W₀ + (c : ℂ) • (1 : Mat n) := by rw [hW₀_def]; abel
    have h2 : (star v ⬝ᵥ (W *ᵥ v)).re = (star v ⬝ᵥ (W₀ *ᵥ v)).re + c * ∑ i, ‖v i‖ ^ 2 := by
      conv_lhs => rw [h1]
      rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_smul, star_dot_self, smul_eq_mul, Complex.re_ofReal_mul,
        Complex.ofReal_re]
    have h3 := cs_bound W₀ v
    rw [hq_eq] at h3
    rw [h2, add_mul]
    linarith
  -- test states `a • 1 - b • W`
  have hHerm : ∀ a b : ℝ, (((a : ℂ) • (1 : Mat n)) - (b : ℂ) • W).IsHermitian := by
    intro a b
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hWH.eq, Complex.star_def, Complex.conj_ofReal]
  have hdens : ∀ a b : ℝ, 0 ≤ b → b * (c + Real.sqrt q) ≤ a →
      a * d - b * τ = 1 → IsDensity (((a : ℂ) • (1 : Mat n)) - (b : ℂ) • W) := by
    intro a b hb hab htr
    constructor
    · apply psd_of _ (hHerm a b)
      intro v
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        dotProduct_sub, dotProduct_smul, dotProduct_smul, star_dot_self, Complex.sub_re,
        smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_re]
      have h1 := hbound v
      have hS : 0 ≤ ∑ i, ‖v i‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      have h2 := mul_le_mul_of_nonneg_left h1 hb
      have h3 := mul_le_mul_of_nonneg_right hab hS
      have e : b * ((c + Real.sqrt q) * ∑ i, ‖v i‖ ^ 2) =
          b * (c + Real.sqrt q) * ∑ i, ‖v i‖ ^ 2 := by ring
      linarith
    · rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, htrW]
      apply Complex.ext
      · simp only [Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul, Complex.natCast_re,
          Complex.ofReal_re, Complex.one_re]
        rw [hcard]; linarith
      · simp only [Complex.sub_im, smul_eq_mul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, Complex.one_im]
        ring
  have hpur : ∀ a b : ℝ, purity (((a : ℂ) • (1 : Mat n)) - (b : ℂ) • W) =
      a ^ 2 * d - 2 * a * b * τ + b ^ 2 * P := by
    intro a b
    have hexp : (((a : ℂ) • (1 : Mat n)) - (b : ℂ) • W) * (((a : ℂ) • (1 : Mat n)) - (b : ℂ) • W) =
        ((a ^ 2 : ℝ) : ℂ) • (1 : Mat n) - ((2 * a * b : ℝ) : ℂ) • W + ((b ^ 2 : ℝ) : ℂ) • (W * W) := by
      simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, smul_smul]
      push_cast
      module
    rw [purity, ovl, hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, htrW]
    simp only [Complex.add_re, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul,
      Complex.natCast_re, Complex.ofReal_re]
    rw [hcard, hWW]
  have hovl : ∀ a b : ℝ, ovl W (((a : ℂ) • (1 : Mat n)) - (b : ℂ) • W) = a * τ - b * P := by
    intro a b
    rw [ovl, mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_smul, htrW]
    simp only [Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul, Complex.ofReal_re]
    rw [hWW]
  -- states of small purity are stabilizer mixtures
  have hbdd : BddBelow {p : ℝ | ∃ ρ : Mat n, IsDensity ρ ∧ ρ ∉ (STAB : Set (Mat n)) ∧
      p = purity ρ} := by
    refine ⟨0, ?_⟩
    rintro p ⟨ρ, hρ, -, rfl⟩
    rw [purity, ovl, trace_mul_self_re ρ hρ.1.1]
    exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
  have hmem : ∀ ρ : Mat n, IsDensity ρ → purity ρ < 1 / (d - 1 / 2) → 0 ≤ ovl W ρ := by
    intro ρ hρ hp
    apply hWS
    by_contra hns
    have hle : minMagicPurity n ≤ purity ρ := csInf_le hbdd ⟨ρ, hρ, hns, rfl⟩
    rw [hr] at hle
    linarith
  have hdlt : 1 / d < 1 / (d - 1 / 2) := one_div_lt_one_div_of_lt (by linarith) (by linarith)
  -- Step A: `Tr W ≥ 0`
  have hτ_nn : 0 ≤ τ := by
    have hρ := hdens (1 / d) 0 le_rfl (by rw [zero_mul]; positivity) (by field_simp; ring)
    have hp : purity (((1 / d : ℝ) : ℂ) • (1 : Mat n) - ((0 : ℝ) : ℂ) • W) < 1 / (d - 1 / 2) := by
      rw [hpur]
      have : (1 / d) ^ 2 * d - 2 * (1 / d) * 0 * τ + 0 ^ 2 * P = 1 / d := by field_simp; ring
      rw [this]; exact hdlt
    have h := hmem _ hρ hp
    rw [hovl] at h
    have e : 1 / d * τ - 0 * P = τ / d := by ring
    rw [e] at h
    exact (div_nonneg_iff.mp h).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr hdpos))
  -- Step B: test states along the traceless direction
  have H : ∀ s : ℝ, 0 < s → s ≤ 1 / d → s ^ 2 < 1 / (d * (2 * d - 1)) →
      s * Real.sqrt q ≤ τ / d := by
    intro s hs hs1 hs2
    rcases eq_or_lt_of_le hq_nn with hq0 | hq_pos
    · rw [← hq0, Real.sqrt_zero, mul_zero]; positivity
    obtain ⟨r, hr_def⟩ : ∃ r : ℝ, r = Real.sqrt q := ⟨_, rfl⟩
    have hr_pos : 0 < r := by rw [hr_def]; exact Real.sqrt_pos.mpr hq_pos
    have hPr : P = r ^ 2 + τ ^ 2 / d := by rw [hPq, hr_def, Real.sq_sqrt hq_pos.le]
    rw [← hr_def]
    have hρ := hdens ((1 + s / r * τ) / d) (s / r) (by positivity)
      (by rw [hc_def, ← hr_def]; exact alg1 d τ r s hdpos hr_pos hs1) (alg2 d τ r s hdpos)
    have hp := hpur ((1 + s / r * τ) / d) (s / r)
    rw [hPr, alg3 d τ r s hdpos hr_pos] at hp
    have hp' : purity ((((1 + s / r * τ) / d : ℝ) : ℂ) • (1 : Mat n) -
        ((s / r : ℝ) : ℂ) • W) < 1 / (d - 1 / 2) := by
      rw [hp, ← alg5 d hd1]; linarith
    have h := hmem _ hρ hp'
    rw [hovl, hPr, alg4 d τ r s hdpos hr_pos] at h
    linarith
  exact real_final d τ q P hd1 hτ_nn hPq (real_key d τ q hd1 hτ_nn hq_nn H) hP_pos
end

section
/- Proof of TriangleMagic.theorem_5, reproduced from the accepted public Prove2Me submission
d53b5899-3cf6-401b-a3be-ca60e6958447 by user wurtle (Apache 2.0). -/

set_option autoImplicit false

open scoped Kronecker ComplexOrder

open QThermalClassical.Supplement

namespace T5aux

open QThermalClassical TriangleMagic Matrix

section tensor

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Product vector `⊗_q v_q`. -/
def tensorVec (v : Q → Bool → ℂ) : (Q → Bool) → ℂ := fun x => ∏ q, v q (x q)

lemma tensorOp_mul (M N : Q → Matrix Bool Bool ℂ) :
    tensorOp M * tensorOp N = tensorOp (fun q => M q * N q) := by
  ext a b
  simp only [tensorOp, Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.prod_mul_distrib]

lemma tensorOp_mulVec (M : Q → Matrix Bool Bool ℂ) (v : Q → Bool → ℂ) :
    tensorOp M *ᵥ tensorVec v = tensorVec (fun q => M q *ᵥ v q) := by
  ext a
  simp only [tensorOp, tensorVec, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.prod_mul_distrib]

lemma tensorOp_one : tensorOp (fun _ : Q => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext a b
  simp only [tensorOp, Matrix.of_apply, Matrix.one_apply]
  by_cases h : a = b
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨q, hq⟩ : ∃ q, a q ≠ b q := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])

lemma tensorOp_trace (M : Q → Matrix Bool Bool ℂ) :
    (tensorOp M).trace = ∏ q, (M q).trace := by
  simp only [Matrix.trace, Matrix.diag, tensorOp, Matrix.of_apply]
  rw [Fintype.prod_sum]

lemma tensorOp_smul (c : Q → ℂ) (M : Q → Matrix Bool Bool ℂ) :
    tensorOp (fun q => c q • M q) = (∏ q, c q) • tensorOp M := by
  ext a b
  simp only [tensorOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

lemma proj_tensorVec (v : Q → Bool → ℂ) :
    proj (tensorVec v) = tensorOp (fun q => proj (v q)) := by
  ext a b
  simp only [proj, tensorVec, tensorOp, Matrix.vecMulVec_apply, Matrix.of_apply, Pi.star_apply,
    star_prod, Finset.prod_mul_distrib]

lemma sum_tensorOp (f : Q → Bool → Matrix Bool Bool ℂ) :
    ∑ o : Q → Bool, tensorOp (fun q => f q (o q)) = tensorOp (fun q => ∑ b, f q b) := by
  ext a c
  simp only [tensorOp, Matrix.sum_apply, Matrix.of_apply]
  rw [Fintype.prod_sum]

lemma norm_tensorVec (v : Q → Bool → ℂ) :
    ∑ x, ‖tensorVec v x‖ ^ 2 = ∏ q, ∑ b, ‖v q b‖ ^ 2 := by
  simp only [tensorVec, norm_prod, ← Finset.prod_pow]
  rw [Fintype.prod_sum]

end tensor

section qubit

/-- `1/√2` as a complex number. -/
noncomputable def sq2 : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

lemma sq2_mul : sq2 * sq2 = 1 / 2 := by
  unfold sq2
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast; ring

lemma sq2_sq : sq2 ^ 2 = 1 / 2 := by rw [sq, sq2_mul]

lemma sq2_norm : ‖sq2‖ ^ 2 = 1 / 2 := by
  unfold sq2
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

lemma star_sq2 : star sq2 = sq2 := by unfold sq2; rw [Complex.star_def, Complex.conj_ofReal]

/-- The measured Pauli at a site: `Z` for the identity letter. -/
def bb (b : Fin 4) : Fin 4 := if b = 0 then 3 else b

/-- Eigenvectors of the single-qubit Paulis (`o = false`: eigenvalue `+1`). -/
noncomputable def ev1 (b : Fin 4) (o : Bool) : Bool → ℂ := fun x =>
  if b = 1 then (if x then (if o then -sq2 else sq2) else sq2)
  else if b = 2 then (if x then (if o then -(Complex.I * sq2) else Complex.I * sq2) else sq2)
  else (if x = o then 1 else 0)

/-- The eigenvalue sign. -/
def sg (o : Bool) : ℂ := if o then -1 else 1

lemma eig1 (b : Fin 4) (o : Bool) : pauli1 (bb b) *ᵥ ev1 b o = sg o • ev1 b o := by
  ext x
  fin_cases b <;> cases o <;> cases x <;>
    simp [bb, pauli1, ev1, sg, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ,
      Matrix.mulVec, dotProduct, Fintype.sum_bool] <;> ring_nf <;> simp [Complex.I_sq]

lemma unit1 (b : Fin 4) (o : Bool) : ∑ x, ‖ev1 b o x‖ ^ 2 = 1 := by
  fin_cases b <;> cases o <;> simp [ev1, Fintype.sum_bool, sq2_norm] <;> norm_num

lemma compl1 (b : Fin 4) : ∑ o, proj (ev1 b o) = 1 := by
  ext x y
  fin_cases b <;> cases x <;> cases y <;>
    simp [proj, ev1, Fintype.sum_bool, Matrix.vecMulVec_apply, star_sq2, sq2_mul] <;>
    ring_nf <;> simp [sq2_mul, sq2_sq, Complex.I_sq] <;> ring_nf

lemma spec1 (b : Fin 4) : ∑ o, sg o • proj (ev1 b o) = pauli1 (bb b) := by
  ext x y
  fin_cases b <;> cases x <;> cases y <;>
    simp [proj, ev1, sg, bb, pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ,
      Fintype.sum_bool, Matrix.vecMulVec_apply, star_sq2, sq2_mul] <;>
    ring_nf <;> simp [sq2_mul, sq2_sq, Complex.I_sq] <;> ring_nf

lemma sq1 (a : Fin 4) : pauli1 a * pauli1 a = 1 := by
  ext x y
  fin_cases a <;> cases x <;> cases y <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.mul_apply,
      Fintype.sum_bool]

lemma tr1 (a : Fin 4) : (pauli1 a).trace = if a = 0 then 2 else 0 := by
  fin_cases a <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.trace,
      Fintype.sum_bool] <;> norm_num

lemma trmul1 (a a' : Fin 4) : (pauli1 a * pauli1 a').trace = if a = a' then 2 else 0 := by
  fin_cases a <;> fin_cases a' <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.trace,
      Matrix.mul_apply, Fintype.sum_bool] <;> norm_num

lemma complP (i j k l : Bool) :
    ∑ a : Fin 4, pauli1 a i j * pauli1 a k l = if i = l ∧ j = k then 2 else 0 := by
  rw [Fin.sum_univ_four]
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ] <;> norm_num

lemma herm1 (a : Fin 4) : (pauli1 a)ᴴ = pauli1 a := by
  ext x y
  fin_cases a <;> cases x <;> cases y <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ,
      Matrix.conjTranspose_apply]

lemma sg_sq (o : Bool) : sg o * sg o = 1 := by cases o <;> simp [sg]

lemma bb_ne (b : Fin 4) : bb b ≠ 0 := by fin_cases b <;> simp [bb]

lemma bb_of_ne (b : Fin 4) (hb : b ≠ 0) : bb b = b := by simp [bb, hb]

end qubit

section pauliops

variable {Q : Type} [Fintype Q] [DecidableEq Q]

lemma pauliOp_apply (P : Q → Fin 4) (x y : Q → Bool) :
    pauliOp P x y = ∏ q, pauli1 (P q) (x q) (y q) := rfl

lemma pauliOp_zero : pauliOp (0 : Q → Fin 4) = 1 := by
  unfold pauliOp
  have : (fun q : Q => pauli1 ((0 : Q → Fin 4) q)) = fun _ => (1 : Matrix Bool Bool ℂ) := by
    funext q; simp [pauli1]
  rw [this, tensorOp_one]

lemma pauli_herm (P : Q → Fin 4) : (pauliOp P)ᴴ = pauliOp P := by
  ext a b
  simp only [Matrix.conjTranspose_apply, pauliOp_apply, star_prod]
  refine Finset.prod_congr rfl fun q _ => ?_
  have := congrFun (congrFun (herm1 (P q)) (a q)) (b q)
  rw [Matrix.conjTranspose_apply] at this
  exact this


lemma pauliOp_mul_self (w : Q → Fin 4) : pauliOp w * pauliOp w = 1 := by
  unfold pauliOp
  rw [tensorOp_mul]
  have : (fun q => pauli1 (w q) * pauli1 (w q)) = fun _ => (1 : Matrix Bool Bool ℂ) := by
    funext q; exact sq1 _
  rw [this, tensorOp_one]

/-- The four unit phases. -/
def U4 : Set ℂ := {1, -1, Complex.I, -Complex.I}

lemma U4_mul {u v : ℂ} (hu : u ∈ U4) (hv : v ∈ U4) : u * v ∈ U4 := by
  simp only [U4, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv ⊢
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
    simp [Complex.I_mul_I]

lemma U4_one : (1 : ℂ) ∈ U4 := by simp [U4]

lemma U4_Ipow (j : ℕ) : Complex.I ^ j ∈ U4 := by
  induction j with
  | zero => simp [U4]
  | succ k ih => rw [pow_succ]; exact U4_mul ih (by simp [U4])

lemma pauli1_entry (a : Fin 4) (u v : Bool) : pauli1 a u v = 0 ∨ pauli1 a u v ∈ U4 := by
  fin_cases a <;> cases u <;> cases v <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, U4]

/-- `σ_a(u, v) ≠ 0` forces `v` from `u`. -/
lemma pauli1_unique (a : Fin 4) (u v v' : Bool) (h : pauli1 a u v ≠ 0) (h' : pauli1 a u v' ≠ 0) :
    v = v' := by
  fin_cases a <;> cases u <;> cases v <;> cases v' <;>
    simp_all [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ]

lemma pauliOp_entry (w : Q → Fin 4) (y x : Q → Bool) (h : pauliOp w y x ≠ 0) :
    pauliOp w y x ∈ U4 := by
  rw [pauliOp_apply] at h ⊢
  have hall : ∀ q ∈ (Finset.univ : Finset Q), pauli1 (w q) (y q) (x q) ∈ U4 := by
    intro q _
    rcases pauli1_entry (w q) (y q) (x q) with h0 | h1
    · exact absurd (Finset.prod_eq_zero (Finset.mem_univ q) h0) h
    · exact h1
  clear h
  have gen : ∀ t : Finset Q, (∀ q ∈ t, pauli1 (w q) (y q) (x q) ∈ U4) →
      ∏ q ∈ t, pauli1 (w q) (y q) (x q) ∈ U4 := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp [U4]
    | insert q t hq ih =>
      intro hh
      rw [Finset.prod_insert hq]
      exact U4_mul (hh q (Finset.mem_insert_self _ _))
        (ih fun q' hq' => hh q' (Finset.mem_insert_of_mem hq'))
  exact gen _ hall

lemma pauliOp_unique (w : Q → Fin 4) (y x z : Q → Bool) (h : pauliOp w y x ≠ 0)
    (h' : pauliOp w y z ≠ 0) : z = x := by
  rw [pauliOp_apply] at h h'
  funext q
  have h1 : pauli1 (w q) (y q) (x q) ≠ 0 := fun h0 => h (Finset.prod_eq_zero (Finset.mem_univ q) h0)
  have h2 : pauli1 (w q) (y q) (z q) ≠ 0 := fun h0 => h' (Finset.prod_eq_zero (Finset.mem_univ q) h0)
  exact pauli1_unique _ _ _ _ h2 h1

lemma pauliOp_trace (w : Q → Fin 4) (hw : w ≠ 0) : (pauliOp w).trace = 0 := by
  obtain ⟨q, hq⟩ : ∃ q, w q ≠ 0 := by
    by_contra h; push Not at h; exact hw (funext h)
  unfold pauliOp
  rw [tensorOp_trace]
  exact Finset.prod_eq_zero (Finset.mem_univ q) (by rw [tr1, if_neg hq])

end pauliops

section group

variable {Q : Type} [Fintype Q] [DecidableEq Q]

lemma pg_mul_star {g : Op Q} (hg : g ∈ pauliGroup Q) : star g * g = 1 := by
  obtain ⟨j, w, rfl⟩ := hg
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, pauli_herm, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, pauliOp_mul_self]
  have : star (Complex.I ^ (j : ℕ)) * Complex.I ^ (j : ℕ) = 1 := by
    rw [star_pow, Complex.star_def, Complex.conj_I, ← mul_pow]; simp
  rw [this, one_smul]

lemma pg_sq {g : Op Q} (hg : g ∈ pauliGroup Q) : ∃ c : ℂ, c * c = 1 ∧ g * g = c • 1 := by
  obtain ⟨j, w, rfl⟩ := hg
  refine ⟨Complex.I ^ (j : ℕ) * Complex.I ^ (j : ℕ), ?_, ?_⟩
  · rw [← mul_pow, Complex.I_mul_I, ← mul_pow]
    rw [show ((-1 : ℂ) * -1) = 1 by ring, one_pow]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliOp_mul_self]

lemma pg_star_mem {S : Set (Op Q)} (hS : S ⊆ pauliGroup Q)
    (hmul : ∀ g ∈ S, ∀ h ∈ S, g * h ∈ S) {g : Op Q} (hg : g ∈ S) : star g ∈ S := by
  obtain ⟨c, hc, hgg⟩ := pg_sq (hS hg)
  have h1 := pg_mul_star (hS hg)
  -- star g = g * g * g
  have : star g = g * (g * g) := by
    have e : star g = star g * (g * g * (g * g)) := by
      rw [hgg, Matrix.smul_mul, Matrix.one_mul, smul_smul, hc, one_smul, Matrix.mul_one]
    calc star g = star g * (g * g * (g * g)) := e
      _ = (star g * g) * (g * (g * g)) := by simp only [Matrix.mul_assoc]
      _ = g * (g * g) := by rw [h1, Matrix.one_mul]
  rw [this]
  exact hmul _ hg _ (hmul _ hg _ hg)

lemma pauliGroup_finite : (pauliGroup Q).Finite := by
  have : pauliGroup Q = Set.range (fun p : Fin 4 × (Q → Fin 4) => Complex.I ^ (p.1 : ℕ) • pauliOp p.2) := by
    ext M; simp only [pauliGroup, Set.mem_setOf_eq, Set.mem_range, Prod.exists]
    constructor
    · rintro ⟨j, w, rfl⟩; exact ⟨j, w, rfl⟩
    · rintro ⟨j, w, rfl⟩; exact ⟨j, w, rfl⟩
  rw [this]; exact Set.finite_range _

lemma pg_entry {g : Op Q} (hg : g ∈ pauliGroup Q) (y x : Q → Bool) (h : g y x ≠ 0) : g y x ∈ U4 := by
  obtain ⟨j, w, rfl⟩ := hg
  simp only [Matrix.smul_apply, smul_eq_mul] at h ⊢
  have hw : pauliOp w y x ≠ 0 := fun h0 => h (by rw [h0, mul_zero])
  exact U4_mul (U4_Ipow _) (pauliOp_entry w y x hw)

lemma pg_unique {g : Op Q} (hg : g ∈ pauliGroup Q) (y x z : Q → Bool) (h : g y x ≠ 0)
    (h' : g y z ≠ 0) : z = x := by
  obtain ⟨j, w, rfl⟩ := hg
  simp only [Matrix.smul_apply, smul_eq_mul] at h h'
  exact pauliOp_unique w y x z (fun h0 => h (by rw [h0, mul_zero])) (fun h0 => h' (by rw [h0, mul_zero]))

/-- The data of a stabilizer group. -/
structure StabData (S : Set (Op Q)) : Prop where
  sub : S ⊆ pauliGroup Q
  one : (1 : Op Q) ∈ S
  mul : ∀ g ∈ S, ∀ h ∈ S, g * h ∈ S
  neg : (-1 : Op Q) ∉ S

lemma trace_ne_one {S : Set (Op Q)} (hS : StabData S) {g : Op Q} (hg : g ∈ S) (hne : g ≠ 1) :
    g.trace = 0 := by
  obtain ⟨j, w, hgw⟩ := hS.sub hg
  by_cases hw : w = 0
  · exfalso
    rw [hw, pauliOp_zero] at hgw
    have hgg := hS.mul g hg g hg
    have e : ∀ c : ℂ, c * c = -1 → (c • (1 : Op Q)) * (c • 1) = -1 := by
      intro c hc
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, hc, neg_one_smul]
    fin_cases j
    · simp at hgw; exact hne hgw
    · apply hS.neg
      have hgw' : g = Complex.I ^ (1 : ℕ) • (1 : Op Q) := hgw
      rw [hgw', e _ (by simp [Complex.I_mul_I])] at hgg; exact hgg
    · apply hS.neg; rw [hgw] at hg; simp [pow_two, Complex.I_mul_I] at hg; simpa using hg
    · apply hS.neg
      have hgw' : g = Complex.I ^ (3 : ℕ) • (1 : Op Q) := hgw
      have h6 : Complex.I ^ (3 : ℕ) * Complex.I ^ (3 : ℕ) = -1 := by
        rw [← pow_add]; norm_num [pow_succ, Complex.I_mul_I]
      rw [hgw', e _ h6] at hgg; exact hgg
  · rw [hgw, Matrix.trace_smul, pauliOp_trace w hw, smul_zero]

end group

section projector

variable {Q : Type} [Fintype Q] [DecidableEq Q]

lemma reindex_left {SF : Finset (Op Q)} (hsub : ∀ g ∈ SF, g ∈ pauliGroup Q)
    (hmul : ∀ g ∈ SF, ∀ h ∈ SF, g * h ∈ SF) {g1 : Op Q} (hg1 : g1 ∈ SF) (F : Op Q → Op Q) :
    ∑ h ∈ SF, F (g1 * h) = ∑ g ∈ SF, F g := by
  have hinj : Set.InjOn (fun h => g1 * h) SF := by
    intro h _ h' _ hh
    have := congrArg (fun M => star g1 * M) hh
    simp only [← Matrix.mul_assoc, pg_mul_star (hsub g1 hg1), Matrix.one_mul] at this
    exact this
  have himg : SF.image (fun h => g1 * h) = SF := by
    apply Finset.eq_of_subset_of_card_le
    · intro g hg
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hg
      exact hmul _ hg1 _ hh
    · rw [Finset.card_image_of_injOn hinj]
  rw [← Finset.sum_image hinj, himg]

lemma reindex_left' {SF : Finset (Op Q)} (hsub : ∀ g ∈ SF, g ∈ pauliGroup Q)
    (hmul : ∀ g ∈ SF, ∀ h ∈ SF, g * h ∈ SF) {g1 : Op Q} (hg1 : g1 ∈ SF) (F : Op Q → ℂ) :
    ∑ h ∈ SF, F (g1 * h) = ∑ g ∈ SF, F g := by
  have hinj : Set.InjOn (fun h => g1 * h) SF := by
    intro h _ h' _ hh
    have := congrArg (fun M => star g1 * M) hh
    simp only [← Matrix.mul_assoc, pg_mul_star (hsub g1 hg1), Matrix.one_mul] at this
    exact this
  have himg : SF.image (fun h => g1 * h) = SF := by
    apply Finset.eq_of_subset_of_card_le
    · intro g hg
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hg
      exact hmul _ hg1 _ hh
    · rw [Finset.card_image_of_injOn hinj]
  rw [← Finset.sum_image hinj, himg]

lemma reindex_star {SF : Finset (Op Q)} (hstar : ∀ g ∈ SF, star g ∈ SF) (F : Op Q → Op Q) :
    ∑ g ∈ SF, F (star g) = ∑ g ∈ SF, F g := by
  have hinj : Set.InjOn (fun h : Op Q => star h) (SF : Set (Op Q)) := by
    intro h _ h' _ hh
    have hh' : star h = star h' := hh
    exact star_injective hh'
  have himg : SF.image (fun h => star h) = SF := by
    apply Finset.eq_of_subset_of_card_le
    · intro g hg
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hg
      exact hstar _ hh
    · rw [Finset.card_image_of_injOn hinj]
  rw [← Finset.sum_image hinj, himg]

/-- The stabilizer projector identity: `|ψ⟩⟨ψ| = 2⁻ⁿ Σ_{g ∈ S} g`. -/
lemma stab_proj {ψ : (Q → Bool) → ℂ} (hψ : IsStabilizerState ψ) :
    ∃ SF : Finset (Op Q), (∀ g ∈ SF, g ∈ pauliGroup Q) ∧ (∀ g ∈ SF, ∀ h ∈ SF, g * h ∈ SF) ∧
      (Fintype.card (Q → Bool) : ℂ) ≠ 0 ∧
      proj ψ = ((Fintype.card (Q → Bool) : ℂ))⁻¹ • ∑ g ∈ SF, g := by
  obtain ⟨hunit, S, hS, h1, hmul, hcomm, hneg, hcard, hfix⟩ := hψ
  have hfin : S.Finite := pauliGroup_finite.subset hS
  set SF := hfin.toFinset with hSF
  have hmemF : ∀ g, g ∈ SF ↔ g ∈ S := fun g => Set.Finite.mem_toFinset hfin
  have hsubF : ∀ g ∈ SF, g ∈ pauliGroup Q := fun g hg => hS ((hmemF g).mp hg)
  have hmulF : ∀ g ∈ SF, ∀ h ∈ SF, g * h ∈ SF := fun g hg h hh =>
    (hmemF _).mpr (hmul g ((hmemF g).mp hg) h ((hmemF h).mp hh))
  have hstarF : ∀ g ∈ SF, star g ∈ SF := fun g hg =>
    (hmemF _).mpr (pg_star_mem hS hmul ((hmemF g).mp hg))
  have h1F : (1 : Op Q) ∈ SF := (hmemF 1).mpr h1
  have hcardF : (SF.card : ℂ) = (Fintype.card (Q → Bool) : ℂ) := by
    have : SF.card = 2 ^ Fintype.card Q := by
      rw [← hcard, Set.ncard_eq_toFinset_card S hfin]
    rw [this, Fintype.card_fun, Fintype.card_bool]
  have hd0 : (Fintype.card (Q → Bool) : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos).ne'
  have hSD : StabData S := ⟨hS, h1, hmul, hneg⟩
  refine ⟨SF, hsubF, hmulF, hd0, ?_⟩
  set c : ℂ := (Fintype.card (Q → Bool) : ℂ) with hc
  set PP := ∑ g ∈ SF, g with hPP
  have hPPPP : PP * PP = c • PP := by
    rw [hPP, Finset.sum_mul]
    have : ∀ g ∈ SF, g * ∑ h ∈ SF, h = ∑ h ∈ SF, h := by
      intro g hg
      rw [Finset.mul_sum]
      exact reindex_left hsubF hmulF hg (fun M => M)
    rw [Finset.sum_congr rfl this, Finset.sum_const, ← hcardF]
    rw [Nat.cast_smul_eq_nsmul]
  have hPPH : PPᴴ = PP := by
    rw [hPP, Matrix.conjTranspose_sum]
    exact reindex_star hstarF (fun M => M)
  have hPPψ : PP *ᵥ ψ = c • ψ := by
    rw [hPP, Matrix.sum_mulVec]
    have : ∀ g ∈ SF, g *ᵥ ψ = ψ := fun g hg => hfix g ((hmemF g).mp hg)
    rw [Finset.sum_congr rfl this, Finset.sum_const, ← hcardF, Nat.cast_smul_eq_nsmul]
  have hPPtr : PP.trace = c := by
    rw [hPP, Matrix.trace_sum, Finset.sum_eq_single (1 : Op Q)]
    · rw [Matrix.trace_one]
    · intro g hg hne; exact trace_ne_one hSD ((hmemF g).mp hg) hne
    · intro h; exact absurd h1F h
  set P' := c⁻¹ • PP with hP'
  have hP'P' : P' * P' = P' := by
    rw [hP', Matrix.smul_mul, Matrix.mul_smul, hPPPP, smul_smul, smul_smul]
    congr 1; field_simp
  have hP'H : P'ᴴ = P' := by
    rw [hP', Matrix.conjTranspose_smul, hPPH]
    congr 1; rw [hc]; simp
  have hP'ψ : P' *ᵥ ψ = ψ := by
    rw [hP', Matrix.smul_mulVec, hPPψ, smul_smul, inv_mul_cancel₀ hd0, one_smul]
  have hP'tr : P'.trace = 1 := by
    rw [hP', Matrix.trace_smul, hPPtr, smul_eq_mul, inv_mul_cancel₀ hd0]
  -- `P' = |ψ⟩⟨ψ|`
  have hnorm : star ψ ⬝ᵥ ψ = 1 := by
    have : star ψ ⬝ᵥ ψ = ((∑ a, ‖ψ a‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply]; push_cast
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.star_def, Complex.conj_mul']
    rw [this, hunit]; simp
  have hA : proj ψ * P' = proj ψ := by
    unfold proj
    rw [Matrix.vecMulVec_mul]
    congr 1
    have := Matrix.star_mulVec P' ψ
    rw [hP'ψ, hP'H] at this
    exact this.symm
  have hB : P' * proj ψ = proj ψ := by
    unfold proj; rw [Matrix.mul_vecMulVec, hP'ψ]
  have hC : proj ψ * proj ψ = proj ψ := by
    unfold proj; rw [Matrix.vecMulVec_mul_vecMulVec, hnorm, one_smul]
  have hprojH : (proj ψ)ᴴ = proj ψ := by
    unfold proj; rw [Matrix.conjTranspose_vecMulVec, star_star]
  have hprojtr : (proj ψ).trace = 1 := by
    unfold proj; rw [Matrix.trace_vecMulVec]
    rw [← hnorm, dotProduct_comm]
  set R := P' - proj ψ with hR
  have hRR : R * R = R := by
    rw [hR, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP'P', hA, hB, hC]; abel
  have hRH : Rᴴ = R := by rw [hR, Matrix.conjTranspose_sub, hP'H, hprojH]
  have hRtr : R.trace = 0 := by rw [hR, Matrix.trace_sub, hP'tr, hprojtr, sub_self]
  have hR0 : R = 0 := by
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [hRH, hRR, hRtr]
  have : P' = proj ψ := sub_eq_zero.mp hR0
  rw [← this]

/-- Two nonzero amplitudes of a stabilizer state differ by a phase in `{±1, ±i}`. -/
lemma amp_rel {ψ : (Q → Bool) → ℂ} (hψ : IsStabilizerState ψ) (x y : Q → Bool) (hx : ψ x ≠ 0)
    (hy : ψ y ≠ 0) : ∃ u ∈ U4, ψ y = u * ψ x := by
  obtain ⟨SF, hsub, hmul, hd0, hproj⟩ := stab_proj hψ
  set c : ℂ := (Fintype.card (Q → Bool) : ℂ) with hc
  have hent : ∀ a b, ψ a * star (ψ b) = c⁻¹ * ∑ g ∈ SF, g a b := by
    intro a b
    have := congrFun (congrFun hproj a) b
    simp only [proj, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul] at this
    exact this
  have hSig : ∑ g ∈ SF, g y x ≠ 0 := by
    intro h0
    have := hent y x
    rw [h0, mul_zero] at this
    exact mul_ne_zero hy (star_ne_zero.mpr hx) this
  obtain ⟨g1, hg1, hg1ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hSig
  have hsum : ∑ g ∈ SF, g y x = g1 y x * ∑ h ∈ SF, h x x := by
    rw [← reindex_left' hsub hmul hg1 (fun M => M y x), Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [Matrix.mul_apply]
    rw [Finset.sum_eq_single x]
    · intro z _ hz
      by_cases hz' : g1 y z = 0
      · rw [hz', zero_mul]
      · exact absurd (pg_unique (hsub g1 hg1) y x z hg1ne hz') hz
    · intro h'; exact absurd (Finset.mem_univ _) h'
  refine ⟨g1 y x, pg_entry (hsub g1 hg1) y x hg1ne, ?_⟩
  have h2 : ψ y * star (ψ x) = g1 y x * ψ x * star (ψ x) := by
    rw [hent y x, hsum, mul_assoc (g1 y x), hent x x]
    ring
  have hsx : star (ψ x) ≠ 0 := star_ne_zero.mpr hx
  exact mul_right_cancel₀ hsx h2

end projector

section block

variable {n : ℕ} [NeZero n]

/-- Configurations whose qubits other than `0` are all `0`. -/
def cnd (x : Fin n → Bool) : Prop := ∀ i : Fin n, i ≠ 0 → x i = false

instance (x : Fin n → Bool) : Decidable (cnd x) := by unfold cnd; infer_instance

/-- `|u⟩ ⊗ |0^{n-1}⟩` as a configuration. -/
def xb (u : Bool) : Fin n → Bool := fun i => if i = 0 then u else false

lemma xb_cnd (u : Bool) : cnd (xb (n := n) u) := by
  intro i hi; simp [xb, hi]

lemma xb_zero (u : Bool) : xb (n := n) u 0 = u := by simp [xb]

lemma cnd_eq (x : Fin n → Bool) (h : cnd x) : x = xb (x 0) := by
  funext i
  by_cases hi : i = 0
  · subst hi; simp [xb]
  · simp [xb, hi, h i hi]

lemma xb_ne : xb (n := n) false ≠ xb true := by
  intro h; have := congrFun h 0; simp [xb] at this

lemma sum_cnd (f : (Fin n → Bool) → ℂ) :
    ∑ x, (if cnd x then f x else 0) = f (xb false) + f (xb true) := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have : (Finset.univ.filter fun x : Fin n → Bool => cnd x) = {xb false, xb true} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro h; rw [cnd_eq x h]; cases x 0 <;> simp
    · rintro (rfl | rfl) <;> exact xb_cnd _
  rw [this, Finset.sum_pair xb_ne]

lemma embed_apply (A : Matrix Bool Bool ℂ) (x y : Fin n → Bool) :
    embedFirst A x y = if cnd x then (if cnd y then A (x 0) (y 0) else 0) else 0 := by
  unfold embedFirst
  simp only [Matrix.of_apply]
  rw [← ite_and]
  exact if_congr Iff.rfl rfl rfl

lemma trace_embed_mul (A : Matrix Bool Bool ℂ) (M : Mat n) :
    (embedFirst A * M).trace = ∑ u, ∑ v, A u v * M (xb v) (xb u) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, embed_apply]
  have e : ∀ x : Fin n → Bool, ∑ y, (if cnd x then (if cnd y then A (x 0) (y 0) else 0) else 0) * M y x =
      if cnd x then (A (x 0) false * M (xb false) x + A (x 0) true * M (xb true) x) else 0 := by
    intro x
    by_cases hx : cnd x
    · simp only [if_pos hx]
      have := sum_cnd (fun y => A (x 0) (y 0) * M y x)
      simp only [xb_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> simp
    · simp [hx]
  simp only [e]
  rw [sum_cnd]
  simp only [xb_zero, Fintype.sum_bool]
  ring

lemma trace_embed_embed (A B : Matrix Bool Bool ℂ) :
    (embedFirst (n := n) A * embedFirst B).trace = (A * B).trace := by
  rw [trace_embed_mul]
  simp only [embed_apply, xb_cnd, if_true, xb_zero, Matrix.trace, Matrix.diag, Matrix.mul_apply]

lemma quad_embed (A : Matrix Bool Bool ℂ) (v : (Fin n → Bool) → ℂ) :
    star v ⬝ᵥ (embedFirst A *ᵥ v) = star (fun u => v (xb u)) ⬝ᵥ (A *ᵥ fun u => v (xb u)) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, embed_apply]
  have e : ∀ x : Fin n → Bool, star (v x) * ∑ y, (if cnd x then (if cnd y then A (x 0) (y 0) else 0) else 0) * v y =
      if cnd x then star (v x) * (A (x 0) false * v (xb false) + A (x 0) true * v (xb true)) else 0 := by
    intro x
    by_cases hx : cnd x
    · simp only [if_pos hx]
      congr 1
      have := sum_cnd (fun y => A (x 0) (y 0) * v y)
      simp only [xb_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> simp
    · simp [hx]
  simp only [e]
  rw [sum_cnd]
  simp only [xb_zero, Fintype.sum_bool]
  ring

lemma embed_herm (A : Matrix Bool Bool ℂ) (hA : A.IsHermitian) : (embedFirst (n := n) A).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, embed_apply]
  by_cases hx : cnd x <;> by_cases hy : cnd y <;> simp [hx, hy]
  have := congrFun (congrFun hA.eq (x 0)) (y 0)
  simpa [Matrix.conjTranspose_apply] using this

lemma embed_psd (A : Matrix Bool Bool ℂ) (hA : A.PosSemidef) : (embedFirst (n := n) A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨embed_herm A hA.1, fun v => ?_⟩
  rw [quad_embed]
  exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 _

/-- The diagonal projector onto configurations outside the block. -/
def Dm : Mat n := Matrix.diagonal fun z => if cnd z then (0 : ℂ) else 1

lemma Dm_psd : (Dm (n := n)).PosSemidef := by
  unfold Dm
  rw [Matrix.posSemidef_diagonal_iff]
  intro z; split_ifs <;> simp

lemma trace_embed_Dm (A : Matrix Bool Bool ℂ) : (embedFirst A * Dm (n := n)).trace = 0 := by
  rw [trace_embed_mul]
  simp [Dm, Matrix.diagonal_apply, xb_cnd]

lemma trace_Dm_embed (A : Matrix Bool Bool ℂ) : (Dm (n := n) * embedFirst A).trace = 0 := by
  rw [Matrix.trace_mul_comm, trace_embed_Dm]

lemma sum_not_cnd : ∑ z : Fin n → Bool, (if cnd z then (0 : ℂ) else 1) =
    (Fintype.card (Fin n → Bool) : ℂ) - 2 := by
  have h1 : ∑ z : Fin n → Bool, (if cnd z then (0 : ℂ) else 1) =
      ∑ z : Fin n → Bool, (1 : ℂ) - ∑ z : Fin n → Bool, (if cnd z then (1 : ℂ) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> simp
  rw [h1, sum_cnd (fun _ => (1 : ℂ))]
  simp; norm_num

lemma trace_Dm : (Dm (n := n)).trace = (Fintype.card (Fin n → Bool) : ℂ) - 2 := by
  unfold Dm; rw [Matrix.trace_diagonal]; exact sum_not_cnd

lemma trace_Dm_Dm : (Dm (n := n) * Dm).trace = (Fintype.card (Fin n → Bool) : ℂ) - 2 := by
  unfold Dm
  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, ← sum_not_cnd]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> simp

end block

section twobytwo

/-- `|0⟩⟨0| + |+⟩⟨+| + |+i⟩⟨+i|`. -/
noncomputable def Mm : Matrix Bool Bool ℂ :=
  Matrix.of fun u v => if u then (if v then 1 else (1 + Complex.I) / 2)
    else (if v then (1 - Complex.I) / 2 else 2)

/-- The witness block `|+⟩⟨+| + |+i⟩⟨+i| + |0⟩⟨0| − 2·1`. -/
noncomputable def Wm : Matrix Bool Bool ℂ :=
  Matrix.of fun u v => if u then (if v then -1 else (1 + Complex.I) / 2)
    else (if v then (1 - Complex.I) / 2 else 0)

/-- The vector `(2, 1)`. -/
def phi : Bool → ℂ := fun u => if u then 1 else 2

/-- `|φ⟩⟨φ|`. -/
def Phim : Matrix Bool Bool ℂ := Matrix.vecMulVec phi (star phi)

lemma tr_M : Mm.trace = 3 := by
  simp [Mm, Matrix.trace, Fintype.sum_bool]; norm_num

lemma tr_MM : (Mm * Mm).trace = 6 := by
  simp [Mm, Matrix.trace, Matrix.mul_apply, Fintype.sum_bool]
  ring_nf; simp [Complex.I_sq]; ring_nf

lemma tr_WM : (Wm * Mm).trace = 0 := by
  simp [Wm, Mm, Matrix.trace, Matrix.mul_apply, Fintype.sum_bool]
  ring_nf
  try simp [Complex.I_sq]
  try ring_nf

lemma tr_WPhi : (Wm * Phim).trace = 1 := by
  simp [Wm, Phim, phi, Matrix.trace, Matrix.mul_apply, Fintype.sum_bool, Matrix.vecMulVec_apply,
    map_ofNat]
  try ring_nf

lemma tr_MPhi : (Mm * Phim).trace = 11 := by
  simp [Mm, Phim, phi, Matrix.trace, Matrix.mul_apply, Fintype.sum_bool, Matrix.vecMulVec_apply,
    map_ofNat]
  ring_nf

lemma tr_PhiPhi : (Phim * Phim).trace = 25 := by
  simp [Phim, phi, Matrix.trace, Matrix.mul_apply, Fintype.sum_bool, Matrix.vecMulVec_apply,
    map_ofNat]
  norm_num

lemma tr_Phi : Phim.trace = 5 := by
  simp [Phim, phi, Matrix.trace, Fintype.sum_bool, Matrix.vecMulVec_apply, map_ofNat]; norm_num

lemma Phi_psd : Phim.PosSemidef := Matrix.posSemidef_vecMulVec_self_star phi

lemma M_psd : Mm.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext u w
    cases u <;> cases w <;> simp [Mm, Matrix.conjTranspose_apply, Complex.ext_iff] <;> norm_num
  · simp only [dotProduct, Matrix.mulVec, Fintype.sum_bool, Pi.star_apply, Mm, Matrix.of_apply,
      if_true, if_false]
    rw [Complex.nonneg_iff]
    constructor
    · simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.add_im, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.sub_re,
        Complex.sub_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      norm_num
      nlinarith [sq_nonneg (2 * (v false).re + ((v true).re + (v true).im) / 2),
        sq_nonneg (2 * (v false).im + ((v true).im - (v true).re) / 2),
        sq_nonneg (v true).re, sq_nonneg (v true).im]
    · simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.add_im, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.sub_re,
        Complex.sub_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.zero_im]
      norm_num
      ring

end twobytwo

section witness

variable {n : ℕ} [NeZero n]

lemma witness_val (ψ : Ket n) :
    ovl (embedFirst Wm) (proj ψ) =
      ((1 - Complex.I) / 2 * ψ (xb true) * star (ψ (xb false)) +
        (1 + Complex.I) / 2 * ψ (xb false) * star (ψ (xb true)) -
        ψ (xb true) * star (ψ (xb true))).re := by
  unfold ovl
  rw [trace_embed_mul]
  simp only [proj, Matrix.vecMulVec_apply, Pi.star_apply, Fintype.sum_bool, Wm, Matrix.of_apply,
    if_true, if_false, Bool.false_eq_true]
  congr 1
  ring

lemma witness_stab (ψ : Ket n) (hψ : IsStabilizerState ψ) : ovl (embedFirst Wm) (proj ψ) ≤ 0 := by
  rw [witness_val]
  set a := ψ (xb false) with ha
  set b := ψ (xb true) with hb
  by_cases hb0 : b = 0
  · rw [hb0]; simp
  by_cases ha0 : a = 0
  · rw [ha0]
    simp only [star_zero, mul_zero, zero_mul, zero_add, Complex.sub_re, Complex.zero_re, zero_sub,
      Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.neg_re]
    nlinarith [sq_nonneg b.re, sq_nonneg b.im]
  obtain ⟨u, hu, hbu⟩ := amp_rel hψ (xb false) (xb true) ha0 hb0
  rw [← hb] at hbu
  rw [hbu]
  simp only [U4, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  rcases hu with rfl | rfl | rfl | rfl <;>
    simp [Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im] <;>
    nlinarith [sq_nonneg a.re, sq_nonneg a.im]

lemma witness_STAB (σ : Mat n) (hσ : σ ∈ (STAB : Set (Mat n))) : ovl (embedFirst Wm) σ ≤ 0 := by
  have hconv : Convex ℝ {τ : Mat n | ovl (embedFirst Wm) τ ≤ 0} := by
    intro τ1 h1 τ2 h2 c1 c2 hc1 hc2 _
    simp only [Set.mem_setOf_eq, ovl] at h1 h2 ⊢
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, Complex.add_re, Complex.real_smul, Complex.real_smul, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul]
    nlinarith [mul_nonneg hc1 (neg_nonneg.mpr h1), mul_nonneg hc2 (neg_nonneg.mpr h2)]
  have hsub : {ρ : Mat n | ∃ ψ : (Fin n → Bool) → ℂ, IsStabilizerState ψ ∧
      ρ = Matrix.vecMulVec ψ (star ψ)} ⊆ {τ : Mat n | ovl (embedFirst Wm) τ ≤ 0} := by
    rintro _ ⟨ψ, hψ, rfl⟩
    exact witness_stab ψ hψ
  exact convexHull_min hsub hconv hσ

lemma trace_embed (A : Matrix Bool Bool ℂ) : (embedFirst (n := n) A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag, embed_apply]
  have : ∀ x : Fin n → Bool, (if cnd x then (if cnd x then A (x 0) (x 0) else 0) else 0) =
      if cnd x then A (x 0) (x 0) else 0 := by
    intro x; by_cases h : cnd x <;> simp [h]
  simp only [this]
  rw [sum_cnd (fun x => A (x 0) (x 0))]
  simp [xb_zero, Fintype.sum_bool, add_comm]

lemma card_conf_n : (Fintype.card (Fin n → Bool) : ℂ) = (2 : ℂ) ^ n := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; ring

end witness

section construction

variable {n : ℕ} [NeZero n]

/-- The boundary state (Eq. (C1)). -/
noncomputable def rho0 (c : ℝ) : Mat n :=
  embedFirst (((c / 2 : ℝ) : ℂ) • Mm) + ((c : ℝ) : ℂ) • Dm

/-- The pure state `|φ⟩⟨φ|/5 ⊗ |0^{n−1}⟩⟨0^{n−1}|` with positive witness value. -/
noncomputable def rho1 : Mat n := embedFirst (((1 / 5 : ℝ) : ℂ) • Phim)

lemma tr_rho0 (c : ℝ) : (rho0 (n := n) c).trace = ((c * (2 ^ n - 1 / 2) : ℝ) : ℂ) := by
  unfold rho0
  rw [Matrix.trace_add, trace_embed, Matrix.trace_smul, Matrix.trace_smul, tr_M, trace_Dm,
    card_conf_n]
  simp only [smul_eq_mul]; push_cast; ring

lemma tr_rho1 : (rho1 (n := n)).trace = 1 := by
  unfold rho1
  rw [trace_embed, Matrix.trace_smul, tr_Phi]
  simp only [smul_eq_mul]; push_cast; norm_num

lemma tr_00 (c : ℝ) : (rho0 (n := n) c * rho0 c).trace = ((c ^ 2 * (2 ^ n - 1 / 2) : ℝ) : ℂ) := by
  unfold rho0
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_smul, trace_embed_embed, trace_embed_Dm, trace_Dm_embed, trace_Dm_Dm, card_conf_n,
    smul_eq_mul, tr_MM]
  push_cast; ring

lemma tr_01 (c : ℝ) : (rho0 (n := n) c * rho1).trace = ((11 * c / 10 : ℝ) : ℂ) := by
  unfold rho0 rho1
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_smul, trace_embed_embed, trace_Dm_embed, smul_eq_mul, tr_MPhi]
  push_cast; ring

lemma tr_10 (c : ℝ) : (rho1 (n := n) * rho0 c).trace = ((11 * c / 10 : ℝ) : ℂ) := by
  rw [Matrix.trace_mul_comm, tr_01]

lemma tr_11 : (rho1 (n := n) * rho1).trace = 1 := by
  unfold rho1
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, trace_embed_embed, smul_eq_mul,
    tr_PhiPhi]
  push_cast; norm_num

lemma wit_0 (c : ℝ) : (embedFirst Wm * rho0 (n := n) c).trace = 0 := by
  unfold rho0
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    trace_embed_embed, trace_embed_Dm, smul_eq_mul, tr_WM]
  simp

lemma wit_1 : (embedFirst Wm * rho1 (n := n)).trace = ((1 / 5 : ℝ) : ℂ) := by
  unfold rho1
  simp only [Matrix.mul_smul, Matrix.trace_smul, trace_embed_embed, smul_eq_mul, tr_WPhi, mul_one]

lemma rho0_psd (c : ℝ) (hc : 0 ≤ c) : (rho0 (n := n) c).PosSemidef := by
  unfold rho0
  refine Matrix.PosSemidef.add (embed_psd _ (M_psd.smul ?_)) (Dm_psd.smul ?_)
  · exact Complex.zero_le_real.mpr (by linarith)
  · exact Complex.zero_le_real.mpr hc

lemma rho1_psd : (rho1 (n := n)).PosSemidef := by
  unfold rho1
  exact embed_psd _ (Phi_psd.smul (Complex.zero_le_real.mpr (by norm_num)))

end construction

end T5aux

open T5aux in
/-- **Theorem 5** (arXiv:2512.16777v2, p. 4). For every number of qubits `n ≥ 1` (`d = 2ⁿ`) there
are magic states with purity arbitrarily close to `1/(d − 1/2)`. -/
theorem TriangleMagic.theorem_5 (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ : TriangleMagic.Mat n, TriangleMagic.IsDensity ρ ∧ ρ ∉ (STAB : Set (TriangleMagic.Mat n)) ∧
      |TriangleMagic.purity ρ - 1 / ((2 : ℝ) ^ n - 1 / 2)| < ε := by
  have : NeZero n := ⟨by omega⟩
  set D : ℝ := (2 : ℝ) ^ n with hD
  have hD2 : 2 ≤ D := by
    rw [hD]
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  set c : ℝ := 1 / (D - 1 / 2) with hc
  have hcpos : 0 < c := by rw [hc]; apply div_pos one_pos; linarith
  have hcle : c ≤ 2 / 3 := by
    rw [hc, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hcD : c * (D - 1 / 2) = 1 := by
    rw [hc, one_div, inv_mul_cancel₀ (by linarith : D - 1 / 2 ≠ 0)]
  set t : ℝ := min (1 / 2) (ε / 4) with ht
  have htpos : 0 < t := lt_min (by norm_num) (by linarith)
  have ht1 : t ≤ 1 / 2 := min_le_left _ _
  have ht2 : t ≤ ε / 4 := min_le_right _ _
  set ρ : TriangleMagic.Mat n := (((1 - t) : ℝ) : ℂ) • rho0 c + ((t : ℝ) : ℂ) • rho1 with hρ
  refine ⟨ρ, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact Matrix.PosSemidef.add ((rho0_psd c hcpos.le).smul (Complex.zero_le_real.mpr (by linarith)))
      (rho1_psd.smul (Complex.zero_le_real.mpr htpos.le))
  · rw [hρ, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, tr_rho0, tr_rho1, ← hD, hcD]
    simp only [smul_eq_mul]; push_cast; ring
  · intro hmem
    have h1 := witness_STAB ρ hmem
    have h2 : TriangleMagic.ovl (TriangleMagic.embedFirst Wm) ρ = t / 5 := by
      unfold TriangleMagic.ovl
      rw [hρ, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
        Matrix.trace_smul, wit_0, wit_1]
      simp only [smul_eq_mul, mul_zero, zero_add]
      rw [← Complex.ofReal_mul, Complex.ofReal_re]; ring
    rw [h2] at h1
    linarith
  · have hpur : TriangleMagic.purity ρ = (1 - t) ^ 2 * c + 2 * (1 - t) * t * (11 * c / 10) + t ^ 2 := by
      unfold TriangleMagic.purity TriangleMagic.ovl
      have e : (ρ * ρ).trace = (((1 - t) ^ 2 * (c ^ 2 * (D - 1 / 2)) +
          2 * (1 - t) * t * (11 * c / 10) + t ^ 2 : ℝ) : ℂ) := by
        rw [hρ]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.trace_add, Matrix.trace_smul, tr_00, tr_01, tr_10, tr_11, smul_eq_mul]
        rw [← hD]; push_cast; ring
      rw [e, Complex.ofReal_re]
      have : c ^ 2 * (D - 1 / 2) = c := by rw [sq, mul_assoc, hcD, mul_one]
      rw [this]
    rw [hpur]
    have e2 : (1 - t) ^ 2 * c + 2 * (1 - t) * t * (11 * c / 10) + t ^ 2 - c =
        t * (c / 5 + t * (1 - 6 * c / 5)) := by ring
    rw [e2, abs_lt]
    constructor
    · nlinarith [mul_pos htpos hcpos]
    · nlinarith [mul_pos htpos hcpos]
end

section
set_option autoImplicit false

open scoped Kronecker ComplexOrder Pointwise
open MeasureTheory TriangleMagic QThermalClassical QThermalClassical.Supplement

@[simp] lemma cre (n : ℕ) : ((2:ℂ)^n).re = 2^n := by
  have : ((2:ℂ)^n) = (((2:ℝ)^n : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.ofReal_re]
@[simp] lemma cim (n : ℕ) : ((2:ℂ)^n).im = 0 := by
  have : ((2:ℂ)^n) = (((2:ℝ)^n : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.ofReal_im]

lemma ovl_add_left {n : ℕ} (A B C : Mat n) : ovl (A + B) C = ovl A C + ovl B C := by
  simp [ovl, Matrix.add_mul]
lemma ovl_smul_left {n : ℕ} (c : ℝ) (A C : Mat n) : ovl (c • A) C = c * ovl A C := by
  simp [ovl]
lemma ovl_sum_left {n M : ℕ} (c : Fin M → ℝ) (O : Fin M → Mat n) (C : Mat n) :
    ovl (∑ i, c i • O i) C = ∑ i, c i * ovl (O i) C := by
  simp [ovl, Matrix.sum_mul, Matrix.trace_sum]

lemma stab_trace {n : ℕ} {σ : Mat n} (h : σ ∈ (STAB : Set (Mat n))) : σ.trace.re = 1 := by
  have : (STAB : Set (Mat n)) ⊆ {σ : Mat n | σ.trace.re = 1} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨ψ, hψ, rfl⟩
      simp only [Set.mem_ofPred_eq, Matrix.trace_vecMulVec, dotProduct, Pi.star_apply, Complex.re_sum]
      rw [← hψ.1]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.star_def, Complex.mul_conj']
      norm_cast
    · intro x hx y hy a b _ _ hab
      simp only [Set.mem_ofPred_eq] at *
      simp [hx, hy, hab]
  exact this h

/-- a detected state is detected by a normalised witness in the span -/
lemma sep {n : ℕ} (hn : 1 ≤ n) (hr : minMagicPurity n = 1 / ((2 : ℝ) ^ n - 1 / 2)) {M : ℕ}
    (O : Fin M → Mat n) (hO : ∀ i, (O i).IsHermitian) (ρ : Mat n) (hρt : ρ.trace = 1) 
    (hd : LinearDetects O ρ) :
    ∃ c : Fin M → ℝ, 
      let V := ∑ i, c i • (O i - ((O i).trace.re / 2^n) • (1 : Mat n))
      ‖toE V‖ ≤ Real.sqrt 2 * 2^n ∧ ovl (1 + V) ρ < 0 := by
  set Φ : Mat n →ₗ[ℝ] (Fin M → ℝ) :=
    { toFun := fun A i => ovl (O i) A
      map_add' := fun A B => by ext i; simp [ovl, Matrix.mul_add]
      map_smul' := fun c A => by ext i; simp [ovl] } with hΦ
  have hΦa : ∀ A i, Φ A i = ovl (O i) A := fun A i => rfl
  have hcompact : IsCompact (Φ '' (STAB : Set (Mat n))) := by
    rw [STAB, LinearMap.image_convexHull]
    exact ((PA.stabProj_finite n).image Φ).isCompact_convexHull ℝ
  have hconv : Convex ℝ (Φ '' (STAB : Set (Mat n))) := (convex_convexHull ℝ _).linear_image Φ
  have hnot : Φ ρ ∉ Φ '' (STAB : Set (Mat n)) := by
    rintro ⟨σ, hσ, he⟩
    obtain ⟨i, hi⟩ := hd σ hσ
    exact hi (congrFun he i)
  obtain ⟨f, u, hf1, hf2⟩ := geometric_hahn_banach_point_closed hconv hcompact.isClosed hnot
  set c : Fin M → ℝ := fun i => f (Pi.single i 1) with hc
  have hfe : ∀ x, f x = ∑ i, c i * x i := by
    intro x
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (Pi.single i (x i) : Fin M → ℝ) = x i • Pi.single i 1 := by
      rw [← Pi.single_smul]; simp
    rw [this, map_smul, smul_eq_mul, mul_comm]
  set W : Mat n := ∑ i, c i • O i + (-u) • (1 : Mat n) with hW
  have hWo : ∀ A : Mat n, ovl W A = f (Φ A) - u * A.trace.re := by
    intro A
    rw [hW, ovl_add_left, ovl_sum_left, ovl_smul_left, hfe]
    simp [hΦa, ovl]; ring
  have hWh : W.IsHermitian := by
    unfold Matrix.IsHermitian
    simp [hW, Matrix.conjTranspose_sum, (hO _).eq]
  have hwit : IsMagicWitness W := by
    refine ⟨hWh, fun σ hσ => ?_⟩
    rw [hWo, stab_trace hσ]
    have := hf2 _ (Set.mem_image_of_mem _ hσ)
    linarith
  have hneg : ovl W ρ < 0 := by
    rw [hWo, hρt]; simp; linarith
  have hW0 : W ≠ 0 := by
    intro h; rw [h] at hneg; simp [ovl] at hneg
  have h5 := lemma_5 n hn hr W hwit hW0
  have hpur : 0 < purity W := by
    rw [purity_eq W hWh]
    have : toE W ≠ 0 := by
      intro h
      apply hW0
      ext x y
      exact congrArg (fun v => v.ofLp (x, y)) h
    positivity
  have hsp : 0 < Real.sqrt (purity W) := Real.sqrt_pos.mpr hpur
  set T := W.trace.re with hT
  have h6 : Real.sqrt (purity W) ≤ Real.sqrt 2 * T := by
    rw [div_le_div_iff₀ (by positivity) hsp] at h5
    linarith
  have hTpos : 0 < T := by
    have : 0 < Real.sqrt 2 * T := lt_of_lt_of_le hsp h6
    exact pos_of_mul_pos_right this (by positivity)
  have hpT : purity W ≤ 2 * T^2 := by
    have := pow_le_pow_left₀ hsp.le h6 2
    rw [Real.sq_sqrt hpur.le, mul_pow, Real.sq_sqrt (by norm_num)] at this
    exact this
  have hTe : T = ∑ i, c i * (O i).trace.re - u * 2^n := by
    rw [hT, hW]
    simp [Matrix.trace_add, Matrix.trace_sum, Matrix.trace_smul]
    ring
  have hd0 : (0:ℝ) < 2^n := by positivity
  refine ⟨fun i => (2^n / T) * c i, ?_⟩
  intro V
  have hV : 1 + V = (2^n / T) • W := by
    have e1 : V = (2^n / T) • (∑ i, c i • O i) - ((2^n/T) * ((∑ i, c i * (O i).trace.re) / 2^n)) • (1 : Mat n) := by
      simp only [V, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul, Finset.sum_div, Finset.mul_sum, Finset.sum_smul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; ring
    have e2 : (∑ i, c i * (O i).trace.re) = T + u * 2^n := by linarith
    rw [e1, e2, hW, smul_add, smul_smul]
    have e3 : (2^n/T) * ((T + u * 2^n) / 2^n) = 1 + 2^n / T * u := by field_simp
    rw [e3]
    module
  have hVh : V.IsHermitian := by
    unfold Matrix.IsHermitian
    simp [V, Matrix.conjTranspose_sum, (hO _).eq]
  constructor
  · have hVt : V.trace.re = 0 := by
      have := congrArg (fun A : Mat n => A.trace.re) hV
      simp [Matrix.trace_add, Matrix.trace_smul] at this
      rw [← hT] at this
      field_simp at this
      linarith
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [← purity_eq V hVh, mul_pow, Real.sq_sqrt (by norm_num)]
    have h1 : purity (1 + V) = 2^n + purity V := by
      simp only [purity, ovl, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.trace_add, Complex.add_re, hVt]
      simp
    have h2 : purity ((2^n / T) • W) = (2^n/T)^2 * purity W := by
      simp [purity, ovl]; ring
    rw [hV, h2] at h1
    have h3 : (2^n/T)^2 * purity W ≤ (2^n/T)^2 * (2 * T^2) := by gcongr
    have h4 : (2^n/T)^2 * (2 * T^2) = 2 * (2^n)^2 := by field_simp
    linarith
  · rw [hV, ovl_smul_left]
    exact mul_neg_of_pos_of_neg (by positivity) hneg

lemma witness_bound {n : ℕ} (hn : 1 ≤ n) (hr : minMagicPurity n = 1 / ((2 : ℝ) ^ n - 1 / 2))
    (k : ℕ) (hk : 1 ≤ k) (W : Mat n) (hW : IsMagicWitness W) :
    piProb n k {ρ | ovl W ρ < 0} ≤ ENNReal.ofReal (Real.exp (-(1/8) * (k:ℝ))) := by
  by_cases hW0 : W = 0
  · have : {ρ : Mat n | ovl W ρ < 0} = ∅ := by
      ext ρ; simp [hW0, ovl]
    rw [this]; simp [piProb]
  have h5 := lemma_5 n hn hr W hW hW0
  have hpur : 0 < purity W := by
    rw [purity_eq W hW.1]
    have : toE W ≠ 0 := by
      intro h
      apply hW0
      ext x y
      exact congrArg (fun v => v.ofLp (x, y)) h
    positivity
  have hsp : 0 < Real.sqrt (purity W) := Real.sqrt_pos.mpr hpur
  set T := W.trace.re with hT
  have h6 : Real.sqrt (purity W) ≤ Real.sqrt 2 * T := by
    rw [div_le_div_iff₀ (by positivity) hsp] at h5
    linarith
  have hTpos : 0 < T := by
    have : 0 < Real.sqrt 2 * T := lt_of_lt_of_le hsp h6
    exact pos_of_mul_pos_right this (by positivity)
  have hpT : purity W ≤ 2 * T^2 := by
    have := pow_le_pow_left₀ hsp.le h6 2
    rw [Real.sq_sqrt hpur.le, mul_pow, Real.sq_sqrt (by norm_num)] at this
    exact this
  have h7 : (1/(4*T))^2 * purity W ≤ 1/8 := by
    calc _ ≤ (1/(4*T))^2 * (2 * T^2) := by gcongr
      _ = 1/8 := by field_simp; norm_num
  refine (key n k hk W hW.1 (1/(4*T)) (by positivity) (by linarith)).trans ?_
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have h8 : 1/(4*T) * T = 1/4 := by field_simp
  rw [← hT, h8]
  have : (0:ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

set_option maxHeartbeats 1000000 in
lemma linear_bound {n : ℕ} (hn : 1 ≤ n) (hr : minMagicPurity n = 1 / ((2 : ℝ) ^ n - 1 / 2))
    (k : ℕ) (hk : 1 ≤ k) (M : ℕ) (hM : 1 ≤ M) (O : Fin M → Mat n) (hO : ∀ i, (O i).IsHermitian) :
    piProb n k {ρ | LinearDetects O ρ} ≤
      ENNReal.ofReal (Real.exp ((M:ℝ) * Real.log (4 * Real.sqrt M * (2:ℝ)^n) - (1/48) * (k:ℝ))) := by
  classical
  set d : ℝ := 2^n with hd
  have hd2 : 2 ≤ d := by
    calc (2:ℝ) = 2^1 := by norm_num
      _ ≤ 2^n := pow_le_pow_right₀ (by norm_num) hn
  have hM1 : 1 ≤ Real.sqrt M := by rw [Real.one_le_sqrt]; exact_mod_cast hM
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2a : Real.sqrt 2 ≤ 1.415 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  set P : Fin M → Mat n := fun i => O i - ((O i).trace.re / d) • (1 : Mat n) with hP
  have hPh : ∀ i, (P i).IsHermitian := fun i => by
    unfold Matrix.IsHermitian; simp [hP, (hO i).eq]
  have hPt : ∀ i, (P i).trace.re = 0 := fun i => by
    simp [hP, Matrix.trace_sub, Matrix.trace_smul]
    have : (2:ℝ)^n ≠ 0 := by positivity
    rw [hd]; field_simp; simp
  set V := Submodule.span ℝ (Set.range fun i => toE (P i)) with hVdef
  have hfr : Module.finrank ℝ V ≤ M := by
    have h := finrank_range_le_card (R := ℝ) (fun i => toE (P i))
    rw [Fintype.card_fin] at h
    exact h
  obtain ⟨N, hNc, hN⟩ := net (V := V) M hM hfr (Real.sqrt 2 * d) (1/2) (by positivity) (by norm_num)
  have hrep : ∀ u : V, ∃ c : Fin M → ℝ, toE (∑ i, c i • P i) = u := by
    intro u
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp u.2
    exact ⟨c, by rw [map_sum]; simpa [map_smul] using hc⟩
  choose c hc using hrep
  set U : V → Mat n := fun u => ∑ i, c u i • P i with hU
  have hUh : ∀ u, (U u).IsHermitian := fun u => by
    unfold Matrix.IsHermitian; simp [hU, Matrix.conjTranspose_sum, (hPh _).eq]
  have hUt : ∀ u, (U u).trace.re = 0 := fun u => by
    simp [hU, Matrix.trace_sum, Matrix.trace_smul, hPt]
  set N' := N.filter (fun u => ‖u‖ ≤ Real.sqrt 2 * d + 1/2) with hN'
  set Z : V → Mat n := fun u => ((1/2:ℝ)) • (1 : Mat n) + U u with hZ
  have hsub : {Ψ : DesignTest.PureVec (2^n*k) | reducedState (Ψ : EuclideanSpace ℂ (Fin (2 ^ n * k))) ∈ {ρ | LinearDetects O ρ}} ⊆
      ⋃ u ∈ N', {Ψ | reducedState (Ψ : EuclideanSpace ℂ (Fin (2 ^ n * k))) ∈ {ρ | ovl (Z u) ρ < 0}} := by
    intro Ψ hΨ
    have hΨ1 : ‖(Ψ : EuclideanSpace ℂ (Fin (2^n*k)))‖ = 1 := by simp
    obtain ⟨a, ha1, ha2⟩ := sep hn hr O hO _ (red_trace _ hΨ1) hΨ
    set ρ := reducedState (Ψ : EuclideanSpace ℂ (Fin (2 ^ n * k))) with hρ
    set Y : Mat n := ∑ i, a i • P i with hY
    have hYV : toE Y ∈ V := by
      rw [hY, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    obtain ⟨u, hu, hu2⟩ := hN ⟨toE Y, hYV⟩ ha1
    simp only [Set.mem_iUnion]
    refine ⟨u, ?_, ?_⟩
    · rw [hN', Finset.mem_filter]
      refine ⟨hu, ?_⟩
      have h1 : ‖u‖ ≤ ‖(⟨toE Y, hYV⟩ : V)‖ + ‖(⟨toE Y, hYV⟩ : V) - u‖ := by
        rw [norm_sub_rev]
        exact norm_le_norm_add_norm_sub' u _
      have h2 : ‖(⟨toE Y, hYV⟩ : V)‖ ≤ Real.sqrt 2 * d := ha1
      linarith
    · change ovl (Z u) ρ < 0
      have h1 : ovl (U u - Y) ρ ≤ 1/2 := by
        rw [ovl_eq_inner _ _ (red_herm _)]
        refine (real_inner_le_norm _ _).trans ?_
        have h2 : ‖toE (U u - Y)‖ ≤ 1/2 := by
          rw [map_sub, hU, hc u, norm_sub_rev]; exact hu2
        have h3 := red_norm _ hΨ1
        calc _ ≤ 1 * (1/2 : ℝ) := mul_le_mul h3 h2 (norm_nonneg _) zero_le_one
          _ = _ := by norm_num
      have h2 : ovl (1 + Y) ρ < 0 := ha2
      have h3 : ovl (1 : Mat n) ρ = 1 := by simp [ovl, hρ, red_trace _ hΨ1]
      have h4 : ovl (Z u) ρ = ovl (1+Y) ρ + ovl (U u - Y) ρ - 1/2 := by
        have : Z u = (1 + Y) + (U u - Y) + (-(1/2:ℝ)) • 1 := by simp only [hZ]; module
        rw [this, ovl_add_left, ovl_add_left, ovl_smul_left, h3]; ring
      linarith
  have hev : ∀ u ∈ N', piProb n k {ρ | ovl (Z u) ρ < 0} ≤ ENNReal.ofReal (Real.exp (-(1/48) * (k:ℝ))) := by
    intro u hu
    have hun : ‖u‖ ≤ Real.sqrt 2 * d + 1/2 := (Finset.mem_filter.mp hu).2
    have hUp : purity (U u) = ‖u‖^2 := by
      rw [purity_eq _ (hUh u), hU, hc u]; rfl
    have hZh : (Z u).IsHermitian := by
      unfold Matrix.IsHermitian; simp [hZ, (hUh u).eq]
    have hZt : (Z u).trace.re = d / 2 := by
      simp [hZ, Matrix.trace_add, Matrix.trace_smul, hUt, hd]; ring
    have hZp : purity (Z u) = d / 4 + ‖u‖^2 := by
      rw [← hUp]
      simp only [hZ, purity, ovl, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.trace_add, Complex.add_re,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re, hUt]
      simp [hd]; ring
    have hZp3 : purity (Z u) ≤ 3 * d^2 := by
      rw [hZp]
      have : ‖u‖^2 ≤ (Real.sqrt 2 * d + 1/2)^2 := pow_le_pow_left₀ (norm_nonneg _) hun 2
      nlinarith [mul_nonneg hs0 (by linarith : (0:ℝ) ≤ d)]
    have hZp0 : 0 ≤ purity (Z u) := by rw [hZp]; positivity
    have ht : (1/(12*d))^2 * purity (Z u) ≤ 1/48 := by
      calc _ ≤ (1/(12*d))^2 * (3*d^2) := by gcongr
        _ = 1/48 := by field_simp; norm_num
    refine (key n k hk (Z u) hZh (1/(12*d)) (by positivity) (by linarith)).trans ?_
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have h8 : 1/(12*d) * (d/2) = 1/24 := by field_simp; norm_num
    rw [hZt, h8]
    have : (0:ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  unfold piProb at hev ⊢
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hev).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hx : 0 < 4 * Real.sqrt M * d := by positivity
  have hxp : Real.exp ((M:ℝ) * Real.log (4 * Real.sqrt M * d)) = (4 * Real.sqrt M * d) ^ M := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hx, Real.rpow_natCast]
  rw [sub_eq_add_neg, Real.exp_add, hxp, neg_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have hc1 : (N'.card : ℝ) ≤ N.card := by exact_mod_cast Finset.card_filter_le _ _
  refine hc1.trans (hNc.trans (pow_le_pow_left₀ (by positivity) ?_ M))
  have h1 : 2 ≤ Real.sqrt M * d := by nlinarith
  have h2 : Real.sqrt 2 * d * Real.sqrt M / (1/2) = 2 * Real.sqrt 2 * (Real.sqrt M * d) := by ring
  rw [h2]
  nlinarith
end

set_option autoImplicit false

open scoped Kronecker ComplexOrder
open MeasureTheory TriangleMagic QThermalClassical QThermalClassical.Supplement

lemma conj_min (n : ℕ) (hn : 1 ≤ n) (h : Conjecture1 n) :
    minMagicPurity n = 1 / ((2 : ℝ) ^ n - 1 / 2) := by
  unfold minMagicPurity
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ?_ ?_ ?_
  · obtain ⟨ρ, h1, h2, _⟩ := theorem_5 n hn 1 one_pos
    exact ⟨_, ρ, h1, h2, rfl⟩
  · rintro p ⟨ρ, h1, h2, rfl⟩
    by_contra hlt
    exact h2 (h ρ h1 (not_le.mp hlt).le)
  · intro w hw
    obtain ⟨ρ, h1, h2, h3⟩ := theorem_5 n hn (w - 1 / ((2 : ℝ) ^ n - 1 / 2)) (by linarith)
    exact ⟨_, ⟨ρ, h1, h2, rfl⟩, by linarith [(abs_lt.mp h3).2]⟩

theorem solution :
    (∃ c₁ : ℝ, 0 < c₁ ∧ ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → Conjecture1 n →
      ∀ W : Mat n, IsMagicWitness W →
        piProb n k {ρ | ovl W ρ < 0} ≤ ENNReal.ofReal (Real.exp (-c₁ * (k : ℝ)))) ∧
    (∃ c₂ : ℝ, 0 < c₂ ∧ ∀ n k M : ℕ, 1 ≤ n → 1 ≤ k → 1 ≤ M → Conjecture1 n →
      ∀ O : Fin M → Mat n, (∀ i, (O i).IsHermitian) →
        piProb n k {ρ | LinearDetects O ρ} ≤
          ENNReal.ofReal (Real.exp ((M : ℝ) * Real.log (4 * Real.sqrt M * (2 : ℝ) ^ n) -
            c₂ * (k : ℝ)))) :=
  ⟨⟨1/8, by norm_num, fun n k hn hk hC W hW => witness_bound hn (conj_min n hn hC) k hk W hW⟩,
   ⟨1/48, by norm_num, fun n k M hn hk hM hC O hO => linear_bound hn (conj_min n hn hC) k hk M hM O hO⟩⟩
