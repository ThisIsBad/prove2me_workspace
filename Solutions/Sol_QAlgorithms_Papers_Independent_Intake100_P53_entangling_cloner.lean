import Definitions.Def_QAlgorithms_Papers_Independent_Intake100_P53

set_option autoImplicit false

noncomputable section

open MeasureTheory

open QAlgorithms.Papers.Independent.Dependency50.P39

open QAlgorithms.Papers.Independent.Intake100.P53

open scoped ComplexConjugate Matrix

namespace P53F

open QAlgorithms.RealRegisters (Hilbert)
open Filter Topology

lemma memlp2 {I : Type} (c : I → ℂ) (h : Summable fun i => ‖c i‖ ^ 2) :
    Memℓp (E := fun _ : I => ℂ) c 2 := memℓp_gen (by simpa using h)

lemma exists_vec {I : Type} (c : I → ℂ) (h : Summable fun i => ‖c i‖ ^ 2) :
    ∃ v : Hilbert I, ∀ i, v i = c i := ⟨⟨c, memlp2 c h⟩, fun _ => rfl⟩

lemma sq_summable {I : Type} (v : Hilbert I) : Summable fun i => ‖v i‖ ^ 2 := by
  simpa using (lp.memℓp v).summable (by norm_num)

lemma norm_sq {I : Type} (v : Hilbert I) : ‖v‖ ^ 2 = ∑' i, ‖v i‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) v

lemma ovc_apply {I : Type} (c : I → ℂ) (h : ∃ v : Hilbert I, ∀ i, v i = c i) (i : I) :
    oscillatorVectorOfCoefficients c i = c i := by
  unfold oscillatorVectorOfCoefficients
  rw [dif_pos h]; exact Classical.choose_spec h i

lemma ovc_eq {I : Type} (c : I → ℂ) (v : Hilbert I) (h : ∀ i, v i = c i) :
    oscillatorVectorOfCoefficients c = v := by
  ext i; rw [ovc_apply c ⟨v, h⟩, h]

/-- basis vectors -/
def ket {I : Type} [DecidableEq I] (i : I) : Hilbert I := lp.single 2 i 1

lemma ket_apply {I : Type} [DecidableEq I] (i j : I) : (ket i : Hilbert I) j = if j = i then 1 else 0 := by
  unfold ket; rw [lp.single_apply]
  split_ifs with h
  · subst h; simp
  · simp [h]

lemma fockKet_eq (n : ℕ) : fockKet n = ket n := by
  ext j; rw [ket_apply]; unfold fockKet; rw [lp.single_apply]
  split_ifs with h
  · subst h; simp
  · simp [h]

lemma inner_ket {I : Type} [DecidableEq I] (i : I) (v : Hilbert I) : inner ℂ (ket i) v = v i := by
  unfold ket; rw [lp.inner_single_left]; simp

lemma ket_norm {I : Type} [DecidableEq I] (i : I) : ‖(ket i : Hilbert I)‖ = 1 := by
  unfold ket; rw [lp.norm_single (by norm_num)]; simp

lemma dense_of_total {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} (f : ι → H) (h : ∀ v, (∀ i, inner ℂ (f i) v = 0) → v = 0) :
    Dense (Submodule.span ℂ (Set.range f) : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro v hv
  refine h v fun i => ?_
  exact (Submodule.mem_orthogonal _ _).mp hv _ (Submodule.subset_span ⟨i, rfl⟩)

lemma dense_ket {I : Type} [DecidableEq I] : Dense (Submodule.span ℂ (Set.range (ket : I → Hilbert I)) : Set (Hilbert I)) := by
  refine dense_of_total _ fun v hv => ?_
  ext i; rw [← inner_ket, hv]; rfl

lemma fact_pos (n : ℕ) : (0:ℝ) < Real.sqrt (n.factorial : ℝ) := Real.sqrt_pos.mpr (by positivity)
lemma fact_ne (n : ℕ) : (Real.sqrt (n.factorial : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (fact_pos n).ne'
lemma fact_sq (n : ℕ) : (Real.sqrt (n.factorial : ℝ) : ℂ) * (Real.sqrt (n.factorial : ℝ) : ℂ) = (n.factorial : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; simp

/-- unnormalized coherent coefficients -/
def ec (x : ℂ) (n : ℕ) : ℂ := x ^ n / (Real.sqrt (n.factorial : ℝ) : ℂ)

lemma ec_sq (x : ℂ) (n : ℕ) : ‖ec x n‖ ^ 2 = (‖x‖ ^ 2) ^ n / n.factorial := by
  rw [ec, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (fact_pos n), div_pow,
    Real.sq_sqrt (by positivity)]
  ring

lemma ec_summable (x : ℂ) : Summable fun n => ‖ec x n‖ ^ 2 := by
  simp_rw [ec_sq]; exact Real.summable_pow_div_factorial _

def Ev (x : ℂ) : Fock := ⟨ec x, memlp2 _ (ec_summable x)⟩

lemma Ev_apply (x : ℂ) (n : ℕ) : Ev x n = ec x n := rfl

lemma hasSum_exp (x : ℂ) : HasSum (fun n : ℕ => x ^ n / (n.factorial : ℂ)) (Complex.exp x) := by
  rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp x

lemma inner_Ev (x y : ℂ) : inner ℂ (Ev x) (Ev y) = Complex.exp (conj x * y) := by
  refine (lp.hasSum_inner (𝕜 := ℂ) (Ev x) (Ev y)).unique ?_
  refine (hasSum_exp (conj x * y)).congr_fun fun n => ?_
  change ec y n * conj (ec x n) = _
  simp only [ec, map_div₀, map_pow, Complex.conj_ofReal]
  rw [div_mul_div_comm, fact_sq, mul_pow, mul_comm (y ^ n)]

lemma coh_exists (a : ℂ) : ∃ u : Fock, ∀ n, u n = coherentCoefficient a n :=
  ⟨(Real.exp (-Complex.normSq a / 2) : ℂ) • Ev a, fun n => by
    rw [lp.coeFn_smul, Pi.smul_apply, Ev_apply, ec, coherentCoefficient, smul_eq_mul, mul_div_assoc]⟩

lemma coh_apply (a : ℂ) (n : ℕ) : coherentKet a n = coherentCoefficient a n := by
  unfold coherentKet; rw [dif_pos (coh_exists a)]; exact Classical.choose_spec (coh_exists a) n

lemma coh_eq (a : ℂ) : coherentKet a = (Real.exp (-Complex.normSq a / 2) : ℂ) • Ev a := by
  ext n
  rw [coh_apply, lp.coeFn_smul, Pi.smul_apply, Ev_apply, ec, coherentCoefficient, smul_eq_mul, mul_div_assoc]

lemma coh_norm (a : ℂ) : ‖coherentKet a‖ = 1 := by
  have h : ‖Ev a‖ ^ 2 = Real.exp (Complex.normSq a) := by
    have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (Ev a)
    rw [inner_Ev, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_exp] at this
    exact (Complex.ofReal_injective (by rw [this]; push_cast; rfl)).symm
  have h2 : ‖coherentKet a‖ ^ 2 = 1 := by
    rw [coh_eq, norm_smul, mul_pow, h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      ← Real.exp_nat_mul, ← Real.exp_add]
    rw [← Real.exp_zero]; congr 1; push_cast; ring
  have := norm_nonneg (coherentKet a)
  nlinarith

/-- uniqueness of power-series coefficients -/
lemma ps_unique (c : ℕ → ℂ) (h : ∀ z : ℂ, HasSum (fun n => c n * z ^ n) 0) : c = 0 := by
  have h1 : HasFPowerSeriesAt (fun _ : ℂ => (0:ℂ)) (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
    rw [hasFPowerSeriesAt_iff]
    refine Filter.Eventually.of_forall fun z => ?_
    refine (h z).congr_fun fun n => ?_
    rw [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm]
  have h2 := h1.eq_zero
  ext n
  have h3 := FormalMultilinearSeries.coeff_ofScalars (𝕜 := ℂ) (p := c) (n := n)
  rw [h2] at h3
  rw [← h3]; simp [FormalMultilinearSeries.coeff]

lemma total_Ev (v : Fock) (h : ∀ x, inner ℂ (Ev x) v = 0) : v = 0 := by
  have h1 : (fun n => v n / (Real.sqrt (n.factorial : ℝ) : ℂ)) = 0 := by
    apply ps_unique
    intro z
    have := lp.hasSum_inner (𝕜 := ℂ) (Ev (conj z)) v
    rw [h] at this
    refine this.congr_fun fun n => ?_
    change _ = v n * conj (ec (conj z) n)
    simp only [ec, map_div₀, map_pow, Complex.conj_ofReal, Complex.conj_conj]
    ring
  ext n
  have := congrFun h1 n
  simp only [Pi.zero_apply, div_eq_zero_iff, fact_ne, or_false] at this
  rw [this]; rfl

lemma dense_Ev : Dense (Submodule.span ℂ (Set.range Ev) : Set Fock) := dense_of_total _ total_Ev

/-! ### Gram matrices determine families up to an isometry -/

lemma gram_iso {H K ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (f : ι → H) (g : ι → K)
    (hf : Dense (Submodule.span ℂ (Set.range f) : Set H)) (hg : Dense (Submodule.span ℂ (Set.range g) : Set K))
    (h : ∀ i j, inner ℂ (f i) (f j) = inner ℂ (g i) (g j)) :
    ∃ U : H ≃ₗᵢ[ℂ] K, ∀ i, U (f i) = g i := by
  classical
  let Lf := Finsupp.linearCombination ℂ f
  let Lg := Finsupp.linearCombination ℂ g
  have hn : ∀ c, ‖Lg c‖ = ‖Lf c‖ := by
    intro c
    have e : inner ℂ (Lg c) (Lg c) = inner ℂ (Lf c) (Lf c) := by
      simp only [Lf, Lg, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
        inner_smul_left, inner_smul_right, h]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at e
    have e' : ‖Lg c‖ ^ 2 = ‖Lf c‖ ^ 2 := by exact_mod_cast e
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e'
  have df : DenseRange Lf := by
    have : Set.range Lf = (Submodule.span ℂ (Set.range f) : Set H) := by
      rw [← Finsupp.range_linearCombination]; rfl
    unfold DenseRange; rw [this]; exact hf
  have dg : DenseRange Lg := by
    have : Set.range Lg = (Submodule.span ℂ (Set.range g) : Set K) := by
      rw [← Finsupp.range_linearCombination]; rfl
    unfold DenseRange; rw [this]; exact hg
  refine ⟨(LinearEquiv.refl ℂ (ι →₀ ℂ)).extendOfIsometry Lf Lg df dg hn, fun i => ?_⟩
  have := (LinearEquiv.refl ℂ (ι →₀ ℂ)).extendOfIsometry_eq Lf Lg df dg hn (Finsupp.single i 1)
  simpa [Lf, Lg] using this

end P53F

namespace P53F

open QAlgorithms.RealRegisters (Hilbert)
open Filter Topology

/-! ### extensionality on total families -/

lemma clm_ext {H F ι : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : ι → H) (hf : Dense (Submodule.span ℂ (Set.range f) : Set H)) (A B : H →L[ℂ] F)
    (h : ∀ i, A (f i) = B (f i)) : A = B := by
  refine ContinuousLinearMap.ext_on hf ?_
  rintro _ ⟨i, rfl⟩; exact h i

lemma inner_ext {H H' K K' ι κ : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup H'] [NormedSpace ℂ H']
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
    (f : ι → H) (hf : Dense (Submodule.span ℂ (Set.range f) : Set H))
    (g : κ → H') (hg : Dense (Submodule.span ℂ (Set.range g) : Set H'))
    (T1 : H →L[ℂ] K) (T2 : H' →L[ℂ] K) (S1 : H →L[ℂ] K') (S2 : H' →L[ℂ] K')
    (h : ∀ i j, inner ℂ (T1 (f i)) (T2 (g j)) = inner ℂ (S1 (f i)) (S2 (g j))) (u : H) (v : H') :
    inner ℂ (T1 u) (T2 v) = inner ℂ (S1 u) (S2 v) := by
  have h1 : ∀ i, ∀ v, inner ℂ (T1 (f i)) (T2 v) = inner ℂ (S1 (f i)) (S2 v) := by
    intro i v
    have := clm_ext g hg ((innerSL ℂ (T1 (f i))).comp T2) ((innerSL ℂ (S1 (f i))).comp S2)
      (fun j => by simpa using h i j)
    simpa using congrArg (fun A => A v) this
  have h2 : ∀ u, inner ℂ (T2 v) (T1 u) = inner ℂ (S2 v) (S1 u) := by
    intro u
    have := clm_ext f hf ((innerSL ℂ (T2 v)).comp T1) ((innerSL ℂ (S2 v)).comp S1)
      (fun j => by
        have := congrArg conj (h1 j v)
        rw [inner_conj_symm, inner_conj_symm] at this
        simpa using this)
    simpa using congrArg (fun A => A u) this
  rw [← inner_conj_symm, h2, inner_conj_symm]

/-! ### coherent vectors depend holomorphically on the amplitude -/

lemma ket_expand (v : Fock) : HasSum (fun n => v n • (ket n : Fock)) v := by
  refine (lp.hasSum_single (by norm_num) v).congr_fun fun n => ?_
  unfold ket; rw [← lp.single_smul]; simp

lemma summable_sqrt (R : ℝ) (hR : 0 ≤ R) : Summable fun n : ℕ => R ^ n / Real.sqrt (n.factorial : ℝ) := by
  have h1 := (Real.summable_pow_div_factorial (2 * R ^ 2)).add (summable_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num))
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h1
  set p := (2 * R ^ 2) ^ n / (n.factorial : ℝ)
  set q := (1 / 2 : ℝ) ^ n
  have hp : 0 ≤ p := by positivity
  have hq : 0 ≤ q := by positivity
  have e : (R ^ n / Real.sqrt (n.factorial : ℝ)) ^ 2 = p * q := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    simp only [p, q]
    rw [div_mul_eq_mul_div, ← mul_pow]
    congr 1
    rw [show 2 * R ^ 2 * (1 / 2) = R ^ 2 by ring]; ring
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [e]; nlinarith

lemma Ev_diff : Differentiable ℂ Ev := by
  have e : Ev = fun x => ∑' n, ec x n • (ket n : Fock) := by
    ext1 x; exact (ket_expand (Ev x)).tsum_eq.symm
  rw [e]
  intro x
  have h : DifferentiableOn ℂ (fun x => ∑' n, ec x n • (ket n : Fock)) (Metric.ball 0 (‖x‖ + 1)) := by
    refine Complex.differentiableOn_tsum_of_summable_norm (summable_sqrt (‖x‖ + 1) (by positivity)) (fun n => ?_)
      Metric.isOpen_ball (fun n w hw => ?_)
    · refine Differentiable.differentiableOn ?_
      unfold ec; fun_prop
    · rw [norm_smul, ket_norm, mul_one, ec, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (fact_pos n)]
      have : ‖w‖ ≤ ‖x‖ + 1 := by simpa using (mem_ball_zero_iff.mp hw).le
      have := fact_pos n
      gcongr
  exact (h x (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds (by simp))

lemma entire_zero (f : ℂ → ℂ) (hf : Differentiable ℂ f) (h : ∀ r : ℝ, f r = 0) (z : ℂ) : f z = 0 := by
  have h1 : AnalyticOnNhd ℂ f Set.univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  have h2 : AnalyticOnNhd ℂ (fun _ : ℂ => (0:ℂ)) Set.univ := analyticOnNhd_const
  have h3 : ∃ᶠ w in 𝓝[≠] (0:ℂ), f w = 0 := by
    have t : Tendsto (fun n : ℕ => (((1:ℝ) / ((n:ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (0:ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa [Function.comp_def] using this
      · have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
        exact this.ne'
    exact t.frequently (Frequently.of_forall fun n => h _)
  exact congrFun (h1.eq_of_frequently_eq h2 h3) z

lemma pol_bilin (B : Fock →L[ℂ] Fock →L[ℂ] ℂ) (h : ∀ a : ℂ, B (Ev a) (Ev (conj a)) = 0) (x y : ℂ) :
    B (Ev x) (Ev y) = 0 := by
  have d1 : ∀ t : ℂ, Differentiable ℂ fun s : ℂ => B (Ev (s + Complex.I * t)) (Ev (s - Complex.I * t)) := by
    intro t
    have a1 : Differentiable ℂ fun s : ℂ => Ev (s + Complex.I * t) := Ev_diff.comp (by fun_prop)
    have a2 : Differentiable ℂ fun s : ℂ => Ev (s - Complex.I * t) := Ev_diff.comp (by fun_prop)
    exact (B.differentiable.comp a1).clm_apply a2
  have d2 : ∀ s : ℂ, Differentiable ℂ fun t : ℂ => B (Ev (s + Complex.I * t)) (Ev (s - Complex.I * t)) := by
    intro s
    have a1 : Differentiable ℂ fun t : ℂ => Ev (s + Complex.I * t) := Ev_diff.comp (by fun_prop)
    have a2 : Differentiable ℂ fun t : ℂ => Ev (s - Complex.I * t) := Ev_diff.comp (by fun_prop)
    exact (B.differentiable.comp a1).clm_apply a2
  have s1 : ∀ (t : ℝ) (s : ℂ), B (Ev (s + Complex.I * t)) (Ev (s - Complex.I * t)) = 0 := by
    intro t
    refine entire_zero _ (d1 t) fun r => ?_
    have := h (r + Complex.I * t)
    rwa [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, neg_mul,
      ← sub_eq_add_neg] at this
  have s2 : ∀ (s t : ℂ), B (Ev (s + Complex.I * t)) (Ev (s - Complex.I * t)) = 0 :=
    fun s => entire_zero _ (d2 s) fun r => s1 r s
  have := s2 ((x + y) / 2) ((x - y) / (2 * Complex.I))
  have e : Complex.I * ((x - y) / (2 * Complex.I)) = (x - y) / 2 := by
    field_simp
  rw [e] at this
  convert this using 3 <;> ring_nf

/-- coordinatewise conjugation -/
def Cst : Fock →L⋆[ℂ] Fock :=
  ((starₗᵢ ℂ : Fock ≃ₗᵢ⋆[ℂ] Fock).toContinuousLinearEquiv : Fock →L⋆[ℂ] Fock)

lemma Cst_apply (v : Fock) (n : ℕ) : Cst v n = conj (v n) := rfl

lemma Cst_Ev (x : ℂ) : Cst (Ev x) = Ev (conj x) := by
  ext n; rw [Cst_apply, Ev_apply, Ev_apply, ec, ec, map_div₀, map_pow, Complex.conj_ofReal]

/-- the bilinear form attached to two operators -/
def bform {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (T1 T2 : Fock →L[ℂ] K) :
    Fock →L[ℂ] Fock →L[ℂ] ℂ :=
  ((ContinuousLinearMap.compL ℂ Fock K ℂ).flip T2).comp ((innerSL ℂ (E := K)).comp (T1.comp Cst))

lemma bform_apply {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (T1 T2 : Fock →L[ℂ] K)
    (u v : Fock) : bform T1 T2 u v = inner ℂ (T1 (Cst u)) (T2 v) := rfl

/-- sesquilinear forms are determined by their coherent diagonal -/
lemma pol_inner {K K' : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] (T1 T2 : Fock →L[ℂ] K) (S1 S2 : Fock →L[ℂ] K')
    (h : ∀ a : ℂ, inner ℂ (T1 (Ev a)) (T2 (Ev a)) = inner ℂ (S1 (Ev a)) (S2 (Ev a))) (u v : Fock) :
    inner ℂ (T1 u) (T2 v) = inner ℂ (S1 u) (S2 v) := by
  refine inner_ext Ev dense_Ev Ev dense_Ev T1 T2 S1 S2 (fun x y => ?_) u v
  have := pol_bilin (bform T1 T2 - bform S1 S2) (fun a => by
    have h' := h (conj a)
    simp only [sub_apply, bform_apply, Cst_Ev, h', sub_self]) (conj x) y
  simp only [sub_apply, bform_apply, Cst_Ev, Complex.conj_conj] at this
  exact sub_eq_zero.mp this

/-! ### displacement operators -/

def dv (z b : ℂ) : Fock := Complex.exp (-(Complex.normSq z : ℂ) / 2 - conj z * b) • Ev (b + z)

lemma nsq (z : ℂ) : (Complex.normSq z : ℂ) = conj z * z := by rw [Complex.normSq_eq_conj_mul_self]

lemma dv_gram (z a b : ℂ) : inner ℂ (Ev a) (Ev b) = inner ℂ (dv z a) (dv z b) := by
  rw [dv, dv, inner_smul_left, inner_smul_right, inner_Ev, inner_Ev, ← Complex.exp_conj, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  simp only [map_sub, map_div₀, map_neg, map_mul, map_add, Complex.conj_conj, nsq,
    map_ofNat]
  ring

lemma dv_dense (z : ℂ) : Dense (Submodule.span ℂ (Set.range (dv z)) : Set Fock) := by
  refine dense_of_total _ fun v hv => total_Ev v fun x => ?_
  have := hv (x - z)
  rw [dv, inner_smul_left, sub_add_cancel] at this
  exact (mul_eq_zero.mp this).resolve_left (by simp [Complex.exp_ne_zero])

def Dz (z : ℂ) : Fock ≃ₗᵢ[ℂ] Fock := Classical.choose (gram_iso Ev (dv z) dense_Ev (dv_dense z) (dv_gram z))

lemma Dz_Ev (z b : ℂ) : Dz z (Ev b) = dv z b :=
  Classical.choose_spec (gram_iso Ev (dv z) dense_Ev (dv_dense z) (dv_gram z)) b

def Dc (z : ℂ) : FockOperator := ((Dz z).toContinuousLinearEquiv : Fock →L[ℂ] Fock)

lemma Dc_apply (z : ℂ) (u : Fock) : Dc z u = Dz z u := rfl

lemma Dz_neg (z : ℂ) (u : Fock) : Dz (-z) (Dz z u) = u := by
  have : (Dc (-z)).comp (Dc z) = ContinuousLinearMap.id ℂ Fock := by
    refine clm_ext Ev dense_Ev _ _ fun b => ?_
    simp only [ContinuousLinearMap.comp_apply, Dc_apply, ContinuousLinearMap.id_apply, Dz_Ev, dv, map_smul,
      smul_smul, ← Complex.exp_add]
    rw [add_neg_cancel_right]
    rw [show (-(Complex.normSq z : ℂ) / 2 - conj z * b + (-(Complex.normSq (-z) : ℂ) / 2 - conj (-z) * (b + z))) = 0 by
      rw [Complex.normSq_neg, nsq, map_neg]; ring]
    simp
  exact congrArg (fun A => A u) this

lemma Dz_inner (z : ℂ) (u v : Fock) : inner ℂ u (Dz z v) = inner ℂ (Dz (-z) u) v := by
  rw [← (Dz (-z)).inner_map_map u, Dz_neg]

lemma hasSum_shift (w : ℂ) (j : ℕ) (b : ℂ) :
    HasSum (fun n : ℕ => if j ≤ n then b ^ n * w ^ (n - j) / ((n - j).factorial : ℂ) else 0)
      (b ^ j * Complex.exp (w * b)) := by
  have h := (hasSum_exp (w * b)).mul_left (b ^ j)
  have h2 := (hasSum_nat_add_iff (f := fun n : ℕ => if j ≤ n then b ^ n * w ^ (n - j) / ((n - j).factorial : ℂ) else 0)
    (g := b ^ j * Complex.exp (w * b)) j).mp (h.congr_fun fun n => by
      simp only [le_add_iff_nonneg_left, zero_le, if_true, Nat.add_sub_cancel]
      rw [pow_add, mul_pow]; ring)
  rw [Finset.sum_eq_zero, add_zero] at h2
  · exact h2
  · intro i hi
    rw [if_neg]; simpa using hi

lemma dm_hasSum (z b : ℂ) (m : ℕ) :
    HasSum (fun n => ec b n * displacementMatrix z m n) (dv z b m) := by
  have h : HasSum (fun n : ℕ => (Real.exp (-Complex.normSq z / 2) : ℂ) * (Real.sqrt (m.factorial : ℝ) : ℂ) *
      ∑ j ∈ Finset.range (m + 1), z ^ (m - j) / ((j.factorial : ℂ) * ((m - j).factorial : ℂ)) *
        (if j ≤ n then b ^ n * (-conj z) ^ (n - j) / ((n - j).factorial : ℂ) else 0))
      ((Real.exp (-Complex.normSq z / 2) : ℂ) * (Real.sqrt (m.factorial : ℝ) : ℂ) *
      ∑ j ∈ Finset.range (m + 1), z ^ (m - j) / ((j.factorial : ℂ) * ((m - j).factorial : ℂ)) *
        (b ^ j * Complex.exp (-conj z * b))) :=
    (hasSum_sum fun j _ => (hasSum_shift (-conj z) j b).mul_left _).mul_left _
  convert h using 1
  · ext n
    have e0 : (Finset.range (m + 1)).filter (fun j => j ≤ n) = Finset.range (min m n + 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    have e : ∑ j ∈ Finset.range (m + 1), z ^ (m - j) / ((j.factorial : ℂ) * ((m - j).factorial : ℂ)) *
        (if j ≤ n then b ^ n * (-conj z) ^ (n - j) / ((n - j).factorial : ℂ) else 0) =
        ∑ j ∈ Finset.range (min m n + 1), z ^ (m - j) / ((j.factorial : ℂ) * ((m - j).factorial : ℂ)) *
          (b ^ n * (-conj z) ^ (n - j) / ((n - j).factorial : ℂ)) := by
      rw [← e0, Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [e, displacementMatrix, ec, Real.sqrt_mul (by positivity)]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := fact_ne n
    simp only [Complex.star_def]
    field_simp
  · have e : ∑ j ∈ Finset.range (m + 1), z ^ (m - j) / ((j.factorial : ℂ) * ((m - j).factorial : ℂ)) *
        (b ^ j * Complex.exp (-conj z * b)) = (b + z) ^ m / (m.factorial : ℂ) * Complex.exp (-conj z * b) := by
      rw [add_pow, Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ m := by simpa [Nat.lt_succ_iff] using hj
      rw [Nat.cast_choose ℂ hj']
      have h1 : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
      field_simp
    rw [e, dv, lp.coeFn_smul, Pi.smul_apply, Ev_apply, ec, smul_eq_mul,
      show (-(Complex.normSq z : ℂ) / 2 - conj z * b) = ((-Complex.normSq z / 2 : ℝ) : ℂ) + -conj z * b by push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp, ← fact_sq m]
    have := fact_ne m
    field_simp

lemma Dz_matrix (z : ℂ) : HasFockMatrix (Dc z) (displacementMatrix z) := by
  intro m n
  rw [fockKet_eq]
  have key : (fun n => (Dz z (ket n) m - displacementMatrix z m n) / (Real.sqrt (n.factorial : ℝ) : ℂ)) = 0 := by
    apply ps_unique
    intro b
    have h1 : HasSum (fun n => ec b n * (Dz z (ket n) m)) (dv z b m) := by
      have := ((innerSL ℂ (ket m : Fock)).comp (Dc z)).hasSum (ket_expand (Ev b))
      have e : ((innerSL ℂ (ket m : Fock)).comp (Dc z)) (Ev b) = dv z b m := by
        rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_ket, Dc_apply, Dz_Ev]
      rw [e] at this
      refine this.congr_fun fun n => ?_
      rw [map_smul, ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_ket, Dc_apply, smul_eq_mul]
      rfl
    have h2 := h1.sub (dm_hasSum z b m)
    rw [sub_self] at h2
    refine h2.congr_fun fun n => ?_
    rw [ec]; ring
  have := congrFun key n
  simp only [Pi.zero_apply, div_eq_zero_iff, fact_ne, or_false] at this
  exact sub_eq_zero.mp this

lemma opm_eq (K : ℕ → ℕ → ℂ) (A : FockOperator) (h : HasFockMatrix A K) : operatorOfMatrix K = A := by
  have h1 : HasFockMatrix (operatorOfMatrix K) K := by
    unfold operatorOfMatrix; rw [dif_pos ⟨A, h⟩]; exact Classical.choose_spec (⟨A, h⟩ : ∃ A, HasFockMatrix A K)
  refine clm_ext ket dense_ket _ _ fun n => ?_
  ext m
  rw [← fockKet_eq, h1, h]

lemma displacement_eq (z : ℂ) : displacement z = Dc z := opm_eq _ _ (Dz_matrix z)

lemma Dc_adjoint (z : ℂ) : ContinuousLinearMap.adjoint (Dc z) = Dc (-z) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  rw [Dc_apply, Dc_apply, Dz_inner]

end P53F

namespace P53F

open QAlgorithms.RealRegisters (Hilbert)
open Filter Topology

lemma swap_sum {I J : Type} (a : I × J → ℝ) (a0 : ∀ x, 0 ≤ a x) (l : I → ℝ) (s : ℝ)
    (h1 : ∀ i, HasSum (fun j => a (i, j)) (l i)) (hl : HasSum l s) :
    HasSum a s ∧ (∀ j, Summable fun i => a (i, j)) ∧ HasSum (fun j => ∑' i, a (i, j)) s := by
  have hs : Summable a := by
    rw [summable_prod_of_nonneg a0]
    refine ⟨fun i => (h1 i).summable, ?_⟩
    simp_rw [(h1 _).tsum_eq]; exact hl.summable
  have h2 : HasSum a s := by
    have := hs.hasSum.prod_fiberwise h1
    rw [← this.unique hl]; exact hs.hasSum
  have hs' : HasSum (fun x : J × I => a (x.2, x.1)) s := (Equiv.prodComm J I).hasSum_iff.mpr h2
  have h3 : ∀ j, Summable fun i => a (i, j) := fun j => hs'.summable.prod_factor j
  exact ⟨h2, h3, hs'.prod_fiberwise fun j => (h3 j).hasSum⟩

lemma dens (l : ℕ → ℝ) (l0 : ∀ k, 0 ≤ l k) (hl : HasSum l 1) (f : ℕ → Fock) (hf : ∀ k, ‖f k‖ = 1) :
    ∃ X : FockOperator, IsDensity X ∧
      HasSum (fun k => (l k : ℂ) • InnerProductSpace.rankOne ℂ (f k) (f k)) X ∧
      ∀ u v, HasSum (fun k => (l k : ℂ) * (inner ℂ (f k) v * inner ℂ u (f k))) (inner ℂ u (X v)) := by
  have hs : Summable (fun k => (l k : ℂ) • InnerProductSpace.rankOne ℂ (f k) (f k)) := by
    refine Summable.of_norm (hl.summable.congr fun k => ?_)
    rw [norm_smul, InnerProductSpace.norm_rankOne, hf, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (l0 k)]
    ring
  obtain ⟨X, hX⟩ := hs
  have he : ∀ u v, HasSum (fun k => (l k : ℂ) * (inner ℂ (f k) v * inner ℂ u (f k))) (inner ℂ u (X v)) := by
    intro u v
    refine (((innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ Fock v)).hasSum hX).congr_fun fun k => ?_
    simp
  refine ⟨X, ⟨⟨fun k => (l k : ℂ) • f k, f, ?_, ?_⟩, ?_, ?_, ?_⟩, hX, he⟩
  · refine hl.summable.congr fun k => ?_
    rw [norm_smul, hf, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (l0 k)]; ring
  · refine hX.congr_fun fun k => ?_
    rw [map_smul]; rfl
  · symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro u v
    have h1 := Complex.hasSum_conj'.mpr (he v u)
    rw [inner_conj_symm] at h1
    refine h1.unique ((he u v).congr_fun fun k => ?_)
    rw [map_mul, map_mul, inner_conj_symm, inner_conj_symm, Complex.conj_ofReal]
    ring
  · intro u
    refine HasSum.nonneg (fun k => ?_) (Complex.hasSum_re (he u u))
    rw [← inner_conj_symm (f k) u, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (l0 k) (Complex.normSq_nonneg _)
  · have hsw := swap_sum (fun x : ℕ × ℕ => l x.1 * ‖f x.1 x.2‖ ^ 2) (fun x => mul_nonneg (l0 _) (by positivity)) l 1
      (fun k => by
        have := ((sq_summable (f k)).hasSum).mul_left (l k)
        rw [← norm_sq, hf] at this
        simpa using this) hl
    have e : ∀ n, X (fockKet n) n = ((∑' k, l k * ‖f k n‖ ^ 2 : ℝ) : ℂ) := by
      intro n
      rw [fockKet_eq, ← inner_ket n (X (ket n))]
      refine (he _ _).unique ?_
      refine (Complex.hasSum_ofReal.mpr (hsw.2.1 n).hasSum).congr_fun fun k => ?_
      rw [inner_ket, ← inner_conj_symm, inner_ket, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      push_cast; ring
    have h3 : HasSum (fun n => X (fockKet n) n) 1 := by
      have h4 := Complex.hasSum_ofReal.mpr hsw.2.2
      rw [Complex.ofReal_one] at h4
      exact h4.congr_fun e
    exact ⟨h3.summable, h3.tsum_eq⟩

/-! ### thermal and displaced thermal states -/

lemma Dp (P : CoherentHeterodyneParameters) : 0 < 2 + P.delta := by linarith [P.delta_nonneg]

def th (P : CoherentHeterodyneParameters) (k : ℕ) : ℝ := 2 / (2 + P.delta) * (P.delta / (2 + P.delta)) ^ k

lemma th_nonneg (P : CoherentHeterodyneParameters) (k : ℕ) : 0 ≤ th P k := by
  have := Dp P
  have := P.delta_nonneg
  unfold th; positivity

lemma th_sum (P : CoherentHeterodyneParameters) : HasSum (th P) 1 := by
  have h := Dp P
  have h0 := P.delta_nonneg
  have := (hasSum_geometric_of_lt_one (r := P.delta / (2 + P.delta)) (by positivity)
    (by rw [div_lt_one h]; linarith)).mul_left (2 / (2 + P.delta))
  have e : 2 / (2 + P.delta) * (1 - P.delta / (2 + P.delta))⁻¹ = 1 := by
    have : 1 - P.delta / (2 + P.delta) = 2 / (2 + P.delta) := by field_simp; ring
    rw [this]; exact mul_inv_cancel₀ (by positivity)
  rw [e] at this; exact this

lemma thermal (P : CoherentHeterodyneParameters) :
    HasFockMatrix (thermalDensity (1 + P.delta)) (thermalMatrix (1 + P.delta)) ∧
    IsDensity (thermalDensity (1 + P.delta)) ∧
    ∀ u v, HasSum (fun k => (th P k : ℂ) * (inner ℂ (ket k : Fock) v * inner ℂ u (ket k : Fock)))
      (inner ℂ u (thermalDensity (1 + P.delta) v)) := by
  obtain ⟨X, h1, -, h3⟩ := dens (th P) (th_nonneg P) (th_sum P) ket ket_norm
  have hm : HasFockMatrix X (thermalMatrix (1 + P.delta)) := by
    intro m n
    rw [fockKet_eq, ← inner_ket m (X (ket n))]
    refine (h3 _ _).unique ?_
    have := hasSum_single (f := fun k => (th P k : ℂ) * (inner ℂ (ket k : Fock) (ket n) * inner ℂ (ket m : Fock) (ket k : Fock))) n
      (fun k hk => by rw [inner_ket, ket_apply, if_neg hk]; ring)
    convert this using 1
    rw [inner_ket, inner_ket, ket_apply, ket_apply, if_pos rfl, thermalMatrix, th]
    split_ifs
    · rw [show (1 + P.delta + 1) = 2 + P.delta by ring, show 1 + P.delta - 1 = P.delta by ring]; simp
    · simp
  have e : thermalDensity (1 + P.delta) = X := opm_eq _ _ hm
  rw [e]
  exact ⟨hm, h1, h3⟩

lemma Dz_ket_norm (z : ℂ) (k : ℕ) : ‖Dz z (ket k)‖ = 1 := by rw [LinearIsometryEquiv.norm_map, ket_norm]

lemma received (P : CoherentHeterodyneParameters) (alpha : ℂ) :
    IsDensity (receivedState P alpha) ∧
    ∀ u v, HasSum (fun k => (th P k : ℂ) * (inner ℂ (Dz ((Real.sqrt P.eta : ℂ) * alpha) (ket k)) v *
        inner ℂ u (Dz ((Real.sqrt P.eta : ℂ) * alpha) (ket k))))
      (inner ℂ u (receivedState P alpha v)) := by
  set z := (Real.sqrt P.eta : ℂ) * alpha with hz
  obtain ⟨X, h1, -, h3⟩ := dens (th P) (th_nonneg P) (th_sum P) (fun k => Dz z (ket k)) (Dz_ket_norm z)
  have e : receivedState P alpha = X := by
    ext1 v
    refine ext_inner_left ℂ fun u => ?_
    refine HasSum.unique ?_ (h3 u v)
    unfold receivedState
    simp only
    rw [← hz, displacement_eq, Dc_adjoint, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      Dc_apply, Dc_apply, Dz_inner]
    refine ((thermal P).2.2 (Dz (-z) u) (Dz (-z) v)).congr_fun fun k => ?_
    rw [Dz_inner, ← inner_conj_symm (Dz z (ket k)) v, Dz_inner, inner_conj_symm]
  rw [e]; exact ⟨h1, h3⟩

lemma received_Ev (P : CoherentHeterodyneParameters) (alpha a b z : ℂ) (hz : z = (Real.sqrt P.eta : ℂ) * alpha) :
    inner ℂ (Ev a) (receivedState P alpha (Ev b)) = ((2 / (2 + P.delta) : ℝ) : ℂ) *
      Complex.exp (-(conj z * z) + conj z * b + z * conj a +
        ((P.delta / (2 + P.delta) : ℝ) : ℂ) * ((conj a - conj z) * (b - z))) := by
  have h := (received P alpha).2 (Ev a) (Ev b)
  rw [← hz] at h
  refine h.unique ?_
  have h2 := (hasSum_exp (((P.delta / (2 + P.delta) : ℝ) : ℂ) * ((conj a - conj z) * (b - z)))).mul_left
    (((2 / (2 + P.delta) : ℝ) : ℂ) * Complex.exp (-(conj z * z) + conj z * b + z * conj a))
  rw [mul_assoc, ← Complex.exp_add] at h2
  refine h2.congr_fun fun k => ?_
  have e1 : ∀ c : ℂ, inner ℂ (Dz z (ket k)) (Ev c) = Complex.exp (-(conj z * z) / 2 + conj z * c) * ec (c - z) k := by
    intro c
    rw [← inner_conj_symm, Dz_inner, inner_conj_symm, inner_ket, Dz_Ev, dv, lp.coeFn_smul, Pi.smul_apply,
      Ev_apply, smul_eq_mul, Complex.normSq_neg, nsq, map_neg]
    congr 2; ring
  rw [e1, ← inner_conj_symm, e1, map_mul, ← Complex.exp_conj]
  have e2 : Complex.exp (-(conj z * z) + conj z * b + z * conj a) =
      Complex.exp (-(conj z * z) / 2 + conj z * b) * Complex.exp (conj (-(conj z * z) / 2 + conj z * a)) := by
    rw [← Complex.exp_add]; congr 1
    simp only [map_add, map_div₀, map_neg, map_mul, Complex.conj_conj, map_ofNat]
    ring
  have e3 : ec (b - z) k * conj (ec (a - z) k) = ((conj a - conj z) * (b - z)) ^ k / (k.factorial : ℂ) := by
    simp only [ec, map_div₀, map_pow, Complex.conj_ofReal, map_sub]
    rw [div_mul_div_comm, fact_sq, mul_pow]; ring
  have e4 : (th P k : ℂ) = ((2 / (2 + P.delta) : ℝ) : ℂ) * ((P.delta / (2 + P.delta) : ℝ) : ℂ) ^ k := by
    rw [th]; push_cast; ring
  rw [e2, e4]
  calc _ = ((2 / (2 + P.delta) : ℝ) : ℂ) * ((P.delta / (2 + P.delta) : ℝ) : ℂ) ^ k *
      (Complex.exp (-(conj z * z) / 2 + conj z * b) * Complex.exp (conj (-(conj z * z) / 2 + conj z * a))) *
        (ec (b - z) k * conj (ec (a - z) k)) := by ring
    _ = _ := by rw [e3, mul_pow (((P.delta / (2 + P.delta) : ℝ) : ℂ))]; ring

lemma husimi_val (P : CoherentHeterodyneParameters) (alpha beta : ℂ) :
    inner ℂ (coherentKet beta) (receivedState P alpha (coherentKet beta)) =
      ((Real.pi * heterodyneDensity P alpha beta : ℝ) : ℂ) := by
  have hD := Dp P
  set z := (Real.sqrt P.eta : ℂ) * alpha with hz
  rw [coh_eq, map_smul, inner_smul_left, inner_smul_right, received_Ev P alpha _ _ z hz, Complex.conj_ofReal,
    heterodyneDensity, ← hz]
  have e : Real.pi * (2 / (Real.pi * (2 + P.delta)) * Real.exp (-2 * Complex.normSq (beta - z) / (2 + P.delta))) =
      2 / (2 + P.delta) * Real.exp (-2 * Complex.normSq (beta - z) / (2 + P.delta)) := by
    field_simp
  rw [e]
  have hc : ((2 + P.delta : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have e2 : (Real.exp (-2 * Complex.normSq (beta - z) / (2 + P.delta)) : ℂ) =
      (Real.exp (-Complex.normSq beta / 2) : ℂ) * ((Real.exp (-Complex.normSq beta / 2) : ℂ) *
      Complex.exp (-(conj z * z) + conj z * beta + z * conj beta +
        ((P.delta / (2 + P.delta) : ℝ) : ℂ) * ((conj beta - conj z) * (beta - z)))) := by
    rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast at hc ⊢
    rw [nsq, nsq, map_sub]
    field_simp
    ring
  rw [Complex.ofReal_mul, e2]; ring

/-! ### Gaussian integrals -/

def pd (P : CoherentHeterodyneParameters) (c x : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal c (Real.toNNReal ((2 + P.delta) / 4)) x

lemma vv (P : CoherentHeterodyneParameters) : ((Real.toNNReal ((2 + P.delta) / 4) : NNReal) : ℝ) = (2 + P.delta) / 4 :=
  Real.coe_toNNReal _ (by linarith [Dp P])

lemma vne (P : CoherentHeterodyneParameters) : Real.toNNReal ((2 + P.delta) / 4) ≠ 0 := by
  have := Dp P
  rw [Ne, Real.toNNReal_eq_zero, not_le]; positivity

lemma pd_int (P : CoherentHeterodyneParameters) (c : ℝ) : Integrable (pd P c) :=
  ProbabilityTheory.integrable_gaussianPDFReal _ _

lemma pd_one (P : CoherentHeterodyneParameters) (c : ℝ) : ∫ x, pd P c x = 1 :=
  ProbabilityTheory.integral_gaussianPDFReal_eq_one _ (vne P)

lemma pd_sq (P : CoherentHeterodyneParameters) (c : ℝ) :
    Integrable (fun x => (x - c) ^ 2 * pd P c x) ∧ ∫ x, (x - c) ^ 2 * pd P c x = (2 + P.delta) / 4 := by
  set v := Real.toNNReal ((2 + P.delta) / 4) with hv
  have h1 : Integrable (fun x : ℝ => (x - c) ^ 2) (ProbabilityTheory.gaussianReal c v) := by
    have := (ProbabilityTheory.memLp_id_gaussianReal (μ := c) (v := v) 2)
    have h2 := (this.sub (memLp_const c)).integrable_sq
    simpa using h2
  have h3 : ∫ x, (x - c) ^ 2 ∂(ProbabilityTheory.gaussianReal c v) = v := by
    have := ProbabilityTheory.variance_fun_id_gaussianReal (μ := c) (v := v)
    rw [ProbabilityTheory.variance_eq_integral (by fun_prop), ProbabilityTheory.integral_id_gaussianReal] at this
    exact this
  constructor
  · rw [ProbabilityTheory.gaussianReal_of_var_ne_zero _ (vne P),
      integrable_withDensity_iff_integrable_smul' (ProbabilityTheory.measurable_gaussianPDF _ _)
        (Filter.Eventually.of_forall fun x => ProbabilityTheory.gaussianPDF_lt_top)] at h1
    refine h1.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [ProbabilityTheory.toReal_gaussianPDF, smul_eq_mul, pd]
    ring
  · rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul (vne P)] at h3
    rw [← vv P, ← h3]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul, pd]
    ring

lemma het_prod (P : CoherentHeterodyneParameters) (alpha beta : ℂ) :
    heterodyneDensity P alpha beta =
      pd P (Real.sqrt P.eta * alpha.re) beta.re * pd P (Real.sqrt P.eta * alpha.im) beta.im := by
  have hD := Dp P
  unfold pd ProbabilityTheory.gaussianPDFReal
  rw [vv, heterodyneDensity]
  have h : (Real.sqrt (2 * Real.pi * ((2 + P.delta) / 4)))⁻¹ * (Real.sqrt (2 * Real.pi * ((2 + P.delta) / 4)))⁻¹ =
      2 / (Real.pi * (2 + P.delta)) := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]; field_simp; norm_num
  rw [← h, mul_mul_mul_comm, ← Real.exp_add]
  congr 2
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  field_simp
  ring

lemma int_prod (f g : ℝ → ℝ) (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun b : ℂ => f b.re * g b.im) ∧ ∫ b : ℂ, f b.re * g b.im = (∫ x, f x) * ∫ y, g y := by
  have mp := Complex.volume_preserving_equiv_real_prod
  have h := hf.mul_prod hg
  constructor
  · exact (mp.integrable_comp_emb Complex.measurableEquivRealProd.measurableEmbedding).mpr h
  · rw [← integral_prod_mul]
    exact mp.integral_comp Complex.measurableEquivRealProd.measurableEmbedding (fun z : ℝ × ℝ => f z.1 * g z.2)

end P53F

namespace P53F

open QAlgorithms.RealRegisters (Hilbert)
open Filter Topology

/-! ### partial contraction of the first register -/

lemma slice_aux {K : Type} (W : Hilbert (ℕ × K)) :
    (∀ k, Summable fun n => ‖W (n, k)‖ ^ 2) ∧ HasSum (fun k => ∑' n, ‖W (n, k)‖ ^ 2) (‖W‖ ^ 2) := by
  have h := sq_summable W
  have h' : HasSum (fun x : K × ℕ => ‖W (x.2, x.1)‖ ^ 2) (‖W‖ ^ 2) := by
    rw [norm_sq]; exact (Equiv.prodComm K ℕ).hasSum_iff.mpr h.hasSum
  have h2 : ∀ k, Summable fun n => ‖W (n, k)‖ ^ 2 := fun k => h'.summable.prod_factor k
  exact ⟨h2, h'.prod_fiberwise fun k => (h2 k).hasSum⟩

def slice {K : Type} (W : Hilbert (ℕ × K)) (k : K) : Fock := ⟨fun n => W (n, k), memlp2 _ ((slice_aux W).1 k)⟩

lemma slice_apply {K : Type} (W : Hilbert (ℕ × K)) (k : K) (n : ℕ) : slice W k n = W (n, k) := rfl

lemma slice_norm {K : Type} (W : Hilbert (ℕ × K)) : HasSum (fun k => ‖slice W k‖ ^ 2) (‖W‖ ^ 2) := by
  refine (slice_aux W).2.congr_fun fun k => ?_
  rw [norm_sq]; rfl

lemma Cst_norm (v : Fock) : ‖Cst v‖ = ‖v‖ := (starₗᵢ ℂ : Fock ≃ₗᵢ⋆[ℂ] Fock).norm_map v

lemma Cst_inner (a b : Fock) : inner ℂ (Cst a) (Cst b) = inner ℂ b a := by
  refine (lp.hasSum_inner (𝕜 := ℂ) (Cst a) (Cst b)).unique ?_
  refine (lp.hasSum_inner (𝕜 := ℂ) b a).congr_fun fun n => ?_
  change conj (b n) * conj (conj (a n)) = a n * conj (b n)
  rw [Complex.conj_conj, mul_comm]

lemma Cst_Cst (a : Fock) : Cst (Cst a) = a := by
  ext n; rw [Cst_apply, Cst_apply, Complex.conj_conj]

lemma Cst_ket (n : ℕ) : Cst (ket n) = ket n := by
  ext m; rw [Cst_apply, ket_apply]; split_ifs <;> simp

lemma con_bound {K : Type} (W : Hilbert (ℕ × K)) (c : Fock) (k : K) :
    ‖(inner ℂ (Cst c) (slice W k) : ℂ)‖ ^ 2 ≤ ‖c‖ ^ 2 * ‖slice W k‖ ^ 2 := by
  have := norm_inner_le_norm (𝕜 := ℂ) (Cst c) (slice W k)
  rw [Cst_norm] at this
  calc _ ≤ (‖c‖ * ‖slice W k‖) ^ 2 := by gcongr
    _ = _ := by ring

lemma con_summable {K : Type} (W : Hilbert (ℕ × K)) (c : Fock) :
    Summable fun k => ‖(inner ℂ (Cst c) (slice W k) : ℂ)‖ ^ 2 :=
  Summable.of_nonneg_of_le (fun _ => by positivity) (con_bound W c) ((slice_norm W).summable.mul_left _)

def con0 {K : Type} (W : Hilbert (ℕ × K)) (c : Fock) : Hilbert K :=
  ⟨fun k => inner ℂ (Cst c) (slice W k), memlp2 _ (con_summable W c)⟩

lemma con0_apply {K : Type} (W : Hilbert (ℕ × K)) (c : Fock) (k : K) :
    con0 W c k = inner ℂ (Cst c) (slice W k) := rfl

lemma con0_norm {K : Type} (W : Hilbert (ℕ × K)) (c : Fock) : ‖con0 W c‖ ≤ 1 * ‖W‖ * ‖c‖ := by
  have h : ‖con0 W c‖ ^ 2 ≤ (‖W‖ * ‖c‖) ^ 2 := by
    rw [norm_sq]
    have := hasSum_le (con_bound W c) (con_summable W c).hasSum ((slice_norm W).mul_left (‖c‖ ^ 2))
    calc _ ≤ _ := this
      _ = _ := by ring
  rw [one_mul]
  exact le_of_sq_le_sq h (by positivity)

/-- `(con W c)_k = ∑ₙ cₙ W_{n,k}` as a bounded bilinear map -/
def con {K : Type} : Hilbert (ℕ × K) →L[ℂ] Fock →L[ℂ] Hilbert K :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℂ (con0 (K := K))
    (fun W W' c => by
      ext k; rw [lp.coeFn_add, Pi.add_apply, con0_apply, con0_apply, con0_apply, ← inner_add_right]; rfl)
    (fun s W c => by
      ext k; rw [lp.coeFn_smul, Pi.smul_apply, con0_apply, con0_apply, smul_eq_mul, ← inner_smul_right]; rfl)
    (fun W c c' => by
      ext k; rw [lp.coeFn_add, Pi.add_apply, con0_apply, con0_apply, con0_apply, map_add, inner_add_left])
    (fun s W c => by
      ext k; rw [lp.coeFn_smul, Pi.smul_apply, con0_apply, con0_apply, smul_eq_mul, map_smulₛₗ, inner_smul_left,
        Complex.conj_conj])) 1 con0_norm

lemma con_apply {K : Type} (W : Hilbert (ℕ × K)) (c : Fock) (k : K) :
    con W c k = inner ℂ (Cst c) (slice W k) := rfl

lemma con_hasSum {K : Type} (W : Hilbert (ℕ × K)) (c : Fock) (k : K) :
    HasSum (fun n => c n * W (n, k)) (con W c k) := by
  rw [con_apply]
  refine (lp.hasSum_inner (𝕜 := ℂ) (Cst c) (slice W k)).congr_fun fun n => ?_
  change _ = W (n, k) * conj (conj (c n))
  rw [Complex.conj_conj, mul_comm]

lemma con_ket {K : Type} (W : Hilbert (ℕ × K)) (n : ℕ) (k : K) : con W (ket n) k = W (n, k) := by
  rw [con_apply, Cst_ket, inner_ket, slice_apply]

/-- the reduced state of a vector with prescribed partial-trace matrix -/
lemma con_reduced {K : Type} (W : Hilbert (ℕ × K)) (rho : FockOperator)
    (h : ∀ m n, (∑' k, W (m, k) * conj (W (n, k))) = rho (ket n) m) (c c' : Fock) :
    inner ℂ (con W c) (con W c') = inner ℂ (Cst (rho (Cst c))) c' := by
  refine inner_ext ket dense_ket ket dense_ket (con W) (con W) (Cst.comp (rho.comp Cst))
    (ContinuousLinearMap.id ℂ Fock) (fun n m => ?_) c c'
  change inner ℂ (con W (ket n)) (con W (ket m)) = inner ℂ (Cst (rho (Cst (ket n)))) (ket m)
  rw [Cst_ket, ← inner_conj_symm _ (ket m), inner_ket, Cst_apply, Complex.conj_conj, ← h,
    lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  change con W (ket m) k * conj (con W (ket n) k) = _
  rw [con_ket, con_ket]

/-! ### Eve's conditional vectors -/

variable {P : CoherentHeterodyneParameters}

lemma Cst_coh (b : ℂ) : Cst (coherentKet b) = coherentKet (conj b) := by
  rw [coh_eq, coh_eq, map_smulₛₗ, Cst_Ev, Complex.conj_ofReal, Complex.normSq_conj]

lemma branch_hasSum (V : GaussianAttack P) (alpha beta : ℂ) (k : ℕ) :
    HasSum (fun n : ℕ => conj (coherentKet beta n) * V.interaction (coherentKet alpha) (n, k))
      (con (V.interaction (coherentKet alpha)) (coherentKet (conj beta)) k) := by
  refine (con_hasSum _ _ _).congr_fun fun n => ?_
  rw [← Cst_coh, Cst_apply]

lemma branch_eq (V : GaussianAttack P) (alpha beta : ℂ) :
    eveBranch V alpha beta = con (V.interaction (coherentKet alpha)) (coherentKet (conj beta)) :=
  ovc_eq _ _ fun k => ((branch_hasSum V alpha beta k).tsum_eq).symm

lemma branch_apply (V : GaussianAttack P) (alpha beta : ℂ) (k : ℕ) :
    eveBranch V alpha beta k = branchCoefficient V alpha beta k := by
  rw [branch_eq]; exact ((branch_hasSum V alpha beta k).tsum_eq).symm

lemma reduced (V : GaussianAttack P) (alpha : ℂ) (c c' : Fock) :
    inner ℂ (con (V.interaction (coherentKet alpha)) c) (con (V.interaction (coherentKet alpha)) c') =
      inner ℂ (Cst (receivedState P alpha (Cst c))) c' :=
  con_reduced _ _ (fun m n => by rw [V.receiver, fockKet_eq]) c c'

lemma het_pos (P : CoherentHeterodyneParameters) (alpha beta : ℂ) : 0 < heterodyneDensity P alpha beta := by
  have := Dp P
  unfold heterodyneDensity; positivity

lemma branch_norm (V : GaussianAttack P) (alpha beta : ℂ) :
    ‖eveBranch V alpha beta‖ ^ 2 = Real.pi * heterodyneDensity P alpha beta := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (eveBranch V alpha beta)
  rw [branch_eq, reduced, ← Cst_coh, Cst_Cst, Cst_inner, husimi_val] at h
  rw [branch_eq, ← Cst_coh]
  refine (Complex.ofReal_injective ?_).symm
  rw [h]; push_cast; rfl

lemma branch_pos (V : GaussianAttack P) (alpha beta : ℂ) : 0 < ‖eveBranch V alpha beta‖ := by
  have h := branch_norm V alpha beta
  have h2 : 0 < Real.pi * heterodyneDensity P alpha beta := mul_pos Real.pi_pos (het_pos P _ _)
  rw [← h] at h2
  exact lt_of_le_of_ne (norm_nonneg _) (fun h0 => by rw [← h0] at h2; simp at h2)

lemma eve_norm (V : GaussianAttack P) (alpha beta : ℂ) : ‖eveVector V alpha beta‖ = 1 := by
  have h := branch_pos V alpha beta
  rw [eveVector, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h, inv_mul_cancel₀ h.ne']

lemma branch_same (V W : GaussianAttack P) (alpha beta : ℂ) :
    ‖eveBranch V alpha beta‖ = ‖eveBranch W alpha beta‖ := by
  have h : ‖eveBranch V alpha beta‖ ^ 2 = ‖eveBranch W alpha beta‖ ^ 2 := by rw [branch_norm, branch_norm]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

lemma Ev_coh (a : ℂ) : Ev a = (Real.exp (Complex.normSq a / 2) : ℂ) • coherentKet a := by
  rw [coh_eq, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, neg_div, add_neg_cancel]; simp

lemma cross (V W : GaussianAttack P) (u u' c c' : Fock) :
    inner ℂ (con (V.interaction u) c) (con (V.interaction u') c') =
      inner ℂ (con (W.interaction u) c) (con (W.interaction u') c') := by
  let T : GaussianAttack P → Fock → (Fock →L[ℂ] Fock) := fun V c =>
    ((con (K := ℕ)).flip c).comp V.interaction.toContinuousLinearMap
  refine pol_inner (T V c) (T V c') (T W c) (T W c') (fun a => ?_) u u'
  change inner ℂ (con (V.interaction (Ev a)) c) (con (V.interaction (Ev a)) c') =
    inner ℂ (con (W.interaction (Ev a)) c) (con (W.interaction (Ev a)) c')
  rw [Ev_coh]
  simp only [map_smul, smul_apply, inner_smul_left, inner_smul_right, reduced]

lemma eve_gram (V W : GaussianAttack P) (a b a' b' : ℂ) :
    inner ℂ (eveVector V a b) (eveVector V a' b') = inner ℂ (eveVector W a b) (eveVector W a' b') := by
  simp only [eveVector, inner_smul_left, inner_smul_right]
  rw [branch_same V W a b, branch_same V W a' b', branch_eq, branch_eq, branch_eq, branch_eq, cross V W]

lemma supp_dense (V : GaussianAttack P) : Dense (Submodule.span ℂ (Set.range fun z : ℂ × ℂ =>
    supportedVector V z.1 z.2) : Set (eveSupport V)) := by
  haveI : CompleteSpace (eveSupport V) := by unfold eveSupport; infer_instance
  refine dense_of_total _ fun v hv => ?_
  have h1 : (v : Fock) ∈ (Submodule.span ℂ (Set.range (fun z : ℂ × ℂ => eveVector V z.1 z.2)))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx => obtain ⟨z, rfl⟩ := hx; exact hv z
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
  rw [← Submodule.orthogonal_closure] at h1
  have h2 := (Submodule.mem_orthogonal _ _).mp h1 v v.2
  exact Subtype.ext (inner_self_eq_zero.mp h2)

end P53F

namespace P53F

open QAlgorithms.RealRegisters (Hilbert)
open Filter Topology

/-! ### two-mode coherent vectors -/

lemma E2_summable (a b : ℂ) : Summable fun x : ℕ × ℕ => ‖ec a x.1 * ec b x.2‖ ^ 2 := by
  simp_rw [norm_mul, mul_pow]
  exact (ec_summable a).mul_of_nonneg (ec_summable b) (fun _ => by positivity) (fun _ => by positivity)

def E2 (a b : ℂ) : Hilbert (ℕ × ℕ) := ⟨fun x => ec a x.1 * ec b x.2, memlp2 _ (E2_summable a b)⟩

lemma E2_apply (a b : ℂ) (k l : ℕ) : E2 a b (k, l) = ec a k * ec b l := rfl

lemma ec_conj (a : ℂ) (n : ℕ) : ec (conj a) n = conj (ec a n) := by
  simp only [ec, map_div₀, map_pow, Complex.conj_ofReal]

lemma E2_inner (a b : ℂ) (v : Hilbert (ℕ × ℕ)) :
    inner ℂ (E2 a b) v = inner ℂ (Ev b) (con v (Ev (conj a))) := by
  have h := lp.hasSum_inner (𝕜 := ℂ) (E2 a b) v
  have h' := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr h
  have h2 : ∀ l : ℕ, HasSum (fun k : ℕ => v (k, l) * conj (ec a k * ec b l))
      (con v (Ev (conj a)) l * conj (ec b l)) := by
    intro l
    refine ((con_hasSum v (Ev (conj a)) l).mul_right (conj (ec b l))).congr_fun fun k => ?_
    rw [Ev_apply, ec_conj, map_mul]; ring
  exact (h'.prod_fiberwise h2).unique (lp.hasSum_inner (𝕜 := ℂ) (Ev b) (con v (Ev (conj a))))

lemma con_zero_imp (v : Hilbert (ℕ × ℕ)) (h : ∀ a, con v (Ev a) = 0) : v = 0 := by
  have h1 : con v = 0 := clm_ext Ev dense_Ev _ _ fun a => by rw [h]; rfl
  ext ⟨k, l⟩
  rw [← con_ket v k l, h1]; rfl

lemma total_E2 (v : Hilbert (ℕ × ℕ)) (h : ∀ x : ℂ × ℂ, inner ℂ (E2 x.1 x.2) v = 0) : v = 0 := by
  refine con_zero_imp v fun a => total_Ev _ fun b => ?_
  have := h (conj a, b)
  rwa [E2_inner, Complex.conj_conj] at this

lemma con_E2 (a b : ℂ) (x : Fock) : con (E2 a b) x = (inner ℂ (Cst x) (Ev a) : ℂ) • Ev b := by
  ext l
  refine (con_hasSum (E2 a b) x l).unique ?_
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  refine ((lp.hasSum_inner (𝕜 := ℂ) (Cst x) (Ev a)).mul_right (Ev b l)).congr_fun fun n => ?_
  change x n * (ec a n * ec b l) = ec a n * conj (conj (x n)) * ec b l
  rw [Complex.conj_conj]; ring

lemma E2_gram (a b a' b' : ℂ) : inner ℂ (E2 a b) (E2 a' b') = Complex.exp (conj a * a' + conj b * b') := by
  rw [E2_inner, con_E2, inner_smul_right, Cst_Ev, Complex.conj_conj, inner_Ev, inner_Ev, ← Complex.exp_add]

/-! ### the beam splitter -/

section BS
variable (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
include hcs

lemma hcsC : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs

lemma bs_exists : ∃ U : Hilbert (ℕ × ℕ) ≃ₗᵢ[ℂ] Hilbert (ℕ × ℕ), ∀ x : ℂ × ℂ,
    U (E2 x.1 x.2) = E2 (c * x.1 - s * x.2) (s * x.1 + c * x.2) := by
  have hC := hcsC c s hcs
  refine gram_iso (fun x : ℂ × ℂ => E2 x.1 x.2) (fun x : ℂ × ℂ => E2 (c * x.1 - s * x.2) (s * x.1 + c * x.2))
    (dense_of_total _ total_E2) (dense_of_total _ fun v hv => total_E2 v fun x => ?_) (fun x y => ?_)
  · have := hv (c * x.1 + s * x.2, -s * x.1 + c * x.2)
    simp only at this
    rw [show (c : ℂ) * (c * x.1 + s * x.2) - s * (-s * x.1 + c * x.2) = x.1 by linear_combination x.1 * hC,
      show (s : ℂ) * (c * x.1 + s * x.2) + c * (-s * x.1 + c * x.2) = x.2 by linear_combination x.2 * hC] at this
    exact this
  · rw [E2_gram, E2_gram]
    congr 1
    simp only [map_sub, map_add, map_mul, Complex.conj_ofReal]
    linear_combination (-(conj x.1 * y.1) - conj x.2 * y.2) * hC

omit hcs in
lemma bs_adj (U : Hilbert (ℕ × ℕ) ≃ₗᵢ[ℂ] Hilbert (ℕ × ℕ)) (hcs : c ^ 2 + s ^ 2 = 1)
    (hU : ∀ x : ℂ × ℂ, U (E2 x.1 x.2) = E2 (c * x.1 - s * x.2) (s * x.1 + c * x.2)) (x y : ℂ)
    (w : Hilbert (ℕ × ℕ)) :
    inner ℂ (E2 x y) (U w) = inner ℂ (E2 (c * x + s * y) (-s * x + c * y)) w := by
  have hC := hcsC c s hcs
  rw [← U.inner_map_map (E2 (c * x + s * y) (-s * x + c * y)) w, hU (c * x + s * y, -s * x + c * y)]
  simp only
  rw [show (c : ℂ) * (c * x + s * y) - s * (-s * x + c * y) = x by linear_combination x * hC,
      show (s : ℂ) * (c * x + s * y) + c * (-s * x + c * y) = y by linear_combination y * hC]

end BS

lemma split_poly (eta : ℝ) (m n : ℕ) (X Y : ℂ) :
    ∑ k ∈ Finset.range (m + n + 1), splitterCoefficient eta m n k * (ec X k * ec Y (m + n - k)) =
      ec (Real.sqrt eta * X + Real.sqrt (1 - eta) * Y) m * ec (-(Real.sqrt (1 - eta) : ℂ) * X + Real.sqrt eta * Y) n := by
  set c : ℂ := (Real.sqrt eta : ℂ)
  set s : ℂ := (Real.sqrt (1 - eta) : ℂ)
  let G : ℕ → ℕ → ℂ := fun j i => (Nat.choose m j : ℂ) * (Nat.choose n i : ℂ) * c ^ j * s ^ (m - j) * (-s) ^ i * c ^ (n - i)
  have h1 : ∀ k ∈ Finset.range (m + n + 1), splitterCoefficient eta m n k * (ec X k * ec Y (m + n - k)) =
      ∑ j ∈ Finset.range (m + 1), (if j ≤ k ∧ k - j ≤ n then
        (Real.sqrt (m.factorial : ℝ) : ℂ)⁻¹ * (Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹ * (G j (k - j) * (X ^ j * X ^ (k - j) *
          (Y ^ (m - j) * Y ^ (n - (k - j))))) else 0) := by
    intro k hk
    have hk' : k ≤ m + n := by simpa [Nat.lt_succ_iff] using hk
    rw [splitterCoefficient, if_pos hk', Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity)]
    push_cast
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ m := by simpa [Nat.lt_succ_iff] using hj
    split_ifs with h
    · rw [← pow_add, ← pow_add, show j + (k - j) = k by omega, show m - j + (n - (k - j)) = m + n - k by omega]
      have a1 := fact_ne m
      have a2 := fact_ne n
      have a3 := fact_ne k
      have a4 := fact_ne (m + n - k)
      simp only [ec, G, c, s]
      field_simp
    · simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ j ∈ Finset.range (m + 1), (∑ k ∈ Finset.range (m + n + 1), (if j ≤ k ∧ k - j ≤ n then
        (Real.sqrt (m.factorial : ℝ) : ℂ)⁻¹ * (Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹ * (G j (k - j) * (X ^ j * X ^ (k - j) *
          (Y ^ (m - j) * Y ^ (n - (k - j))))) else 0)) =
      ∑ i ∈ Finset.range (n + 1), (Real.sqrt (m.factorial : ℝ) : ℂ)⁻¹ * (Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹ *
        (G j i * (X ^ j * X ^ i * (Y ^ (m - j) * Y ^ (n - i)))) := by
    intro j hj
    have hj' : j ≤ m := by simpa [Nat.lt_succ_iff] using hj
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun k => k - j) (fun i => i + j) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; omega
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk; omega
    · intro i hi; omega
    · intro k hk; rfl
  rw [Finset.sum_congr rfl h2, ec, ec, add_pow, add_pow, Finset.sum_div, Finset.sum_div, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [G, mul_pow, div_eq_mul_inv]
  ring

/-- image of a number state -/
def sv (eta : ℝ) (m n : ℕ) : Hilbert (ℕ × ℕ) :=
  ∑ k ∈ Finset.range (m + n + 1), splitterCoefficient eta m n k • ket (k, m + n - k)

lemma sv_apply (eta : ℝ) (m n k l : ℕ) :
    sv eta m n (k, l) = if k + l = m + n then splitterCoefficient eta m n k else 0 := by
  rw [← inner_ket (k, l) (sv eta m n), sv, inner_sum]
  simp_rw [inner_smul_right, inner_ket, ket_apply, Prod.mk.injEq]
  split_ifs with h
  · rw [Finset.sum_eq_single k]
    · rw [if_pos ⟨rfl, by omega⟩, mul_one]
    · intro b _ hb; rw [if_neg (fun h => hb h.1.symm), mul_zero]
    · intro hk; exfalso; apply hk; simp; omega
  · refine Finset.sum_eq_zero fun b hb => ?_
    rw [if_neg, mul_zero]
    rintro ⟨rfl, rfl⟩
    simp only [Finset.mem_range] at hb
    omega

lemma split_conj (eta : ℝ) (m n k : ℕ) : conj (splitterCoefficient eta m n k) = splitterCoefficient eta m n k := by
  unfold splitterCoefficient
  split_ifs
  · rw [map_mul, Complex.conj_ofReal, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [Complex.conj_ofReal]
  · simp

lemma inner_vket {I : Type} [DecidableEq I] (i : I) (v : Hilbert I) : inner ℂ v (ket i) = conj (v i) := by
  rw [← inner_conj_symm, inner_ket]

lemma bs_ket (eta : ℝ) (U : Hilbert (ℕ × ℕ) ≃ₗᵢ[ℂ] Hilbert (ℕ × ℕ))
    (hcs : Real.sqrt eta ^ 2 + Real.sqrt (1 - eta) ^ 2 = 1)
    (hU : ∀ x : ℂ × ℂ, U (E2 x.1 x.2) = E2 ((Real.sqrt eta : ℝ) * x.1 - (Real.sqrt (1 - eta) : ℝ) * x.2)
      ((Real.sqrt (1 - eta) : ℝ) * x.1 + (Real.sqrt eta : ℝ) * x.2)) (m n : ℕ) :
    U (ket (m, n)) = sv eta m n := by
  refine sub_eq_zero.mp (total_E2 _ fun x => ?_)
  rw [inner_sub_right, bs_adj _ _ U hcs hU, inner_vket, E2_apply, ← split_poly, sv, inner_sum, map_sum, sub_eq_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_smul_right, inner_vket, E2_apply, map_mul, split_conj]

/-- tensoring with a number state -/
lemma jn_hasSum (n : ℕ) (u : Fock) :
    HasSum (fun x : ℕ × ℕ => ‖(if x.2 = n then u x.1 else 0 : ℂ)‖ ^ 2) (‖u‖ ^ 2) := by
  have inj : Function.Injective fun m : ℕ => (m, n) := fun a b h => (Prod.mk.inj h).1
  refine (inj.hasSum_iff ?_).mp ?_
  · rintro ⟨a, b⟩ hx
    have : b ≠ n := by rintro rfl; exact hx ⟨a, rfl⟩
    simp [this]
  · rw [norm_sq]
    refine (sq_summable u).hasSum.congr_fun fun m => ?_
    simp

def jn0 (n : ℕ) (u : Fock) : Hilbert (ℕ × ℕ) :=
  ⟨fun x => if x.2 = n then u x.1 else 0, memlp2 _ (jn_hasSum n u).summable⟩

lemma jn0_apply (n : ℕ) (u : Fock) (m l : ℕ) : jn0 n u (m, l) = if l = n then u m else 0 := rfl

lemma jn0_norm (n : ℕ) (u : Fock) : ‖jn0 n u‖ = ‖u‖ := by
  have h : ‖jn0 n u‖ ^ 2 = ‖u‖ ^ 2 := by rw [norm_sq]; exact (jn_hasSum n u).tsum_eq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

def jn (n : ℕ) : Fock →L[ℂ] Hilbert (ℕ × ℕ) :=
  LinearMap.mkContinuous
    { toFun := jn0 n
      map_add' := fun u v => by
        ext ⟨m, l⟩; rw [lp.coeFn_add, Pi.add_apply, jn0_apply, jn0_apply, jn0_apply]
        split_ifs
        · rfl
        · simp
      map_smul' := fun a v => by
        ext ⟨m, l⟩; rw [lp.coeFn_smul, Pi.smul_apply, jn0_apply, jn0_apply]
        split_ifs
        · rfl
        · simp } 1 (fun u => by rw [one_mul]; exact (jn0_norm n u).le)

lemma jn_apply (n : ℕ) (u : Fock) (m l : ℕ) : jn n u (m, l) = if l = n then u m else 0 := rfl

lemma jn_norm (n : ℕ) (u : Fock) : ‖jn n u‖ = ‖u‖ := jn0_norm n u

lemma jn_ket (n m : ℕ) : jn n (ket m) = ket (m, n) := by
  ext ⟨a, b⟩
  rw [jn_apply, ket_apply, ket_apply]
  by_cases h1 : a = m <;> by_cases h2 : b = n <;> simp [h1, h2]

lemma con_jn (n : ℕ) (u x : Fock) : con (jn n u) x = (inner ℂ (Cst x) u : ℂ) • (ket n : Fock) := by
  ext l
  refine (con_hasSum (jn n u) x l).unique ?_
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  refine ((lp.hasSum_inner (𝕜 := ℂ) (Cst x) u).mul_right ((ket n : Fock) l)).congr_fun fun m => ?_
  change x m * (if l = n then u m else 0) = u m * conj (conj (x m)) * (ket n : Fock) l
  rw [Complex.conj_conj, ket_apply]
  split_ifs <;> ring

lemma bs_jn_apply (eta : ℝ) (U : Hilbert (ℕ × ℕ) ≃ₗᵢ[ℂ] Hilbert (ℕ × ℕ))
    (hk : ∀ m n, U (ket (m, n)) = sv eta m n) (n : ℕ) (u : Fock) (k l : ℕ) :
    U (jn n u) (k, l) = if n ≤ k + l then u (k + l - n) * splitterCoefficient eta (k + l - n) n k else 0 := by
  let L : Fock →L[ℂ] ℂ := (innerSL ℂ (ket (k, l) : Hilbert (ℕ × ℕ))).comp
    ((U.toContinuousLinearEquiv : Hilbert (ℕ × ℕ) →L[ℂ] Hilbert (ℕ × ℕ)).comp (jn n))
  have hL : ∀ v, L v = U (jn n v) (k, l) := fun v => inner_ket (k, l) (U (jn n v))
  rw [← hL]
  refine (L.hasSum (ket_expand u)).unique ?_
  have e : ∀ m, L (u m • ket m) = u m * (if k + l = m + n then splitterCoefficient eta m n k else 0) := by
    intro m; rw [map_smul, hL, jn_ket, hk, sv_apply, smul_eq_mul]
  split_ifs with h
  · have := hasSum_single (f := fun m => L (u m • ket m)) (k + l - n) (fun m hm => by
      rw [e, if_neg (by omega), mul_zero])
    rw [e, if_pos (by omega)] at this
    exact this
  · refine hasSum_zero.congr_fun fun m => ?_
    rw [e, if_neg (by omega), mul_zero]

lemma inner_Ev_ket (w : ℂ) (n : ℕ) : inner ℂ (Ev w) (ket n : Fock) = ec (conj w) n := by
  rw [inner_vket]; exact (ec_conj w n).symm

/-! ### contraction of the split state against a coherent bra -/

lemma phi_eq (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (U : Hilbert (ℕ × ℕ) ≃ₗᵢ[ℂ] Hilbert (ℕ × ℕ))
    (hU : ∀ x : ℂ × ℂ, U (E2 x.1 x.2) = E2 (c * x.1 - s * x.2) (s * x.1 + c * x.2)) (al x : ℂ) (n : ℕ) :
    con (U (jn n (coherentKet al))) (Ev x) =
      Complex.exp (-(conj al * al) / 2 + al * c * x + (conj (s * al) * (s * al)) / 2) •
        ∑ j ∈ Finset.range (n + 1), ((Nat.choose n j : ℂ) * (c : ℂ) ^ j * ((s : ℂ) * (c * conj al - x)) ^ (n - j) *
          (Real.sqrt (j.factorial : ℝ) : ℂ) / (Real.sqrt (n.factorial : ℝ) : ℂ)) • Dz (s * al) (ket j) := by
  refine sub_eq_zero.mp (total_Ev _ fun b => ?_)
  rw [inner_sub_right, sub_eq_zero]
  have h1 := E2_inner (conj x) b (U (jn n (coherentKet al)))
  rw [Complex.conj_conj] at h1
  rw [← h1, bs_adj c s U hcs hU, E2_inner, con_jn, inner_smul_right, inner_Ev_ket, Cst_Ev, Complex.conj_conj, coh_eq,
    inner_smul_right, inner_Ev, inner_smul_right, inner_sum]
  have e1 : ∀ j, inner ℂ (Ev b) (Dz ((s:ℂ) * al) (ket j)) =
      Complex.exp (-(conj (s * al) * (s * al)) / 2 + (s * al) * conj b) * (conj b - conj (s * al)) ^ j /
        (Real.sqrt (j.factorial : ℝ) : ℂ) := by
    intro j
    rw [Dz_inner, inner_vket, Dz_Ev, dv, lp.coeFn_smul, Pi.smul_apply, Ev_apply, smul_eq_mul, map_mul, ← ec_conj,
      ← Complex.exp_conj, Complex.normSq_neg, nsq, ec, mul_div_assoc]
    congr 2
    · simp only [map_sub, map_neg, map_mul, map_div₀, Complex.conj_conj, Complex.conj_ofReal, map_ofNat]; ring
    · simp only [map_add, map_neg]; ring
  have e2 : ∑ j ∈ Finset.range (n + 1), inner ℂ (Ev b) (((Nat.choose n j : ℂ) * (c : ℂ) ^ j * ((s : ℂ) * (c * conj al - x)) ^ (n - j) *
          (Real.sqrt (j.factorial : ℝ) : ℂ) / (Real.sqrt (n.factorial : ℝ) : ℂ)) • Dz (s * al) (ket j)) =
      Complex.exp (-(conj (s * al) * (s * al)) / 2 + (s * al) * conj b) / (Real.sqrt (n.factorial : ℝ) : ℂ) *
        (-(s:ℂ) * x + c * conj b) ^ n := by
    rw [show (-(s:ℂ) * x + c * conj b) = c * (conj b - conj (s * al)) + s * (c * conj al - x) by
      rw [map_mul, Complex.conj_ofReal]; ring, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_right, e1, mul_pow (c : ℂ)]
    have := fact_ne j
    have := fact_ne n
    field_simp
  have key : ∀ A B f p : ℂ, A * (B / f * p) = A * B * (p / f) := by intros; ring
  rw [e2, key, ← Complex.exp_add, ec, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  · congr 1
    push_cast
    rw [nsq]
    simp only [map_add, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    ring
  · simp only [map_add, map_neg, map_mul, Complex.conj_conj, Complex.conj_ofReal]

end P53F

namespace P53F

open QAlgorithms.RealRegisters (Hilbert)
open Filter Topology

lemma nb_real (p w : ℝ) (p0 : 0 ≤ p) (p1 : p < 1) (w0 : 0 ≤ w) :
    HasSum (fun x : ℕ × ℕ => ((x.2 + x.1).choose x.1 : ℝ) * p ^ x.2 * (w ^ x.1 / x.1.factorial))
      (Real.exp (w / (1 - p)) * (1 / (1 - p))) := by
  have hp : 0 < 1 - p := by linarith
  refine (swap_sum _ (fun x => by positivity) (fun i => (w / (1 - p)) ^ i / i.factorial * (1 / (1 - p))) _ (fun i => ?_) ?_).1
  · have h := (hasSum_choose_mul_geometric_of_norm_lt_one i (r := p) (by rwa [Real.norm_eq_abs, abs_of_nonneg p0])).mul_right
      (w ^ i / i.factorial)
    have e : (w / (1 - p)) ^ i / i.factorial * (1 / (1 - p)) = 1 / (1 - p) ^ (i + 1) * (w ^ i / i.factorial) := by
      rw [div_pow, pow_succ]; field_simp
    simp only [e]; exact h
  · have h := (NormedSpace.expSeries_div_hasSum_exp (w / (1 - p))).mul_right (1 / (1 - p))
    rw [← Real.exp_eq_exp_ℝ] at h; exact h

lemma nb_cplx (p : ℝ) (w : ℂ) (p0 : 0 ≤ p) (p1 : p < 1) :
    HasSum (fun x : ℕ × ℕ => ((x.2 + x.1).choose x.1 : ℂ) * (p : ℂ) ^ x.2 * (w ^ x.1 / (x.1.factorial : ℂ)))
      (Complex.exp (w / (1 - p)) * (1 / (1 - p))) := by
  have hp : (1 - p : ℂ) ≠ 0 := by
    have : (1 - p : ℝ) ≠ 0 := by linarith
    exact_mod_cast this
  have hs : Summable (fun x : ℕ × ℕ => ((x.2 + x.1).choose x.1 : ℂ) * (p : ℂ) ^ x.2 * (w ^ x.1 / (x.1.factorial : ℂ))) := by
    refine Summable.of_norm ((nb_real p ‖w‖ p0 p1 (norm_nonneg _)).summable.congr fun x => ?_)
    simp only [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg p0]
  have h1 : ∀ i : ℕ, HasSum (fun j : ℕ => ((j + i).choose i : ℂ) * (p : ℂ) ^ j * (w ^ i / (i.factorial : ℂ)))
      ((w / (1 - p)) ^ i / (i.factorial : ℂ) * (1 / (1 - p))) := by
    intro i
    have h := (hasSum_choose_mul_geometric_of_norm_lt_one i (r := (p : ℂ))
      (by rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg p0])).mul_right (w ^ i / (i.factorial : ℂ))
    have e : (w / (1 - p)) ^ i / (i.factorial : ℂ) * (1 / (1 - p)) = 1 / (1 - (p : ℂ)) ^ (i + 1) * (w ^ i / (i.factorial : ℂ)) := by
      rw [div_pow, pow_succ]; field_simp
    rw [e]; exact h
  have h2 := hs.hasSum.prod_fiberwise h1
  have h3 := (hasSum_exp (w / (1 - p))).mul_right (1 / (1 - (p : ℂ)))
  rw [← h2.unique h3]; exact hs.hasSum

def antiE : (Σ n : ℕ, Finset.HasAntidiagonal.antidiagonal n) ≃ ℕ × ℕ where
  toFun x := x.2.1
  invFun x := ⟨x.1 + x.2, x, Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl⟩
  left_inv := by
    rintro ⟨n, ⟨k, l⟩, h⟩
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at h
    exact Sigma.subtype_ext h rfl
  right_inv := fun _ => rfl

lemma dsum (p : ℝ) (w : ℂ) (p0 : 0 ≤ p) (p1 : p < 1) :
    HasSum (fun n : ℕ => ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * (p : ℂ) ^ j * (w ^ (n - j) / ((n - j).factorial : ℂ)))
      (Complex.exp (w / (1 - p)) * (1 / (1 - p))) := by
  have h := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr (nb_cplx p w p0 p1)
  have h2 := antiE.hasSum_iff.mpr h
  have h3 := h2.sigma (fun n => hasSum_fintype _)
  refine h3.congr_fun fun n => ?_
  have e : (∑ x : Finset.HasAntidiagonal.antidiagonal n, ((x.1.2 + x.1.1).choose x.1.2 : ℂ) * (p : ℂ) ^ x.1.1 * (w ^ x.1.2 / (x.1.2.factorial : ℂ))) =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * (p : ℂ) ^ j * (w ^ (n - j) / ((n - j).factorial : ℂ)) := by
    rw [Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal n) (fun x : ℕ × ℕ => ((x.2 + x.1).choose x.2 : ℂ) * (p : ℂ) ^ x.1 * (w ^ x.2 / (x.2.factorial : ℂ))),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ n := by simpa [Nat.lt_succ_iff] using hj
    simp only
    rw [show n - j + j = n by omega, Nat.choose_symm hj']
  rw [← e]
  refine Finset.sum_congr rfl fun x _ => ?_
  change _ = ((x.1.1 + x.1.2).choose x.1.2 : ℂ) * (p : ℂ) ^ x.1.1 * (w ^ x.1.2 / (x.1.2.factorial : ℂ))
  rw [Nat.add_comm x.1.1 x.1.2]

lemma phi_inner (z : ℂ) (n : ℕ) (a b : ℕ → ℂ) :
    inner ℂ (∑ j ∈ Finset.range (n + 1), a j • Dz z (ket j)) (∑ j ∈ Finset.range (n + 1), b j • Dz z (ket j)) =
      ∑ j ∈ Finset.range (n + 1), conj (a j) * b j := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_left, inner_smul_right, LinearIsometryEquiv.inner_map_map, inner_ket, ket_apply, if_pos rfl, mul_one]
  · intro j _ hj
    rw [inner_smul_left, inner_smul_right, LinearIsometryEquiv.inner_map_map, inner_ket, ket_apply, if_neg (Ne.symm hj)]; ring
  · intro h; exact absurd hi h

section cloner
variable (P : CoherentHeterodyneParameters) (r gamma : ℝ) (h1 : P.eta < 1)
  (hd : P.delta = 2 * (1 - P.eta) * Real.sinh r ^ 2)

def mu (r gamma : ℝ) : ℂ := -Complex.exp (Complex.I * (gamma : ℂ)) * (Real.tanh r : ℂ)

lemma mu_sq (r gamma : ℝ) : conj (mu r gamma) * mu r gamma = ((Real.tanh r ^ 2 : ℝ) : ℂ) := by
  have : conj (Complex.exp (Complex.I * (gamma : ℂ))) * Complex.exp (Complex.I * (gamma : ℂ)) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
    simp
  rw [mu, map_mul, map_neg, Complex.conj_ofReal, Complex.ofReal_pow]
  linear_combination ((Real.tanh r : ℂ) ^ 2) * this

lemma mu_norm (r gamma : ℝ) : ‖mu r gamma‖ ^ 2 = Real.tanh r ^ 2 := by
  have := mu_sq r gamma
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq] at this
  exact_mod_cast this

include h1 in
lemma eta_cs : Real.sqrt P.eta ^ 2 + Real.sqrt (1 - P.eta) ^ 2 = 1 := by
  rw [Real.sq_sqrt P.eta_pos.le, Real.sq_sqrt (by linarith)]; ring

/-- the beam-splitter unitary -/
lemma bsU : ∃ U : Hilbert (ℕ × ℕ) ≃ₗᵢ[ℂ] Hilbert (ℕ × ℕ), Real.sqrt P.eta ^ 2 + Real.sqrt (1 - P.eta) ^ 2 = 1 →
    ∀ x : ℂ × ℂ, U (E2 x.1 x.2) = E2 ((Real.sqrt P.eta : ℝ) * x.1 - (Real.sqrt (1 - P.eta) : ℝ) * x.2)
      ((Real.sqrt (1 - P.eta) : ℝ) * x.1 + (Real.sqrt P.eta : ℝ) * x.2) := by
  by_cases h : Real.sqrt P.eta ^ 2 + Real.sqrt (1 - P.eta) ^ 2 = 1
  · obtain ⟨U, hU⟩ := bs_exists _ _ h; exact ⟨U, fun _ => hU⟩
  · exact ⟨LinearIsometryEquiv.refl _ _, fun h' => absurd h' h⟩

lemma cc_eq (U : Hilbert (ℕ × ℕ) ≃ₗᵢ[ℂ] Hilbert (ℕ × ℕ)) (hk : ∀ m n, U (ket (m, n)) = sv P.eta m n)
    (alpha : ℂ) (k l n : ℕ) :
    clonerCoefficient P.eta r gamma alpha (k, (l, n)) =
      mu r gamma ^ n / (Real.cosh r : ℂ) * U (jn n (coherentKet alpha)) (k, l) := by
  rw [bs_jn_apply P.eta U hk]
  unfold clonerCoefficient
  simp only
  split_ifs
  · rw [coh_apply, mu]; ring
  · simp

lemma cloner_sum (U : Hilbert (ℕ × ℕ) ≃ₗᵢ[ℂ] Hilbert (ℕ × ℕ)) (hk : ∀ m n, U (ket (m, n)) = sv P.eta m n)
    (alpha : ℂ) : HasSum (fun z => ‖clonerCoefficient P.eta r gamma alpha z‖ ^ 2) 1 := by
  have hc := Real.cosh_pos r
  have ht : Real.tanh r ^ 2 = 1 - 1 / Real.cosh r ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp; linarith [Real.cosh_sq r]
  have ht1 : Real.tanh r ^ 2 < 1 := by
    rw [ht]; have : 0 < 1 / Real.cosh r ^ 2 := by positivity
    linarith
  have h1 := swap_sum (fun x : ℕ × (ℕ × ℕ) => ‖mu r gamma ^ x.1 / (Real.cosh r : ℂ) * U (jn x.1 (coherentKet alpha)) x.2‖ ^ 2)
    (fun x => by positivity) (fun n => (Real.tanh r ^ 2) ^ n * (1 / Real.cosh r ^ 2)) 1 (fun n => by
      have h := (sq_summable (U (jn n (coherentKet alpha)))).hasSum.mul_left (‖mu r gamma ^ n / (Real.cosh r : ℂ)‖ ^ 2)
      rw [← norm_sq, LinearIsometryEquiv.norm_map, jn_norm, coh_norm, one_pow, mul_one, norm_div, div_pow, norm_pow,
        ← pow_mul, mul_comm n 2, pow_mul, mu_norm, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
      rw [mul_one_div]
      refine h.congr_fun fun x => ?_
      simp only
      rw [norm_mul, mul_pow, norm_div, div_pow, norm_pow, ← pow_mul, mul_comm n 2, pow_mul, mu_norm, Complex.norm_real,
        Real.norm_eq_abs, sq_abs])
    (by
      have h := (hasSum_geometric_of_lt_one (sq_nonneg (Real.tanh r)) ht1).mul_right (1 / Real.cosh r ^ 2)
      have e : (1 - Real.tanh r ^ 2)⁻¹ * (1 / Real.cosh r ^ 2) = 1 := by
        rw [ht, sub_sub_cancel]; exact inv_mul_cancel₀ (by positivity)
      rw [e] at h; exact h)
  let e : ℕ × (ℕ × ℕ) ≃ ℕ × (ℕ × ℕ) :=
    ⟨fun z => (z.2.2, (z.1, z.2.1)), fun z => (z.2.1, (z.2.2, z.1)), fun _ => rfl, fun _ => rfl⟩
  refine (e.hasSum_iff.mpr h1.1).congr_fun fun z => ?_
  obtain ⟨k, l, n⟩ := z
  rw [cc_eq P r gamma U hk]; rfl

include h1 hd in
lemma cloner_main (alpha : ℂ) :
    (∀ z, clonerVector P.eta r gamma alpha z = clonerCoefficient P.eta r gamma alpha z) ∧
    ‖clonerVector P.eta r gamma alpha‖ = 1 ∧
    ∀ c c' : Fock, inner ℂ (con (clonerVector P.eta r gamma alpha) c) (con (clonerVector P.eta r gamma alpha) c') =
      inner ℂ (Cst (receivedState P alpha (Cst c))) c' := by
  have hcs := eta_cs P h1
  obtain ⟨U, hU'⟩ := bsU P
  have hU := hU' hcs
  have hk := bs_ket P.eta U hcs hU
  have hs := cloner_sum P r gamma U hk alpha
  have hv : ∀ z, clonerVector P.eta r gamma alpha z = clonerCoefficient P.eta r gamma alpha z :=
    fun z => ovc_apply _ (exists_vec _ hs.summable) z
  refine ⟨hv, ?_, ?_⟩
  · have h : ‖clonerVector P.eta r gamma alpha‖ ^ 2 = 1 := by
      rw [norm_sq]; simp_rw [hv]; exact hs.tsum_eq
    have := norm_nonneg (clonerVector P.eta r gamma alpha)
    nlinarith
  set Psi := clonerVector P.eta r gamma alpha
  set c := Real.sqrt P.eta with hc
  set s := Real.sqrt (1 - P.eta) with hs'
  have hch := Real.cosh_pos r
  have hC := hcsC c s hcs
  have hc2 : c ^ 2 = P.eta := Real.sq_sqrt P.eta_pos.le
  have hs2 : s ^ 2 = 1 - P.eta := Real.sq_sqrt (by linarith)
  have ht : Real.tanh r ^ 2 = Real.sinh r ^ 2 / Real.cosh r ^ 2 := by rw [Real.tanh_eq_sinh_div_cosh, div_pow]
  have hcosh := Real.cosh_sq r
  set S := Real.sinh r ^ 2 with hS
  have hS0 : 0 ≤ S := sq_nonneg _
  have hp : c ^ 2 * Real.tanh r ^ 2 < 1 := by
    rw [ht, ← mul_div_assoc, div_lt_one (by positivity), hcosh, hc2]
    nlinarith [P.eta_le_one]
  have hG : 0 < 1 + s ^ 2 * S := by positivity
  have h1p : 1 - c ^ 2 * Real.tanh r ^ 2 = (1 + s ^ 2 * S) / Real.cosh r ^ 2 := by
    rw [ht, eq_div_iff (by positivity), hcosh]
    field_simp
    rw [hc2, hs2]; ring
  have hcomp : ∀ (x : ℂ) (l n : ℕ), con Psi (Ev x) (l, n) =
      mu r gamma ^ n / (Real.cosh r : ℂ) * con (U (jn n (coherentKet alpha))) (Ev x) l := by
    intro x l n
    refine (con_hasSum Psi (Ev x) (l, n)).unique ?_
    refine ((con_hasSum (U (jn n (coherentKet alpha))) (Ev x) l).mul_left (mu r gamma ^ n / (Real.cosh r : ℂ))).congr_fun fun k => ?_
    rw [hv, cc_eq P r gamma U hk]; ring
  let K : ℂ → ℂ := fun x => Complex.exp (-(conj alpha * alpha) / 2 + alpha * c * x + (conj (s * alpha) * (s * alpha)) / 2)
  let g : ℂ → ℂ := fun x => (s : ℂ) * (c * conj alpha - x)
  have hphi : ∀ x y n, inner ℂ (con (U (jn n (coherentKet alpha))) (Ev x)) (con (U (jn n (coherentKet alpha))) (Ev y)) =
      conj (K x) * K y * ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * ((c : ℂ) ^ 2) ^ j *
        ((conj (g x) * g y) ^ (n - j) / ((n - j).factorial : ℂ)) := by
    intro x y n
    rw [phi_eq c s hcs U hU, phi_eq c s hcs U hU, inner_smul_left, inner_smul_right, phi_inner, ← mul_assoc]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ n := by simpa [Nat.lt_succ_iff] using hj
    simp only [map_div₀, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_natCast, g, map_sub, Complex.conj_conj]
    have e1 : (n.choose j : ℂ) = (n.factorial : ℂ) / ((j.factorial : ℂ) * ((n - j).factorial : ℂ)) := Nat.cast_choose ℂ hj'
    have a1 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have a2 : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    have a3 : ((n - j).factorial : ℂ) ≠ 0 := by exact_mod_cast (n - j).factorial_ne_zero
    have b1 := fact_sq n
    have b2 := fact_sq j
    have b3 := fact_ne n
    calc _ = (n.choose j : ℂ) * (n.choose j : ℂ) * ((c:ℂ) ^ 2) ^ j * (((s:ℂ) * (c * alpha - conj x)) ^ (n - j) * ((s:ℂ) * (c * conj alpha - y)) ^ (n - j)) *
          (((Real.sqrt (j.factorial : ℝ) : ℂ) * (Real.sqrt (j.factorial : ℝ) : ℂ)) / ((Real.sqrt (n.factorial : ℝ) : ℂ) * (Real.sqrt (n.factorial : ℝ) : ℂ))) := by
            field_simp
            ring
      _ = _ := by
        rw [b1, b2, e1, ← mul_pow]
        field_simp
  intro c₀ c₁
  refine inner_ext Ev dense_Ev Ev dense_Ev (con Psi) (con Psi) (Cst.comp ((receivedState P alpha).comp Cst))
    (ContinuousLinearMap.id ℂ Fock) (fun x y => ?_) c₀ c₁
  change inner ℂ (con Psi (Ev x)) (con Psi (Ev y)) = inner ℂ (Cst (receivedState P alpha (Cst (Ev x)))) (Ev y)
  rw [show Ev y = Cst (Ev (conj y)) by rw [Cst_Ev, Complex.conj_conj], Cst_inner, Cst_Ev, Cst_Ev, Complex.conj_conj,
    received_Ev P alpha _ _ _ rfl, ← hc]
  simp only [Complex.conj_conj]
  have H1 := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr (lp.hasSum_inner (𝕜 := ℂ) (con Psi (Ev x)) (con Psi (Ev y)))
  have H2 := H1.prod_fiberwise (g := fun n => conj (mu r gamma ^ n / (Real.cosh r : ℂ)) * (mu r gamma ^ n / (Real.cosh r : ℂ)) *
      inner ℂ (con (U (jn n (coherentKet alpha))) (Ev x)) (con (U (jn n (coherentKet alpha))) (Ev y))) (fun n => by
    refine ((lp.hasSum_inner (𝕜 := ℂ) (con (U (jn n (coherentKet alpha))) (Ev x)) (con (U (jn n (coherentKet alpha))) (Ev y))).mul_left _).congr_fun
      fun l => ?_
    change con Psi (Ev y) (l, n) * conj (con Psi (Ev x) (l, n)) = _ * (con (U (jn n (coherentKet alpha))) (Ev y) l * conj (con (U (jn n (coherentKet alpha))) (Ev x) l))
    rw [hcomp, hcomp, map_mul]; ring)
  refine H2.unique ?_
  have H3 := (dsum (c ^ 2 * Real.tanh r ^ 2) (((Real.tanh r ^ 2 : ℝ) : ℂ) * (conj (g x) * g y)) (by positivity) hp).mul_left
    (conj (K x) * K y * (1 / (Real.cosh r : ℂ) ^ 2))
  have hval : conj (K x) * K y * (1 / (Real.cosh r : ℂ) ^ 2) *
      (Complex.exp (((Real.tanh r ^ 2 : ℝ) : ℂ) * (conj (g x) * g y) / (1 - ((c ^ 2 * Real.tanh r ^ 2 : ℝ) : ℂ))) *
        (1 / (1 - ((c ^ 2 * Real.tanh r ^ 2 : ℝ) : ℂ)))) =
      ((2 / (2 + P.delta) : ℝ) : ℂ) * Complex.exp (-(conj ((c:ℂ) * alpha) * ((c:ℂ) * alpha)) + conj ((c:ℂ) * alpha) * conj x + (c:ℂ) * alpha * y +
        ((P.delta / (2 + P.delta) : ℝ) : ℂ) * ((y - conj ((c:ℂ) * alpha)) * (conj x - (c:ℂ) * alpha))) := by
    have e1 : (1 - ((c ^ 2 * Real.tanh r ^ 2 : ℝ) : ℂ)) = (((1 + s ^ 2 * S) / Real.cosh r ^ 2 : ℝ) : ℂ) := by
      rw [← h1p]; push_cast; ring
    have hd' : P.delta = 2 * (s ^ 2 * S) := by rw [hd, hs2]; ring
    have e2 : (2 / (2 + P.delta) : ℝ) = 1 / Real.cosh r ^ 2 * (1 / ((1 + s ^ 2 * S) / Real.cosh r ^ 2)) := by
      rw [hd']; field_simp
    have e3 : (P.delta / (2 + P.delta) : ℝ) = s ^ 2 * (Real.tanh r ^ 2 / ((1 + s ^ 2 * S) / Real.cosh r ^ 2)) := by
      rw [hd', ht]; field_simp
    rw [e1, e2, e3]
    generalize (1 + s ^ 2 * S) / Real.cosh r ^ 2 = G
    generalize Real.tanh r ^ 2 = t
    have e4 : conj (K x) * K y * Complex.exp ((t : ℂ) * (conj (g x) * g y) / (G : ℂ)) =
        Complex.exp (-(conj ((c:ℂ) * alpha) * ((c:ℂ) * alpha)) + conj ((c:ℂ) * alpha) * conj x + (c:ℂ) * alpha * y +
        ((s ^ 2 * (t / G) : ℝ) : ℂ) * ((y - conj ((c:ℂ) * alpha)) * (conj x - (c:ℂ) * alpha))) := by
      simp only [K, g]
      rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [map_add, map_neg, map_mul, map_div₀, map_sub, Complex.conj_conj, Complex.conj_ofReal, map_ofNat]
      push_cast
      linear_combination (conj alpha * alpha) * hC
    rw [← e4]; push_cast; ring
  rw [hval] at H3
  refine H3.congr_fun fun n => ?_
  rw [hphi]
  have e5 : conj (mu r gamma ^ n / (Real.cosh r : ℂ)) * (mu r gamma ^ n / (Real.cosh r : ℂ)) =
      ((Real.tanh r ^ 2 : ℝ) : ℂ) ^ n * (1 / (Real.cosh r : ℂ) ^ 2) := by
    rw [← mu_sq r gamma, map_div₀, map_pow, Complex.conj_ofReal, mul_pow]; ring
  rw [e5, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := by simpa [Nat.lt_succ_iff] using hj
  have e6 : ((Real.tanh r ^ 2 : ℝ) : ℂ) ^ n = ((Real.tanh r ^ 2 : ℝ) : ℂ) ^ j * ((Real.tanh r ^ 2 : ℝ) : ℂ) ^ (n - j) := by
    rw [← pow_add]; congr 1; omega
  rw [e6, mul_pow (((Real.tanh r ^ 2 : ℝ) : ℂ)) (conj (g x) * g y), Complex.ofReal_mul, mul_pow (((c ^ 2 : ℝ) : ℂ))]
  push_cast
  ring

end cloner

end P53F

attribute [local instance] Classical.propDecidable

theorem solution (kappa eta r gamma : ℝ) (hk : 0 < kappa)
    (he : 0 < eta) (he1 : eta < 1) (hr : 0 ≤ r) :
    (∀ delta : ℝ, 0 ≤ delta → ∃ r0 : ℝ, 0 ≤ r0 ∧
      delta = 2 * (1 - eta) * Real.sinh r0 ^ 2) ∧
    let P : CoherentHeterodyneParameters := ⟨kappa, eta, 2 * (1 - eta) * Real.sinh r ^ 2,
      hk, he, he1.le, mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr he1.le)) (sq_nonneg _)⟩
    ∀ alpha : ℂ,
      (∀ z, clonerVector eta r gamma alpha z = clonerCoefficient eta r gamma alpha z) ∧
      ‖clonerVector eta r gamma alpha‖ = 1 ∧
      ∀ m n : ℕ,
        Summable (fun z : ℕ × ℕ => clonerVector eta r gamma alpha (m, z) *
          conj (clonerVector eta r gamma alpha (n, z))) ∧
        (∑' z : ℕ × ℕ, clonerVector eta r gamma alpha (m, z) *
          conj (clonerVector eta r gamma alpha (n, z))) =
          receivedState P alpha (fockKet n) m := by
  refine ⟨fun delta hd => ?_, ?_⟩
  · have h1 : 0 < 1 - eta := by linarith
    refine ⟨Real.arsinh (Real.sqrt (delta / (2 * (1 - eta)))), Real.arsinh_nonneg_iff.mpr (Real.sqrt_nonneg _), ?_⟩
    rw [Real.sinh_arsinh, Real.sq_sqrt (by positivity)]; field_simp
  · intro P alpha
    obtain ⟨h1, h2, h3⟩ := P53F.cloner_main P r gamma he1 rfl alpha
    refine ⟨h1, h2, fun m n => ?_⟩
    have h4 := lp.hasSum_inner (𝕜 := ℂ) (P53F.con (clonerVector P.eta r gamma alpha) (P53F.ket n))
      (P53F.con (clonerVector P.eta r gamma alpha) (P53F.ket m))
    rw [h3, P53F.Cst_ket, P53F.inner_vket, P53F.Cst_apply, Complex.conj_conj] at h4
    have h5 : HasSum (fun z : ℕ × ℕ => clonerVector eta r gamma alpha (m, z) *
          conj (clonerVector eta r gamma alpha (n, z))) (receivedState P alpha (fockKet n) m) := by
      rw [P53F.fockKet_eq]
      refine h4.congr_fun fun z => ?_
      change _ = P53F.con (clonerVector P.eta r gamma alpha) (P53F.ket m) z *
        conj (P53F.con (clonerVector P.eta r gamma alpha) (P53F.ket n) z)
      rw [P53F.con_ket, P53F.con_ket]
    exact ⟨h5.summable, h5.tsum_eq⟩

end
