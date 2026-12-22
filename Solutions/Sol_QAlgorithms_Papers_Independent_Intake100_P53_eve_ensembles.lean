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

namespace P53Bin

lemma D_pos (P : CoherentHeterodyneParameters) : 0 < 2 + P.delta := by linarith [P.delta_nonneg]

/-- common factor of the four sign densities -/
def K (P : CoherentHeterodyneParameters) (a b : ℝ × ℝ) : ℝ :=
  (Real.exp (-(a.1 ^ 2 + a.2 ^ 2) / (2 * P.kappa)) / (2 * Real.pi * P.kappa)) *
    (2 / (Real.pi * (2 + P.delta)) *
      Real.exp (-2 * (b.1 ^ 2 + (Real.sqrt P.eta * a.1) ^ 2 + (b.2 - Real.sqrt P.eta * a.2) ^ 2) / (2 + P.delta)))

def T (P : CoherentHeterodyneParameters) (a b : ℝ × ℝ) : ℝ :=
  Real.exp (4 * Real.sqrt P.eta * a.1 * b.1 / (2 + P.delta))

lemma K_pos (P : CoherentHeterodyneParameters) (a b : ℝ × ℝ) : 0 < K P a b := by
  have := D_pos P
  have := P.kappa_pos
  unfold K; positivity

lemma T_pos (P : CoherentHeterodyneParameters) (a b : ℝ × ℝ) : 0 < T P a b := Real.exp_pos _

lemma normSq_signed (a : ℝ × ℝ) (i : Bool) :
    Complex.normSq (signedAmplitude a i) = a.1 ^ 2 + a.2 ^ 2 := by
  cases i <;> simp [signedAmplitude, Complex.normSq_apply] <;> ring

lemma normSq_diff (s : ℝ) (a b : ℝ × ℝ) (i j : Bool) :
    Complex.normSq (signedAmplitude b j - (s : ℂ) * signedAmplitude a i) =
      b.1 ^ 2 + (s * a.1) ^ 2 + (b.2 - s * a.2) ^ 2 - (if i = j then 1 else -1) * (2 * s * a.1 * b.1) := by
  cases i <;> cases j <;> simp [signedAmplitude, Complex.normSq_apply] <;> ring

lemma prior_signed (P : CoherentHeterodyneParameters) (a : ℝ × ℝ) (i : Bool) :
    priorDensity P (signedAmplitude a i) =
      Real.exp (-(a.1 ^ 2 + a.2 ^ 2) / (2 * P.kappa)) / (2 * Real.pi * P.kappa) := by
  rw [priorDensity, normSq_signed]

lemma sad_eq (P : CoherentHeterodyneParameters) (a b : ℝ × ℝ) (i j : Bool) :
    signAnnouncementDensity P a b i j = K P a b * (if i = j then T P a b else (T P a b)⁻¹) := by
  have hD := D_pos P
  have h : Real.exp (-2 * (b.1 ^ 2 + (Real.sqrt P.eta * a.1) ^ 2 + (b.2 - Real.sqrt P.eta * a.2) ^ 2 -
      (if i = j then 1 else -1) * (2 * Real.sqrt P.eta * a.1 * b.1)) / (2 + P.delta)) =
      Real.exp (-2 * (b.1 ^ 2 + (Real.sqrt P.eta * a.1) ^ 2 + (b.2 - Real.sqrt P.eta * a.2) ^ 2) / (2 + P.delta)) *
      (if i = j then T P a b else (T P a b)⁻¹) := by
    rw [T, ← Real.exp_neg]
    split_ifs
    · rw [← Real.exp_add]; congr 1; field_simp; ring
    · rw [← Real.exp_add]; congr 1; field_simp; ring
  rw [signAnnouncementDensity, prior_signed, heterodyneDensity, normSq_diff, h, K]
  ring

lemma ad_eq (P : CoherentHeterodyneParameters) (a b : ℝ × ℝ) :
    announcementDensity P a b = 2 * K P a b * (T P a b + (T P a b)⁻¹) := by
  simp [announcementDensity, sad_eq]; ring

lemma ad_pos (P : CoherentHeterodyneParameters) (a b : ℝ × ℝ) : 0 < announcementDensity P a b := by
  rw [ad_eq]
  have := K_pos P a b
  have := T_pos P a b
  positivity

lemma sk_eq (P : CoherentHeterodyneParameters) (a b : ℝ × ℝ) (i j : Bool) :
    signKernel P a b i j = (if i = j then T P a b else (T P a b)⁻¹) / (2 * (T P a b + (T P a b)⁻¹)) := by
  have h1 := K_pos P a b
  have h2 := T_pos P a b
  have h3 : 0 < T P a b + (T P a b)⁻¹ := by positivity
  rw [signKernel, sad_eq, ad_eq, mul_comm 2 (K P a b), mul_assoc, mul_div_mul_left _ _ h1.ne']

lemma be_eq (P : CoherentHeterodyneParameters) (a b : ℝ × ℝ) :
    bitError P a b = (T P a b)⁻¹ / (T P a b + (T P a b)⁻¹) := by
  have h2 := T_pos P a b
  have h3 : 0 < T P a b + (T P a b)⁻¹ := by positivity
  simp [bitError, sk_eq]
  field_simp

lemma be_logistic (P : CoherentHeterodyneParameters) (a b : ℝ × ℝ) :
    bitError P a b = 1 / (1 + Real.exp (8 * Real.sqrt P.eta * a.1 * b.1 / (2 + P.delta))) := by
  have h2 := T_pos P a b
  have : Real.exp (8 * Real.sqrt P.eta * a.1 * b.1 / (2 + P.delta)) = T P a b * T P a b := by
    rw [T, ← Real.exp_add]; congr 1; ring
  rw [be_eq, this]
  field_simp
  ring

lemma be_nonneg (P : CoherentHeterodyneParameters) (a b : ℝ × ℝ) : 0 ≤ bitError P a b := by
  rw [be_logistic]; positivity

lemma be_le (P : CoherentHeterodyneParameters) (a b : ℝ × ℝ) (ha : 0 ≤ a.1) (hb : 0 ≤ b.1) :
    bitError P a b ≤ 1 / 2 := by
  rw [be_logistic]
  have hD := D_pos P
  have : 1 ≤ Real.exp (8 * Real.sqrt P.eta * a.1 * b.1 / (2 + P.delta)) :=
    Real.one_le_exp (by positivity)
  apply one_div_le_one_div_of_le (by norm_num) (by linarith)

lemma sk_be (P : CoherentHeterodyneParameters) (a b : ℝ × ℝ) (i j : Bool) :
    signKernel P a b i j = (if i = j then 1 - bitError P a b else bitError P a b) / 2 := by
  have h2 := T_pos P a b
  have h3 : 0 < T P a b + (T P a b)⁻¹ := by positivity
  rw [sk_eq, be_eq]
  split_ifs
  · field_simp; ring
  · field_simp

lemma sk_row (P : CoherentHeterodyneParameters) (a b : ℝ × ℝ) (i : Bool) :
    (∑ j : Bool, signKernel P a b i j) = 1 / 2 := by
  cases i <;> simp [sk_be] <;> ring

lemma sk_col (P : CoherentHeterodyneParameters) (a b : ℝ × ℝ) (i : Bool) :
    (∑ j : Bool, signKernel P a b j i) = 1 / 2 := by
  cases i <;> simp [sk_be] <;> ring


end P53Bin

namespace P53F

lemma dens4 (w : Fin 4 → ℝ) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (v : Fin 4 → Fock) (hv : ∀ i, ‖v i‖ = 1) :
    IsDensity (∑ i, (w i : ℂ) • InnerProductSpace.rankOne ℂ (v i) (v i)) := by
  let l : ℕ → ℝ := fun k => if h : k < 4 then w ⟨k, h⟩ else 0
  let f : ℕ → Fock := fun k => if h : k < 4 then v ⟨k, h⟩ else ket 0
  have hz : ∀ k ∉ Finset.range 4, l k = 0 := fun k hk => by
    simp only [Finset.mem_range] at hk; simp only [l, dif_neg hk]
  have hl : HasSum l 1 := by
    have : HasSum l (∑ b ∈ Finset.range 4, l b) := hasSum_sum_of_ne_finset_zero hz
    rw [Finset.sum_range] at this
    simp only [l, Fin.is_lt, dif_pos, Fin.eta, w1] at this
    exact this
  obtain ⟨X, h1, h2, -⟩ := dens l (fun k => by simp only [l]; split_ifs; exacts [w0 _, le_rfl]) hl f
    (fun k => by simp only [f]; split_ifs; exacts [hv _, ket_norm _])
  have h3 : HasSum (fun k => (l k : ℂ) • InnerProductSpace.rankOne ℂ (f k) (f k))
      (∑ k ∈ Finset.range 4, (l k : ℂ) • InnerProductSpace.rankOne ℂ (f k) (f k)) :=
    hasSum_sum_of_ne_finset_zero (fun k hk => by rw [hz k hk, Complex.ofReal_zero, zero_smul])
  rw [Finset.sum_range] at h3
  have e := h2.unique h3
  simp only [l, f, Fin.is_lt, dif_pos, Fin.eta] at e
  rw [← e]; exact h1

lemma pmix_eq {P : CoherentHeterodyneParameters} (V : GaussianAttack P) (a b : ℝ × ℝ) :
    physicalMixture V a b = ((1 / 2 : ℝ) : ℂ) •
        (((1 - bitError P a b : ℝ) : ℂ) • (physicalDyad V a b false false + physicalDyad V a b true true) +
          (bitError P a b : ℂ) • (physicalDyad V a b false true + physicalDyad V a b true false)) := by
  unfold physicalMixture
  simp only [Fintype.sum_bool, P53Bin.sk_be, if_true, Bool.true_eq_false, Bool.false_eq_true, if_false]
  push_cast
  module

lemma pdr_eq {P : CoherentHeterodyneParameters} (V : GaussianAttack P) (a b : ℝ × ℝ) (i : Bool) :
    physicalDR V a b i = ((1 - bitError P a b : ℝ) : ℂ) • physicalDyad V a b i i +
        (bitError P a b : ℂ) • physicalDyad V a b i (!i) := by
  have h : (∑ j : Bool, (signKernel P a b i j : ℂ)) = 1 / 2 := by
    have := congrArg (fun x : ℝ => (x : ℂ)) (P53Bin.sk_row P a b i)
    push_cast at this; exact this
  unfold physicalDR
  rw [h]
  cases i <;> simp only [Fintype.sum_bool, P53Bin.sk_be, if_true, Bool.true_eq_false, Bool.false_eq_true, if_false,
    Bool.not_true, Bool.not_false] <;> push_cast <;> module

lemma prr_eq {P : CoherentHeterodyneParameters} (V : GaussianAttack P) (a b : ℝ × ℝ) (j : Bool) :
    physicalRR V a b j = ((1 - bitError P a b : ℝ) : ℂ) • physicalDyad V a b j j +
        (bitError P a b : ℂ) • physicalDyad V a b (!j) j := by
  have h : (∑ i : Bool, (signKernel P a b i j : ℂ)) = 1 / 2 := by
    have := congrArg (fun x : ℝ => (x : ℂ)) (P53Bin.sk_col P a b j)
    push_cast at this; exact this
  unfold physicalRR
  rw [h]
  cases j <;> simp only [Fintype.sum_bool, P53Bin.sk_be, if_true, Bool.true_eq_false, Bool.false_eq_true, if_false,
    Bool.not_true, Bool.not_false] <;> push_cast <;> module

lemma two_dens {P : CoherentHeterodyneParameters} (V : GaussianAttack P) (a b : ℝ × ℝ) (e : ℝ) (e0 : 0 ≤ e) (e1 : e ≤ 1)
    (i j i' j' : Bool) : IsDensity (((1 - e : ℝ) : ℂ) • physicalDyad V a b i j + (e : ℂ) • physicalDyad V a b i' j') := by
  have := dens4 ![1 - e, e, 0, 0] (by intro k; fin_cases k <;> simp <;> linarith) (by simp [Fin.sum_univ_succ])
    ![eveVector V (signedAmplitude a i) (signedAmplitude b j), eveVector V (signedAmplitude a i') (signedAmplitude b j'),
      ket 0, ket 0] (by intro k; fin_cases k <;> simp [eve_norm, ket_norm])
  rw [Fin.sum_univ_four] at this
  change IsDensity (((1 - e : ℝ) : ℂ) • physicalDyad V a b i j + (e : ℂ) • physicalDyad V a b i' j' +
    ((0 : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ (ket 0 : Fock) (ket 0) +
    ((0 : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ (ket 0 : Fock) (ket 0)) at this
  rw [Complex.ofReal_zero, zero_smul, add_zero, add_zero] at this
  exact this

end P53F

attribute [local instance] Classical.propDecidable

theorem solution (P : CoherentHeterodyneParameters) (V : GaussianAttack P) :
    (∀ alpha beta : ℂ,
      (∀ k, Summable (fun n : ℕ => conj (coherentKet beta n) *
        V.interaction (coherentKet alpha) (n, k))) ∧
      (∀ k, eveBranch V alpha beta k = branchCoefficient V alpha beta k) ∧
      ‖eveBranch V alpha beta‖ ^ 2 = Real.pi * heterodyneDensity P alpha beta ∧
      0 < ‖eveBranch V alpha beta‖ ∧ ‖eveVector V alpha beta‖ = 1) ∧
    ∀ a b : ℝ × ℝ, 0 ≤ a.1 → 0 ≤ b.1 →
      let e := bitError P a b
      IsDensity (physicalMixture V a b) ∧
      (∀ i, IsDensity (physicalDR V a b i) ∧ IsDensity (physicalRR V a b i)) ∧
      physicalMixture V a b = ((1 / 2 : ℝ) : ℂ) •
        (((1 - e : ℝ) : ℂ) • (physicalDyad V a b false false + physicalDyad V a b true true) +
          (e : ℂ) • (physicalDyad V a b false true + physicalDyad V a b true false)) ∧
      physicalMixture V a b = ((1 / 2 : ℝ) : ℂ) •
        (physicalDR V a b false + physicalDR V a b true) ∧
      physicalMixture V a b = ((1 / 2 : ℝ) : ℂ) •
        (physicalRR V a b false + physicalRR V a b true) ∧
      (∀ i, physicalDR V a b i = ((1 - e : ℝ) : ℂ) • physicalDyad V a b i i +
        (e : ℂ) • physicalDyad V a b i (!i)) ∧
      (∀ j, physicalRR V a b j = ((1 - e : ℝ) : ℂ) • physicalDyad V a b j j +
        (e : ℂ) • physicalDyad V a b (!j) j) := by
  refine ⟨fun al be => ⟨fun k => (P53F.branch_hasSum V al be k).summable, P53F.branch_apply V al be,
    P53F.branch_norm V al be, P53F.branch_pos V al be, P53F.eve_norm V al be⟩, fun a b ha hb => ?_⟩
  have e0 := P53Bin.be_nonneg P a b
  have e1 : bitError P a b ≤ 1 := by linarith [P53Bin.be_le P a b ha hb]
  refine ⟨?_, fun i => ⟨?_, ?_⟩, P53F.pmix_eq V a b, ?_, ?_, P53F.pdr_eq V a b, P53F.prr_eq V a b⟩
  · have := P53F.dens4 ![(1 - bitError P a b) / 2, (1 - bitError P a b) / 2, bitError P a b / 2, bitError P a b / 2]
      (by intro k; fin_cases k <;> simp <;> linarith) (by simp [Fin.sum_univ_succ]; ring)
      ![eveVector V (signedAmplitude a false) (signedAmplitude b false),
        eveVector V (signedAmplitude a true) (signedAmplitude b true),
        eveVector V (signedAmplitude a false) (signedAmplitude b true),
        eveVector V (signedAmplitude a true) (signedAmplitude b false)]
      (by intro k; fin_cases k <;> simp [P53F.eve_norm])
    convert this using 1
    rw [P53F.pmix_eq]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, physicalDyad]
    simp
    module
  · rw [P53F.pdr_eq]; exact P53F.two_dens V a b _ e0 e1 _ _ _ _
  · rw [P53F.prr_eq]; exact P53F.two_dens V a b _ e0 e1 _ _ _ _
  · rw [P53F.pmix_eq, P53F.pdr_eq, P53F.pdr_eq]
    simp only [Bool.not_true, Bool.not_false]; module
  · rw [P53F.pmix_eq, P53F.prr_eq, P53F.prr_eq]
    simp only [Bool.not_true, Bool.not_false]; module

end
