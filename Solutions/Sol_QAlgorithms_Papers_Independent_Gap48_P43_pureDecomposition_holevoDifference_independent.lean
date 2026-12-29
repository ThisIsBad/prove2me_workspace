import Definitions.Def_QAlgorithms_Papers_Independent_Gap48_P43

noncomputable section
open scoped ENNReal
open QAlgorithms.RealRegisters (Hilbert)

namespace Fb7

instance instCFCRealHilbert (I : Type) :
    ContinuousFunctionalCalculus ℝ (Hilbert I →L[ℂ] Hilbert I) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

instance instIsoCFCRealHilbert (I : Type) :
    IsometricContinuousFunctionalCalculus ℝ (Hilbert I →L[ℂ] Hilbert I) IsSelfAdjoint :=
  IsSelfAdjoint.instIsometricContinuousFunctionalCalculus

section Generic
variable {H₁ H₂ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

lemma sa_adj_comp (M : H₂ →L[ℂ] H₁) : IsSelfAdjoint (ContinuousLinearMap.adjoint M ∘L M) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]

lemma sa_comp_adj (M : H₂ →L[ℂ] H₁) : IsSelfAdjoint (M ∘L ContinuousLinearMap.adjoint M) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]

theorem intertwine (M : H₂ →L[ℂ] H₁) (f : ℝ → ℝ) (hf : Continuous f) :
    M ∘L cfc f (ContinuousLinearMap.adjoint M ∘L M) =
      cfc f (M ∘L ContinuousLinearMap.adjoint M) ∘L M := by
  have ha : IsSelfAdjoint (ContinuousLinearMap.adjoint M ∘L M) := sa_adj_comp M
  have hb : IsSelfAdjoint (M ∘L ContinuousLinearMap.adjoint M) := sa_comp_adj M
  have hab : M ∘L (ContinuousLinearMap.adjoint M ∘L M) =
      (M ∘L ContinuousLinearMap.adjoint M) ∘L M := by
    simp only [ContinuousLinearMap.comp_assoc]
  let K : Set ℝ := spectrum ℝ (ContinuousLinearMap.adjoint M ∘L M) ∪
    spectrum ℝ (M ∘L ContinuousLinearMap.adjoint M)
  have hKc : IsCompact K :=
    (ContinuousFunctionalCalculus.isCompact_spectrum (p := IsSelfAdjoint)
      (ContinuousLinearMap.adjoint M ∘L M)).union
      (ContinuousFunctionalCalculus.isCompact_spectrum (p := IsSelfAdjoint)
        (M ∘L ContinuousLinearMap.adjoint M))
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  let ιa : C(spectrum ℝ (ContinuousLinearMap.adjoint M ∘L M), K) :=
    ⟨Set.inclusion Set.subset_union_left, continuous_inclusion _⟩
  let ιb : C(spectrum ℝ (M ∘L ContinuousLinearMap.adjoint M), K) :=
    ⟨Set.inclusion Set.subset_union_right, continuous_inclusion _⟩
  have hid : M ∘L cfcHom ha ((ContinuousMap.restrict K (ContinuousMap.id ℝ)).comp ιa) =
      cfcHom hb ((ContinuousMap.restrict K (ContinuousMap.id ℝ)).comp ιb) ∘L M := by
    have e1 : (ContinuousMap.restrict K (ContinuousMap.id ℝ)).comp ιa =
        ContinuousMap.restrict _ (ContinuousMap.id ℝ) := by ext x; rfl
    have e2 : (ContinuousMap.restrict K (ContinuousMap.id ℝ)).comp ιb =
        ContinuousMap.restrict _ (ContinuousMap.id ℝ) := by ext x; rfl
    rw [e1, e2, cfcHom_id ha, cfcHom_id hb]
    exact hab
  have key : ∀ g : C(K, ℝ), M ∘L cfcHom ha (g.comp ιa) = cfcHom hb (g.comp ιb) ∘L M := by
    intro g
    induction g using ContinuousMap.induction_on_of_compact with
    | const r =>
      rw [ContinuousMap.const_comp, ContinuousMap.const_comp]
      have e : ∀ (s : Set ℝ), ContinuousMap.const s r = algebraMap ℝ C(s, ℝ) r := fun s => rfl
      rw [e, e, AlgHomClass.commutes, AlgHomClass.commutes]
      refine ContinuousLinearMap.ext fun x => ?_
      simp [Algebra.algebraMap_eq_smul_one]
    | id => exact hid
    | star_id =>
      rw [star_trivial]
      exact hid
    | add f g hf hg =>
      rw [ContinuousMap.add_comp, ContinuousMap.add_comp, map_add, map_add,
        ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, hf, hg]
    | mul f g hf hg =>
      rw [ContinuousMap.mul_comp, ContinuousMap.mul_comp, map_mul, map_mul]
      refine ContinuousLinearMap.ext fun x => ?_
      have h1 := DFunLike.congr_fun hf (cfcHom ha (g.comp ιa) x)
      have h2 := DFunLike.congr_fun hg x
      simp only [ContinuousLinearMap.comp_apply] at h1 h2
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply]
      rw [h1, h2]
    | frequently f hf =>
      have hc : IsClosed {g : C(K, ℝ) | M ∘L cfcHom ha (g.comp ιa) = cfcHom hb (g.comp ιb) ∘L M} := by
        apply isClosed_eq
        · exact continuous_const.clm_comp
            ((cfcHom_continuous ha).comp (ContinuousMap.continuous_precomp ιa))
        · exact ((cfcHom_continuous hb).comp
            (ContinuousMap.continuous_precomp ιb)).clm_comp continuous_const
      exact hc.closure_subset (mem_closure_of_frequently_of_tendsto hf Filter.tendsto_id)
  have hfa : cfc f (ContinuousLinearMap.adjoint M ∘L M) =
      cfcHom ha ((ContinuousMap.restrict K ⟨f, hf⟩).comp ιa) := by
    rw [cfc_apply f _ ha hf.continuousOn]
    rfl
  have hfb : cfc f (M ∘L ContinuousLinearMap.adjoint M) =
      cfcHom hb ((ContinuousMap.restrict K ⟨f, hf⟩).comp ιb) := by
    rw [cfc_apply f _ hb hf.continuousOn]
    rfl
  rw [hfa, hfb]
  exact key _

end Generic



section Coord
variable {I J : Type}

lemma normsq (x : Hilbert I) : HasSum (fun i => ‖(x : I → ℂ) i‖ ^ 2) (‖x‖ ^ 2) := by
  have := lp.hasSum_norm (p := 2) (by norm_num) x
  simpa using this

lemma ofReal_normsq (x : Hilbert I) :
    ENNReal.ofReal (‖x‖ ^ 2) = ∑' i, ENNReal.ofReal (‖(x : I → ℂ) i‖ ^ 2) := by
  rw [← (normsq x).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) (normsq x).summable]

lemma coord_eq_inner [DecidableEq I] (x : Hilbert I) (i : I) :
    (x : I → ℂ) i = inner ℂ (lp.single 2 i (1 : ℂ)) x := by
  rw [lp.inner_single_left, RCLike.inner_apply]
  simp

lemma adj_coord [DecidableEq I] [DecidableEq J] (T : Hilbert J →L[ℂ] Hilbert I) (i : I) (j : J) :
    (ContinuousLinearMap.adjoint T (lp.single 2 i (1:ℂ)) : J → ℂ) j =
      star ((T (lp.single 2 j (1:ℂ)) : I → ℂ) i) := by
  rw [coord_eq_inner (ContinuousLinearMap.adjoint T _) j, ContinuousLinearMap.adjoint_inner_right,
    coord_eq_inner (T _) i, ← inner_conj_symm]
  rfl

lemma hs_swap [DecidableEq I] [DecidableEq J] (T : Hilbert J →L[ℂ] Hilbert I) :
    ∑' i, ENNReal.ofReal (‖ContinuousLinearMap.adjoint T (lp.single 2 i (1:ℂ))‖ ^ 2) =
      ∑' j, ENNReal.ofReal (‖T (lp.single 2 j (1:ℂ))‖ ^ 2) := by
  simp_rw [ofReal_normsq, adj_coord, norm_star]
  exact ENNReal.tsum_comm

/-- real part of a diagonal coefficient -/
def dg [DecidableEq I] (T : Hilbert I →L[ℂ] Hilbert I) (i : I) : ℝ :=
  ((T (lp.single 2 i (1:ℂ)) : I → ℂ) i).re

/-- clipped diagonal sum -/
def Tr [DecidableEq I] (T : Hilbert I →L[ℂ] Hilbert I) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (dg T i)

lemma tr_SSadj [DecidableEq I] [DecidableEq J] (S : Hilbert J →L[ℂ] Hilbert I) :
    Tr (S ∘L ContinuousLinearMap.adjoint S) =
      ∑' i, ENNReal.ofReal (‖ContinuousLinearMap.adjoint S (lp.single 2 i (1:ℂ))‖ ^ 2) := by
  unfold Tr dg
  refine tsum_congr fun i => ?_
  congr 1
  rw [coord_eq_inner, ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

lemma tr_comm [DecidableEq I] [DecidableEq J] (S : Hilbert J →L[ℂ] Hilbert I) :
    Tr (S ∘L ContinuousLinearMap.adjoint S) = Tr (ContinuousLinearMap.adjoint S ∘L S) := by
  have h2 : Tr (ContinuousLinearMap.adjoint S ∘L S) =
      ∑' j, ENNReal.ofReal (‖S (lp.single 2 j (1:ℂ))‖ ^ 2) := by
    have := tr_SSadj (ContinuousLinearMap.adjoint S)
    rwa [ContinuousLinearMap.adjoint_adjoint] at this
  rw [tr_SSadj, h2, hs_swap]

lemma tr_phi [DecidableEq I] [DecidableEq J] (M : Hilbert J →L[ℂ] Hilbert I) (φ : ℝ → ℝ)
    (hφ : Continuous φ) :
    Tr (cfc (fun x => φ x * x * φ x) (M ∘L ContinuousLinearMap.adjoint M)) =
      Tr (cfc (fun x => φ x * x * φ x) (ContinuousLinearMap.adjoint M ∘L M)) := by
  have hb : IsSelfAdjoint (M ∘L ContinuousLinearMap.adjoint M) := sa_comp_adj M
  have ha : IsSelfAdjoint (ContinuousLinearMap.adjoint M ∘L M) := sa_adj_comp M
  have hPsa : ContinuousLinearMap.adjoint (cfc φ (M ∘L ContinuousLinearMap.adjoint M)) =
      cfc φ (M ∘L ContinuousLinearMap.adjoint M) := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact (IsSelfAdjoint.cfc (f := φ) (a := M ∘L ContinuousLinearMap.adjoint M)).star_eq
  have hint : M ∘L cfc φ (ContinuousLinearMap.adjoint M ∘L M) =
      cfc φ (M ∘L ContinuousLinearMap.adjoint M) ∘L M := intertwine M φ hφ
  have e1 : cfc (fun x => φ x * x * φ x) (M ∘L ContinuousLinearMap.adjoint M) =
      (cfc φ (M ∘L ContinuousLinearMap.adjoint M) ∘L M) ∘L
        ContinuousLinearMap.adjoint (cfc φ (M ∘L ContinuousLinearMap.adjoint M) ∘L M) := by
    rw [cfc_mul (fun x => φ x * x) φ _ (hφ.mul continuous_id').continuousOn hφ.continuousOn,
      cfc_mul φ (fun x => x) _ hφ.continuousOn continuous_id'.continuousOn, cfc_id' ℝ _ hb,
      ContinuousLinearMap.adjoint_comp, hPsa]
    refine ContinuousLinearMap.ext fun x => ?_
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  have e2 : cfc (fun x => φ x * x * φ x) (ContinuousLinearMap.adjoint M ∘L M) =
      ContinuousLinearMap.adjoint (cfc φ (M ∘L ContinuousLinearMap.adjoint M) ∘L M) ∘L
        (cfc φ (M ∘L ContinuousLinearMap.adjoint M) ∘L M) := by
    have hf : (fun x => φ x * x * φ x) = (fun x => x * φ x * φ x) := by funext x; ring
    rw [hf, cfc_mul (fun x => x * φ x) φ _ (continuous_id'.mul hφ).continuousOn hφ.continuousOn,
      cfc_mul (fun x => x) φ _ continuous_id'.continuousOn hφ.continuousOn, cfc_id' ℝ _ ha,
      ContinuousLinearMap.adjoint_comp, hPsa]
    refine ContinuousLinearMap.ext fun x => ?_
    have h1 : ∀ y, M (cfc φ (ContinuousLinearMap.adjoint M ∘L M) y) =
        cfc φ (M ∘L ContinuousLinearMap.adjoint M) (M y) :=
      fun y => DFunLike.congr_fun hint y
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    rw [← h1, ← h1]
  rw [e1, e2, tr_comm]

/-- entropy function -/
def eta (x : ℝ) : ℝ := -x * Real.log x

def phiE (ε x : ℝ) : ℝ := Real.sqrt (-Real.log (max x ε))

def fE (ε x : ℝ) : ℝ := phiE ε x * x * phiE ε x

lemma fE_eq (ε x : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hx1 : x ≤ 1) :
    fE ε x = -x * Real.log (max x ε) := by
  have hm0 : 0 < max x ε := lt_max_of_lt_right hε
  have hm1 : max x ε ≤ 1 := max_le hx1 hε1
  have hl : Real.log (max x ε) ≤ 0 := Real.log_nonpos hm0.le hm1
  have hs : Real.sqrt (-Real.log (max x ε)) * Real.sqrt (-Real.log (max x ε)) =
      -Real.log (max x ε) := Real.mul_self_sqrt (by linarith)
  unfold fE phiE
  calc Real.sqrt (-Real.log (max x ε)) * x * Real.sqrt (-Real.log (max x ε))
      = x * (Real.sqrt (-Real.log (max x ε)) * Real.sqrt (-Real.log (max x ε))) := by ring
    _ = -x * Real.log (max x ε) := by rw [hs]; ring

lemma fE_le_eta (ε x : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    fE ε x ≤ eta x := by
  rw [fE_eq ε x hε hε1 hx1]
  unfold eta
  rcases hx0.eq_or_lt with h | h
  · subst h; simp
  · have : Real.log x ≤ Real.log (max x ε) := Real.log_le_log h (le_max_left _ _)
    nlinarith

lemma eta_sub_fE_le (ε x : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    eta x - fE ε x ≤ ε := by
  rw [fE_eq ε x hε hε1 hx1]
  unfold eta
  rcases hx0.eq_or_lt with h | h
  · subst h; simp; linarith
  · have hm0 : 0 < max x ε := lt_max_of_lt_right hε
    have hlog : Real.log (max x ε / x) ≤ max x ε / x - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hm0 h)
    rw [Real.log_div hm0.ne' h.ne'] at hlog
    have hmx : max x ε - x ≤ ε := by
      rcases le_total x ε with h' | h'
      · rw [max_eq_right h']; linarith
      · rw [max_eq_left h']; linarith
    have h3 : x * (Real.log (max x ε) - Real.log x) ≤ x * (max x ε / x - 1) :=
      mul_le_mul_of_nonneg_left hlog h.le
    have hx' : x ≠ 0 := h.ne'
    have e : x * (max x ε / x) = max x ε := by field_simp
    nlinarith

lemma phiE_cont (ε : ℝ) (hε : 0 < ε) : Continuous (phiE ε) := by
  unfold phiE
  exact ((continuous_id.max continuous_const).log (fun x => (lt_max_of_lt_right hε).ne')).neg.sqrt

lemma eta_cont : Continuous eta := by
  have e : eta = fun x => -(x * Real.log x) := by funext x; unfold eta; ring
  rw [e]
  exact Real.continuous_mul_log.neg

lemma fE_cont (ε : ℝ) (hε : 0 < ε) : Continuous (fE ε) := by
  unfold fE
  exact ((phiE_cont ε hε).mul continuous_id').mul (phiE_cont ε hε)

lemma spec_unit (M : Hilbert J →L[ℂ] Hilbert I) (hM : ‖M‖ ≤ 1) :
    ∀ x ∈ spectrum ℝ (M ∘L ContinuousLinearMap.adjoint M), 0 ≤ x ∧ x ≤ 1 := by
  intro x hx
  have hpos : 0 ≤ M ∘L ContinuousLinearMap.adjoint M :=
    (ContinuousLinearMap.nonneg_iff_isPositive _).mpr
      (ContinuousLinearMap.isPositive_self_comp_adjoint M)
  refine ⟨spectrum_nonneg_of_nonneg hpos hx, ?_⟩
  rcases subsingleton_or_nontrivial (Hilbert I) with hI | hI
  · haveI : Subsingleton (Hilbert I →L[ℂ] Hilbert I) :=
      ⟨fun f g => ContinuousLinearMap.ext fun y => Subsingleton.elim _ _⟩
    rw [spectrum.of_subsingleton] at hx
    simp at hx
  · haveI := hI
    have h1 : ‖x‖ ≤ ‖M ∘L ContinuousLinearMap.adjoint M‖ := spectrum.norm_le_norm_of_mem hx
    have h2 : ‖M ∘L ContinuousLinearMap.adjoint M‖ ≤ ‖M‖ * ‖ContinuousLinearMap.adjoint M‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    have h3 : ‖ContinuousLinearMap.adjoint M‖ = ‖M‖ := by simp
    rw [h3] at h2
    have h4 : ‖M‖ * ‖M‖ ≤ 1 := by nlinarith [norm_nonneg M]
    have := le_abs_self x
    rw [Real.norm_eq_abs] at h1
    linarith

lemma dg_le_norm [DecidableEq I] (T : Hilbert I →L[ℂ] Hilbert I) (i : I) : |dg T i| ≤ ‖T‖ := by
  have h1 : ‖(T (lp.single 2 i (1:ℂ)) : I → ℂ) i‖ ≤ ‖T (lp.single 2 i (1:ℂ))‖ :=
    lp.norm_apply_le_norm (by norm_num) _ _
  have h2 : ‖T (lp.single 2 i (1:ℂ))‖ ≤ ‖T‖ * ‖(lp.single 2 i (1:ℂ) : Hilbert I)‖ :=
    T.le_opNorm _
  have h3 : ‖(lp.single 2 i (1:ℂ) : Hilbert I)‖ = 1 := by
    rw [lp.norm_single (by norm_num)]; simp
  rw [h3, mul_one] at h2
  exact (Complex.abs_re_le_norm _).trans (h1.trans h2)

lemma dg_sub [DecidableEq I] (T T' : Hilbert I →L[ℂ] Hilbert I) (i : I) :
    dg (T - T') i = dg T i - dg T' i := by
  simp [dg]

lemma dg_mono [DecidableEq I] {T T' : Hilbert I →L[ℂ] Hilbert I} (h : T' ≤ T) (i : I) :
    dg T' i ≤ dg T i := by
  have hp := (ContinuousLinearMap.le_def T' T).mp h
  have h0 := hp.re_inner_nonneg_left (lp.single 2 i (1:ℂ))
  have e : inner ℂ ((T - T') (lp.single 2 i (1:ℂ))) (lp.single 2 i (1:ℂ)) =
      (starRingEnd ℂ) (((T - T') (lp.single 2 i (1:ℂ)) : I → ℂ) i) := by
    rw [lp.inner_single_right, RCLike.inner_apply]; simp
  rw [e] at h0
  have h5 : 0 ≤ dg (T - T') i := by
    unfold dg
    simpa using h0
  rw [dg_sub] at h5
  linarith

lemma main_le [DecidableEq I] [DecidableEq J] (M : Hilbert J →L[ℂ] Hilbert I) (hM : ‖M‖ ≤ 1) :
    Tr (cfc eta (M ∘L ContinuousLinearMap.adjoint M)) ≤
      Tr (cfc eta (ContinuousLinearMap.adjoint M ∘L M)) := by
  have hsb := spec_unit M hM
  have hsa : ∀ x ∈ spectrum ℝ (ContinuousLinearMap.adjoint M ∘L M), 0 ≤ x ∧ x ≤ 1 := by
    have := spec_unit (ContinuousLinearMap.adjoint M) (by simpa using hM)
    rwa [ContinuousLinearMap.adjoint_adjoint] at this
  rw [Tr, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  have hδ' : (0 : ℝ) < δ := NNReal.coe_pos.mpr hδ
  set N : ℕ := s.card with hN
  set ε : ℝ := min 1 ((δ : ℝ) / (N + 1)) with hε_def
  have hε0 : 0 < ε := lt_min one_pos (div_pos hδ' (by positivity))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεN : (N : ℝ) * ε ≤ δ := by
    have h1 : ε ≤ (δ : ℝ) / (N + 1) := min_le_right _ _
    have h2 : (N : ℝ) * ((δ : ℝ) / (N + 1)) ≤ δ := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    calc (N : ℝ) * ε ≤ N * ((δ : ℝ) / (N + 1)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ δ := h2
  have hnorm : ‖cfc eta (M ∘L ContinuousLinearMap.adjoint M) -
      cfc (fE ε) (M ∘L ContinuousLinearMap.adjoint M)‖ ≤ ε := by
    rw [← cfc_sub eta (fE ε) (M ∘L ContinuousLinearMap.adjoint M) eta_cont.continuousOn
      (fE_cont ε hε0).continuousOn]
    refine norm_cfc_le hε0.le fun x hx => ?_
    obtain ⟨h0, h1⟩ := hsb x hx
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have := fE_le_eta ε x hε0 hε1 h0 h1; linarith
    · exact eta_sub_fE_le ε x hε0 hε1 h0 h1
  have hent : ∀ i, dg (cfc eta (M ∘L ContinuousLinearMap.adjoint M)) i ≤
      dg (cfc (fE ε) (M ∘L ContinuousLinearMap.adjoint M)) i + ε := by
    intro i
    have h1 := dg_le_norm (cfc eta (M ∘L ContinuousLinearMap.adjoint M) -
      cfc (fE ε) (M ∘L ContinuousLinearMap.adjoint M)) i
    rw [dg_sub] at h1
    have := (abs_le.mp (h1.trans hnorm)).2
    linarith
  have hid : Tr (cfc (fE ε) (M ∘L ContinuousLinearMap.adjoint M)) =
      Tr (cfc (fE ε) (ContinuousLinearMap.adjoint M ∘L M)) :=
    tr_phi M (phiE ε) (phiE_cont ε hε0)
  have hmono : Tr (cfc (fE ε) (ContinuousLinearMap.adjoint M ∘L M)) ≤
      Tr (cfc eta (ContinuousLinearMap.adjoint M ∘L M)) := by
    have hle : cfc (fE ε) (ContinuousLinearMap.adjoint M ∘L M) ≤
        cfc eta (ContinuousLinearMap.adjoint M ∘L M) :=
      cfc_mono (fun x hx => fE_le_eta ε x hε0 hε1 (hsa x hx).1 (hsa x hx).2)
        (fE_cont ε hε0).continuousOn eta_cont.continuousOn
    exact ENNReal.tsum_le_tsum fun i => ENNReal.ofReal_le_ofReal (dg_mono hle i)
  calc ∑ i ∈ s, ENNReal.ofReal (dg (cfc eta (M ∘L ContinuousLinearMap.adjoint M)) i)
      ≤ ∑ i ∈ s, (ENNReal.ofReal (dg (cfc (fE ε) (M ∘L ContinuousLinearMap.adjoint M)) i) +
          ENNReal.ofReal ε) := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact (ENNReal.ofReal_le_ofReal (hent i)).trans ENNReal.ofReal_add_le
    _ = ∑ i ∈ s, ENNReal.ofReal (dg (cfc (fE ε) (M ∘L ContinuousLinearMap.adjoint M)) i) +
          N * ENNReal.ofReal ε := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ Tr (cfc (fE ε) (M ∘L ContinuousLinearMap.adjoint M)) + ENNReal.ofReal (N * ε) := by
        refine add_le_add (ENNReal.sum_le_tsum s) (le_of_eq ?_)
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    _ ≤ Tr (cfc eta (ContinuousLinearMap.adjoint M ∘L M)) + δ := by
        refine add_le_add (hid ▸ hmono) ?_
        calc ENNReal.ofReal (N * ε) ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hεN
          _ = δ := ENNReal.ofReal_coe_nnreal

lemma main_eq [DecidableEq I] [DecidableEq J] (M : Hilbert J →L[ℂ] Hilbert I) (hM : ‖M‖ ≤ 1) :
    Tr (cfc eta (M ∘L ContinuousLinearMap.adjoint M)) =
      Tr (cfc eta (ContinuousLinearMap.adjoint M ∘L M)) := by
  apply le_antisymm (main_le M hM)
  have := main_le (ContinuousLinearMap.adjoint M) (by simpa using hM)
  rwa [ContinuousLinearMap.adjoint_adjoint] at this

end Coord

end Fb7


namespace Fb7

open QAlgorithms.Papers.Independent.Dependency50.P33 (State PureState productCoeff rankOne)
open QAlgorithms.Papers.Independent.Frontier18.P01 (boundedConjugation traceSecond traceFirst)
open QAlgorithms.Papers.Independent.Frontier18.P18 (boundedOperator operatorCoeff)
open QAlgorithms.Papers.Independent.Claimed50.P35 (spectralEntropyBits)

section Build
variable {Q E I : Type}

lemma row_mem (w : Hilbert (Q × E)) (q : Q) :
    Memℓp (fun e : E => star ((w : Q × E → ℂ) (q, e))) 2 := by
  apply memℓp_gen
  have hs : Summable (fun z : Q × E => ‖(w : Q × E → ℂ) z‖ ^ 2) := (normsq w).summable
  have hinj : Function.Injective (fun e : E => (q, e)) := fun e e' h => (Prod.mk.inj h).2
  have : Summable (fun e : E => ‖(w : Q × E → ℂ) (q, e)‖ ^ 2) := hs.comp_injective hinj
  simpa [norm_star] using this

def row (w : Hilbert (Q × E)) (q : Q) : Hilbert E :=
  ⟨fun e => star ((w : Q × E → ℂ) (q, e)), row_mem w q⟩

lemma row_apply (w : Hilbert (Q × E)) (q : Q) (e : E) :
    (row w q : E → ℂ) e = star ((w : Q × E → ℂ) (q, e)) := rfl

lemma row_sq (w : Hilbert (Q × E)) : HasSum (fun q => ‖row w q‖ ^ 2) (‖w‖ ^ 2) := by
  refine (normsq w).prod_fiberwise fun q => ?_
  have := normsq (row w q)
  simpa [row_apply, norm_star] using this

lemma Mfun_mem (w : Hilbert (Q × E)) (x : Hilbert E) :
    Memℓp (fun q : Q => inner ℂ (row w q) x) 2 := by
  apply memℓp_gen
  have h2 : ((2 : ℝ≥0∞).toReal) = 2 := by norm_num
  rw [h2]
  refine Summable.of_nonneg_of_le (fun q => by positivity) (fun q => ?_)
    ((row_sq w).summable.mul_right (‖x‖ ^ 2))
  rw [Real.rpow_two, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

def Mlin (w : Hilbert (Q × E)) : Hilbert E →ₗ[ℂ] Hilbert Q where
  toFun x := ⟨fun q => inner ℂ (row w q) x, Mfun_mem w x⟩
  map_add' x y := by
    ext q
    simp only [lp.coeFn_add, Pi.add_apply]
    exact inner_add_right _ _ _
  map_smul' c x := by
    ext q
    simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    exact inner_smul_right _ _ _

lemma Mlin_apply (w : Hilbert (Q × E)) (x : Hilbert E) (q : Q) :
    (Mlin w x : Q → ℂ) q = inner ℂ (row w q) x := rfl

lemma Mlin_bound (w : Hilbert (Q × E)) (x : Hilbert E) : ‖Mlin w x‖ ≤ ‖w‖ * ‖x‖ := by
  have hs : Summable (fun q => ‖row w q‖ ^ 2 * ‖x‖ ^ 2) := (row_sq w).summable.mul_right _
  have hle : ‖Mlin w x‖ ^ 2 ≤ (‖w‖ * ‖x‖) ^ 2 := by
    rw [← (normsq (Mlin w x)).tsum_eq, mul_pow, ← (row_sq w).tsum_eq, ← tsum_mul_right]
    refine Summable.tsum_le_tsum (fun q => ?_) (normsq (Mlin w x)).summable hs
    rw [Mlin_apply, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
  nlinarith [norm_nonneg (Mlin w x), mul_nonneg (norm_nonneg w) (norm_nonneg x)]

def Mop (w : Hilbert (Q × E)) : Hilbert E →L[ℂ] Hilbert Q :=
  (Mlin w).mkContinuous ‖w‖ (Mlin_bound w)

lemma Mop_apply (w : Hilbert (Q × E)) (x : Hilbert E) (q : Q) :
    (Mop w x : Q → ℂ) q = inner ℂ (row w q) x := rfl

lemma Mop_norm (w : Hilbert (Q × E)) : ‖Mop w‖ ≤ ‖w‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

lemma Mop_single [DecidableEq E] (w : Hilbert (Q × E)) (j : E) (q : Q) :
    (Mop w (lp.single 2 j (1:ℂ)) : Q → ℂ) q = (w : Q × E → ℂ) (q, j) := by
  rw [Mop_apply, lp.inner_single_right, RCLike.inner_apply, row_apply]
  simp

lemma Mop_adj_single [DecidableEq Q] (w : Hilbert (Q × E)) (q : Q) :
    ContinuousLinearMap.adjoint (Mop w) (lp.single 2 q (1:ℂ)) = row w q := by
  refine ext_inner_right ℂ fun v => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, ← coord_eq_inner, Mop_apply]

lemma coeff_MMadj [DecidableEq Q] (w : Hilbert (Q × E)) (i j : Q) :
    ((Mop w ∘L ContinuousLinearMap.adjoint (Mop w)) (lp.single 2 j (1:ℂ)) : Q → ℂ) i =
      ∑' r : E, (w : Q × E → ℂ) (i, r) * star ((w : Q × E → ℂ) (j, r)) := by
  rw [ContinuousLinearMap.comp_apply, Mop_adj_single, Mop_apply, lp.inner_eq_tsum]
  refine tsum_congr fun r => ?_
  simp only [row_apply, RCLike.inner_apply, starRingEnd_apply, star_star]
  ring

lemma coeff_MadjM [DecidableEq E] (w : Hilbert (Q × E)) (i j : E) :
    ((ContinuousLinearMap.adjoint (Mop w) ∘L Mop w) (lp.single 2 j (1:ℂ)) : E → ℂ) i =
      ∑' r : Q, (w : Q × E → ℂ) (r, j) * star ((w : Q × E → ℂ) (r, i)) := by
  rw [ContinuousLinearMap.comp_apply,
    coord_eq_inner (ContinuousLinearMap.adjoint (Mop w) (Mop w (lp.single 2 j (1:ℂ)))) i,
    ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum]
  refine tsum_congr fun r => ?_
  rw [Mop_single, Mop_single, RCLike.inner_apply]
  simp

lemma inner_star_star (u v : Hilbert I) : inner ℂ (star u) (star v) = inner ℂ v u := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun i => ?_
  simp only [lp.star_apply, RCLike.inner_apply, starRingEnd_apply, star_star]
  ring

def conjLin (X : Hilbert I →L[ℂ] Hilbert I) : Hilbert I →ₗ[ℂ] Hilbert I where
  toFun x := star (X (star x))
  map_add' x y := by simp only [star_add, map_add]
  map_smul' c x := by simp only [star_smul, map_smul, star_star, RingHom.id_apply]

def conjOp (X : Hilbert I →L[ℂ] Hilbert I) : Hilbert I →L[ℂ] Hilbert I :=
  (conjLin X).mkContinuous ‖X‖ fun x => by
    show ‖star (X (star x))‖ ≤ ‖X‖ * ‖x‖
    rw [norm_star]
    calc ‖X (star x)‖ ≤ ‖X‖ * ‖star x‖ := X.le_opNorm _
      _ = ‖X‖ * ‖x‖ := by rw [norm_star]

lemma conjOp_apply (X : Hilbert I →L[ℂ] Hilbert I) (x : Hilbert I) :
    conjOp X x = star (X (star x)) := rfl

lemma conjOp_norm (X : Hilbert I →L[ℂ] Hilbert I) : ‖conjOp X‖ ≤ ‖X‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

def Phi : (Hilbert I →L[ℂ] Hilbert I) →⋆ₐ[ℝ] (Hilbert I →L[ℂ] Hilbert I) where
  toFun := conjOp
  map_one' := ContinuousLinearMap.ext fun x => by simp [conjOp_apply]
  map_mul' X Y := ContinuousLinearMap.ext fun x => by
    simp [conjOp_apply, ContinuousLinearMap.mul_def]
  map_zero' := ContinuousLinearMap.ext fun x => by simp [conjOp_apply]
  map_add' X Y := ContinuousLinearMap.ext fun x => by simp [conjOp_apply]
  commutes' r := ContinuousLinearMap.ext fun x => by
    simp [conjOp_apply, Algebra.algebraMap_eq_smul_one]
  map_star' X := by
    show conjOp (star X) = star (conjOp X)
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    rw [conjOp_apply, conjOp_apply]
    calc inner ℂ (star (ContinuousLinearMap.adjoint X (star x))) y
        = inner ℂ (star (ContinuousLinearMap.adjoint X (star x))) (star (star y)) := by
          rw [star_star]
      _ = inner ℂ (star y) (ContinuousLinearMap.adjoint X (star x)) := inner_star_star _ _
      _ = inner ℂ (X (star y)) (star x) := ContinuousLinearMap.adjoint_inner_right _ _ _
      _ = inner ℂ (star (star (X (star y)))) (star x) := by rw [star_star]
      _ = inner ℂ x (star (X (star y))) := by rw [inner_star_star]

lemma Phi_apply (X : Hilbert I →L[ℂ] Hilbert I) : Phi X = conjOp X := rfl

lemma Phi_cont : Continuous (Phi (I := I)) :=
  AddMonoidHomClass.continuous_of_bound (Phi (I := I)) 1 fun X => by
    rw [one_mul, Phi_apply]; exact conjOp_norm X

lemma Phi_cfc (f : ℝ → ℝ) (hf : Continuous f) (a : Hilbert I →L[ℂ] Hilbert I)
    (ha : IsSelfAdjoint a) : Phi (cfc f a) = cfc f (Phi a) :=
  StarAlgHom.map_cfc Phi f a hf.continuousOn Phi_cont ha (ha.map Phi)

lemma star_single [DecidableEq I] (i : I) :
    star (lp.single 2 i (1:ℂ)) = (lp.single 2 i (1:ℂ) : Hilbert I) := by
  ext j
  rw [lp.star_apply, lp.single_apply, Pi.single_apply]
  split_ifs <;> simp

lemma Phi_coord [DecidableEq I] (T : Hilbert I →L[ℂ] Hilbert I) (i j : I) :
    ((Phi T) (lp.single 2 j (1:ℂ)) : I → ℂ) i = star ((T (lp.single 2 j (1:ℂ)) : I → ℂ) i) := by
  rw [Phi_apply, conjOp_apply, star_single, lp.star_apply]

lemma Tr_Phi [DecidableEq I] (T : Hilbert I →L[ℂ] Hilbert I) : Tr (Phi T) = Tr T := by
  unfold Tr dg
  refine tsum_congr fun i => ?_
  rw [Phi_coord]
  exact congrArg ENNReal.ofReal (Complex.conj_re _)

lemma Tr_irrel (d₁ d₂ : DecidableEq I) (T : Hilbert I →L[ℂ] Hilbert I) :
    @Tr I d₁ T = @Tr I d₂ T := by
  rw [Subsingleton.elim d₁ d₂]

lemma opCoeff_apply [dI : DecidableEq I] (A : Hilbert I →L[ℂ] Hilbert I) (i j : I) :
    operatorCoeff A i j = (A (@lp.single I (fun _ => ℂ) _ dI 2 j 1) : I → ℂ) i := by
  have h : ∀ (d : DecidableEq I), (A (@lp.single I (fun _ => ℂ) _ d 2 j 1) : I → ℂ) i =
      (A (@lp.single I (fun _ => ℂ) _ dI 2 j 1) : I → ℂ) i := by
    intro d; rw [Subsingleton.elim d dI]
  exact h _

lemma opCoeff_inj [DecidableEq I] {A B : Hilbert I →L[ℂ] Hilbert I}
    (h : ∀ i j, (A (lp.single 2 j (1:ℂ)) : I → ℂ) i = (B (lp.single 2 j (1:ℂ)) : I → ℂ) i) :
    A = B := by
  have hb : ∀ j (c : ℂ), A (lp.single 2 j c) = B (lp.single 2 j c) := by
    intro j c
    have e : (lp.single 2 j c : Hilbert I) = c • lp.single 2 j (1:ℂ) := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [e, map_smul, map_smul]
    congr 1
    ext i
    exact h i j
  refine ContinuousLinearMap.ext fun x => ?_
  have hx := lp.hasSum_single (p := 2) (by norm_num) x
  have h1 := hx.mapL A
  have h2 := hx.mapL B
  simp only [hb] at h1
  exact h1.unique h2

lemma boundedOperator_eq [DecidableEq I] {X : Matrix I I ℂ} {A : Hilbert I →L[ℂ] Hilbert I}
    (h : ∀ i j, X i j = (A (lp.single 2 j (1:ℂ)) : I → ℂ) i) : boundedOperator X = A := by
  have hA : operatorCoeff A = X := by
    funext i j; rw [opCoeff_apply, h]
  have hex : ∃ B : Hilbert I →L[ℂ] Hilbert I, operatorCoeff B = X := ⟨A, hA⟩
  unfold boundedOperator
  rw [dif_pos hex]
  apply opCoeff_inj
  intro i j
  rw [← opCoeff_apply, ← opCoeff_apply, hex.choose_spec, hA]

lemma bO_bob [DecidableEq Q] (w : Hilbert (Q × E)) :
    boundedOperator (traceSecond (rankOne w)) = Mop w ∘L ContinuousLinearMap.adjoint (Mop w) := by
  apply boundedOperator_eq
  intro i j
  rw [coeff_MMadj]
  rfl

lemma bO_eve [DecidableEq E] (w : Hilbert (Q × E)) :
    boundedOperator (traceFirst (rankOne w)) =
      Phi (ContinuousLinearMap.adjoint (Mop w) ∘L Mop w) := by
  apply boundedOperator_eq
  intro i j
  rw [Phi_coord, coeff_MadjM, tsum_star]
  refine tsum_congr fun r => ?_
  simp only [rankOne, star_mul', star_star]
  ring

lemma key_entropy [DecidableEq Q] [DecidableEq E] (w : Hilbert (Q × E)) (hw : ‖w‖ ≤ 1) :
    spectralEntropyBits (traceSecond (rankOne w)) =
      spectralEntropyBits (traceFirst (rankOne w)) := by
  have hM : ‖Mop w‖ ≤ 1 := (Mop_norm w).trans hw
  have hb := bO_bob w
  have he := bO_eve w
  have hsa1 : IsSelfAdjoint (Mop w ∘L ContinuousLinearMap.adjoint (Mop w)) := sa_comp_adj _
  have hsa2 : IsSelfAdjoint (Phi (ContinuousLinearMap.adjoint (Mop w) ∘L Mop w)) :=
    (sa_adj_comp _).map Phi
  have hmain := main_eq (Mop w) hM
  have hphi : Tr (cfc eta (Phi (ContinuousLinearMap.adjoint (Mop w) ∘L Mop w))) =
      Tr (cfc eta (ContinuousLinearMap.adjoint (Mop w) ∘L Mop w)) := by
    rw [← Phi_cfc eta eta_cont _ (sa_adj_comp _), Tr_Phi]
  have key : Tr (cfc eta (Mop w ∘L ContinuousLinearMap.adjoint (Mop w))) =
      Tr (cfc eta (Phi (ContinuousLinearMap.adjoint (Mop w) ∘L Mop w))) := hmain.trans hphi.symm
  unfold spectralEntropyBits
  rw [hb, he, ← cfc_real_eq_complex (fun x => -x * Real.log x) hsa1,
    ← cfc_real_eq_complex (fun x => -x * Real.log x) hsa2]
  congr 1
  exact (Tr_irrel _ _ _).trans (key.trans (Tr_irrel _ _ _))


lemma basis_expand {J : Type} (dI : DecidableEq I) [DecidableEq J] (V : Hilbert I →L[ℂ] Hilbert J)
    (v : Hilbert I) (p : J) :
    HasSum (fun i => (V (@lp.single I (fun _ => ℂ) _ dI 2 i 1) : J → ℂ) p * (v : I → ℂ) i)
      ((V v : J → ℂ) p) := by
  have hx := ((lp.hasSum_single (p := 2) (by norm_num) v).mapL V).mapL
    (innerSL ℂ (lp.single 2 p (1:ℂ)))
  simp only [innerSL_apply_apply, ← coord_eq_inner] at hx
  have hfun : (fun i => (V (@lp.single I (fun _ => ℂ) _ dI 2 i 1) : J → ℂ) p * (v : I → ℂ) i) =
      (fun b => (V (lp.single 2 b ((v : I → ℂ) b)) : J → ℂ) p) := by
    funext i
    have e : (lp.single 2 i ((v : I → ℂ) i) : Hilbert I) =
        (v : I → ℂ) i • lp.single 2 i (1:ℂ) := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [e, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [hfun]
  exact hx

lemma conj_rankOne_aux {J : Type} (dI : DecidableEq I) (V : Hilbert I →L[ℂ] Hilbert J)
    (v : Hilbert I) (p q : J) :
    ∑' i, ∑' j, (V (@lp.single I (fun _ => ℂ) _ dI 2 i 1) : J → ℂ) p *
      ((v : I → ℂ) i * star ((v : I → ℂ) j)) *
        star ((V (@lp.single I (fun _ => ℂ) _ dI 2 j 1) : J → ℂ) q) =
      (V v : J → ℂ) p * star ((V v : J → ℂ) q) := by
  classical
  have h1 := (basis_expand dI V v p).tsum_eq
  have h2 := (basis_expand dI V v q).tsum_eq
  calc _ = ∑' i, ((V (@lp.single I (fun _ => ℂ) _ dI 2 i 1) : J → ℂ) p * (v : I → ℂ) i) *
          ∑' j, star ((V (@lp.single I (fun _ => ℂ) _ dI 2 j 1) : J → ℂ) q * (v : I → ℂ) j) := by
        refine tsum_congr fun i => ?_
        rw [← tsum_mul_left]
        refine tsum_congr fun j => ?_
        simp only [star_mul']; ring
    _ = (∑' i, (V (@lp.single I (fun _ => ℂ) _ dI 2 i 1) : J → ℂ) p * (v : I → ℂ) i) *
          star (∑' j, (V (@lp.single I (fun _ => ℂ) _ dI 2 j 1) : J → ℂ) q * (v : I → ℂ) j) := by
        rw [tsum_mul_right, tsum_star]
    _ = _ := by rw [h1, h2]

lemma conj_rankOne {J : Type} (V : Hilbert I →L[ℂ] Hilbert J) (v : Hilbert I) :
    boundedConjugation V (rankOne v) = rankOne (V v) := by
  funext p q
  exact conj_rankOne_aux _ V v p q

lemma prodVec_mem (u : Hilbert Q) (φ : Hilbert E) :
    Memℓp (fun z : Q × E => (u : Q → ℂ) z.1 * (φ : E → ℂ) z.2) 2 := by
  apply memℓp_gen
  have h2 : ((2 : ℝ≥0∞).toReal) = 2 := by norm_num
  rw [h2]
  have hs := Summable.mul_of_nonneg (normsq u).summable (normsq φ).summable
    (fun _ => by positivity) (fun _ => by positivity)
  refine hs.congr fun z => ?_
  rw [Real.rpow_two, norm_mul, mul_pow]

def prodVec (u : Hilbert Q) (φ : Hilbert E) : Hilbert (Q × E) := ⟨_, prodVec_mem u φ⟩

lemma prodVec_apply (u : Hilbert Q) (φ : Hilbert E) (z : Q × E) :
    (prodVec u φ : Q × E → ℂ) z = (u : Q → ℂ) z.1 * (φ : E → ℂ) z.2 := rfl

lemma prodVec_norm (u : Hilbert Q) (φ : Hilbert E) (hu : ‖u‖ = 1) (hφ : ‖φ‖ = 1) :
    ‖prodVec u φ‖ ≤ 1 := by
  have hs := Summable.mul_of_nonneg (normsq u).summable (normsq φ).summable
    (fun _ => by positivity) (fun _ => by positivity)
  have h := HasSum.mul (normsq u) (normsq φ) hs
  have h' := normsq (prodVec u φ)
  have e : (fun z : Q × E => ‖(prodVec u φ : Q × E → ℂ) z‖ ^ 2) =
      (fun z : Q × E => ‖(u : Q → ℂ) z.1‖ ^ 2 * ‖(φ : E → ℂ) z.2‖ ^ 2) := by
    funext z; rw [prodVec_apply, norm_mul, mul_pow]
  rw [e] at h'
  have h1 : ‖prodVec u φ‖ ^ 2 = 1 := by
    rw [h'.unique h, hu, hφ]; norm_num
  nlinarith [norm_nonneg (prodVec u φ)]

lemma productCoeff_rankOne (u : Hilbert Q) (φ : Hilbert E) :
    productCoeff (rankOne u) (rankOne φ) = rankOne (prodVec u φ) := by
  funext p q
  simp only [productCoeff, rankOne, prodVec_apply, star_mul']
  ring

end Build

open QAlgorithms.Papers.Independent.Gap48.P43
open QAlgorithms.Papers.Independent.Frontier18.P01 (CountableStateEnsemble)

lemma key_pure {Q E : Type} (d : PureDilation Q E) (psi : PureState Q) :
    spectralEntropyBits (bobOutput d psi.val.coefficients) =
      spectralEntropyBits (eveOutput d psi.val.coefficients) := by
  classical
  obtain ⟨u, hu, hcu⟩ := psi.property
  obtain ⟨φ, hφ, hcφ⟩ := d.initial.property
  have hw : ‖d.unitary.toLinearIsometry.toContinuousLinearMap (prodVec u φ)‖ ≤ 1 := by
    show ‖d.unitary (prodVec u φ)‖ ≤ 1
    rw [LinearIsometryEquiv.norm_map]
    exact prodVec_norm u φ hu hφ
  unfold bobOutput eveOutput
  rw [hcu, hcφ, productCoeff_rankOne, conj_rankOne]
  exact key_entropy _ hw

lemma coh_identity {Q E : Type} (d : PureDilation Q E) (a : CountableStateEnsemble Q)
    (hpure : ActivePure a) :
    (spectralEntropyBits (bobOutput d (averageInput a))).toReal -
      (spectralEntropyBits (eveOutput d (averageInput a))).toReal =
      holevoBits a (bobOutput d) - holevoBits a (eveOutput d) := by
  have hsum : (∑' n, a.weight n * spectralEntropyBits (bobOutput d (a.state n).coefficients)) =
      ∑' n, a.weight n * spectralEntropyBits (eveOutput d (a.state n).coefficients) := by
    refine tsum_congr fun n => ?_
    by_cases hn : a.weight n = 0
    · simp [hn]
    · obtain ⟨psi, hpsi⟩ := hpure n hn
      rw [← hpsi, key_pure d psi]
  unfold holevoBits
  rw [hsum]
  ring

end Fb7

open MeasureTheory
open scoped ENNReal BigOperators
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Gap48.P43
open QAlgorithms.Papers.Independent.Dependency50.P33
  (State PureState productCoeff)
open QAlgorithms.Papers.Independent.Frontier18.P01
  (CountableStateEnsemble boundedConjugation traceSecond traceFirst)
open QAlgorithms.Papers.Independent.Frontier18.P18
  (boundedOperator operatorCoeff)
open QAlgorithms.Papers.Independent.Claimed50.P35 (spectralEntropyBits)
open QAlgorithms.Papers.Independent.Frontier30.P10 (HilbertPOVM)

attribute [local instance] Classical.propDecidable Classical.decEq

/-- Two pure decompositions with the same average have the same Holevo difference. -/
theorem solution {Q E : Type}
    (d : PureDilation Q E) (a b : CountableStateEnsemble Q)
    (ha : ActivePure a) (hb : ActivePure b)
    (haverage : averageInput a = averageInput b)
    (haBob : FiniteOutputEntropies a (bobOutput d))
    (haEve : FiniteOutputEntropies a (eveOutput d))
    (hbBob : FiniteOutputEntropies b (bobOutput d))
    (hbEve : FiniteOutputEntropies b (eveOutput d)) :
    holevoBits a (bobOutput d) - holevoBits a (eveOutput d) =
      holevoBits b (bobOutput d) - holevoBits b (eveOutput d) := by
  rw [← Fb7.coh_identity d a ha, ← Fb7.coh_identity d b hb, haverage]

end
