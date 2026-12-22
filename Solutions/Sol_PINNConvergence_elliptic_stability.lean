import Mathlib
import Definitions.Def_PINNConvergence_Basic

open MeasureTheory Filter Topology

namespace Eo6

open PINNConvergence

section E1
variable {d : ℕ}

noncomputable def ee (i : Fin d) : Rd d := EuclideanSpace.single i 1

noncomputable def D2 (u : Rd d → ℝ) (x : Rd d) : Rd d →L[ℝ] Rd d →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ u) x

noncomputable def tr2 (A : Fin d → Fin d → ℝ) (H : Rd d →L[ℝ] Rd d →L[ℝ] ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * H (ee i) (ee j)

lemma ee_norm (i : Fin d) : ‖(ee i : Rd d)‖ = 1 := by simp [ee]

lemma tr2_add (A : Fin d → Fin d → ℝ) (H K : Rd d →L[ℝ] Rd d →L[ℝ] ℝ) :
    tr2 A (H + K) = tr2 A H + tr2 A K := by
  simp [tr2, mul_add, Finset.sum_add_distrib]

lemma tr2_sub (A : Fin d → Fin d → ℝ) (H K : Rd d →L[ℝ] Rd d →L[ℝ] ℝ) :
    tr2 A (H - K) = tr2 A H - tr2 A K := by
  simp [tr2, mul_sub, Finset.sum_sub_distrib]

lemma tr2_smul (A : Fin d → Fin d → ℝ) (c : ℝ) (H : Rd d →L[ℝ] Rd d →L[ℝ] ℝ) :
    tr2 A (c • H) = c * tr2 A H := by
  simp only [tr2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp; ring

/-- vectors as sums -/
lemma sum_ee (v : Rd d) : ∑ i, v i • ee i = v := by
  ext j
  simp [ee, Finset.sum_apply, Pi.single_apply]

lemma clm_sum (φ : Rd d →L[ℝ] ℝ) (v : Rd d) : φ v = ∑ i, v i * φ (ee i) := by
  conv_lhs => rw [← sum_ee v]
  simp [map_sum]

lemma bil_sum (H : Rd d →L[ℝ] Rd d →L[ℝ] ℝ) (v w : Rd d) :
    H v w = ∑ i, ∑ j, v i * w j * H (ee i) (ee j) := by
  conv_lhs => rw [← sum_ee v]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [clm_sum (H (ee i)) w, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

open scoped MatrixOrder ComplexOrder in
lemma tr2_nonpos (A : Fin d → Fin d → ℝ) (hs : ∀ i j, A i j = A j i)
    (hp : ∀ ξ : Fin d → ℝ, 0 ≤ ∑ i, ∑ j, A i j * ξ i * ξ j)
    (H : Rd d →L[ℝ] Rd d →L[ℝ] ℝ) (hH : ∀ v, H v v ≤ 0) : tr2 A H ≤ 0 := by
  classical
  have hM : (Matrix.of A).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · ext i j; simp [hs i j]
    · intro x
      refine (hp x).trans (le_of_eq ?_)
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp; ring
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  have hA : ∀ i j, A i j = ∑ k, B k i * B k j := by
    intro i j
    have := congrFun (congrFun hB i) j
    simpa [Matrix.mul_apply] using this
  have : tr2 A H = ∑ k, H (WithLp.toLp 2 (B k)) (WithLp.toLp 2 (B k)) := by
    simp only [tr2, hA, bil_sum H (WithLp.toLp 2 (B _)), Finset.sum_mul]
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
    rw [Finset.sum_comm]
    conv_lhs => 
      enter [2, i]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [this]
  exact Finset.sum_nonpos fun k _ => hH _

/-! C² calculus -/
lemma c2_fd {u : Rd d → ℝ} {x : Rd d} (h : ContDiffAt ℝ 2 u x) : HasFDerivAt u (fderiv ℝ u x) x :=
  (h.differentiableAt (by norm_num)).hasFDerivAt

lemma c2_fd1 {u : Rd d → ℝ} {x : Rd d} (h : ContDiffAt ℝ 2 u x) : ContDiffAt ℝ 1 (fderiv ℝ u) x :=
  h.fderiv_right (by norm_num)

lemma c2_fd2 {u : Rd d → ℝ} {x : Rd d} (h : ContDiffAt ℝ 2 u x) :
    HasFDerivAt (fderiv ℝ u) (D2 u x) x :=
  ((c2_fd1 h).differentiableAt (by norm_num)).hasFDerivAt

lemma c2_ev {u : Rd d → ℝ} {x : Rd d} (h : ContDiffAt ℝ 2 u x) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 u y :=
  h.eventually (by simp)

lemma D2_eq {u : Rd d → ℝ} {x : Rd d} {g : Rd d → Rd d →L[ℝ] ℝ} {H}
    (h1 : ∀ᶠ y in 𝓝 x, HasFDerivAt u (g y) y) (h2 : HasFDerivAt g H x) : D2 u x = H := by
  have : fderiv ℝ u =ᶠ[𝓝 x] g := h1.mono fun y hy => hy.fderiv
  exact (h2.congr_of_eventuallyEq this).fderiv

lemma fd_sub {u w : Rd d → ℝ} {x : Rd d} (h : ContDiffAt ℝ 2 u x) (h' : ContDiffAt ℝ 2 w x) :
    fderiv ℝ (fun z => u z - w z) x = fderiv ℝ u x - fderiv ℝ w x :=
  ((c2_fd h).sub (c2_fd h')).fderiv

lemma D2_sub {u w : Rd d → ℝ} {x : Rd d} (h : ContDiffAt ℝ 2 u x) (h' : ContDiffAt ℝ 2 w x) :
    D2 (fun z => u z - w z) x = D2 u x - D2 w x :=
  D2_eq (g := fun y => fderiv ℝ u y - fderiv ℝ w y)
    (((c2_ev h).and (c2_ev h')).mono fun _ hy => (c2_fd hy.1).sub (c2_fd hy.2))
    ((c2_fd2 h).sub (c2_fd2 h'))

lemma fd_add {u w : Rd d → ℝ} {x : Rd d} (h : ContDiffAt ℝ 2 u x) (h' : ContDiffAt ℝ 2 w x) :
    fderiv ℝ (fun z => u z + w z) x = fderiv ℝ u x + fderiv ℝ w x :=
  ((c2_fd h).add (c2_fd h')).fderiv

lemma D2_add {u w : Rd d → ℝ} {x : Rd d} (h : ContDiffAt ℝ 2 u x) (h' : ContDiffAt ℝ 2 w x) :
    D2 (fun z => u z + w z) x = D2 u x + D2 w x :=
  D2_eq (g := fun y => fderiv ℝ u y + fderiv ℝ w y)
    (((c2_ev h).and (c2_ev h')).mono fun _ hy => (c2_fd hy.1).add (c2_fd hy.2))
    ((c2_fd2 h).add (c2_fd2 h'))

lemma fd_cmul {u : Rd d → ℝ} {x : Rd d} (c : ℝ) (h : ContDiffAt ℝ 2 u x) :
    fderiv ℝ (fun z => c * u z) x = c • fderiv ℝ u x :=
  ((c2_fd h).const_mul c).fderiv

lemma D2_cmul {u : Rd d → ℝ} {x : Rd d} (c : ℝ) (h : ContDiffAt ℝ 2 u x) :
    D2 (fun z => c * u z) x = c • D2 u x :=
  D2_eq (g := fun y => c • fderiv ℝ u y)
    ((c2_ev h).mono fun _ hy => (c2_fd hy).const_mul c) ((c2_fd2 h).const_smul c)

lemma fd_const (c : ℝ) (x : Rd d) : fderiv ℝ (fun _ : Rd d => c) x = 0 := by simp

lemma D2_const (c : ℝ) (x : Rd d) : D2 (fun _ : Rd d => c) x = 0 :=
  D2_eq (g := fun _ => 0) (Eventually.of_forall fun y => hasFDerivAt_const c y) (hasFDerivAt_const _ x)

/-- affine substitution -/
lemma aff_fd (c : Rd d) (L : Rd d →L[ℝ] Rd d) (z : Rd d) : HasFDerivAt (fun y => c + L y) L z :=
  (L.hasFDerivAt).const_add c

lemma c2_aff {u : Rd d → ℝ} (c : Rd d) (L : Rd d →L[ℝ] Rd d) {z : Rd d}
    (h : ContDiffAt ℝ 2 u (c + L z)) : ContDiffAt ℝ 2 (fun y => u (c + L y)) z :=
  ContDiffAt.comp (g := u) (f := fun y => c + L y) z h (contDiffAt_const.add L.contDiff.contDiffAt)

lemma fd_aff {u : Rd d → ℝ} (c : Rd d) (L : Rd d →L[ℝ] Rd d) {z : Rd d}
    (h : ContDiffAt ℝ 2 u (c + L z)) :
    fderiv ℝ (fun y => u (c + L y)) z = (fderiv ℝ u (c + L z)).comp L :=
  ((c2_fd h).comp z (aff_fd c L z)).fderiv

lemma D2_aff {u : Rd d → ℝ} (c : Rd d) (L : Rd d →L[ℝ] Rd d) {z : Rd d}
    (h : ContDiffAt ℝ 2 u (c + L z)) (v w : Rd d) :
    D2 (fun y => u (c + L y)) z v w = D2 u (c + L z) (L v) (L w) := by
  have hc : ContinuousAt (fun y => c + L y) z := (aff_fd c L z).continuousAt
  have h1 : ∀ᶠ y in 𝓝 z, HasFDerivAt (fun y => u (c + L y)) ((fderiv ℝ u (c + L y)).comp L) y :=
    (hc.eventually (c2_ev h)).mono fun y hy => (c2_fd hy).comp y (aff_fd c L y)
  have h2 : HasFDerivAt (fun y => (fderiv ℝ u (c + L y)).comp L)
      (((ContinuousLinearMap.compL ℝ (Rd d) (Rd d) ℝ).flip L).comp ((D2 u (c + L z)).comp L)) z :=
    (((ContinuousLinearMap.compL ℝ (Rd d) (Rd d) ℝ).flip L).hasFDerivAt).comp z
      ((c2_fd2 h).comp z (aff_fd c L z))
  rw [D2_eq h1 h2]; rfl

/-- second-order necessary condition -/
lemma D2_nonpos_of_max {u : Rd d → ℝ} {x : Rd d} (h : ContDiffAt ℝ 2 u x) (hm : IsLocalMax u x)
    (v : Rd d) : D2 u x v v ≤ 0 := by
  by_contra hpos
  push Not at hpos
  set c := D2 u x v v with hc
  let φ : ℝ → ℝ := fun t => u (x + t • v)
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hcont : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    have := (hl 0).continuousAt.tendsto; simpa using this
  have h1 : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt φ (fderiv ℝ u (x + t • v) v) t :=
    (hcont.eventually (c2_ev h)).mono fun t ht => (c2_fd ht).comp_hasDerivAt t (hl t)
  have h2 : HasDerivAt (fun t : ℝ => fderiv ℝ u (x + t • v) v) c 0 := by
    have e0 : x + (0:ℝ) • v = x := by simp
    have := (c2_fd2 h)
    rw [← e0] at this
    have := (this.comp_hasDerivAt (0:ℝ) (hl 0))
    have := this.clm_apply (hasDerivAt_const (0:ℝ) v)
    simpa [hc] using this
  have hmax : ∀ᶠ t in 𝓝 (0:ℝ), φ t ≤ φ 0 := by
    have := hcont.eventually hm
    simpa [φ] using this
  let ψ : ℝ → ℝ := fun t => φ t - c / 4 * t ^ 2
  have h1' : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt ψ (fderiv ℝ u (x + t • v) v - c / 2 * t) t := by
    filter_upwards [h1] with t ht
    have := ht.sub ((hasDerivAt_pow 2 t).const_mul (c/4))
    convert! this using 1; simp; ring
  have hd1 : deriv ψ =ᶠ[𝓝 0] fun t => fderiv ℝ u (x + t • v) v - c / 2 * t :=
    h1'.mono fun t ht => ht.deriv
  have hd2 : deriv (deriv ψ) 0 = c / 2 := by
    rw [hd1.deriv_eq]
    have := h2.sub ((hasDerivAt_id (0:ℝ)).const_mul (c/2))
    simp only [id] at this
    exact this.deriv.trans (by ring)
  have hd0 : deriv ψ 0 = 0 := by
    rw [hd1.eq_of_nhds]; simp [hm.fderiv_eq_zero]
  have hmin := isLocalMin_of_deriv_deriv_pos (by rw [hd2]; positivity) hd0
    (h1'.self_of_nhds.continuousAt)
  have hf : ∀ᶠ t in 𝓝 (0:ℝ), t = 0 := by
    filter_upwards [hmin, hmax] with t a b
    simp only [ψ] at a
    by_contra ht
    have : 0 < c / 4 * t^2 := by positivity
    nlinarith
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp hf
  have := hb (y := δ/2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
  linarith

/-- touching point lemma -/
lemma touch {V : Set (Rd d)} (hV : IsOpen V) (hb : Bornology.IsBounded V) {z : Rd d → ℝ}
    (hz : ContinuousOn z (closure V)) (h2 : ∀ x ∈ V, ContDiffAt ℝ 2 z x)
    (hf : ∀ x ∈ frontier V, z x ≤ 0) {x0 : Rd d} (hx0 : x0 ∈ closure V) (hpos : 0 < z x0) :
    ∃ x ∈ V, z x0 ≤ z x ∧ fderiv ℝ z x = 0 ∧ ∀ v, D2 z x v v ≤ 0 := by
  obtain ⟨x, hx, hmax⟩ := hb.isCompact_closure.exists_isMaxOn ⟨x0, hx0⟩ hz
  have h0 : z x0 ≤ z x := hmax hx0
  have hxV : x ∈ V := by
    by_contra hn
    have : x ∈ frontier V := by rw [hV.frontier_eq]; exact ⟨hx, hn⟩
    linarith [hf x this]
  have hl : IsLocalMax z x := by
    filter_upwards [hV.mem_nhds hxV] with y hy using hmax (subset_closure hy)
  exact ⟨x, hxV, h0, hl.fderiv_eq_zero, D2_nonpos_of_max (h2 x hxV) hl⟩

end E1

section E2
variable {d : ℕ}

/-- ellipticity structure for a constant matrix -/
structure Ell (d : ℕ) (lam Lam : ℝ) (A : Fin d → Fin d → ℝ) : Prop where
  sym : ∀ i j, A i j = A j i
  ell : ∀ ξ : Fin d → ℝ, lam * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, A i j * ξ i * ξ j
  bd : ∀ i j, |A i j| ≤ Lam

lemma Ell.psd {lam Lam : ℝ} {A : Fin d → Fin d → ℝ} (h : Ell d lam Lam A) (hl : 0 < lam)
    (ξ : Fin d → ℝ) : 0 ≤ ∑ i, ∑ j, A i j * ξ i * ξ j :=
  le_trans (by positivity) (h.ell ξ)

lemma nsq (v : Rd d) : ∑ i, v i ^ 2 = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp

lemma abs_co (v : Rd d) (i : Fin d) : |v i| ≤ ‖v‖ := by
  have := PiLp.norm_apply_le v i; simpa using this

noncomputable def Av (A : Fin d → Fin d → ℝ) (v : Rd d) : Rd d := WithLp.toLp 2 (fun i => ∑ j, A i j * v j)

lemma inner_Av (A : Fin d → Fin d → ℝ) (v w : Rd d) :
    inner ℝ v (Av A w) = ∑ i, ∑ j, A i j * v i * w j := by
  simp only [PiLp.inner_apply, Av]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [RCLike.inner_apply, conj_trivial, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma Av_surj {lam Lam : ℝ} {A : Fin d → Fin d → ℝ} (h : Ell d lam Lam A) (hl : 0 < lam)
    (w : Rd d) : ∃ v, Av A v = w := by
  let T : Rd d →ₗ[ℝ] Rd d :=
    { toFun := Av A
      map_add' := fun x y => by ext i; simp [Av, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        ext i; simp [Av, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring }
  have hi : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 := h.ell v
    rw [← inner_Av A v v, show Av A v = 0 from hv, inner_zero_right, nsq] at h1
    have : ‖v‖ ^ 2 ≤ 0 := by
      by_contra hh; push Not at hh; nlinarith
    have : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
    exact norm_eq_zero.mp this
  exact (LinearMap.injective_iff_surjective.mp hi) w

lemma Av_norm {Lam : ℝ} {A : Fin d → Fin d → ℝ} (h : ∀ i j, |A i j| ≤ Lam) (v : Rd d) :
    ‖Av A v‖ ≤ d * (d * Lam) * ‖v‖ := by
  have h1 : ∀ i, |Av A v i| ≤ d * Lam * ‖v‖ := by
    intro i
    simp only [Av]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |A i j * v j| ≤ ∑ _j : Fin d, Lam * ‖v‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul (h i j) (abs_co v j) (abs_nonneg _) ((abs_nonneg _).trans (h i j))
      _ = d * Lam * ‖v‖ := by simp; ring
  calc ‖Av A v‖ = ‖∑ i, (Av A v) i • (ee i : Rd d)‖ := by rw [sum_ee]
    _ ≤ ∑ i, ‖(Av A v) i • (ee i : Rd d)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, d * Lam * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul, ee_norm, mul_one]; exact h1 i
    _ = _ := by simp; ring

/-- oblique reflection -/
noncomputable def refl (ν p : Rd d) (q : ℝ) : Rd d →L[ℝ] Rd d :=
  ContinuousLinearMap.id ℝ _ - (2 / q) • (innerSL ℝ ν).smulRight p

lemma refl_apply (ν p : Rd d) (q : ℝ) (z : Rd d) :
    refl ν p q z = z - (2 / q * inner ℝ ν z) • p := by
  simp [refl, smul_smul]

lemma inner_ee (ν : Rd d) (i : Fin d) : inner ℝ ν (ee i) = ν i := by
  simp [ee, EuclideanSpace.inner_single_right]

lemma tr2_refl {A : Fin d → Fin d → ℝ} (hs : ∀ i j, A i j = A j i) (ν : Rd d) {q : ℝ}
    (hq : q = inner ℝ ν (Av A ν)) (hq0 : q ≠ 0) (T : Rd d →L[ℝ] Rd d →L[ℝ] ℝ) :
    ∑ i, ∑ j, A i j * T (refl ν (Av A ν) q (ee i)) (refl ν (Av A ν) q (ee j)) = tr2 A T := by
  set p := Av A ν with hp
  have hpi : ∀ i, p i = ∑ j, A i j * ν j := fun i => rfl
  have h1 : ∑ i, ∑ j, A i j * (ν j * T (ee i) p) = T p p := by
    have : T p p = ∑ i, p i * T (ee i) p := by
      have := clm_sum (T.flip p) p; simpa using this
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hpi, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ i, ∑ j, A i j * (ν i * T p (ee j)) = T p p := by
    rw [Finset.sum_comm, clm_sum (T p) p]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hpi, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by rw [hs]; ring
  have h3 : ∑ i, ∑ j, A i j * (ν i * ν j) = q := by
    rw [hq, inner_Av]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have : ∀ i j, A i j * T (refl ν p q (ee i)) (refl ν p q (ee j)) =
      A i j * T (ee i) (ee j) - 2 / q * (A i j * (ν j * T (ee i) p))
      - 2 / q * (A i j * (ν i * T p (ee j))) + (2 / q) ^ 2 * T p p * (A i j * (ν i * ν j)) := by
    intro i j
    simp only [refl_apply, inner_ee, map_sub, map_smul, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2, h3, tr2]
  field_simp
  ring

noncomputable def barr (ν : Rd d) (c β s : ℝ) (z : Rd d) : ℝ :=
  c * ‖z‖ ^ 2 + β * (inner ℝ ν z * (s - inner ℝ ν z))

lemma barr_cd (ν : Rd d) (c β s : ℝ) : ContDiff ℝ 2 (barr ν c β s) := by
  unfold barr
  have h1 : ContDiff ℝ 2 (fun z : Rd d => ‖z‖ ^ 2) := contDiff_norm_sq ℝ
  have h2 : ContDiff ℝ 2 (fun z : Rd d => inner ℝ ν z) := (innerSL ℝ ν).contDiff
  fun_prop

noncomputable def iS : Rd d →L[ℝ] Rd d →L[ℝ] ℝ := innerSL ℝ

lemma iS_apply (v w : Rd d) : iS v w = inner ℝ v w := rfl

lemma iS_eq (v : Rd d) : iS v = innerSL ℝ v := rfl

lemma barr_D2 (ν : Rd d) (c β s : ℝ) (z v w : Rd d) :
    D2 (barr ν c β s) z v w = 2 * c * inner ℝ v w - 2 * β * (inner ℝ ν v * inner ℝ ν w) := by
  have h1 : ∀ y, HasFDerivAt (barr ν c β s)
      ((2 * c) • innerSL ℝ y + (β * (s - 2 * inner ℝ ν y)) • innerSL ℝ ν) y := by
    intro y
    have a := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul c
    have b : HasFDerivAt (fun z => inner ℝ ν z) (innerSL ℝ ν) y := (innerSL ℝ ν).hasFDerivAt
    have := a.add ((b.mul ((hasFDerivAt_const s y).sub b)).const_mul β)
    refine this.congr_fderiv ?_
    ext w
    simp; ring
  have h2 : HasFDerivAt (fun y => (2 * c) • innerSL ℝ y + (β * (s - 2 * inner ℝ ν y)) • innerSL ℝ ν)
      ((2 * c) • iS + (-(2 * β)) • (innerSL ℝ ν).smulRight (innerSL ℝ ν)) z := by
    have b : HasFDerivAt (fun z => inner ℝ ν z) (innerSL ℝ ν) z := (innerSL ℝ ν).hasFDerivAt
    have b1 : HasFDerivAt (fun y => (2 * c) • iS y) ((2 * c) • iS) z :=
      ((iS (d := d)).hasFDerivAt (x := z)).const_smul (2 * c)
    have := b1.add
      (((((hasFDerivAt_const s z).sub (b.const_mul 2))).const_mul β).smul_const (innerSL ℝ ν))
    refine this.congr_fderiv ?_
    ext v w
    simp; ring
  rw [D2_eq (Eventually.of_forall h1) h2]
  simp [iS_apply]; ring

lemma grad_est {lam Lam : ℝ} (hl : 0 < lam) (hL : 0 < Lam) {A : Fin d → Fin d → ℝ}
    (hA : Ell d lam Lam A) {G : Rd d → ℝ} {m h : Rd d} {R Q M : ℝ} (hR : 0 < R) (hQ : 0 < Q)
    (h2 : ∀ z ∈ Metric.closedBall m ((1 + 2 * (d * (d * Lam)) / lam) * R), ContDiffAt ℝ 2 G z)
    (hG : ∀ z ∈ Metric.closedBall m ((1 + 2 * (d * (d * Lam)) / lam) * R), |tr2 A (D2 G z)| ≤ Q)
    (hM : ∀ z ∈ Metric.closedBall m ((1 + 2 * (d * (d * Lam)) / lam) * R),
      ∀ z' ∈ Metric.closedBall m ((1 + 2 * (d * (d * Lam)) / lam) * R), |G z - G z'| ≤ M)
    (hh : ‖h‖ < R) :
    G (m + h) - G (m - h) ≤ (1 + (d * Lam + 2) / lam) * ‖h‖ * (M / R + Q * R) := by
  have hM0 : 0 ≤ M := by
    have hm : m ∈ Metric.closedBall m ((1 + 2 * (d * (d * Lam)) / lam) * R) :=
      Metric.mem_closedBall_self (by positivity)
    exact (abs_nonneg _).trans (hM m hm m hm)
  rcases eq_or_ne h 0 with rfl | hne
  · simp
  obtain ⟨ν, hν⟩ := Av_surj hA hl h
  have hν0 : ν ≠ 0 := by
    rintro rfl; apply hne; rw [← hν]; ext i; simp [Av]
  have hνp : 0 < ‖ν‖ := norm_pos_iff.mpr hν0
  set q : ℝ := inner ℝ ν (Av A ν) with hq
  have hq1 : lam * ‖ν‖ ^ 2 ≤ q := by rw [hq, inner_Av, ← nsq]; exact hA.ell ν
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq1
  have hνh : lam * ‖ν‖ ≤ ‖h‖ := by
    have : q ≤ ‖ν‖ * ‖h‖ := by rw [hq, hν]; exact real_inner_le_norm _ _
    have : ‖ν‖ * (lam * ‖ν‖) ≤ ‖ν‖ * ‖h‖ := by nlinarith
    exact le_of_mul_le_mul_left this hνp
  set κ := 1 + 2 * (d * (d * Lam)) / lam with hκ
  have hκ1 : 1 ≤ κ := by rw [hκ]; have : 0 ≤ 2 * (d * (d * Lam)) / lam := by positivity
                         linarith
  set L := refl ν (Av A ν) q with hLdef
  have hLn : ∀ z, ‖L z‖ ≤ κ * ‖z‖ := by
    intro z
    rw [hLdef, refl_apply]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 / q)]
    have a1 : |inner ℝ ν z| ≤ ‖ν‖ * ‖z‖ := abs_real_inner_le_norm _ _
    have a2 := Av_norm hA.bd ν
    have : 2 / q * |inner ℝ ν z| * ‖Av A ν‖ ≤ 2 / (lam * ‖ν‖ ^ 2) * (‖ν‖ * ‖z‖) * (d * (d * Lam) * ‖ν‖) := by
      gcongr
    refine (add_le_add_right this _).trans (le_of_eq ?_)
    rw [hκ]; field_simp
  have hcl : ∀ z : Rd d, ‖z‖ ≤ R → m + z ∈ Metric.closedBall m (κ * R) := by
    intro z hz
    rw [mem_closedBall_iff_norm]; simp only [add_sub_cancel_left]
    nlinarith
  have hcl' : ∀ z : Rd d, ‖z‖ ≤ R → m + L z ∈ Metric.closedBall m (κ * R) := by
    intro z hz
    rw [mem_closedBall_iff_norm]; simp only [add_sub_cancel_left]
    exact (hLn z).trans (by gcongr)
  set s := ‖ν‖ * R with hs
  set c := M / R ^ 2 with hc
  set β := (c * (d * Lam) + 2 * Q) / q with hβ
  have hc0 : 0 ≤ c := by positivity
  have hβ0 : 0 ≤ β := by positivity
  let I : Rd d →L[ℝ] Rd d := ContinuousLinearMap.id ℝ _
  let H : Rd d → ℝ := fun z => (G (m + I z) - G (m + L z)) - barr ν c β s z
  have hcd : ∀ z : Rd d, ‖z‖ ≤ R → ContDiffAt ℝ 2 H z := fun z hz =>
    ((c2_aff m I (h2 _ (hcl z hz))).sub (c2_aff m L (h2 _ (hcl' z hz)))).sub
      (barr_cd ν c β s).contDiffAt
  let V : Set (Rd d) := {z | ‖z‖ < R ∧ 0 < inner ℝ ν z}
  have hVo : IsOpen V := (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const (innerSL ℝ ν).continuous)
  have hVb : Bornology.IsBounded V := by
    refine (Metric.isBounded_ball (x := (0 : Rd d)) (r := R)).subset fun z hz => ?_
    simpa using hz.1
  have hVc : closure V ⊆ {z | ‖z‖ ≤ R ∧ 0 ≤ inner ℝ ν z} := by
    refine closure_minimal (fun z hz => ⟨hz.1.le, hz.2.le⟩) ?_
    exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const (innerSL ℝ ν).continuous)
  have hts : ∀ z : Rd d, ‖z‖ ≤ R → inner ℝ ν z ≤ s := fun z hz =>
    (real_inner_le_norm _ _).trans (by rw [hs]; gcongr)
  have key : H h ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hhV : h ∈ V := ⟨hh, by rw [← hν]; exact hq0⟩
    obtain ⟨z, hz, -, -, hD⟩ := touch hVo hVb
      (fun z hz => (hcd z (hVc hz).1).continuousAt.continuousWithinAt)
      (fun z hz => hcd z hz.1.le) (by
        intro z hz
        rw [hVo.frontier_eq] at hz
        obtain ⟨hz1, hz2⟩ := hz
        have hz1 := hVc hz1
        have t1 := hts z hz1.1
        have hb0 : 0 ≤ β * (inner ℝ ν z * (s - inner ℝ ν z)) :=
          mul_nonneg hβ0 (mul_nonneg hz1.2 (by linarith))
        by_cases ht : inner ℝ ν z = 0
        · have : L z = z := by rw [hLdef, refl_apply, ht]; simp
          simp only [H, this, I, barr, ht]
          simp; positivity
        · have hzR : ‖z‖ = R := by
            by_contra hzn
            exact hz2 ⟨lt_of_le_of_ne hz1.1 hzn, lt_of_le_of_ne hz1.2 (Ne.symm ht)⟩
          have := (abs_le.mp (hM _ (hcl z hz1.1) _ (hcl' z hz1.1))).2
          simp only [H, barr, hzR, I, ContinuousLinearMap.id_apply]
          have : c * R ^ 2 = M := by rw [hc]; field_simp
          linarith) (subset_closure hhV) hpos
    have t0 := tr2_nonpos A hA.sym (hA.psd hl) _ hD
    have e1 : D2 H z = D2 (fun y => G (m + I y)) z - D2 (fun y => G (m + L y)) z - D2 (barr ν c β s) z := by
      rw [← D2_sub (c2_aff m I (h2 _ (hcl z hz.1.le))) (c2_aff m L (h2 _ (hcl' z hz.1.le))),
        ← D2_sub ((c2_aff m I (h2 _ (hcl z hz.1.le))).sub (c2_aff m L (h2 _ (hcl' z hz.1.le))))
          (barr_cd ν c β s).contDiffAt]
    have e2 : tr2 A (D2 (fun y => G (m + I y)) z) = tr2 A (D2 G (m + z)) := by
      simp only [tr2, D2_aff m I (h2 _ (hcl z hz.1.le))]; rfl
    have e3 : tr2 A (D2 (fun y => G (m + L y)) z) = tr2 A (D2 G (m + L z)) := by
      rw [← tr2_refl hA.sym ν hq hq0.ne' (D2 G (m + L z))]
      simp only [tr2, D2_aff m L (h2 _ (hcl' z hz.1.le))]; rfl
    have e4 : tr2 A (D2 (barr ν c β s) z) ≤ 2 * c * (d * Lam) - 2 * β * q := by
      have : tr2 A (D2 (barr ν c β s) z) = 2 * c * ∑ i, A i i - 2 * β * q := by
        rw [hq, inner_Av]
        simp only [tr2, barr_D2, inner_ee, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · simp [ee, EuclideanSpace.inner_single_left]; ring
          · intro j _ hj; simp [ee, EuclideanSpace.inner_single_left, hj]
          · simp
        · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      rw [this]
      have : ∑ i, A i i ≤ d * Lam :=
        (Finset.sum_le_sum fun i _ => (le_abs_self _).trans (hA.bd i i)).trans (by simp)
      gcongr
    have hβq : β * q = c * (d * Lam) + 2 * Q := by rw [hβ]; field_simp
    have g1 := (abs_le.mp (hG _ (hcl z hz.1.le))).1
    have g2 := (abs_le.mp (hG _ (hcl' z hz.1.le))).2
    rw [e1, tr2_sub, tr2_sub, e2, e3] at t0
    linarith
  have hLh : L h = -h := by
    rw [hLdef, refl_apply, hν, show (inner ℝ ν h : ℝ) = q by rw [hq, hν]]
    rw [div_mul_cancel₀ _ hq0.ne', two_smul]; abel
  have hqs : (inner ℝ ν h : ℝ) = q := by rw [hq, hν]
  simp only [H, hLh, I, barr, hqs, ContinuousLinearMap.id_apply, ← sub_eq_add_neg] at key
  have k1 : β * (q * (s - q)) ≤ (c * (d * Lam) + 2 * Q) * (‖ν‖ * R) := by
    have : β * (q * (s - q)) = (c * (d * Lam) + 2 * Q) * (s - q) := by rw [hβ]; field_simp
    rw [this]; gcongr; linarith
  have k2 : (c * (d * Lam) + 2 * Q) * (‖ν‖ * R) ≤ (c * (d * Lam) + 2 * Q) * (‖h‖ / lam * R) := by
    gcongr; rw [le_div_iff₀ hl]; linarith
  have k3 : c * ‖h‖ ^ 2 ≤ M / R * ‖h‖ := by
    have : M / R * ‖h‖ = c * (R * ‖h‖) := by rw [hc]; field_simp
    rw [this, sq]; gcongr
  have k4 : (c * (d * Lam) + 2 * Q) * (‖h‖ / lam * R) = ‖h‖ / lam * (d * Lam * (M / R) + 2 * (Q * R)) := by
    rw [hc]; field_simp
  have hx : 0 ≤ M / R := by positivity
  have hy : 0 < Q * R := by positivity
  have k5 : ‖h‖ / lam * (d * Lam * (M / R) + 2 * (Q * R)) ≤ ‖h‖ / lam * ((d * Lam + 2) * (M / R + Q * R)) := by
    gcongr
    have : 0 ≤ d * Lam * (Q * R) := by positivity
    nlinarith
  have k6 : (1 + (d * Lam + 2) / lam) * ‖h‖ * (M / R + Q * R) =
      M / R * ‖h‖ + Q * R * ‖h‖ + ‖h‖ / lam * ((d * Lam + 2) * (M / R + Q * R)) := by
    field_simp
  have k7 : 0 ≤ Q * R * ‖h‖ := by positivity
  rw [k6]
  linarith

end E2

section E3
variable {d : ℕ}

lemma exists_small (α δ : ℝ) (ha : 0 < α) (hδ : 0 < δ) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε ^ α ≤ δ := by
  refine ⟨min 1 (δ ^ (1/α)), by positivity, min_le_left _ _, ?_⟩
  calc (min 1 (δ ^ (1/α))) ^ α ≤ (δ ^ (1/α)) ^ α :=
        Real.rpow_le_rpow (by positivity) (min_le_right _ _) ha.le
    _ = δ := by rw [← Real.rpow_mul hδ.le, one_div_mul_cancel ha.ne', Real.rpow_one]

lemma exists_large (α a b δ : ℝ) (h1 : α < 1) (hb : 0 ≤ b) (hδ : 0 < δ) :
    ∃ n : ℝ, 2 ≤ n ∧ (a + (b * n) ^ α) / n ≤ δ := by
  have t1 : Tendsto (fun n : ℝ => a / n + b ^ α * n ^ (-(1 - α))) atTop (𝓝 (0 + b ^ α * 0)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).add
      ((tendsto_rpow_neg_atTop (by linarith)).const_mul _)
  rw [mul_zero, add_zero] at t1
  obtain ⟨n, hn, h2⟩ := ((t1.eventually (gt_mem_nhds hδ)).and (eventually_ge_atTop 2)).exists
  refine ⟨n, h2, le_trans (le_of_eq ?_) hn.le⟩
  have hn0 : 0 < n := by linarith
  rw [Real.mul_rpow hb hn0.le, add_div, mul_div_assoc]
  congr 2
  rw [show -(1 - α) = α - 1 by ring, Real.rpow_sub hn0, Real.rpow_one]

lemma line_deriv {u : Rd d → ℝ} {z v : Rd d} {t : ℝ} (h : ContDiffAt ℝ 2 u (z + t • v)) :
    HasDerivAt (fun t : ℝ => u (z + t • v)) (fderiv ℝ u (z + t • v) v) t := by
  have hl : HasDerivAt (fun t : ℝ => z + t • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add z
  exact (c2_fd h).comp_hasDerivAt t hl

lemma line_deriv2 {u : Rd d → ℝ} {z v w : Rd d} {t : ℝ} (h : ContDiffAt ℝ 2 u (z + t • v)) :
    HasDerivAt (fun t : ℝ => fderiv ℝ u (z + t • v) w) (D2 u (z + t • v) v w) t := by
  have hl : HasDerivAt (fun t : ℝ => z + t • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add z
  have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ u (z + t • v)) (D2 u (z + t • v) v) t :=
    (c2_fd2 h).comp_hasDerivAt t hl
  exact ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt).comp_hasDerivAt t h1

lemma sd_approx {u : Rd d → ℝ} {z v : Rd d} {τ c η : ℝ} (hτ : 0 < τ) (hv : ‖v‖ ≤ 1)
    (h2 : ∀ a ∈ Metric.closedBall z τ, ContDiffAt ℝ 2 u a)
    (hη : ∀ a ∈ Metric.closedBall z τ, |D2 u a v v - c| ≤ η) :
    |(u (z + τ • v) + u (z - τ • v) - 2 * u z) / τ ^ 2 - c| ≤ 2 * η := by
  have hmem : ∀ t ∈ Set.Icc 0 τ, z + t • v ∈ Metric.closedBall z τ := by
    intro t ht
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    nlinarith [ht.1, ht.2, norm_nonneg v]
  have hmem' : ∀ t ∈ Set.Icc 0 τ, z + t • (-v) ∈ Metric.closedBall z τ := by
    intro t ht
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1,
      norm_neg]
    nlinarith [ht.1, ht.2, norm_nonneg v]
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hη z (Metric.mem_closedBall_self hτ.le))
  let φ' : ℝ → ℝ := fun t => fderiv ℝ u (z + t • v) v + fderiv ℝ u (z + t • (-v)) (-v) - 2 * c * t
  let φ : ℝ → ℝ := fun t => u (z + t • v) + u (z + t • (-v)) - c * t ^ 2
  have d2 : ∀ t ∈ Set.Icc 0 τ, HasDerivWithinAt φ'
      (D2 u (z + t • v) v v + D2 u (z + t • (-v)) (-v) (-v) - 2 * c) (Set.Icc 0 τ) t := by
    intro t ht
    have := ((line_deriv2 (w := v) (h2 _ (hmem t ht))).add
      (line_deriv2 (w := -v) (h2 _ (hmem' t ht)))).sub ((hasDerivAt_id t).const_mul (2 * c))
    exact (this.congr_deriv (by simp)).hasDerivWithinAt
  have d1 : ∀ t ∈ Set.Icc 0 τ, HasDerivWithinAt φ (φ' t) (Set.Icc 0 τ) t := by
    intro t ht
    have := ((line_deriv (h2 _ (hmem t ht))).add
      (line_deriv (h2 _ (hmem' t ht)))).sub ((hasDerivAt_pow 2 t).const_mul c)
    exact (this.congr_deriv (by simp [φ']; ring)).hasDerivWithinAt
  have h0 : (0:ℝ) ∈ Set.Icc 0 τ := ⟨le_rfl, hτ.le⟩
  have b2 : ∀ t ∈ Set.Icc 0 τ, ‖φ' t‖ ≤ 2 * η * τ := by
    intro t ht
    have := (convex_Icc 0 τ).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 2 * η) d2 (by
      intro s hs
      have a1 := hη _ (hmem s hs)
      have a2 := hη _ (hmem' s hs)
      simp only [map_neg, neg_apply, neg_neg] at a2 ⊢
      rw [Real.norm_eq_abs, abs_le] 
      rw [abs_le] at a1 a2
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]) h0 ht
    have e0 : φ' 0 = 0 := by simp [φ']
    rw [e0, sub_zero, sub_zero, Real.norm_eq_abs t, abs_of_nonneg ht.1] at this
    exact this.trans (by gcongr; exact ht.2)
  have := (convex_Icc 0 τ).norm_image_sub_le_of_norm_hasDerivWithin_le d1 b2 h0
    (⟨hτ.le, le_rfl⟩ : τ ∈ Set.Icc 0 τ)
  have e1 : (u (z + τ • v) + u (z - τ • v) - 2 * u z) / τ ^ 2 - c = (φ τ - φ 0) / τ ^ 2 := by
    simp only [φ, smul_neg, ← sub_eq_add_neg]
    field_simp; simp; ring
  rw [e1, abs_div, abs_of_pos (by positivity : 0 < τ ^ 2), div_le_iff₀ (by positivity)]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_pos hτ] at this
  linarith

lemma fd_bound {u : Rd d → ℝ} {z : Rd d} {τ M S : ℝ} (hτ : 0 < τ)
    (h2 : ∀ a ∈ Metric.closedBall z τ, ContDiffAt ℝ 2 u a)
    (hM : ∀ a ∈ Metric.closedBall z τ, |u a| ≤ M)
    (hS : ∀ a ∈ Metric.closedBall z τ, ‖D2 u a‖ ≤ S) : ‖fderiv ℝ u z‖ ≤ 2 * M / τ + S * τ := by
  have hz : z ∈ Metric.closedBall z τ := Metric.mem_closedBall_self hτ.le
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM z hz)
  have hS0 : 0 ≤ S := (norm_nonneg (D2 u z)).trans (hS z hz)
  have h1 : ∀ a ∈ Metric.closedBall z τ, ‖fderiv ℝ u a - fderiv ℝ u z‖ ≤ S * τ := by
    intro a ha
    refine ((convex_closedBall z τ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y hy => (c2_fd2 (h2 y hy)).hasFDerivWithinAt) hS hz ha).trans ?_
    gcongr
    exact mem_closedBall_iff_norm.mp ha
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv => ?_
  have hy : z + τ • v ∈ Metric.closedBall z τ := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, hv, Real.norm_eq_abs, abs_of_pos hτ,
      mul_one]
  have := (convex_closedBall z τ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun y hy => (c2_fd (h2 y hy)).hasFDerivWithinAt) h1 hz hy
  rw [add_sub_cancel_left, norm_smul, hv, Real.norm_eq_abs τ, abs_of_pos hτ, mul_one, map_smul,
    smul_eq_mul, Real.norm_eq_abs] at this
  have a1 := abs_le.mp (hM _ hy)
  have a2 := abs_le.mp (hM _ hz)
  rw [abs_le] at this
  have e : 2 * M / τ + S * τ = (2 * M + S * τ * τ) / τ := by field_simp
  rw [e, le_div_iff₀ hτ, Real.norm_eq_abs, ← abs_of_pos hτ, ← abs_mul, abs_of_pos hτ, abs_le]
  constructor <;> linarith [this.1, this.2, a1.1, a1.2, a2.1, a2.2]

lemma op_diag {H : Rd d →L[ℝ] Rd d →L[ℝ] ℝ} (hs : ∀ v w, H v w = H w v) {S : ℝ} (hS : 0 ≤ S)
    (h : ∀ v, ‖v‖ ≤ 1 → |H v v| ≤ S) : ‖H‖ ≤ 2 * S := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv => ?_
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun w hw => ?_
  have e1 : H v w = H ((1/2:ℝ) • (v + w)) ((1/2:ℝ) • (v + w)) - H ((1/2:ℝ) • (v - w)) ((1/2:ℝ) • (v - w)) := by
    simp only [map_smul, map_add, map_sub, _root_.smul_apply, _root_.add_apply, _root_.sub_apply,
      smul_eq_mul, hs w v]
    ring
  have a1 := h ((1/2:ℝ) • (v + w)) (by
    rw [norm_smul]; have := norm_add_le v w; rw [hv, hw] at this; norm_num; linarith)
  have a2 := h ((1/2:ℝ) • (v - w)) (by
    rw [norm_smul]; have := norm_sub_le v w; rw [hv, hw] at this; norm_num; linarith)
  rw [e1, Real.norm_eq_abs]
  rw [abs_le] at a1 a2 ⊢
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

lemma D2_symm {u : Rd d → ℝ} {x : Rd d} (h : ContDiffAt ℝ 2 u x) (v w : Rd d) :
    D2 u x v w = D2 u x w v := by
  have := h.isSymmSndFDerivAt (by simp)
  exact this v w

noncomputable def SD (u : Rd d → ℝ) (p : Rd d) (k : ℝ) (z : Rd d) : ℝ :=
  k * ((u (p + (ContinuousLinearMap.id ℝ (Rd d)) z) + u (-p + (ContinuousLinearMap.id ℝ (Rd d)) z)) - 2 * u z)

lemma SD_cd {u : Rd d → ℝ} {p z : Rd d} (k : ℝ) (h1 : ContDiffAt ℝ 2 u (p + z))
    (h2 : ContDiffAt ℝ 2 u (-p + z)) (h3 : ContDiffAt ℝ 2 u z) : ContDiffAt ℝ 2 (SD u p k) z :=
  contDiffAt_const.mul (((c2_aff p (ContinuousLinearMap.id ℝ (Rd d)) h1).add
    (c2_aff (-p) (ContinuousLinearMap.id ℝ (Rd d)) h2)).sub (contDiffAt_const.mul h3))

lemma SD_tr {u : Rd d → ℝ} {p z : Rd d} (k : ℝ) (A : Fin d → Fin d → ℝ) (h1 : ContDiffAt ℝ 2 u (p + z))
    (h2 : ContDiffAt ℝ 2 u (-p + z)) (h3 : ContDiffAt ℝ 2 u z) :
    tr2 A (D2 (SD u p k) z) = k * (tr2 A (D2 u (p + z)) + tr2 A (D2 u (-p + z)) - 2 * tr2 A (D2 u z)) := by
  have a1 := c2_aff p (ContinuousLinearMap.id ℝ (Rd d)) h1
  have a2 := c2_aff (-p) (ContinuousLinearMap.id ℝ (Rd d)) h2
  have a3 : ContDiffAt ℝ 2 (fun z => 2 * u z) z := contDiffAt_const.mul h3
  unfold SD
  rw [D2_cmul k ((a1.add a2).sub a3), D2_sub (a1.add a2) a3, D2_add a1 a2, D2_cmul 2 h3,
    tr2_smul, tr2_sub, tr2_add, tr2_smul]
  have e1 : tr2 A (D2 (fun y => u (p + (ContinuousLinearMap.id ℝ (Rd d)) y)) z) = tr2 A (D2 u (p + z)) := by
    simp only [tr2, D2_aff p (ContinuousLinearMap.id ℝ (Rd d)) h1]; rfl
  have e2 : tr2 A (D2 (fun y => u (-p + (ContinuousLinearMap.id ℝ (Rd d)) y)) z) = tr2 A (D2 u (-p + z)) := by
    simp only [tr2, D2_aff (-p) (ContinuousLinearMap.id ℝ (Rd d)) h2]; rfl
  rw [e1, e2]

/-- key one-step oscillation estimate -/
lemma step {lam Lam α : ℝ} (d : ℕ) (hl : 0 < lam) (hL : 0 < Lam) (h0 : 0 < α) (h1 : α < 1) {θ : ℝ} (hθ : 0 < θ) :
    ∃ N C : ℝ, 1 ≤ N ∧ 0 < C ∧ ∀ (A : Fin d → Fin d → ℝ), Ell d lam Lam A →
      ∀ (u : Rd d → ℝ) (m h : Rd d) (K F : ℝ), 0 ≤ K → 0 < F → h ≠ 0 →
      (∀ z ∈ Metric.closedBall m (N * ‖h‖), ContDiffAt ℝ 2 u z) →
      (∀ z ∈ Metric.closedBall m (N * ‖h‖), ∀ z' ∈ Metric.closedBall m (N * ‖h‖),
        ‖D2 u z - D2 u z'‖ ≤ K * ‖z - z'‖ ^ α) →
      (∀ z ∈ Metric.closedBall m (N * ‖h‖), ∀ z' ∈ Metric.closedBall m (N * ‖h‖),
        |tr2 A (D2 u z) - tr2 A (D2 u z')| ≤ F * ‖z - z'‖ ^ α) →
      ∀ v : Rd d, ‖v‖ ≤ 1 →
        D2 u (m + h) v v - D2 u (m - h) v v ≤ (θ * K + C * F) * ‖h‖ ^ α := by
  set κ := 1 + 2 * (d * (d * Lam)) / lam with hκ
  set C0 := 1 + (d * Lam + 2) / lam with hC0
  have hκ1 : 1 ≤ κ := by
    rw [hκ]; have : 0 ≤ 2 * (d * (d * Lam)) / lam := by positivity
    linarith
  have hC0p : 0 < C0 := by positivity
  obtain ⟨n, hn2, hn⟩ := exists_large α 4 (2 * κ) (θ / 2 / C0) h1 (by positivity) (by positivity)
  obtain ⟨ε, hε, hε1, hεα⟩ := exists_small α (θ / 8) h0 (by positivity)
  have hn0 : 0 < n := by linarith
  refine ⟨κ * n + 1, C0 * (2 * ε ^ α / ε ^ 2 * n), by nlinarith, by positivity, ?_⟩
  intro A hA u m h K F hK hF hh h2 hD hT v hv
  set s := ‖h‖ with hs
  have hs0 : 0 < s := norm_pos_iff.mpr hh
  set τ := ε * s with hτ
  have hτ0 : 0 < τ := by positivity
  have hτs : τ ≤ s := by rw [hτ]; nlinarith
  have hsub : ∀ z ∈ Metric.closedBall m (κ * (n * s)), Metric.closedBall z τ ⊆
      Metric.closedBall m ((κ * n + 1) * s) := by
    intro z hz
    refine Metric.closedBall_subset_closedBall' ?_
    rw [Metric.mem_closedBall] at hz
    nlinarith
  have hpv : ‖τ • v‖ ≤ τ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ0]; nlinarith [norm_nonneg v]
  have hp1 : ∀ z : Rd d, τ • v + z ∈ Metric.closedBall z τ := fun z => by
    rw [mem_closedBall_iff_norm]; simpa using hpv
  have hp2 : ∀ z : Rd d, -(τ • v) + z ∈ Metric.closedBall z τ := fun z => by
    rw [mem_closedBall_iff_norm]; simpa using hpv
  have hzz : ∀ z : Rd d, z ∈ Metric.closedBall z τ := fun z => Metric.mem_closedBall_self hτ0.le
  let G := SD u (τ • v) (1 / τ ^ 2)
  have hGD : ∀ z ∈ Metric.closedBall m (κ * (n * s)), |G z - D2 u z v v| ≤ 2 * (K * τ ^ α) := by
    intro z hz
    have := sd_approx (c := D2 u z v v) (η := K * τ ^ α) hτ0 hv (fun a ha => h2 a (hsub z hz ha)) (by
      intro a ha
      have e : D2 u a v v - D2 u z v v = (D2 u a - D2 u z) v v := by simp
      rw [e, ← Real.norm_eq_abs]
      refine ((D2 u a - D2 u z).le_opNorm₂ v v).trans ?_
      have a1 := hD a (hsub z hz ha) z (hsub z hz (hzz z))
      have a2 : ‖a - z‖ ^ α ≤ τ ^ α :=
        Real.rpow_le_rpow (norm_nonneg _) (mem_closedBall_iff_norm.mp ha) h0.le
      calc ‖D2 u a - D2 u z‖ * ‖v‖ * ‖v‖ ≤ ‖D2 u a - D2 u z‖ * 1 * 1 := by gcongr
        _ ≤ K * τ ^ α := by rw [mul_one, mul_one]; exact a1.trans (by gcongr))
    have e : G z = (u (z + τ • v) + u (z - τ • v) - 2 * u z) / τ ^ 2 := by
      simp only [G, SD, ContinuousLinearMap.id_apply]
      rw [add_comm (τ • v) z, neg_add_eq_sub]; ring
    rw [e]; exact this
  have hGc : ∀ z ∈ Metric.closedBall m (κ * (n * s)), ContDiffAt ℝ 2 G z := fun z hz =>
    SD_cd _ (h2 _ (hsub z hz (hp1 z))) (h2 _ (hsub z hz (hp2 z))) (h2 _ (hsub z hz (hzz z)))
  have hmain := grad_est hl hL hA (G := G) (m := m) (h := h) (R := n * s) (Q := 2 * F * τ ^ α / τ ^ 2)
    (M := K * (4 * τ ^ α + (2 * κ * (n * s)) ^ α)) (by positivity) (by positivity) hGc (by
      intro z hz
      rw [SD_tr _ _ (h2 _ (hsub z hz (hp1 z))) (h2 _ (hsub z hz (hp2 z))) (h2 _ (hsub z hz (hzz z)))]
      have a1 := hT _ (hsub z hz (hp1 z)) _ (hsub z hz (hzz z))
      have a2 := hT _ (hsub z hz (hp2 z)) _ (hsub z hz (hzz z))
      rw [add_sub_cancel_right] at a1 a2
      rw [norm_neg] at a2
      have a3 : ‖τ • v‖ ^ α ≤ τ ^ α := Real.rpow_le_rpow (norm_nonneg _) hpv h0.le
      have a4 : F * ‖τ • v‖ ^ α ≤ F * τ ^ α := by gcongr
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / τ ^ 2), one_div_mul_eq_div]
      gcongr
      rw [abs_le] at a1 a2 ⊢
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]) (by
      intro z hz z' hz'
      have b1 := hGD z hz
      have b2 := hGD z' hz'
      have b3 : |D2 u z v v - D2 u z' v v| ≤ K * (2 * κ * (n * s)) ^ α := by
        have e : D2 u z v v - D2 u z' v v = (D2 u z - D2 u z') v v := by simp
        rw [e, ← Real.norm_eq_abs]
        refine ((D2 u z - D2 u z').le_opNorm₂ v v).trans ?_
        have a1 := hD z (hsub z hz (hzz z)) z' (hsub z' hz' (hzz z'))
        have a2 : ‖z - z'‖ ^ α ≤ (2 * κ * (n * s)) ^ α := by
          refine Real.rpow_le_rpow (norm_nonneg _) ?_ h0.le
          rw [← dist_eq_norm]
          have := dist_triangle_right z z' m
          rw [Metric.mem_closedBall] at hz hz'
          linarith
        calc ‖D2 u z - D2 u z'‖ * ‖v‖ * ‖v‖ ≤ ‖D2 u z - D2 u z'‖ * 1 * 1 := by gcongr
          _ ≤ _ := by rw [mul_one, mul_one]; exact a1.trans (by gcongr)
      rw [abs_le] at b1 b2 b3 ⊢
      constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]) (by
      show s < n * s
      nlinarith)
  have hmh : ∀ w : Rd d, ‖w‖ = s → m + w ∈ Metric.closedBall m (κ * (n * s)) := by
    intro w hw
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, hw]
    have : 1 * (1 * s) ≤ κ * (n * s) := by gcongr; linarith
    linarith
  have c1 := (abs_le.mp (hGD _ (hmh h rfl))).1
  have c2 := (abs_le.mp (hGD _ (hmh (-h) (norm_neg h)))).2
  rw [← sub_eq_add_neg] at c2
  have hτα : τ ^ α = ε ^ α * s ^ α := Real.mul_rpow hε.le hs0.le
  have hκα : (2 * κ * (n * s)) ^ α = (2 * κ * n) ^ α * s ^ α := by
    rw [← mul_assoc, Real.mul_rpow (by positivity) hs0.le]
  have hsα : 0 < s ^ α := by positivity
  have e1 : C0 * s * (K * (4 * τ ^ α + (2 * κ * (n * s)) ^ α) / (n * s) + 2 * F * τ ^ α / τ ^ 2 * (n * s))
      = (K * (C0 * ((4 * ε ^ α + (2 * κ * n) ^ α) / n)) + C0 * (2 * ε ^ α / ε ^ 2 * n) * F) * s ^ α := by
    rw [hτα, hκα, hτ]; field_simp
  have e2 : C0 * ((4 * ε ^ α + (2 * κ * n) ^ α) / n) ≤ θ / 2 := by
    have : (4 * ε ^ α + (2 * κ * n) ^ α) / n ≤ θ / 2 / C0 := by
      refine le_trans ?_ hn
      gcongr
      have : ε ^ α ≤ 1 := Real.rpow_le_one hε.le hε1 h0.le
      linarith
    rw [le_div_iff₀ hC0p] at this
    linarith
  rw [e1] at hmain
  have e3 : K * (C0 * ((4 * ε ^ α + (2 * κ * n) ^ α) / n)) ≤ K * (θ / 2) := by gcongr
  have e4 : K * ε ^ α ≤ K * (θ / 8) := by gcongr
  have e5 : (K * (C0 * ((4 * ε ^ α + (2 * κ * n) ^ α) / n)) + C0 * (2 * ε ^ α / ε ^ 2 * n) * F) * s ^ α
      ≤ (K * (θ / 2) + C0 * (2 * ε ^ α / ε ^ 2 * n) * F) * s ^ α := by gcongr
  have e6 : K * ε ^ α * s ^ α ≤ K * (θ / 8) * s ^ α := by gcongr
  rw [hτα] at c1 c2
  have e7 : (θ * K + C0 * (2 * ε ^ α / ε ^ 2 * n) * F) * s ^ α =
    (K * (θ / 2) + C0 * (2 * ε ^ α / ε ^ 2 * n) * F) * s ^ α + 4 * (K * (θ / 8) * s ^ α) := by ring
  rw [e7]
  linarith

end E3

section E4
variable {d : ℕ}

/-- nondivergence operator -/
noncomputable def Nop (a : Fin d → Fin d → Rd d → ℝ) (B : Fin d → Rd d → ℝ) (C : Rd d → ℝ)
    (u : Rd d → ℝ) (x : Rd d) : ℝ :=
  tr2 (fun i j => a i j x) (D2 u x) + ∑ i, B i x * fderiv ℝ u x (ee i) + C x * u x

structure Coef (lam Lam α : ℝ) (W : Set (Rd d)) (a : Fin d → Fin d → Rd d → ℝ)
    (B : Fin d → Rd d → ℝ) (C : Rd d → ℝ) : Prop where
  ell : ∀ x ∈ W, Ell d lam Lam (fun i j => a i j x)
  ha : ∀ i j, ∀ x ∈ W, ∀ y ∈ W, |a i j x - a i j y| ≤ Lam * ‖x - y‖ ^ α
  bB : ∀ i, ∀ x ∈ W, |B i x| ≤ Lam
  hB : ∀ i, ∀ x ∈ W, ∀ y ∈ W, |B i x - B i y| ≤ Lam * ‖x - y‖ ^ α
  bC : ∀ x ∈ W, |C x| ≤ Lam
  hC : ∀ x ∈ W, ∀ y ∈ W, |C x - C y| ≤ Lam * ‖x - y‖ ^ α

lemma tr2_bd {A : Fin d → Fin d → ℝ} {t : ℝ} (hA : ∀ i j, |A i j| ≤ t)
    (H : Rd d →L[ℝ] Rd d →L[ℝ] ℝ) : |tr2 A H| ≤ d ^ 2 * t * ‖H‖ := by
  unfold tr2
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |∑ j, A i j * H (ee i) (ee j)| ≤ ∑ _i : Fin d, ∑ _j : Fin d, t * ‖H‖ := by
        refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        have := H.le_opNorm₂ (ee i) (ee j)
        rw [ee_norm, ee_norm, mul_one, mul_one] at this
        exact mul_le_mul (hA i j) this (abs_nonneg _) ((abs_nonneg _).trans (hA i j))
    _ = _ := by simp; ring

lemma sum_bd {B : Fin d → ℝ} {t : ℝ} (hB : ∀ i, |B i| ≤ t) (φ : Rd d →L[ℝ] ℝ) :
    |∑ i, B i * φ (ee i)| ≤ d * t * ‖φ‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |B i * φ (ee i)| ≤ ∑ _i : Fin d, t * ‖φ‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        have := φ.le_opNorm (ee i)
        rw [ee_norm, mul_one] at this
        exact mul_le_mul (hB i) this (abs_nonneg _) ((abs_nonneg _).trans (hB i))
    _ = _ := by simp; ring

lemma tr2_subl (A A' : Fin d → Fin d → ℝ) (H : Rd d →L[ℝ] Rd d →L[ℝ] ℝ) :
    tr2 (fun i j => A i j - A' i j) H = tr2 A H - tr2 A' H := by
  simp [tr2, sub_mul, Finset.sum_sub_distrib]

lemma rpow_self_le {t α : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (ha : 0 < α) (ha1 : α < 1) : t ≤ t ^ α := by
  rcases h0.eq_or_lt with rfl | h
  · rw [Real.zero_rpow ha.ne']
  · calc t = t ^ (1:ℝ) := (Real.rpow_one t).symm
      _ ≤ t ^ α := Real.rpow_le_rpow_of_exponent_ge h h1 ha1.le

/-- frozen operator Hölder bound on a small ball -/
lemma frozen {lam Lam α : ℝ} (hL : 0 < Lam) (h0 : 0 < α) (h1 : α < 1) {a : Fin d → Fin d → Rd d → ℝ}
    {B : Fin d → Rd d → ℝ} {C : Rd d → ℝ} {m : Rd d} {r : ℝ} (hr : 0 < r) (hr1 : 2 * r ≤ 1)
    (hc : Coef lam Lam α (Metric.closedBall m r) a B C) {u : Rd d → ℝ} {F S1 S2 M K : ℝ}
    (hF : 0 ≤ F) (hK : 0 ≤ K)
    (h2 : ∀ z ∈ Metric.closedBall m r, ContDiffAt ℝ 2 u z)
    (hf : ∀ z ∈ Metric.closedBall m r, ∀ z' ∈ Metric.closedBall m r,
      |Nop a B C u z - Nop a B C u z'| ≤ F * ‖z - z'‖ ^ α)
    (hS2 : ∀ z ∈ Metric.closedBall m r, ‖D2 u z‖ ≤ S2)
    (hS1 : ∀ z ∈ Metric.closedBall m r, ‖fderiv ℝ u z‖ ≤ S1)
    (hM : ∀ z ∈ Metric.closedBall m r, |u z| ≤ M)
    (hD : ∀ z ∈ Metric.closedBall m r, ∀ z' ∈ Metric.closedBall m r,
      ‖D2 u z - D2 u z'‖ ≤ K * ‖z - z'‖ ^ α) :
    ∀ z ∈ Metric.closedBall m r, ∀ z' ∈ Metric.closedBall m r,
      |tr2 (fun i j => a i j m) (D2 u z) - tr2 (fun i j => a i j m) (D2 u z')| ≤
        (1 + Lam * (d ^ 2 + d + 1)) * (F + S2 + S1 + M + K * r ^ α) * ‖z - z'‖ ^ α := by
  intro z hz z' hz'
  have hm : m ∈ Metric.closedBall m r := Metric.mem_closedBall_self hr.le
  set t := ‖z - z'‖ ^ α with ht
  have ht0 : 0 ≤ t := by positivity
  have hzz : ‖z - z'‖ ≤ 1 := by
    rw [← dist_eq_norm]
    have := dist_triangle_right z z' m
    rw [Metric.mem_closedBall] at hz hz'
    linarith
  have hzt : ‖z - z'‖ ≤ t := rpow_self_le (norm_nonneg _) hzz h0 h1
  have hS20 : 0 ≤ S2 := (norm_nonneg (D2 u m)).trans (hS2 m hm)
  have hS10 : 0 ≤ S1 := (norm_nonneg _).trans (hS1 m hm)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM m hm)
  have hdu : ‖fderiv ℝ u z - fderiv ℝ u z'‖ ≤ S2 * t :=
    ((convex_closedBall m r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y hy => (c2_fd2 (h2 y hy)).hasFDerivWithinAt) hS2 hz' hz).trans (by gcongr)
  have hu : |u z - u z'| ≤ S1 * t := by
    rw [← Real.norm_eq_abs]
    exact ((convex_closedBall m r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y hy => (c2_fd (h2 y hy)).hasFDerivWithinAt) hS1 hz' hz).trans (by gcongr)
  have T2a : |tr2 (fun i j => a i j z - a i j z') (D2 u z)| ≤ d ^ 2 * (Lam * t) * S2 :=
    (tr2_bd (fun i j => hc.ha i j z hz z' hz') _).trans (by gcongr; exact hS2 z hz)
  have T2b : |tr2 (fun i j => a i j z' - a i j m) (D2 u z - D2 u z')| ≤ d ^ 2 * (Lam * r ^ α) * (K * t) := by
    refine (tr2_bd (t := Lam * r ^ α) (fun i j => ?_) _).trans (by gcongr; exact hD z hz z' hz')
    refine (hc.ha i j z' hz' m hm).trans ?_
    gcongr
    exact mem_closedBall_iff_norm.mp hz'
  have T3a : |∑ i, (B i z - B i z') * fderiv ℝ u z (ee i)| ≤ d * (Lam * t) * S1 :=
    (sum_bd (fun i => hc.hB i z hz z' hz') _).trans (by gcongr; exact hS1 z hz)
  have T3b : |∑ i, B i z' * (fderiv ℝ u z - fderiv ℝ u z') (ee i)| ≤ d * Lam * (S2 * t) :=
    (sum_bd (fun i => hc.bB i z' hz') _).trans (by gcongr)
  have T4a : |(C z - C z') * u z| ≤ Lam * t * M := by
    rw [abs_mul]; exact mul_le_mul (hc.hC z hz z' hz') (hM z hz) (abs_nonneg _) (by positivity)
  have T4b : |C z' * (u z - u z')| ≤ Lam * (S1 * t) := by
    rw [abs_mul]; exact mul_le_mul (hc.bC z' hz') hu (abs_nonneg _) hL.le
  have T1 := hf z hz z' hz'
  have key : tr2 (fun i j => a i j m) (D2 u z) - tr2 (fun i j => a i j m) (D2 u z') =
      (Nop a B C u z - Nop a B C u z') - tr2 (fun i j => a i j z - a i j z') (D2 u z)
      - tr2 (fun i j => a i j z' - a i j m) (D2 u z - D2 u z')
      - ∑ i, (B i z - B i z') * fderiv ℝ u z (ee i)
      - ∑ i, B i z' * (fderiv ℝ u z - fderiv ℝ u z') (ee i)
      - (C z - C z') * u z - C z' * (u z - u z') := by
    rw [tr2_subl, tr2_subl, tr2_sub, tr2_sub]
    simp only [Nop, _root_.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [key]
  have final : (1 + Lam * (d ^ 2 + d + 1)) * (F + S2 + S1 + M + K * r ^ α) * t =
      F * t + d ^ 2 * (Lam * t) * S2 + d ^ 2 * (Lam * r ^ α) * (K * t) + d * (Lam * t) * S1 +
      d * Lam * (S2 * t) + Lam * t * M + Lam * (S1 * t)
      + (Lam * (d ^ 2 + d + 1) * F + S2 + S1 + M + K * r ^ α + Lam * S2 + Lam * (d ^ 2) * S1
        + Lam * (d ^ 2 + d) * M + Lam * (d + 1) * (K * r ^ α)) * t := by ring
  have hrest : 0 ≤ (Lam * (d ^ 2 + d + 1) * F + S2 + S1 + M + K * r ^ α + Lam * S2 + Lam * (d ^ 2) * S1
        + Lam * (d ^ 2 + d) * M + Lam * (d + 1) * (K * r ^ α)) * t := by positivity
  rw [final]
  rw [abs_le] at *
  constructor <;> linarith [T1.1, T1.2, T2a.1, T2a.2, T2b.1, T2b.2, T3a.1, T3a.2, T3b.1, T3b.2,
    T4a.1, T4a.2, T4b.1, T4b.2]

lemma half_iter {P : ℝ → Prop} (mono : ∀ K K', K ≤ K' → P K → P K') {c : ℝ}
    (hc : 0 ≤ c) (st : ∀ K, 0 ≤ K → P K → P (K / 2 + c)) {K0 : ℝ} (h0 : 0 ≤ K0) (hP : P K0)
    {ε : ℝ} (hε : 0 < ε) : P (2 * c + ε) := by
  have h : ∀ n : ℕ, P (K0 * (1/2) ^ n + 2 * c) := by
    intro n
    induction n with
    | zero => exact mono _ _ (by simp; linarith) hP
    | succ n ih => exact mono _ _ (by rw [pow_succ]; linarith) (st _ (by positivity) ih)
  have : Tendsto (fun n : ℕ => K0 * (1/2 : ℝ) ^ n) atTop (𝓝 (K0 * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
  rw [mul_zero] at this
  obtain ⟨n, hn⟩ := (this.eventually (gt_mem_nhds hε)).exists
  exact mono _ _ (by linarith) (h n)

/-- weighted Hölder predicate -/
def PW (α ρ : ℝ) (x0 : Rd d) (u : Rd d → ℝ) (K : ℝ) : Prop :=
  ∀ x y : Rd d, ∀ δ : ℝ, 0 < δ → δ ≤ ρ - ‖x - x0‖ → δ ≤ ρ - ‖y - x0‖ →
    ‖D2 u x - D2 u y‖ * (δ ^ 2 * δ ^ α) ≤ K * ‖x - y‖ ^ α

lemma wt {x0 z a : Rd d} {ρ δ t : ℝ} (hz : δ ≤ ρ - ‖z - x0‖) (ha : a ∈ Metric.closedBall z t) :
    δ - t ≤ ρ - ‖a - x0‖ := by
  have := norm_sub_le_norm_sub_add_norm_sub a z x0
  rw [mem_closedBall_iff_norm] at ha
  linarith

lemma PW_loc {α ρ : ℝ} (h0 : 0 < α) (h1 : α < 1) {x0 : Rd d} {u : Rd d → ℝ} {K : ℝ} (hP : PW α ρ x0 u K)
    {x y : Rd d} {δ : ℝ} (hδ : 0 < δ) (hx : δ / 2 ≤ ρ - ‖x - x0‖) (hy : δ / 2 ≤ ρ - ‖y - x0‖)  :
    ‖D2 u x - D2 u y‖ ≤ 8 * K / (δ ^ 2 * δ ^ α) * ‖x - y‖ ^ α := by
  have := hP x y (δ/2) (by positivity) hx hy
  have e : (δ / 2) ^ α = δ ^ α / 2 ^ α := Real.div_rpow hδ.le (by norm_num) α
  have e2 : (2:ℝ) ^ α ≤ 2 := by
    calc (2:ℝ) ^ α ≤ 2 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1.le
      _ = 2 := Real.rpow_one 2
  have e3 : δ ^ 2 * δ ^ α / 8 ≤ (δ / 2) ^ 2 * (δ / 2) ^ α := by
    rw [e]
    have : δ ^ α / 2 ≤ δ ^ α / 2 ^ α := by gcongr
    calc δ ^ 2 * δ ^ α / 8 = (δ/2)^2 * (δ ^ α / 2) := by ring
      _ ≤ _ := by gcongr
  have h3 : ‖D2 u x - D2 u y‖ * (δ ^ 2 * δ ^ α / 8) ≤ K * ‖x - y‖ ^ α :=
    (mul_le_mul_of_nonneg_left e3 (norm_nonneg (D2 u x - D2 u y))).trans this
  have hp : 0 < δ ^ 2 * δ ^ α := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hp]
  linarith

lemma interp2 {α ρ : ℝ} (h0 : 0 < α) (h1 : α < 1) {x0 : Rd d} {u : Rd d → ℝ} {K M : ℝ} (hK : 0 ≤ K)
    (hP : PW α ρ x0 u K) (h2 : ∀ z ∈ Metric.ball x0 ρ, ContDiffAt ℝ 2 u z)
    (hM : ∀ z ∈ Metric.ball x0 ρ, |u z| ≤ M) {z : Rd d} {δ η : ℝ} (hδ : 0 < δ)
    (hz : δ ≤ ρ - ‖z - x0‖) (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    ‖D2 u z‖ ≤ (8 * M / η ^ 2 + 32 * K * η ^ α) / δ ^ 2 := by
  have hin : ∀ a ∈ Metric.closedBall z (η * δ), δ / 2 ≤ ρ - ‖a - x0‖ := by
    intro a ha
    have := wt hz ha
    nlinarith
  have hb : ∀ a ∈ Metric.closedBall z (η * δ), a ∈ Metric.ball x0 ρ := by
    intro a ha
    rw [mem_ball_iff_norm]; linarith [hin a ha]
  have hτ : 0 < η * δ := by positivity
  have hzz : z ∈ Metric.closedBall z (η * δ) := Metric.mem_closedBall_self hτ.le
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM z (hb z hzz))
  have hkey : ∀ v : Rd d, ‖v‖ ≤ 1 → |D2 u z v v| ≤ (4 * M / η ^ 2 + 16 * K * η ^ α) / δ ^ 2 := by
    intro v hv
    have := sd_approx (u := u) (z := z) (v := v) (c := D2 u z v v) (η := 8 * K * η ^ α / δ ^ 2) hτ hv
      (fun a ha => h2 a (hb a ha)) (by
        intro a ha
        have e : D2 u a v v - D2 u z v v = (D2 u a - D2 u z) v v := by simp
        rw [e, ← Real.norm_eq_abs]
        refine ((D2 u a - D2 u z).le_opNorm₂ v v).trans ?_
        have a1 := PW_loc h0 h1 hP hδ (hin a ha) (hin z hzz)
        have a2 : ‖a - z‖ ^ α ≤ (η * δ) ^ α :=
          Real.rpow_le_rpow (norm_nonneg _) (mem_closedBall_iff_norm.mp ha) h0.le
        calc ‖D2 u a - D2 u z‖ * ‖v‖ * ‖v‖ ≤ ‖D2 u a - D2 u z‖ * 1 * 1 := by gcongr
          _ ≤ 8 * K / (δ ^ 2 * δ ^ α) * (η * δ) ^ α := by
              rw [mul_one, mul_one]; exact a1.trans (by gcongr)
          _ = _ := by rw [Real.mul_rpow hη.le hδ.le]; field_simp)
    have hv' : ‖(η * δ) • v‖ ≤ η * δ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ]; nlinarith [norm_nonneg v]
    have m1 := abs_le.mp (hM _ (hb (z + (η * δ) • v) (by rw [mem_closedBall_iff_norm]; simpa using hv')))
    have m2 := abs_le.mp (hM _ (hb (z - (η * δ) • v) (by rw [mem_closedBall_iff_norm]; simpa using hv')))
    have m3 := abs_le.mp (hM _ (hb z hzz))
    have m4 : |(u (z + (η * δ) • v) + u (z - (η * δ) • v) - 2 * u z) / (η * δ) ^ 2| ≤ 4 * M / (η * δ) ^ 2 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < (η * δ) ^ 2)]
      gcongr
      rw [abs_le]
      constructor <;> linarith [m1.1, m1.2, m2.1, m2.2, m3.1, m3.2]
    have e : (4 * M / η ^ 2 + 16 * K * η ^ α) / δ ^ 2 = 4 * M / (η * δ) ^ 2 + 2 * (8 * K * η ^ α / δ ^ 2) := by
      field_simp; ring
    rw [e]
    rw [abs_le] at this m4 ⊢
    constructor <;> linarith [this.1, this.2, m4.1, m4.2]
  refine (op_diag (D2_symm (h2 z (hb z hzz))) (by positivity) hkey).trans (le_of_eq (by ring))

lemma interp1 {ρ : ℝ} {x0 : Rd d} {u : Rd d → ℝ} {S M : ℝ}
    (h2 : ∀ z ∈ Metric.ball x0 ρ, ContDiffAt ℝ 2 u z)
    (hM : ∀ z ∈ Metric.ball x0 ρ, |u z| ≤ M)
    (hS : ∀ z : Rd d, ∀ δ : ℝ, 0 < δ → δ ≤ ρ - ‖z - x0‖ → ‖D2 u z‖ ≤ S / δ ^ 2) {z : Rd d} {δ : ℝ} (hδ : 0 < δ)
    (hz : δ ≤ ρ - ‖z - x0‖) : ‖fderiv ℝ u z‖ ≤ (4 * M + 2 * S) / δ := by
  have hin : ∀ a ∈ Metric.closedBall z (δ / 2), δ / 2 ≤ ρ - ‖a - x0‖ := by
    intro a ha
    have := wt hz ha
    linarith
  have hb : ∀ a ∈ Metric.closedBall z (δ / 2), a ∈ Metric.ball x0 ρ := by
    intro a ha
    rw [mem_ball_iff_norm]; linarith [hin a ha]
  refine (fd_bound (half_pos hδ) (fun a ha => h2 a (hb a ha)) (fun a ha => hM a (hb a ha))
    (fun a ha => hS a (δ/2) (half_pos hδ) (hin a ha))).trans (le_of_eq ?_)
  field_simp; ring

end E4

section E5
variable {d : ℕ}

lemma nD (H K : Rd d →L[ℝ] Rd d →L[ℝ] ℝ) : ‖H - K‖ ≤ ‖H‖ + ‖K‖ := norm_sub_le H K

lemma nD0 (H : Rd d →L[ℝ] Rd d →L[ℝ] ℝ) : 0 ≤ ‖H‖ := norm_nonneg H

lemma Coef.mono {lam Lam α : ℝ} {W W' : Set (Rd d)} {a : Fin d → Fin d → Rd d → ℝ}
    {B : Fin d → Rd d → ℝ} {C : Rd d → ℝ} (h : Coef lam Lam α W a B C) (hs : W' ⊆ W) :
    Coef lam Lam α W' a B C where
  ell x hx := h.ell x (hs hx)
  ha i j x hx y hy := h.ha i j x (hs hx) y (hs hy)
  bB i x hx := h.bB i x (hs hx)
  hB i x hx y hy := h.hB i x (hs hx) y (hs hy)
  bC x hx := h.bC x (hs hx)
  hC x hx y hy := h.hC x (hs hx) y (hs hy)

set_option maxHeartbeats 4000000 in
/-- the weighted absorption step -/
lemma absorb (d : ℕ) {lam Lam α : ℝ} (hl : 0 < lam) (hL : 0 < Lam) (h0 : 0 < α) (h1 : α < 1) :
    ∃ C2 : ℝ, 0 < C2 ∧ ∀ (a : Fin d → Fin d → Rd d → ℝ) (B : Fin d → Rd d → ℝ) (C : Rd d → ℝ)
      (x0 : Rd d) (ρ : ℝ), 0 < ρ → ρ ≤ 1 → Coef lam Lam α (Metric.ball x0 ρ) a B C →
      ∀ (u : Rd d → ℝ) (M F : ℝ), 0 < F → (∀ z ∈ Metric.ball x0 ρ, ContDiffAt ℝ 2 u z) →
      (∀ z ∈ Metric.ball x0 ρ, |u z| ≤ M) →
      (∀ z ∈ Metric.ball x0 ρ, ∀ z' ∈ Metric.ball x0 ρ,
        |Nop a B C u z - Nop a B C u z'| ≤ F * ‖z - z'‖ ^ α) →
      ∀ K, 0 ≤ K → PW α ρ x0 u K → PW α ρ x0 u (K / 2 + C2 * (M + F)) := by
  obtain ⟨N, Cs, hN1, hCs, hstep⟩ := step (lam := lam) (Lam := Lam) d hl hL h0 h1 (θ := 1 / 128) (by norm_num)
  set c := 1 + Lam * ((d:ℝ) ^ 2 + d + 1) with hc
  have hcp : 0 < c := by positivity
  obtain ⟨μ', hμ', hμ1', hμα⟩ := exists_small α (1 / (128 * (Cs * c))) h0 (by positivity)
  have hN0 : 0 < N := by linarith
  set μ := μ' / (4 * N) with hμ
  have hμ0 : 0 < μ := by positivity
  have hμN : N * μ ≤ 1 / 4 := by rw [hμ]; field_simp; linarith
  have hμN' : N * μ ≤ μ' := by
    rw [hμ]; have : N * (μ' / (4 * N)) = μ' / 4 := by field_simp
    rw [this]; linarith
  have hNα : (N * μ) ^ α ≤ 1 / (128 * (Cs * c)) :=
    (Real.rpow_le_rpow (by positivity) hμN' h0.le).trans hμα
  set D := 16 * Cs * c + 2 * μ ^ (-α) with hD
  have hDp : 0 < D := by positivity
  obtain ⟨η', hη', hη1', hηα⟩ := exists_small α (1 / (256 * D)) h0 (by positivity)
  set η := η' / 2 with hη
  have hη0 : 0 < η := by positivity
  have hη2 : η ≤ 1 / 2 := by rw [hη]; linarith
  have hηα' : D * (32 * η ^ α) ≤ 1 / 8 := by
    have : η ^ α ≤ 1 / (256 * D) :=
      (Real.rpow_le_rpow hη0.le (by rw [hη]; linarith) h0.le).trans hηα
    calc D * (32 * η ^ α) ≤ D * (32 * (1 / (256 * D))) := by gcongr
      _ = 1 / 8 := by field_simp; norm_num
  refine ⟨18 * Cs * c + D * 8 / η ^ 2, by positivity, ?_⟩
  intro a B C x0 ρ hρ hρ1 hco u M F hF h2 hM hf K hK hP x y δ hδ hx hy
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x0 (Metric.mem_ball_self hρ))
  have hδ1 : δ ≤ 1 := by linarith [norm_nonneg (x - x0)]
  rcases eq_or_ne x y with rfl | hxy
  · rw [sub_self (D2 u x), ContinuousLinearMap.opNorm_zero]; simp [Real.zero_rpow h0.ne']
  set S := 8 * M / η ^ 2 + 32 * K * η ^ α with hS
  have hS0 : 0 ≤ S := by positivity
  have hI2 : ∀ z : Rd d, ∀ δ : ℝ, 0 < δ → δ ≤ ρ - ‖z - x0‖ → ‖D2 u z‖ ≤ S / δ ^ 2 :=
    fun z δ hδ hz => interp2 h0 h1 hK hP h2 hM hδ hz hη0 hη2
  have hI1 : ∀ z : Rd d, ∀ δ : ℝ, 0 < δ → δ ≤ ρ - ‖z - x0‖ → ‖fderiv ℝ u z‖ ≤ (4 * M + 2 * S) / δ :=
    fun z δ hδ hz => interp1 h2 hM hI2 hδ hz
  have hDS : D * S ≤ D * 8 / η ^ 2 * M + K / 8 := by
    have : D * S = D * 8 / η ^ 2 * M + K * (D * (32 * η ^ α)) := by rw [hS]; ring
    rw [this]
    have : K * (D * (32 * η ^ α)) ≤ K * (1 / 8) := by gcongr
    linarith
  have hxy0 : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hδα : δ ^ α ≤ 1 := Real.rpow_le_one hδ.le hδ1 h0.le
  have hδα0 : 0 < δ ^ α := by positivity
  set h := (1 / 2 : ℝ) • (x - y) with hh
  set m := (1 / 2 : ℝ) • (x + y) with hm
  have hmx : m + h = x := by
    rw [hm, hh, ← smul_add, show x + y + (x - y) = (2:ℝ) • x by rw [two_smul]; abel, smul_smul]; norm_num
  have hmy : m - h = y := by
    rw [hm, hh, ← smul_sub, show x + y - (x - y) = (2:ℝ) • y by rw [two_smul]; abel, smul_smul]; norm_num
  have hhn : ‖h‖ = ‖x - y‖ / 2 := by rw [hh, norm_smul]; norm_num; ring
  set s := ‖h‖ with hs
  have hs0 : 0 < s := by rw [hhn]; positivity
  have hsα : s ^ α ≤ ‖x - y‖ ^ α := Real.rpow_le_rpow hs0.le (by rw [hhn]; linarith) h0.le
  have hcoefM : 0 ≤ Cs * c * M := by positivity
  have hcoefF : 0 ≤ Cs * c * F := by positivity
  have hetaM : 0 ≤ D * 8 / η ^ 2 * F := by positivity
  rcases lt_or_ge s (μ * δ) with hlt | hge
  · -- small distance
    have hball : ∀ z ∈ Metric.closedBall m (N * s), δ / 2 ≤ ρ - ‖z - x0‖ := by
      intro z hz
      have hzx : ‖z - x‖ ≤ N * s + s := by
        have e : z - x = (z - m) - h := by rw [← hmx]; abel
        rw [e]
        exact (norm_sub_le _ _).trans (by gcongr; exact mem_closedBall_iff_norm.mp hz)
      have := norm_sub_le_norm_sub_add_norm_sub z x x0
      have e2 : N * s ≤ δ / 4 := by
        calc N * s ≤ N * (μ * δ) := by gcongr
          _ = (N * μ) * δ := by ring
          _ ≤ 1 / 4 * δ := by gcongr
          _ = δ / 4 := by ring
      have e3 : s ≤ N * s := le_mul_of_one_le_left hs0.le hN1
      linarith
    have hin : ∀ z ∈ Metric.closedBall m (N * s), z ∈ Metric.ball x0 ρ := by
      intro z hz; rw [mem_ball_iff_norm]; linarith [hball z hz]
    have hNs : N * s ≤ N * μ * δ := by
      calc N * s ≤ N * (μ * δ) := by gcongr
        _ = _ := by ring
    have hNs1 : N * s ≤ N * μ := hNs.trans (mul_le_of_le_one_right (by positivity) hδ1)
    have hKl : 0 ≤ 8 * K / (δ ^ 2 * δ ^ α) := by positivity
    have hfr := frozen (u := u) (F := F) (S1 := (4 * M + 2 * S) / (δ / 2)) (S2 := S / (δ / 2) ^ 2)
      (M := M) (K := 8 * K / (δ ^ 2 * δ ^ α)) (r := N * s) (m := m) hL h0 h1 (by positivity)
      (by linarith) (hco.mono hin) hF.le hKl (fun z hz => h2 z (hin z hz))
      (fun z hz z' hz' => hf z (hin z hz) z' (hin z' hz'))
      (fun z hz => hI2 z _ (half_pos hδ) (hball z hz)) (fun z hz => hI1 z _ (half_pos hδ) (hball z hz))
      (fun z hz => hM z (hin z hz))
      (fun z hz z' hz' => PW_loc h0 h1 hP hδ (hball z hz) (hball z' hz'))
    set Fl := (1 + Lam * ((d:ℝ) ^ 2 + d + 1)) * (F + S / (δ / 2) ^ 2 + (4 * M + 2 * S) / (δ / 2) + M +
      8 * K / (δ ^ 2 * δ ^ α) * (N * s) ^ α) with hFl
    have hFl0 : 0 < Fl := by positivity
    have hmc : m ∈ Metric.closedBall m (N * s) := Metric.mem_closedBall_self (by positivity)
    have hA : Ell d lam Lam (fun i j => a i j m) := hco.ell m (hin m hmc)
    have hst1 := hstep _ hA u m h (8 * K / (δ ^ 2 * δ ^ α)) Fl hKl hFl0 (norm_pos_iff.mp hs0)
      (fun z hz => h2 z (hin z hz)) (fun z hz z' hz' => PW_loc h0 h1 hP hδ (hball z hz) (hball z' hz')) hfr
    have hst2 := hstep _ hA u m (-h) (8 * K / (δ ^ 2 * δ ^ α)) Fl hKl hFl0
      (neg_ne_zero.mpr (norm_pos_iff.mp hs0))
      (by rw [norm_neg]; exact fun z hz => h2 z (hin z hz))
      (by rw [norm_neg]; exact fun z hz z' hz' => PW_loc h0 h1 hP hδ (hball z hz) (hball z' hz'))
      (by rw [norm_neg]; exact hfr)
    rw [norm_neg, ← sub_eq_add_neg, sub_neg_eq_add, hmx, hmy] at hst2
    rw [hmx, hmy] at hst1
    have hxb : x ∈ Metric.ball x0 ρ := by rw [mem_ball_iff_norm]; linarith
    have hyb : y ∈ Metric.ball x0 ρ := by rw [mem_ball_iff_norm]; linarith
    have hop := op_diag (H := D2 u x - D2 u y) (S := (1/128 * (8 * K / (δ ^ 2 * δ ^ α)) + Cs * Fl) * s ^ α)
      (by intro v w; simp only [_root_.sub_apply]; rw [D2_symm (h2 x hxb), D2_symm (h2 y hyb)])
      (by positivity) (by
        intro v hv
        simp only [_root_.sub_apply]
        rw [abs_le]
        constructor <;> linarith [hst1 v hv, hst2 v hv])
    have hNsα : (N * s) ^ α ≤ 1 / (128 * (Cs * c)) := by
      exact (Real.rpow_le_rpow (by positivity) hNs1 h0.le).trans hNα
    have hFlb : Fl * (δ ^ 2 * δ ^ α) ≤ c * (F + 8 * S + 9 * M) + K / (16 * Cs) := by
      have e : Fl * (δ ^ 2 * δ ^ α) = c * (F * (δ ^ 2 * δ ^ α) + 4 * S * δ ^ α + 2 * (4 * M + 2 * S) * (δ * δ ^ α)
          + M * (δ ^ 2 * δ ^ α)) + c * (8 * K * (N * s) ^ α) := by
        rw [hFl, hc]; field_simp; ring
      rw [e]
      have e1 : c * (8 * K * (N * s) ^ α) ≤ K / (16 * Cs) := by
        calc c * (8 * K * (N * s) ^ α) ≤ c * (8 * K * (1 / (128 * (Cs * c)))) := by gcongr
          _ = K / (16 * Cs) := by field_simp; ring
      have d2 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ1
      have d3 : δ ^ 2 * δ ^ α ≤ 1 := mul_le_one₀ d2 hδα0.le hδα
      have d4 : δ * δ ^ α ≤ 1 := mul_le_one₀ hδ1 hδα0.le hδα
      have e2 : c * (F * (δ ^ 2 * δ ^ α) + 4 * S * δ ^ α + 2 * (4 * M + 2 * S) * (δ * δ ^ α)
          + M * (δ ^ 2 * δ ^ α)) ≤ c * (F * 1 + 4 * S * 1 + 2 * (4 * M + 2 * S) * 1 + M * 1) := by gcongr
      have e3 : c * (F * 1 + 4 * S * 1 + 2 * (4 * M + 2 * S) * 1 + M * 1) = c * (F + 8 * S + 9 * M) := by ring
      linarith
    have q1 : ‖D2 u x - D2 u y‖ * (δ ^ 2 * δ ^ α) ≤
        (K / 8 + 2 * Cs * (Fl * (δ ^ 2 * δ ^ α))) * ‖x - y‖ ^ α := by
      calc ‖D2 u x - D2 u y‖ * (δ ^ 2 * δ ^ α) ≤
          (2 * ((1/128 * (8 * K / (δ ^ 2 * δ ^ α)) + Cs * Fl) * s ^ α)) * (δ ^ 2 * δ ^ α) := by gcongr
        _ = (K / 8 + 2 * Cs * (Fl * (δ ^ 2 * δ ^ α))) * s ^ α := by field_simp; ring
        _ ≤ _ := by gcongr
    refine q1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have q2 : 2 * Cs * (Fl * (δ ^ 2 * δ ^ α)) ≤ 2 * Cs * (c * (F + 8 * S + 9 * M) + K / (16 * Cs)) := by gcongr
    have q3 : 2 * Cs * (c * (F + 8 * S + 9 * M) + K / (16 * Cs)) =
        2 * (Cs * c * F) + 18 * (Cs * c * M) + 16 * Cs * c * S + K / 8 := by field_simp; ring
    have q4 : 16 * Cs * c * S ≤ D * S := by
      gcongr; rw [hD]; have : 0 < μ ^ (-α) := by positivity
      linarith
    have q5 : K / 2 + (18 * Cs * c + D * 8 / η ^ 2) * (M + F) = K / 2 + 18 * (Cs * c * M) + 18 * (Cs * c * F)
      + D * 8 / η ^ 2 * M + D * 8 / η ^ 2 * F := by ring
    rw [q5]; linarith
  · have a1 := hI2 x δ hδ hx
    have a2 := hI2 y δ hδ hy
    have a3 : ‖D2 u x - D2 u y‖ ≤ 2 * S / δ ^ 2 := (nD _ _).trans (by
      have : 2 * S / δ ^ 2 = S / δ ^ 2 + S / δ ^ 2 := by ring
      linarith)
    have a4 : δ ^ α ≤ μ ^ (-α) * ‖x - y‖ ^ α := by
      have : δ ≤ s / μ := by rw [le_div_iff₀ hμ0]; linarith
      calc δ ^ α ≤ (s / μ) ^ α := Real.rpow_le_rpow hδ.le this h0.le
        _ = μ ^ (-α) * s ^ α := by rw [Real.div_rpow hs0.le hμ0.le, Real.rpow_neg hμ0.le]; ring
        _ ≤ _ := by gcongr
    calc ‖D2 u x - D2 u y‖ * (δ ^ 2 * δ ^ α) ≤ 2 * S / δ ^ 2 * (δ ^ 2 * δ ^ α) := by gcongr
      _ = 2 * S * δ ^ α := by field_simp
      _ ≤ 2 * S * (μ ^ (-α) * ‖x - y‖ ^ α) := by gcongr
      _ = (2 * μ ^ (-α)) * S * ‖x - y‖ ^ α := by ring
      _ ≤ D * S * ‖x - y‖ ^ α := by
          gcongr; rw [hD]; have : 0 < Cs * c := by positivity
          linarith
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have q5 : K / 2 + (18 * Cs * c + D * 8 / η ^ 2) * (M + F) = K / 2 + 18 * (Cs * c * M) + 18 * (Cs * c * F)
            + D * 8 / η ^ 2 * M + D * 8 / η ^ 2 * F := by ring
          rw [q5]; linarith

/-- interior Schauder estimate -/
theorem schauder (d : ℕ) {lam Lam α ρ : ℝ} (hl : 0 < lam) (hL : 0 < Lam) (h0 : 0 < α) (h1 : α < 1)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ (a : Fin d → Fin d → Rd d → ℝ) (B : Fin d → Rd d → ℝ) (C : Rd d → ℝ)
      (x0 : Rd d), Coef lam Lam α (Metric.ball x0 ρ) a B C →
      ∀ (u : Rd d → ℝ) (M F K0 : ℝ), 0 < F → (∀ z ∈ Metric.ball x0 ρ, ContDiffAt ℝ 2 u z) →
      (∀ z ∈ Metric.ball x0 ρ, |u z| ≤ M) →
      (∀ z ∈ Metric.ball x0 ρ, ∀ z' ∈ Metric.ball x0 ρ,
        |Nop a B C u z - Nop a B C u z'| ≤ F * ‖z - z'‖ ^ α) →
      (∀ z ∈ Metric.ball x0 ρ, ∀ z' ∈ Metric.ball x0 ρ, ‖D2 u z - D2 u z'‖ ≤ K0 * ‖z - z'‖ ^ α) →
      (∀ z ∈ Metric.closedBall x0 (ρ / 2), ∀ z' ∈ Metric.closedBall x0 (ρ / 2),
        ‖D2 u z - D2 u z'‖ ≤ C1 * (M + F) * ‖z - z'‖ ^ α) ∧
      ∀ z ∈ Metric.closedBall x0 (ρ / 2), ‖D2 u z‖ ≤ C1 * (M + F) ∧ ‖fderiv ℝ u z‖ ≤ C1 * (M + F) := by
  obtain ⟨C2, hC2, habs⟩ := absorb d hl hL h0 h1
  set C3 := 2 * C2 + 1 with hC3
  set p := (ρ / 2) ^ 2 * (ρ / 2) ^ α with hp
  have hp0 : 0 < p := by positivity
  set C4 := 32 + 32 * C3 with hC4
  have hC30 : 0 < C3 := by positivity
  have hC40 : 0 < C4 := by positivity
  refine ⟨C3 / p + C4 / (ρ / 2) ^ 2 + (4 + 2 * C4) / (ρ / 2), by positivity, ?_⟩
  intro a B C x0 hco u M F K0 hF h2 hM hf hK0
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x0 (Metric.mem_ball_self hρ))
  have hMF : 0 < M + F := by linarith
  have hP0 : PW α ρ x0 u (max K0 0) := by
    intro x y δ hδ hx hy
    have hxb : x ∈ Metric.ball x0 ρ := by rw [mem_ball_iff_norm]; linarith
    have hyb : y ∈ Metric.ball x0 ρ := by rw [mem_ball_iff_norm]; linarith
    have hδ1 : δ ≤ 1 := by linarith [norm_nonneg (x - x0)]
    have d3 : δ ^ 2 * δ ^ α ≤ 1 := mul_le_one₀ (pow_le_one₀ hδ.le hδ1) (by positivity)
      (Real.rpow_le_one hδ.le hδ1 h0.le)
    calc ‖D2 u x - D2 u y‖ * (δ ^ 2 * δ ^ α) ≤ ‖D2 u x - D2 u y‖ * 1 := by gcongr
      _ ≤ K0 * ‖x - y‖ ^ α := by rw [mul_one]; exact hK0 x hxb y hyb
      _ ≤ _ := by gcongr; exact le_max_left _ _
  have hP := half_iter (P := PW α ρ x0 u) (fun K K' hKK h x y δ hδ hx hy =>
      (h x y δ hδ hx hy).trans (by gcongr)) (c := C2 * (M + F)) (by positivity)
      (fun K hK h => habs a B C x0 ρ hρ hρ1 hco u M F hF h2 hM hf K hK h) (le_max_right _ _) hP0 hMF
  have hC3e : 2 * (C2 * (M + F)) + (M + F) = C3 * (M + F) := by rw [hC3]; ring
  rw [hC3e] at hP
  have hK3 : 0 ≤ C3 * (M + F) := by positivity
  have hw : ∀ z ∈ Metric.closedBall x0 (ρ / 2), ρ / 2 ≤ ρ - ‖z - x0‖ := by
    intro z hz; rw [mem_closedBall_iff_norm] at hz; linarith
  have hS : ∀ z : Rd d, ∀ δ : ℝ, 0 < δ → δ ≤ ρ - ‖z - x0‖ → ‖D2 u z‖ ≤ C4 * (M + F) / δ ^ 2 := by
    intro z δ hδ hz
    refine (interp2 h0 h1 hK3 hP h2 hM hδ hz (η := 1/2) (by norm_num) le_rfl).trans ?_
    gcongr
    have : ((1:ℝ)/2) ^ α ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) h0.le
    have : 32 * (C3 * (M + F)) * (1/2:ℝ) ^ α ≤ 32 * (C3 * (M + F)) * 1 := by gcongr
    have e : 8 * M / (1/2:ℝ) ^ 2 = 32 * M := by norm_num; ring
    rw [e, hC4]; nlinarith
  refine ⟨fun z hz z' hz' => ?_, fun z hz => ⟨?_, ?_⟩⟩
  · have := hP z z' (ρ / 2) (by positivity) (hw z hz) (hw z' hz')
    rw [← hp, ← le_div_iff₀ hp0] at this
    refine this.trans ?_
    have e : C3 * (M + F) * ‖z - z'‖ ^ α / p = C3 / p * (M + F) * ‖z - z'‖ ^ α := by ring
    rw [e]; gcongr
    have : 0 ≤ C4 / (ρ / 2) ^ 2 + (4 + 2 * C4) / (ρ / 2) := by positivity
    linarith
  · refine (hS z (ρ/2) (by positivity) (hw z hz)).trans ?_
    have e : C4 * (M + F) / (ρ / 2) ^ 2 = C4 / (ρ / 2) ^ 2 * (M + F) := by ring
    rw [e]; gcongr
    have : 0 ≤ C3 / p := by positivity
    have : 0 ≤ (4 + 2 * C4) / (ρ / 2) := by positivity
    linarith
  · refine (interp1 h2 hM hS (δ := ρ / 2) (by positivity) (hw z hz)).trans ?_
    have e : (4 * M + 2 * (C4 * (M + F))) / (ρ / 2) ≤ (4 + 2 * C4) / (ρ / 2) * (M + F) := by
      rw [div_mul_eq_mul_div]; gcongr; linarith
    refine e.trans ?_
    gcongr
    have : 0 ≤ C3 / p := by positivity
    have : 0 ≤ C4 / (ρ / 2) ^ 2 := by positivity
    linarith

end E5

section E5b
section absW
variable {W : Type*} [NormedAddCommGroup W]
lemma abs_cauchy (us : ℕ → W) (h : ∀ δ > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ‖us m - us n‖ < δ) : CauchySeq us := by
  rw [Metric.cauchySeq_iff]
  intro δ hδ
  obtain ⟨N, hN⟩ := h δ hδ
  exact ⟨N, fun m hm n hn => by rw [dist_eq_norm]; exact hN m hm n hn⟩
lemma abs_ucau {X : Type*} (us : ℕ → X → W) (S : Set X)
    (h : ∀ δ > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ z ∈ S, ‖us m z - us n z‖ < δ) : UniformCauchySeqOn us atTop S := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro δ hδ
  obtain ⟨N, hN⟩ := h δ hδ
  exact ⟨N, fun m hm n hn z hz => by rw [dist_eq_norm]; exact hN m hm n hn z hz⟩
lemma abs_tn {us : ℕ → W} {u : W} (h : Tendsto us atTop (𝓝 u)) : Tendsto (fun n => ‖us n‖) atTop (𝓝 ‖u‖) := h.norm
lemma abs_ts {us vs : ℕ → W} {u v : W} (h : Tendsto us atTop (𝓝 u)) (h' : Tendsto vs atTop (𝓝 v)) :
    Tendsto (fun n => ‖us n - vs n‖) atTop (𝓝 ‖u - v‖) := (h.sub h').norm
lemma abs_bd {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K) {f : X → W} (hf : ContinuousOn f K) :
    ∃ M, ∀ x ∈ K, ‖f x‖ ≤ M := hK.exists_bound_of_continuousOn hf
lemma abs_g1 {a b c : W} (h : b = a - c) : a = b + c := by rw [h]; abel
lemma abs_g2 (a : W) : a - 0 = a := sub_zero a
lemma abs_g3 (a : W) : a + 0 = a := add_zero a
lemma abs_g4 (a : W) : 0 + a = a := zero_add a
lemma abs_g5 : ‖(0 : W) - 0‖ = 0 := by simp
end absW

variable {d : ℕ}

local notation "W2" => (Rd d →L[ℝ] Rd d →L[ℝ] ℝ)

lemma cau2 (us : ℕ → W2) (h : ∀ δ > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ‖us m - us n‖ < δ) : CauchySeq us := abs_cauchy us h
lemma ucau2 {X : Type*} (us : ℕ → X → W2) (S : Set X)
    (h : ∀ δ > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ z ∈ S, ‖us m z - us n z‖ < δ) : UniformCauchySeqOn us atTop S := abs_ucau us S h
lemma tn2 {us : ℕ → W2} {u : W2} (h : Tendsto us atTop (𝓝 u)) : Tendsto (fun n => ‖us n‖) atTop (𝓝 ‖u‖) :=
  abs_tn (W := W2) h
set_option maxHeartbeats 1000000 in
lemma ts2 {us vs : ℕ → W2} {u v : W2} (h : Tendsto us atTop (𝓝 u)) (h' : Tendsto vs atTop (𝓝 v)) :
    Tendsto (fun n => ‖us n - vs n‖) atTop (𝓝 ‖u - v‖) := abs_ts (W := W2) h h'
lemma bd2 {K : Set (Rd d)} (hK : IsCompact K) {f : Rd d → W2} (hf : ContinuousOn f K) :
    ∃ M, ∀ x ∈ K, ‖f x‖ ≤ M := abs_bd (W := W2) hK hf
lemma ev2 {us : ℕ → W2} {u : W2} (h : Tendsto us atTop (𝓝 u)) (v w : Rd d) :
    Tendsto (fun n => us n v w) atTop (𝓝 (u v w)) :=
  (((ContinuousLinearMap.apply ℝ ℝ w).continuous.comp
    (ContinuousLinearMap.apply ℝ (Rd d →L[ℝ] ℝ) v).continuous).tendsto u).comp h
lemma ev1 {us : ℕ → Rd d →L[ℝ] ℝ} {u : Rd d →L[ℝ] ℝ} (h : Tendsto us atTop (𝓝 u)) (w : Rd d) :
    Tendsto (fun n => us n w) atTop (𝓝 (u w)) :=
  ((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto u).comp h

lemma D2_subc {u : Rd d → ℝ} {x : Rd d} (c : ℝ) (h : ContDiffAt ℝ 2 u x) : D2 (fun z => u z - c) x = D2 u x := by
  rw [D2_sub h contDiffAt_const, D2_const]; exact abs_g2 (W := W2) _
lemma D2_addc {u : Rd d → ℝ} {x : Rd d} (c : ℝ) (h : ContDiffAt ℝ 2 u x) : D2 (fun z => u z + c) x = D2 u x := by
  rw [D2_add h contDiffAt_const, D2_const]; exact abs_g3 (W := W2) _
lemma D2_cadd {u : Rd d → ℝ} {x : Rd d} (c : ℝ) (h : ContDiffAt ℝ 2 u x) : D2 (fun z => c + u z) x = D2 u x := by
  rw [D2_add contDiffAt_const h, D2_const]; exact abs_g4 (W := W2) _
lemma nD00 : ‖(0 : W2)‖ = 0 := ContinuousLinearMap.opNorm_zero
lemma nDs : ‖(0 : W2) - 0‖ = 0 := abs_g5 (W := W2)
lemma D2g {a b c : W2} (h : b = a - c) : a = b + c := abs_g1 (W := W2) h

end E5b

section E6
variable {d : ℕ}

lemma diff_bounds {w1 w2 : Rd d → ℝ} {z : Rd d} {τ ε L α : ℝ} (h0 : 0 < α) (hτ : 0 < τ) (hL : 0 ≤ L)
    (h1 : ∀ a ∈ Metric.closedBall z τ, ContDiffAt ℝ 2 w1 a)
    (h2 : ∀ a ∈ Metric.closedBall z τ, ContDiffAt ℝ 2 w2 a)
    (he : ∀ a ∈ Metric.closedBall z τ, |w1 a - w2 a| ≤ ε)
    (b1 : ∀ a ∈ Metric.closedBall z τ, ‖D2 w1 a‖ ≤ L)
    (b2 : ∀ a ∈ Metric.closedBall z τ, ‖D2 w2 a‖ ≤ L)
    (c1 : ∀ a ∈ Metric.closedBall z τ, ‖D2 w1 a - D2 w1 z‖ ≤ L * ‖a - z‖ ^ α)
    (c2 : ∀ a ∈ Metric.closedBall z τ, ‖D2 w2 a - D2 w2 z‖ ≤ L * ‖a - z‖ ^ α) :
    ‖D2 w1 z - D2 w2 z‖ ≤ 8 * L * τ ^ α + 8 * ε / τ ^ 2 ∧
      ‖fderiv ℝ w1 z - fderiv ℝ w2 z‖ ≤ 2 * ε / τ + 2 * L * τ := by
  have hzz : z ∈ Metric.closedBall z τ := Metric.mem_closedBall_self hτ.le
  have he0 : 0 ≤ ε := (abs_nonneg _).trans (he z hzz)
  constructor
  · have hkey : ∀ v : Rd d, ‖v‖ ≤ 1 → |(D2 w1 z - D2 w2 z) v v| ≤ 4 * L * τ ^ α + 4 * ε / τ ^ 2 := by
      intro v hv
      have gen : ∀ w : Rd d → ℝ, (∀ a ∈ Metric.closedBall z τ, ContDiffAt ℝ 2 w a) →
          (∀ a ∈ Metric.closedBall z τ, ‖D2 w a - D2 w z‖ ≤ L * ‖a - z‖ ^ α) →
          |(w (z + τ • v) + w (z - τ • v) - 2 * w z) / τ ^ 2 - D2 w z v v| ≤ 2 * (L * τ ^ α) := by
        intro w hw hD
        refine sd_approx hτ hv hw fun a ha => ?_
        have e : D2 w a v v - D2 w z v v = (D2 w a - D2 w z) v v := by simp
        rw [e, ← Real.norm_eq_abs]
        refine ((D2 w a - D2 w z).le_opNorm₂ v v).trans ?_
        have a2 : ‖a - z‖ ^ α ≤ τ ^ α :=
          Real.rpow_le_rpow (norm_nonneg _) (mem_closedBall_iff_norm.mp ha) h0.le
        calc ‖D2 w a - D2 w z‖ * ‖v‖ * ‖v‖ ≤ ‖D2 w a - D2 w z‖ * 1 * 1 := by gcongr
          _ ≤ _ := by rw [mul_one, mul_one]; exact (hD a ha).trans (by gcongr)
      have g1 := gen w1 h1 c1
      have g2 := gen w2 h2 c2
      have hv' : ‖τ • v‖ ≤ τ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ]; nlinarith [norm_nonneg v]
      have m1 := abs_le.mp (he (z + τ • v) (by rw [mem_closedBall_iff_norm]; simpa using hv'))
      have m2 := abs_le.mp (he (z - τ • v) (by rw [mem_closedBall_iff_norm]; simpa using hv'))
      have m3 := abs_le.mp (he z hzz)
      have m4 : |(w1 (z + τ • v) + w1 (z - τ • v) - 2 * w1 z) / τ ^ 2 -
          (w2 (z + τ • v) + w2 (z - τ • v) - 2 * w2 z) / τ ^ 2| ≤ 4 * ε / τ ^ 2 := by
        rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < τ ^ 2)]
        gcongr
        rw [abs_le]
        constructor <;> linarith [m1.1, m1.2, m2.1, m2.2, m3.1, m3.2]
      simp only [_root_.sub_apply]
      rw [abs_le] at g1 g2 m4 ⊢
      constructor <;> linarith [g1.1, g1.2, g2.1, g2.2, m4.1, m4.2]
    refine (op_diag (fun v w => ?_) (by positivity) hkey).trans (le_of_eq (by ring))
    simp only [_root_.sub_apply]; rw [D2_symm (h1 z hzz), D2_symm (h2 z hzz)]
  · have := fd_bound (u := fun a => w1 a - w2 a) (S := 2 * L) hτ (fun a ha => (h1 a ha).sub (h2 a ha)) he (by
      intro a ha
      rw [D2_sub (h1 a ha) (h2 a ha)]
      exact (nD _ _).trans (by linarith [b1 a ha, b2 a ha]))
    rwa [fd_sub (h1 z hzz) (h2 z hzz)] at this

lemma c2_of_derivs {s : Set (Rd d)} (hs : IsOpen s) {u : Rd d → ℝ} {G1 : Rd d → Rd d →L[ℝ] ℝ}
    {G2 : Rd d → Rd d →L[ℝ] Rd d →L[ℝ] ℝ} (h1 : ∀ x ∈ s, HasFDerivAt u (G1 x) x)
    (h2 : ∀ x ∈ s, HasFDerivAt G1 (G2 x) x) (h3 : ContinuousOn G2 s) : ContDiffOn ℝ 2 u s := by
  have a1 : ContDiffOn ℝ 1 G1 s := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hs]
    refine ⟨fun x hx => (h2 x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact h3.congr fun x hx => (h2 x hx).fderiv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hs]
  refine ⟨fun x hx => (h1 x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact a1.congr fun x hx => (h1 x hx).fderiv

lemma small_combo {α A : ℝ} (h0 : 0 < α) (hA : 0 ≤ A) {δ t0 : ℝ} (hδ : 0 < δ) (ht : 0 < t0) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ t0 ∧ A * τ ^ α ≤ δ ∧ A * τ ≤ δ := by
  obtain ⟨ε, hε, -, h⟩ := exists_small α (δ / (A + 1)) h0 (by positivity)
  refine ⟨min (min ε t0) (δ / (A + 1)), by positivity, (min_le_left _ _).trans (min_le_right _ _), ?_, ?_⟩
  · have : (min (min ε t0) (δ / (A + 1))) ^ α ≤ δ / (A + 1) :=
      (Real.rpow_le_rpow (by positivity) ((min_le_left _ _).trans (min_le_left _ _)) h0.le).trans h
    calc A * _ ≤ A * (δ / (A + 1)) := by gcongr
      _ ≤ δ := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  · calc A * _ ≤ A * (δ / (A + 1)) := by gcongr; exact min_le_right _ _
      _ ≤ δ := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith

/-- convergence of derivatives under uniform C^{2,α} bounds -/
lemma conv_derivs {x0 : Rd d} {r L α : ℝ} (h0 : 0 < α) (hr : 0 < r) (hL : 0 ≤ L)
    {us : ℕ → Rd d → ℝ} {u : Rd d → ℝ}
    (h2 : ∀ n, ∀ z ∈ Metric.closedBall x0 (2 * r), ContDiffAt ℝ 2 (us n) z)
    (hu : TendstoUniformlyOn us u atTop (Metric.closedBall x0 (2 * r)))
    (hb2 : ∀ n, ∀ z ∈ Metric.closedBall x0 (2 * r), ‖D2 (us n) z‖ ≤ L)
    (hH : ∀ n, ∀ z ∈ Metric.closedBall x0 (2 * r), ∀ z' ∈ Metric.closedBall x0 (2 * r),
      ‖D2 (us n) z - D2 (us n) z'‖ ≤ L * ‖z - z'‖ ^ α) :
    ContDiffOn ℝ 2 u (Metric.ball x0 r) ∧ ∀ z ∈ Metric.ball x0 r,
      Tendsto (fun n => D2 (us n) z) atTop (𝓝 (D2 u z)) ∧
      Tendsto (fun n => fderiv ℝ (us n) z) atTop (𝓝 (fderiv ℝ u z)) := by
  have hcl : ∀ z ∈ Metric.ball x0 r, ∀ τ ≤ r, Metric.closedBall z τ ⊆ Metric.closedBall x0 (2 * r) := by
    intro z hz τ hτ
    refine Metric.closedBall_subset_closedBall' ?_
    rw [Metric.mem_ball] at hz; linarith
  have hsub : Metric.ball x0 r ⊆ Metric.closedBall x0 (2 * r) := fun z hz => by
    rw [Metric.mem_ball] at hz; rw [Metric.mem_closedBall]; linarith
  have cau : ∀ δ > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ z ∈ Metric.ball x0 r,
      ‖D2 (us m) z - D2 (us n) z‖ < δ ∧ ‖fderiv ℝ (us m) z - fderiv ℝ (us n) z‖ < δ := by
    intro δ hδ
    obtain ⟨τ, hτ, hτr, t1, t2⟩ := small_combo (A := 8 * L) (δ := δ / 4) h0 (by positivity) (by positivity) hr
    set ε := min (δ * τ ^ 2 / 64) (δ * τ / 16) with hε
    have hε0 : 0 < ε := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hu ε hε0)
    refine ⟨N, fun m hm n hn z hz => ?_⟩
    have db := diff_bounds (w1 := us m) (w2 := us n) (ε := 2 * ε) h0 hτ hL
      (fun a ha => h2 m a (hcl z hz τ hτr ha)) (fun a ha => h2 n a (hcl z hz τ hτr ha)) (by
        intro a ha
        have b1 := hN m hm a (hcl z hz τ hτr ha)
        have b2 := hN n hn a (hcl z hz τ hτr ha)
        rw [Real.dist_eq, abs_lt] at b1 b2
        rw [abs_le]; constructor <;> linarith [b1.1, b1.2, b2.1, b2.2])
      (fun a ha => hb2 m a (hcl z hz τ hτr ha)) (fun a ha => hb2 n a (hcl z hz τ hτr ha))
      (fun a ha => hH m a (hcl z hz τ hτr ha) z (hsub hz)) (fun a ha => hH n a (hcl z hz τ hτr ha) z (hsub hz))
    have e1 : 8 * (2 * ε) / τ ^ 2 ≤ δ / 4 := by
      rw [div_le_iff₀ (by positivity)]; linarith [min_le_left (δ * τ ^ 2 / 64) (δ * τ / 16)]
    have e2 : 2 * (2 * ε) / τ ≤ δ / 4 := by
      rw [div_le_iff₀ (by positivity)]; linarith [min_le_right (δ * τ ^ 2 / 64) (δ * τ / 16)]
    have : 0 ≤ L * τ := by positivity
    exact ⟨by linarith [db.1], by linarith [db.2]⟩
  have ex2 : ∀ z, ∃ g : Rd d →L[ℝ] Rd d →L[ℝ] ℝ, z ∈ Metric.ball x0 r →
      Tendsto (fun n => D2 (us n) z) atTop (𝓝 g) := by
    intro z
    by_cases hz : z ∈ Metric.ball x0 r
    · have : CauchySeq fun n => D2 (us n) z := by
        refine cau2 _ fun δ hδ => ?_
        obtain ⟨N, hN⟩ := cau δ hδ
        exact ⟨N, fun m hm n hn => (hN m hm n hn z hz).1⟩
      obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete this
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h => absurd h hz⟩
  have ex1 : ∀ z, ∃ g : Rd d →L[ℝ] ℝ, z ∈ Metric.ball x0 r →
      Tendsto (fun n => fderiv ℝ (us n) z) atTop (𝓝 g) := by
    intro z
    by_cases hz : z ∈ Metric.ball x0 r
    · have : CauchySeq fun n => fderiv ℝ (us n) z := by
        rw [Metric.cauchySeq_iff]
        intro δ hδ
        obtain ⟨N, hN⟩ := cau δ hδ
        exact ⟨N, fun m hm n hn => by rw [dist_eq_norm]; exact (hN m hm n hn z hz).2⟩
      obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete this
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose G2 hG2 using ex2
  choose G1 hG1 using ex1
  have U2 : TendstoUniformlyOn (fun n => D2 (us n)) G2 atTop (Metric.ball x0 r) := by
    refine UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto ?_ hG2
    refine ucau2 _ _ fun δ hδ => ?_
    obtain ⟨N, hN⟩ := cau δ hδ
    exact ⟨N, fun m hm n hn z hz => (hN m hm n hn z hz).1⟩
  have U1 : TendstoUniformlyOn (fun n => fderiv ℝ (us n)) G1 atTop (Metric.ball x0 r) := by
    refine UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto ?_ hG1
    rw [Metric.uniformCauchySeqOn_iff]
    intro δ hδ
    obtain ⟨N, hN⟩ := cau δ hδ
    exact ⟨N, fun m hm n hn z hz => by rw [dist_eq_norm]; exact (hN m hm n hn z hz).2⟩
  have D1 : ∀ z ∈ Metric.ball x0 r, HasFDerivAt u (G1 z) z := fun z hz =>
    hasFDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball U1 (fun n x hx => c2_fd (h2 n x (hsub hx)))
      (fun x hx => hu.tendsto_at (hsub hx)) hz
  have D22 : ∀ z ∈ Metric.ball x0 r, HasFDerivAt G1 (G2 z) z := fun z hz =>
    hasFDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball U2 (fun n x hx => c2_fd2 (h2 n x (hsub hx)))
      (fun x hx => hG1 x hx) hz
  have hc : ContinuousOn G2 (Metric.ball x0 r) := by
    refine U2.continuousOn (Frequently.of_forall fun n => ?_)
    intro z hz
    exact ((c2_fd1 (h2 n z (hsub hz))).continuousAt_fderiv (by norm_num)).continuousWithinAt
  refine ⟨c2_of_derivs Metric.isOpen_ball D1 D22 hc, fun z hz => ⟨?_, ?_⟩⟩
  · have : D2 u z = G2 z := D2_eq (g := G1) (by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy using D1 y hy) (D22 z hz)
    rw [this]; exact hG2 z hz
  · rw [(D1 z hz).fderiv]; exact hG1 z hz

lemma Nop_tendsto {a : Fin d → Fin d → Rd d → ℝ} {B : Fin d → Rd d → ℝ} {C : Rd d → ℝ}
    {us : ℕ → Rd d → ℝ} {u : Rd d → ℝ} {z : Rd d}
    (h2 : Tendsto (fun n => D2 (us n) z) atTop (𝓝 (D2 u z)))
    (h1 : Tendsto (fun n => fderiv ℝ (us n) z) atTop (𝓝 (fderiv ℝ u z)))
    (h0 : Tendsto (fun n => us n z) atTop (𝓝 (u z))) :
    Tendsto (fun n => Nop a B C (us n) z) atTop (𝓝 (Nop a B C u z)) := by
  unfold Nop tr2
  refine ((tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_).add
    (tendsto_finsetSum _ fun i _ => ?_)).add (h0.const_mul _)
  · exact (ev2 h2 _ _).const_mul _
  · exact (ev1 h1 _).const_mul _

/-- compactness theorem: locally uniform limits of approximate solutions -/
theorem compactness (d : ℕ) {lam Lam α ρ : ℝ} (hl : 0 < lam) (hL : 0 < Lam) (h0 : 0 < α) (h1 : α < 1)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ (a : Fin d → Fin d → Rd d → ℝ) (B : Fin d → Rd d → ℝ) (C : Rd d → ℝ)
      (x0 : Rd d), Coef lam Lam α (Metric.ball x0 ρ) a B C →
      ∀ (us : ℕ → Rd d → ℝ) (u : Rd d → ℝ) (M F : ℝ), 0 < F →
      (∀ n, ∀ z ∈ Metric.ball x0 ρ, ContDiffAt ℝ 2 (us n) z) →
      (∀ n, ∀ z ∈ Metric.ball x0 ρ, |us n z| ≤ M) →
      (∀ n, ∀ z ∈ Metric.ball x0 ρ, ∀ z' ∈ Metric.ball x0 ρ,
        |Nop a B C (us n) z - Nop a B C (us n) z'| ≤ F * ‖z - z'‖ ^ α) →
      (∀ n, ∃ K0 : ℝ, ∀ z ∈ Metric.ball x0 ρ, ∀ z' ∈ Metric.ball x0 ρ,
        ‖D2 (us n) z - D2 (us n) z'‖ ≤ K0 * ‖z - z'‖ ^ α) →
      TendstoUniformlyOn us u atTop (Metric.ball x0 ρ) →
      ContDiffOn ℝ 2 u (Metric.ball x0 (ρ / 4)) ∧
      (∀ z ∈ Metric.ball x0 (ρ / 4), Tendsto (fun n => Nop a B C (us n) z) atTop (𝓝 (Nop a B C u z))) ∧
      (∀ z ∈ Metric.ball x0 (ρ / 4), ∀ z' ∈ Metric.ball x0 (ρ / 4),
        ‖D2 u z - D2 u z'‖ ≤ C1 * (M + F) * ‖z - z'‖ ^ α) ∧
      ∀ z ∈ Metric.ball x0 (ρ / 4), ‖D2 u z‖ ≤ C1 * (M + F) ∧ ‖fderiv ℝ u z‖ ≤ C1 * (M + F) := by
  obtain ⟨C1, hC1, hsch⟩ := schauder d hl hL h0 h1 hρ hρ1
  refine ⟨C1, hC1, ?_⟩
  intro a B C x0 hco us u M F hF h2 hM hf hK0 hu
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 x0 (Metric.mem_ball_self hρ))
  have hs := fun n => hsch a B C x0 hco (us n) M F (hK0 n).choose hF (h2 n) (hM n) (hf n) (hK0 n).choose_spec
  have e : 2 * (ρ / 4) = ρ / 2 := by ring
  have hsub : Metric.closedBall x0 (2 * (ρ / 4)) ⊆ Metric.ball x0 ρ := by
    rw [e]; exact Metric.closedBall_subset_ball (by linarith)
  have hsub' : Metric.ball x0 (ρ / 4) ⊆ Metric.closedBall x0 (ρ / 2) :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))
  obtain ⟨c1, c2⟩ := conv_derivs (x0 := x0) (r := ρ / 4) (L := C1 * (M + F)) h0 (by positivity) (by positivity)
    (fun n z hz => h2 n z (hsub hz)) (hu.mono hsub)
    (fun n z hz => ((hs n).2 z (by rwa [e] at hz)).1)
    (fun n z hz z' hz' => (hs n).1 z (by rwa [e] at hz) z' (by rwa [e] at hz'))
  refine ⟨c1, fun z hz => Nop_tendsto (c2 z hz).1 (c2 z hz).2
    (hu.tendsto_at (hsub (by rw [e]; exact hsub' hz))), fun z hz z' hz' => ?_, fun z hz => ⟨?_, ?_⟩⟩
  · exact le_of_tendsto' (ts2 (c2 z hz).1 (c2 z' hz').1) fun n => (hs n).1 z (hsub' hz) z' (hsub' hz')
  · exact le_of_tendsto' (tn2 (c2 z hz).1) fun n => ((hs n).2 z (hsub' hz)).1
  · exact le_of_tendsto' (c2 z hz).2.norm fun n => ((hs n).2 z (hsub' hz)).2

end E6

section E7
variable {d : ℕ}

lemma sup_bd {F : Type*} [NormedAddCommGroup F] {S : Set (Rd d)} {f : Rd d → F}
    (h : supNorm S f < ⊤) : ∀ x ∈ S, ‖f x‖ ≤ (supNorm S f).toReal := by
  intro x hx
  have : ‖f x‖ₑ ≤ supNorm S f := le_iSup₂ (f := fun x _ => ‖f x‖ₑ) x hx
  have := ENNReal.toReal_mono h.ne this
  simpa using this

lemma hold_bd {F : Type*} [NormedAddCommGroup F] {S : Set (Rd d)} {f : Rd d → F} {α : ℝ}
    (h : holderConst α S f < ⊤) :
    ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ≤ (holderConst α S f).toReal * ‖x - y‖ ^ α := by
  intro x hx y hy
  rcases eq_or_ne x y with rfl | hne
  · simp only [sub_self, norm_zero]; positivity
  have h1 : ENNReal.ofReal (‖f x - f y‖ / ‖x - y‖ ^ α) ≤ holderConst α S f :=
    (le_iSup (fun _ : x ≠ y => ENNReal.ofReal (‖f x - f y‖ / ‖x - y‖ ^ α)) hne).trans
      ((le_iSup₂ (f := fun y _ => ⨆ (_ : x ≠ y), ENNReal.ofReal (‖f x - f y‖ / ‖x - y‖ ^ α)) y hy).trans
        (le_iSup₂ (f := fun x _ => ⨆ y ∈ S, ⨆ (_ : x ≠ y), ENNReal.ofReal (‖f x - f y‖ / ‖x - y‖ ^ α)) x hx))
  have h2 := (ENNReal.ofReal_le_iff_le_toReal h.ne).mp h1
  have : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rwa [div_le_iff₀ (by positivity)] at h2

lemma it0 {S : Set (Rd d)} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Rd d → F} (x y : Rd d) :
    ‖iteratedFDerivWithin ℝ 0 f S x‖ = ‖f x‖ ∧
    ‖iteratedFDerivWithin ℝ 0 f S x - iteratedFDerivWithin ℝ 0 f S y‖ = ‖f x - f y‖ := by
  rw [iteratedFDerivWithin_zero_eq_comp]
  simp only [Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map, and_self]

lemma itS {S : Set (Rd d)} (hS : UniqueDiffOn ℝ S) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Rd d → F} (n : ℕ) {x y : Rd d} (hx : x ∈ S) (hy : y ∈ S) :
    ‖iteratedFDerivWithin ℝ (n + 1) f S x‖ = ‖iteratedFDerivWithin ℝ n (fderivWithin ℝ f S) S x‖ ∧
    ‖iteratedFDerivWithin ℝ (n + 1) f S x - iteratedFDerivWithin ℝ (n + 1) f S y‖ =
      ‖iteratedFDerivWithin ℝ n (fderivWithin ℝ f S) S x - iteratedFDerivWithin ℝ n (fderivWithin ℝ f S) S y‖ := by
  rw [iteratedFDerivWithin_succ_eq_comp_right hS hx, iteratedFDerivWithin_succ_eq_comp_right hS hy]
  simp only [Function.comp_apply]
  exact ⟨LinearIsometryEquiv.norm_map _ _,
    (congrArg norm (LinearIsometryEquiv.map_sub _ _ _).symm).trans (LinearIsometryEquiv.norm_map _ _)⟩

lemma it_congr {S : Set (Rd d)} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Rd d → F} (h : Set.EqOn f g S) (n : ℕ) {x : Rd d} (hx : x ∈ S) :
    iteratedFDerivWithin ℝ n f S x = iteratedFDerivWithin ℝ n g S x :=
  iteratedFDerivWithin_congr h hx n

lemma hol0 {S : Set (Rd d)} {f : Rd d → ℝ} {α : ℝ} (h : IsHolderCk 0 α S f) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ x ∈ S, |f x| ≤ K) ∧ ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ K * ‖x - y‖ ^ α := by
  obtain ⟨-, h1, h2⟩ := h
  refine ⟨max (supNorm S (iteratedFDerivWithin ℝ 0 f S)).toReal
    (holderConst α S (iteratedFDerivWithin ℝ 0 f S)).toReal, by positivity, fun x hx => ?_, fun x hx y hy => ?_⟩
  · have := sup_bd (h1 0 le_rfl) x hx
    rw [(it0 x x).1] at this
    exact this.trans (le_max_left _ _)
  · have := hold_bd h2 x hx y hy
    rw [(it0 x y).2] at this
    exact this.trans (by gcongr; exact le_max_right _ _)

lemma hol1 {U : Set (Rd d)} (hU : IsOpen U) {f : Rd d → ℝ} {α : ℝ} (h : IsHolderCk 1 α U f) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ x ∈ U, ContDiffAt ℝ 1 f x) ∧ (∀ x ∈ U, |f x| ≤ K) ∧ (∀ x ∈ U, ‖fderiv ℝ f x‖ ≤ K) ∧
      ∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ K * ‖x - y‖ ^ α := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨max (supNorm U (iteratedFDerivWithin ℝ 0 f U)).toReal (max (supNorm U (iteratedFDerivWithin ℝ 1 f U)).toReal
    (holderConst α U (iteratedFDerivWithin ℝ 1 f U)).toReal), by positivity,
    fun x hx => h0.contDiffAt (hU.mem_nhds hx), fun x hx => ?_, fun x hx => ?_, fun x hx y hy => ?_⟩
  · have := sup_bd (h1 0 (by norm_num)) x hx
    rw [(it0 x x).1] at this
    exact this.trans (le_max_left _ _)
  · have := sup_bd (h1 1 le_rfl) x hx
    rw [(itS hU.uniqueDiffOn 0 hx hx).1, (it0 x x).1, fderivWithin_of_isOpen hU hx] at this
    exact this.trans ((le_max_left _ _).trans (le_max_right _ _))
  · have := hold_bd h2 x hx y hy
    rw [(itS hU.uniqueDiffOn 0 hx hy).2, (it0 x y).2, fderivWithin_of_isOpen hU hx,
      fderivWithin_of_isOpen hU hy] at this
    exact this.trans (by gcongr; exact (le_max_right _ _).trans (le_max_right _ _))

lemma hol2 {U : Set (Rd d)} (hU : IsOpen U) {f : Rd d → ℝ} {α : ℝ} (h : IsHolderCk 2 α U f) :
    ∃ K : ℝ, ∀ x ∈ U, ∀ y ∈ U, ‖D2 f x - D2 f y‖ ≤ K * ‖x - y‖ ^ α := by
  obtain ⟨-, -, h2⟩ := h
  refine ⟨(holderConst α U (iteratedFDerivWithin ℝ 2 f U)).toReal, fun x hx y hy => ?_⟩
  have := hold_bd h2 x hx y hy
  have hD : ∀ z ∈ U, fderivWithin ℝ (fderivWithin ℝ f U) U z = D2 f z := by
    intro z hz
    rw [fderivWithin_of_isOpen hU hz]
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [hU.mem_nhds hz] with w hw using fderivWithin_of_isOpen hU hw
  rw [(itS hU.uniqueDiffOn 1 hx hy).2, (itS hU.uniqueDiffOn 0 hx hy).2, (it0 x y).2, hD x hx, hD y hy] at this
  exact this

lemma pd_eq (i : Fin d) (F : Rd d → ℝ) (x : Rd d) : pd i F x = fderiv ℝ F x (ee i) := rfl

/-- the divergence form operator in nondivergence form -/
lemma op_eq {U : Set (Rd d)} (hU : IsOpen U) {a : Fin d → Fin d → Rd d → ℝ} {b c : Fin d → Rd d → ℝ}
    {e u : Rd d → ℝ} (hs : ∀ x ∈ U, ∀ i j, a i j x = a j i x)
    (ha : ∀ i j, ∀ x ∈ U, ContDiffAt ℝ 1 (a i j) x) (hb : ∀ i, ∀ x ∈ U, ContDiffAt ℝ 1 (b i) x)
    {x : Rd d} (hx : x ∈ U) (hu : ContDiffAt ℝ 2 u x) :
    ellipticOp a b c e u x = Nop a (btilde a b c) (ctilde b e) u x := by
  have hda : ∀ i j, HasFDerivAt (a i j) (fderiv ℝ (a i j) x) x := fun i j =>
    ((ha i j x hx).differentiableAt (by norm_num)).hasFDerivAt
  have hdb : ∀ i, HasFDerivAt (b i) (fderiv ℝ (b i) x) x := fun i =>
    ((hb i x hx).differentiableAt (by norm_num)).hasFDerivAt
  have hsym : ∀ i j k, pd k (a i j) x = pd k (a j i) x := by
    intro i j k
    have : a i j =ᶠ[𝓝 x] a j i := by filter_upwards [hU.mem_nhds hx] with y hy using hs y hy i j
    rw [pd_eq, pd_eq, this.fderiv_eq]
  have hp : ∀ j, HasFDerivAt (pd j u) ((ContinuousLinearMap.apply ℝ ℝ (ee j)).comp (D2 u x)) x := fun j =>
    ((ContinuousLinearMap.apply ℝ ℝ (ee j)).hasFDerivAt).comp x (c2_fd2 hu)
  have h1 : ∀ i, pd i (fun y => ∑ j, a i j y * pd j u y + b i y * u y) x =
      ∑ j, (a i j x * D2 u x (ee i) (ee j) + pd j u x * pd i (a i j) x) +
        (b i x * pd i u x + u x * pd i (b i) x) := by
    intro i
    have := (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => (hda i j).mul (hp j)).add ((hdb i).mul (c2_fd hu))
    have h2 := congrArg (fun φ : Rd d →L[ℝ] ℝ => φ (ee i)) this.fderiv
    refine Eq.trans h2 ?_
    simp [pd_eq]
  unfold ellipticOp Nop
  simp only [h1, btilde, ctilde, Finset.sum_add_distrib, tr2, add_mul, Finset.sum_mul]
  have h3 : ∑ i, ∑ j, pd j u x * pd i (a i j) x = ∑ i, ∑ j, pd j (a i j) x * fderiv ℝ u x (ee i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsym j i j, mul_comm]; rfl
  rw [h3]
  have h4 : ∑ i, u x * pd i (b i) x = ∑ i, pd i (b i) x * u x := Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h4]
  simp only [pd_eq]
  ring

lemma lip_hol {x0 : Rd d} {ρ K α : ℝ} (hρ : ρ ≤ 1) (h0 : 0 < α) (h1 : α < 1) {f : Rd d → ℝ}
    (hd : ∀ z ∈ Metric.ball x0 ρ, DifferentiableAt ℝ f z) (hK : ∀ z ∈ Metric.ball x0 ρ, ‖fderiv ℝ f z‖ ≤ K)
    {x y : Rd d} (hx : x ∈ Metric.ball x0 ρ) (hy : y ∈ Metric.ball x0 ρ) :
    |f x - f y| ≤ 2 * K * ‖x - y‖ ^ α := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK x hx)
  have l1 : ‖f x - f y‖ ≤ K * ‖x - y‖ :=
    (convex_ball x0 ρ).norm_image_sub_le_of_norm_fderiv_le hd hK hy hx
  have key : ‖x - y‖ ≤ 2 * ‖x - y‖ ^ α := by
    rcases le_total ‖x - y‖ 1 with hle | hge
    · have := rpow_self_le (norm_nonneg _) hle h0 h1
      have : 0 ≤ ‖x - y‖ ^ α := by positivity
      linarith
    · have e1 : 1 ≤ ‖x - y‖ ^ α := Real.one_le_rpow hge h0.le
      have e2 : ‖x - y‖ ≤ 2 := by
        rw [← dist_eq_norm]
        have := dist_triangle_right x y x0
        rw [Metric.mem_ball] at hx hy; linarith
      linarith
  calc |f x - f y| ≤ K * ‖x - y‖ := l1
    _ ≤ K * (2 * ‖x - y‖ ^ α) := by gcongr
    _ = _ := by ring

/-- structural bounds extracted from the assumption -/
lemma coef_of {α : ℝ} {U : Set (Rd d)} (hU : IsOpen U) {a : Fin d → Fin d → Rd d → ℝ} {b c : Fin d → Rd d → ℝ}
    {e f g : Rd d → ℝ} {lam0 Lam v : ℝ} (h : EllipticAssumption α U a b c e f g lam0 Lam v) :
    ∃ L : ℝ, 0 < L ∧ (∀ x0 ρ, ρ ≤ 1 → Metric.ball x0 ρ ⊆ U →
      Coef lam0 L α (Metric.ball x0 ρ) a (btilde a b c) (ctilde b e)) ∧
      (∀ x ∈ U, Ell d lam0 L (fun i j => a i j x)) ∧ (∀ i, ∀ x ∈ U, |btilde a b c i x| ≤ L) ∧
      (∀ x ∈ U, |ctilde b e x| ≤ L) := by
  obtain ⟨h0, h1, hl, hell, hsym, hc, he, ha, hb, -⟩ := h
  choose Ka hKa0 _ hKa1 hKa2 hKa3 using fun i j => hol1 hU (ha i j)
  choose Kb hKb0 _ hKb1 hKb2 hKb3 using fun i => hol1 hU (hb i)
  choose Kc hKc0 hKc1 hKc2 using fun i => hol0 (hc i)
  obtain ⟨Ke, hKe0, hKe1, hKe2⟩ := hol0 he
  set L := 2 * ((∑ i, ∑ j, Ka i j) + (∑ i, Kb i) + (∑ i, Kc i) + Ke) + 1 with hL
  have sa0 : 0 ≤ ∑ i, ∑ j, Ka i j := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hKa0 i j
  have sb0 : 0 ≤ ∑ i, Kb i := Finset.sum_nonneg fun i _ => hKb0 i
  have sc0 : 0 ≤ ∑ i, Kc i := Finset.sum_nonneg fun i _ => hKc0 i
  have sai : ∀ i, ∑ j, Ka i j ≤ ∑ i, ∑ j, Ka i j := fun i =>
    Finset.single_le_sum (f := fun i => ∑ j, Ka i j) (fun i _ => Finset.sum_nonneg fun j _ => hKa0 i j) (Finset.mem_univ i)
  have saij : ∀ i j, Ka i j ≤ ∑ i, ∑ j, Ka i j := fun i j =>
    (Finset.single_le_sum (f := fun j => Ka i j) (fun j _ => hKa0 i j) (Finset.mem_univ j)).trans (sai i)
  have sbi : ∀ i, Kb i ≤ ∑ i, Kb i := fun i => Finset.single_le_sum (fun i _ => hKb0 i) (Finset.mem_univ i)
  have sci : ∀ i, Kc i ≤ ∑ i, Kc i := fun i => Finset.single_le_sum (fun i _ => hKc0 i) (Finset.mem_univ i)
  have pdb : ∀ (F : Rd d → ℝ) (i : Fin d) x, |pd i F x| ≤ ‖fderiv ℝ F x‖ := fun F i x => by
    have := (fderiv ℝ F x).le_opNorm (ee i); rwa [ee_norm, mul_one] at this
  have pdb2 : ∀ (F : Rd d → ℝ) (i : Fin d) x y, |pd i F x - pd i F y| ≤ ‖fderiv ℝ F x - fderiv ℝ F y‖ := fun F i x y => by
    have := (fderiv ℝ F x - fderiv ℝ F y).le_opNorm (ee i); rwa [ee_norm, mul_one] at this
  have ELL : ∀ x ∈ U, Ell d lam0 L (fun i j => a i j x) := fun x hx =>
    ⟨fun i j => hsym x hx i j, fun ξ => hell x hx ξ, fun i j => (hKa1 i j x hx).trans (by linarith [saij i j])⟩
  have BB : ∀ i, ∀ x ∈ U, |btilde a b c i x| ≤ L := by
    intro i x hx
    unfold btilde
    have t1 : |∑ j, pd j (a i j) x| ≤ ∑ j, Ka i j := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => (pdb _ _ _).trans (hKa2 i j x hx))
    calc |∑ j, pd j (a i j) x + b i x + c i x| ≤ |∑ j, pd j (a i j) x| + |b i x| + |c i x| := abs_add_three _ _ _
      _ ≤ _ := by linarith [hKb1 i x hx, hKc1 i x hx, sai i, sbi i, sci i]
  have CC : ∀ x ∈ U, |ctilde b e x| ≤ L := by
    intro x hx
    unfold ctilde
    have t1 : |∑ i, pd i (b i) x| ≤ ∑ i, Kb i := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => (pdb _ _ _).trans (hKb2 j x hx))
    exact (abs_add_le _ _).trans (by linarith [hKe1 x hx])
  refine ⟨L, by positivity, fun x0 ρ hρ hs => ?_, ELL, BB, CC⟩
  refine ⟨fun x hx => ELL x (hs hx), ?_, fun i x hx => BB i x (hs hx), ?_, fun x hx => CC x (hs hx), ?_⟩
  · intro i j x hx y hy
    refine (lip_hol hρ h0 h1 (fun z hz => ((ha i j).1.contDiffAt (hU.mem_nhds (hs hz))).differentiableAt (by norm_num))
        (fun z hz => hKa2 i j z (hs hz)) hx hy).trans ?_
    gcongr; linarith [saij i j]
  · intro i x hx y hy
    have t2 : |b i x - b i y| ≤ 2 * Kb i * ‖x - y‖ ^ α :=
      lip_hol hρ h0 h1 (fun z hz => ((hb i).1.contDiffAt (hU.mem_nhds (hs hz))).differentiableAt (by norm_num))
        (fun z hz => hKb2 i z (hs hz)) hx hy
    have hx := hs hx; have hy := hs hy
    unfold btilde
    have t1 : |∑ j, pd j (a i j) x - ∑ j, pd j (a i j) y| ≤ (∑ j, Ka i j) * ‖x - y‖ ^ α := by
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ => (pdb2 _ _ _ _).trans (hKa3 i j x hx y hy))
    have t3 := hKc2 i x hx y hy
    have e : ∑ j, pd j (a i j) x + b i x + c i x - (∑ j, pd j (a i j) y + b i y + c i y) =
      (∑ j, pd j (a i j) x - ∑ j, pd j (a i j) y) + (b i x - b i y) + (c i x - c i y) := by ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    calc _ ≤ (∑ j, Ka i j) * ‖x - y‖ ^ α + 2 * Kb i * ‖x - y‖ ^ α + Kc i * ‖x - y‖ ^ α := by gcongr
      _ = (∑ j, Ka i j + 2 * Kb i + Kc i) * ‖x - y‖ ^ α := by ring
      _ ≤ _ := by gcongr; linarith [sai i, sbi i, sci i]
  · intro x hx y hy
    have hx := hs hx; have hy := hs hy
    unfold ctilde
    have t1 : |∑ i, pd i (b i) x - ∑ i, pd i (b i) y| ≤ (∑ i, Kb i) * ‖x - y‖ ^ α := by
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ => (pdb2 _ _ _ _).trans (hKb3 j x hx y hy))
    have t3 := hKe2 x hx y hy
    have e : ∑ i, pd i (b i) x + e x - (∑ i, pd i (b i) y + e y) =
      (∑ i, pd i (b i) x - ∑ i, pd i (b i) y) + (e x - e y) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    calc _ ≤ (∑ i, Kb i) * ‖x - y‖ ^ α + Ke * ‖x - y‖ ^ α := by gcongr
      _ = (∑ i, Kb i + Ke) * ‖x - y‖ ^ α := by ring
      _ ≤ _ := by gcongr; linarith

end E7

section E8
variable {d : ℕ}

lemma tr2_nonpos_ell {lam L : ℝ} (hl : 0 < lam) {A : Fin d → Fin d → ℝ} (h : Ell d lam L A)
    {H : Rd d →L[ℝ] Rd d →L[ℝ] ℝ} (hH : ∀ v, H v v ≤ 0) : tr2 A H ≤ 0 :=
  tr2_nonpos A h.sym (h.psd hl) H hH

lemma Nop_sub {a : Fin d → Fin d → Rd d → ℝ} {B : Fin d → Rd d → ℝ} {C : Rd d → ℝ} {u w : Rd d → ℝ} {x : Rd d}
    (h : ContDiffAt ℝ 2 u x) (h' : ContDiffAt ℝ 2 w x) :
    Nop a B C (fun z => u z - w z) x = Nop a B C u x - Nop a B C w x := by
  unfold Nop
  rw [D2_sub h h', fd_sub h h', tr2_sub]
  simp only [_root_.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring

lemma Nop_add {a : Fin d → Fin d → Rd d → ℝ} {B : Fin d → Rd d → ℝ} {C : Rd d → ℝ} {u w : Rd d → ℝ} {x : Rd d}
    (h : ContDiffAt ℝ 2 u x) (h' : ContDiffAt ℝ 2 w x) :
    Nop a B C (fun z => u z + w z) x = Nop a B C u x + Nop a B C w x := by
  unfold Nop
  rw [D2_add h h', fd_add h h', tr2_add]
  simp only [_root_.add_apply, mul_add, Finset.sum_add_distrib]; ring

lemma Nop_cmul {a : Fin d → Fin d → Rd d → ℝ} {B : Fin d → Rd d → ℝ} {C : Rd d → ℝ} {u : Rd d → ℝ} {x : Rd d}
    (c : ℝ) (h : ContDiffAt ℝ 2 u x) :
    Nop a B C (fun z => c * u z) x = c * Nop a B C u x := by
  unfold Nop
  rw [D2_cmul c h, fd_cmul c h, tr2_smul]
  simp only [_root_.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  · congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  · ring

lemma Nop_const {a : Fin d → Fin d → Rd d → ℝ} {B : Fin d → Rd d → ℝ} {C : Rd d → ℝ} (c : ℝ) (x : Rd d) :
    Nop a B C (fun _ => c) x = C x * c := by
  unfold Nop; rw [D2_const]; simp [tr2]

/-- strict maximum principle on a bounded open set -/
lemma maxp {U : Set (Rd d)} (hU : IsOpen U) (hb : Bornology.IsBounded U) {lam L : ℝ} (hl : 0 < lam)
    {a : Fin d → Fin d → Rd d → ℝ} {B : Fin d → Rd d → ℝ} {C : Rd d → ℝ}
    (ha : ∀ x ∈ U, Ell d lam L (fun i j => a i j x)) (hC : ∀ x ∈ U, C x ≤ 0) {z : Rd d → ℝ}
    (hc : ContinuousOn z (closure U)) (h2 : ∀ x ∈ U, ContDiffAt ℝ 2 z x)
    (hf : ∀ x ∈ frontier U, z x ≤ 0) (hp : ∀ x ∈ U, 0 < Nop a B C z x) : ∀ x ∈ closure U, z x ≤ 0 := by
  intro x hx
  by_contra hn
  push Not at hn
  obtain ⟨y, hy, h1, hd, hD⟩ := touch hU hb hc h2 hf hx hn
  have := hp y hy
  unfold Nop at this
  rw [hd] at this
  have t := tr2_nonpos_ell hl (ha y hy) hD
  have : C y * z y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (hC y hy) (by linarith)
  simp at *
  linarith

noncomputable def ew (E κ : ℝ) (i : Fin d) (x : Rd d) : ℝ := E - Real.exp (κ * x i)

lemma co_fd (i : Fin d) (y : Rd d) : HasFDerivAt (fun x : Rd d => x i) (EuclideanSpace.proj i : Rd d →L[ℝ] ℝ) y :=
  (EuclideanSpace.proj i : Rd d →L[ℝ] ℝ).hasFDerivAt

lemma ew_cd (E κ : ℝ) (i : Fin d) : ContDiff ℝ 2 (ew E κ i) := by
  unfold ew
  have : ContDiff ℝ 2 (fun x : Rd d => x i) := (EuclideanSpace.proj i : Rd d →L[ℝ] ℝ).contDiff
  fun_prop

lemma ew_fd (E κ : ℝ) (i : Fin d) (y : Rd d) :
    HasFDerivAt (ew E κ i) ((-(κ * Real.exp (κ * y i))) • (EuclideanSpace.proj i : Rd d →L[ℝ] ℝ)) y := by
  have := ((co_fd i y).const_mul κ).exp.const_sub E
  refine this.congr_fderiv ?_
  ext v; simp; ring

lemma ew_D2 (E κ : ℝ) (i : Fin d) (y v w : Rd d) :
    D2 (ew E κ i) y v w = -(κ ^ 2 * Real.exp (κ * y i)) * (v i * w i) := by
  have h2 : HasFDerivAt (fun y : Rd d => (-(κ * Real.exp (κ * y i))) • (EuclideanSpace.proj i : Rd d →L[ℝ] ℝ))
      ((-(κ ^ 2 * Real.exp (κ * y i))) •
        (EuclideanSpace.proj i : Rd d →L[ℝ] ℝ).smulRight (EuclideanSpace.proj i : Rd d →L[ℝ] ℝ)) y := by
    have := ((((co_fd i y).const_mul κ).exp.const_mul κ).fun_neg).smul_const (EuclideanSpace.proj i : Rd d →L[ℝ] ℝ)
    refine this.congr_fderiv ?_
    ext v w; simp; ring
  rw [D2_eq (Eventually.of_forall (ew_fd E κ i)) h2]
  simp

lemma ew_Nop {a : Fin d → Fin d → Rd d → ℝ} {B : Fin d → Rd d → ℝ} {C : Rd d → ℝ} (E κ : ℝ) (i : Fin d) (x : Rd d) :
    Nop a B C (ew E κ i) x = -(κ ^ 2 * a i i x + κ * B i x) * Real.exp (κ * x i) + C x * ew E κ i x := by
  unfold Nop
  rw [(ew_fd E κ i x).fderiv]
  simp only [tr2, ew_D2]
  have e : ∀ k : Fin d, (ee k : Rd d) i = if i = k then 1 else 0 := fun k => by
    simp [ee, Pi.single_apply]
  simp only [e]
  have s1 : ∑ i_1, ∑ j, a i_1 j x * (-(κ ^ 2 * Real.exp (κ * x i)) * ((if i = i_1 then (1:ℝ) else 0) * if i = j then 1 else 0))
      = -(κ ^ 2 * a i i x) * Real.exp (κ * x i) := by
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
    · simp; ring
    · intro j _ hj; simp [Ne.symm hj]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  have s2 : ∑ i_1, B i_1 x * ((-(κ * Real.exp (κ * x i))) • (EuclideanSpace.proj i : Rd d →L[ℝ] ℝ)) (ee i_1)
      = -(κ * B i x) * Real.exp (κ * x i) := by
    rw [Finset.sum_eq_single i]
    · simp [e]; ring
    · intro j _ hj; simp [e, Ne.symm hj]
    · simp
  rw [s1, s2]; ring

/-- the stability estimate for the nondivergence operator, with a constant depending only on
the domain, the ellipticity constant and a bound of one drift coefficient -/
lemma stab {U : Set (Rd d)} (hU : IsOpen U) (hb : Bornology.IsBounded U) (i0 : Fin d) {lam : ℝ} (hl : 0 < lam)
    (β : ℝ) (hβ : 0 ≤ β) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (L : ℝ) (a : Fin d → Fin d → Rd d → ℝ) (B : Fin d → Rd d → ℝ) (C : Rd d → ℝ),
      ∀ V ⊆ U, IsOpen V →
      (∀ x ∈ V, Ell d lam L (fun i j => a i j x)) → (∀ x ∈ V, C x ≤ 0) → (∀ x ∈ V, |B i0 x| ≤ β) →
      ∀ (z : Rd d → ℝ) (F G : ℝ), 0 ≤ F → 0 ≤ G → ContinuousOn z (closure V) → (∀ x ∈ V, ContDiffAt ℝ 2 z x) →
      (∀ x ∈ V, |Nop a B C z x| ≤ F) → (∀ x ∈ frontier V, |z x| ≤ G) → ∀ x ∈ closure V, |z x| ≤ K * (F + G) := by
  obtain ⟨R, hR⟩ := hb.closure.exists_norm_le
  set R' := max R 0
  have hR' : ∀ x ∈ closure U, |x i0| ≤ R' := fun x hx => (abs_co x i0).trans ((hR x hx).trans (le_max_left _ _))
  set κ := (β + 1) / lam with hκ
  have hκ0 : 0 < κ := by positivity
  have hκl : κ * lam = β + 1 := by rw [hκ]; field_simp
  set E := Real.exp (κ * R') with hE
  set γ := κ * Real.exp (-(κ * R')) with hγ
  have hγ0 : 0 < γ := by positivity
  have hE0 : 0 < E := Real.exp_pos _
  refine ⟨max 1 (E / γ), le_max_left _ _, ?_⟩
  intro L a B C V hVU hVo ha hC hB
  have hw0 : ∀ x ∈ closure V, 0 ≤ ew E κ i0 x ∧ ew E κ i0 x ≤ E := by
    intro x hx
    have h1 := abs_le.mp (hR' x (closure_mono hVU hx))
    have h2 : Real.exp (κ * x i0) ≤ E := Real.exp_le_exp.mpr (by gcongr; exact h1.2)
    have h3 := Real.exp_pos (κ * x i0)
    unfold ew; constructor <;> linarith
  have hwN : ∀ x ∈ V, Nop a B C (ew E κ i0) x ≤ -γ := by
    intro x hx
    rw [ew_Nop]
    have h1 := abs_le.mp (hR' x (closure_mono hVU (subset_closure hx)))
    have h2 : Real.exp (-(κ * R')) ≤ Real.exp (κ * x i0) := Real.exp_le_exp.mpr (by nlinarith [h1.1])
    have h3 : C x * ew E κ i0 x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (hC x hx) (hw0 x (subset_closure hx)).1
    have h4 : lam ≤ a i0 i0 x := by
      have := (ha x hx).ell (fun j => if j = i0 then 1 else 0)
      simpa using this
    have h5 := (abs_le.mp (hB x hx)).1
    have h6 : κ ≤ κ ^ 2 * a i0 i0 x + κ * B i0 x := by
      have : κ * (κ * lam) ≤ κ * (κ * a i0 i0 x) := by gcongr
      rw [hκl] at this
      nlinarith
    have h7 : κ * Real.exp (-(κ * R')) ≤ (κ ^ 2 * a i0 i0 x + κ * B i0 x) * Real.exp (κ * x i0) := by
      have : 0 ≤ κ ^ 2 * a i0 i0 x + κ * B i0 x := by linarith
      gcongr
    rw [hγ]; linarith
  have one : ∀ (z : Rd d → ℝ) (F G : ℝ), 0 ≤ F → 0 ≤ G → ContinuousOn z (closure V) → (∀ x ∈ V, ContDiffAt ℝ 2 z x) →
      (∀ x ∈ V, -F ≤ Nop a B C z x) → (∀ x ∈ frontier V, z x ≤ G) → ∀ x ∈ closure V, z x ≤ max 1 (E / γ) * (F + G) := by
    intro z F G hF hG hc h2 hN hf x hx
    have main : ∀ δ > 0, z x ≤ G + (F + δ) / γ * E := by
      intro δ hδ
      have hk : 0 ≤ (F + δ) / γ := by positivity
      have cdw : ∀ x, ContDiffAt ℝ 2 (fun y => G + (F + δ) / γ * ew E κ i0 y) x := fun x =>
        contDiffAt_const.add (contDiffAt_const.mul (ew_cd E κ i0).contDiffAt)
      have := maxp hVo (hb.subset hVU) hl (B := B) ha hC (z := fun y => z y - (G + (F + δ) / γ * ew E κ i0 y))
        (hc.sub fun y _ => (cdw y).continuousAt.continuousWithinAt)
        (fun y hy => (h2 y hy).sub (cdw y)) (by
          intro y hy
          have h1 := (hw0 y (frontier_subset_closure hy)).1
          have : 0 ≤ (F + δ) / γ * ew E κ i0 y := by positivity
          linarith [hf y hy]) (by
          intro y hy
          rw [Nop_sub (h2 y hy) (cdw y), Nop_add contDiffAt_const (contDiffAt_const.mul (ew_cd E κ i0).contDiffAt),
            Nop_const, Nop_cmul _ (ew_cd E κ i0).contDiffAt]
          have h1 : (F + δ) / γ * Nop a B C (ew E κ i0) y ≤ (F + δ) / γ * (-γ) := by gcongr; exact hwN y hy
          have h2 : (F + δ) / γ * (-γ) = -(F + δ) := by field_simp
          have h3 : C y * G ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (hC y hy) hG
          linarith [hN y hy]) x hx
      have h1 := (hw0 x hx).2
      have : (F + δ) / γ * ew E κ i0 x ≤ (F + δ) / γ * E := by gcongr
      linarith
    have lim : z x ≤ G + F / γ * E := by
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      have := main (δ * γ / E) (by positivity)
      have e : (F + δ * γ / E) / γ * E = F / γ * E + δ := by field_simp
      linarith
    have m1 := le_max_left 1 (E / γ)
    have m2 := le_max_right 1 (E / γ)
    have e : F / γ * E = E / γ * F := by ring
    nlinarith
  intro z F G hF hG hc h2 hN hf x hx
  rw [abs_le]
  constructor
  · have := one (fun y => (-1) * z y) F G hF hG (continuousOn_const.mul hc) (fun y hy => contDiffAt_const.mul (h2 y hy))
      (fun y hy => by rw [Nop_cmul _ (h2 y hy)]; linarith [(abs_le.mp (hN y hy)).2])
      (fun y hy => by linarith [(abs_le.mp (hf y hy)).1]) x hx
    linarith
  · exact one z F G hF hG hc h2 (fun y hy => (abs_le.mp (hN y hy)).1) (fun y hy => (abs_le.mp (hf y hy)).2) x hx

/-- local Hölder continuity of the second derivative -/
def LH (α : ℝ) (U : Set (Rd d)) (u : Rd d → ℝ) : Prop :=
  ∀ x0 ∈ U, ∃ ρ > 0, ∃ K : ℝ, ∀ z ∈ Metric.ball x0 ρ, ∀ z' ∈ Metric.ball x0 ρ,
      ‖D2 u z - D2 u z'‖ ≤ K * ‖z - z'‖ ^ α

lemma LH.ball {α : ℝ} (h0 : 0 < α) {U : Set (Rd d)} {u : Rd d → ℝ} (h : LH α U u) (h2 : ∀ z ∈ U, ContDiffAt ℝ 2 u z)
    {x0 : Rd d} {ρ : ℝ} (hb : Metric.closedBall x0 ρ ⊆ U) :
    ∃ K : ℝ, ∀ z ∈ Metric.closedBall x0 ρ, ∀ z' ∈ Metric.closedBall x0 ρ, ‖D2 u z - D2 u z'‖ ≤ K * ‖z - z'‖ ^ α := by
  have hc : IsCompact (Metric.closedBall x0 ρ) := isCompact_closedBall x0 ρ
  have hcont : ContinuousOn (D2 u) (Metric.closedBall x0 ρ) := fun z hz =>
    ((c2_fd1 (h2 z (hb hz))).continuousAt_fderiv (by norm_num)).continuousWithinAt
  obtain ⟨M, hM⟩ := bd2 hc hcont
  refine hc.induction_on (p := fun T => ∃ K : ℝ, ∀ z ∈ T, ∀ z' ∈ Metric.closedBall x0 ρ,
    ‖D2 u z - D2 u z'‖ ≤ K * ‖z - z'‖ ^ α) ⟨0, by simp⟩ ?_ ?_ ?_
  · rintro S T hST ⟨K, hK⟩; exact ⟨K, fun z hz => hK z (hST hz)⟩
  · rintro S T ⟨K, hK⟩ ⟨K', hK'⟩
    refine ⟨max K K', fun z hz z' hz' => ?_⟩
    rcases hz with hz | hz
    · exact (hK z hz z' hz').trans (by gcongr; exact le_max_left _ _)
    · exact (hK' z hz z' hz').trans (by gcongr; exact le_max_right _ _)
  · intro x hx
    obtain ⟨r, hr, K, hK⟩ := h x (hb hx)
    refine ⟨Metric.ball x (r / 2) ∩ Metric.closedBall x0 ρ,
      inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (by positivity))) self_mem_nhdsWithin,
      max K (2 * M / (r / 2) ^ α), ?_⟩
    rintro z ⟨hz, hz2⟩ z' hz'
    by_cases hin : z' ∈ Metric.ball x r
    · exact (hK z (Metric.ball_subset_ball (by linarith) hz) z' hin).trans (by gcongr; exact le_max_left _ _)
    · have hd : r / 2 ≤ ‖z - z'‖ := by
        rw [Metric.mem_ball, not_lt] at hin
        rw [Metric.mem_ball] at hz
        have := dist_triangle z' z x
        rw [dist_comm z' z] at this
        rw [← dist_eq_norm]; linarith
      have hM0 : 0 ≤ M := (nD0 _).trans (hM z hz2)
      calc ‖D2 u z - D2 u z'‖ ≤ 2 * M := (nD _ _).trans (by linarith [hM z hz2, hM z' hz'])
        _ = 2 * M / (r / 2) ^ α * (r / 2) ^ α := by field_simp
        _ ≤ 2 * M / (r / 2) ^ α * ‖z - z'‖ ^ α := by gcongr
        _ ≤ _ := by gcongr; exact le_max_right _ _

/-- passing to the limit of approximate solutions on an open set -/
lemma limit_sol {U : Set (Rd d)} (hU : IsOpen U) {lam L α : ℝ} (hl : 0 < lam) (hL : 0 < L) (h0 : 0 < α) (h1 : α < 1)
    {a : Fin d → Fin d → Rd d → ℝ} {B : Fin d → Rd d → ℝ} {C : Rd d → ℝ}
    (hco : ∀ x0 ρ, ρ ≤ 1 → Metric.ball x0 ρ ⊆ U → Coef lam L α (Metric.ball x0 ρ) a B C)
    {us : ℕ → Rd d → ℝ} {u f : Rd d → ℝ} {F M : ℝ} (hF : 0 ≤ F)
    (h2 : ∀ n, ∀ z ∈ U, ContDiffAt ℝ 2 (us n) z) (hM : ∀ n, ∀ z ∈ U, |us n z| ≤ M)
    (hN : ∀ n, ∀ z ∈ U, ∀ z' ∈ U, |Nop a B C (us n) z - Nop a B C (us n) z'| ≤ F * ‖z - z'‖ ^ α)
    (hK : ∀ n, LH α U (us n))
    (hu : TendstoUniformlyOn us u atTop U) (hf : ∀ z ∈ U, Tendsto (fun n => Nop a B C (us n) z) atTop (𝓝 (f z))) :
    (∀ z ∈ U, ContDiffAt ℝ 2 u z) ∧ (∀ z ∈ U, Nop a B C u z = f z) ∧ LH α U u := by
  have key : ∀ x0 ∈ U, ContDiffAt ℝ 2 u x0 ∧ Nop a B C u x0 = f x0 ∧ ∃ ρ > 0, ∃ K : ℝ, ∀ z ∈ Metric.ball x0 ρ,
      ∀ z' ∈ Metric.ball x0 ρ, ‖D2 u z - D2 u z'‖ ≤ K * ‖z - z'‖ ^ α := by
    intro x0 hx0
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hU x0 hx0
    set ρ := min (r / 2) 1 with hρ
    have hρ0 : 0 < ρ := by positivity
    have hcb : Metric.closedBall x0 ρ ⊆ U :=
      (Metric.closedBall_subset_ball (by have := min_le_left (r/2) 1; linarith)).trans hb
    have hs := Metric.ball_subset_closedBall.trans hcb
    obtain ⟨C1, hC1, hcp⟩ := compactness d hl hL h0 h1 hρ0 (min_le_right _ _)
    obtain ⟨c1, c2, c3, -⟩ := hcp a B C x0 (hco x0 ρ (min_le_right _ _) hs) us u M (F + 1) (by linarith)
      (fun n z hz => h2 n z (hs hz)) (fun n z hz => hM n z (hs hz))
      (fun n z hz z' hz' => (hN n z (hs hz) z' (hs hz')).trans (by gcongr; linarith))
      (fun n => by
        obtain ⟨K, hK⟩ := (hK n).ball h0 (h2 n) hcb
        exact ⟨K, fun z hz z' hz' => hK z (Metric.ball_subset_closedBall hz) z' (Metric.ball_subset_closedBall hz')⟩)
      (hu.mono hs)
    have hm : x0 ∈ Metric.ball x0 (ρ / 4) := Metric.mem_ball_self (by positivity)
    exact ⟨c1.contDiffAt (Metric.isOpen_ball.mem_nhds hm), tendsto_nhds_unique (c2 x0 hm) (hf x0 hx0),
      ρ / 4, by positivity, _, c3⟩
  exact ⟨fun z hz => (key z hz).1, fun z hz => (key z hz).2.1, fun z hz => (key z hz).2.2⟩

end E8

section E11
variable {d : ℕ}

/-- standing structural hypotheses on a domain and a nondivergence operator -/
structure Sys (lam L α : ℝ) (U : Set (Rd d)) (a : Fin d → Fin d → Rd d → ℝ) (B : Fin d → Rd d → ℝ)
    (C : Rd d → ℝ) : Prop where
  bd : Bornology.IsBounded U
  op : IsOpen U
  hl : 0 < lam
  hL : 0 < L
  h0 : 0 < α
  h1 : α < 1
  co : ∀ x0 ρ, ρ ≤ 1 → Metric.ball x0 ρ ⊆ U → Coef lam L α (Metric.ball x0 ρ) a B C
  ell : ∀ x ∈ U, Ell d lam L (fun i j => a i j x)
  bB : ∀ i, ∀ x ∈ U, |B i x| ≤ L
  bC : ∀ x ∈ U, |C x| ≤ L
  sC : ∀ x ∈ U, C x ≤ 0

lemma sys_of {α : ℝ} {U : Set (Rd d)} (hU : IsBoundedDomain U) {a : Fin d → Fin d → Rd d → ℝ} {b c : Fin d → Rd d → ℝ}
    {e f g : Rd d → ℝ} {lam0 Lam v : ℝ} (h : EllipticAssumption α U a b c e f g lam0 Lam v)
    (hct : ∀ x ∈ U, ctilde b e x ≤ 0) :
    (∃ L, Sys lam0 L α U a (btilde a b c) (ctilde b e)) ∧
    ∀ u : Rd d → ℝ, ∀ x ∈ U, ContDiffAt ℝ 2 u x → ellipticOp a b c e u x = Nop a (btilde a b c) (ctilde b e) u x := by
  obtain ⟨L, hL, hco, hell, hB, hC⟩ := coef_of hU.2.1 h
  obtain ⟨h0, h1, hl, -, hsym, -, -, ha, hb, -⟩ := h
  refine ⟨⟨L, hU.1, hU.2.1, hl, hL, h0, h1, hco, hell, hB, hC, hct⟩, fun u x hx hu => ?_⟩
  exact op_eq hU.2.1 hsym (fun i j x hx => (ha i j).1.contDiffAt (hU.2.1.mem_nhds hx))
    (fun i x hx => (hb i).1.contDiffAt (hU.2.1.mem_nhds hx)) hx hu

/-- solution in the nondivergence form -/
structure Sol (U : Set (Rd d)) (a : Fin d → Fin d → Rd d → ℝ) (B : Fin d → Rd d → ℝ)
    (C : Rd d → ℝ) (f g u : Rd d → ℝ) : Prop where
  c2 : ∀ x ∈ U, ContDiffAt ℝ 2 u x
  cc : ContinuousOn u (closure U)
  eq : ∀ x ∈ U, Nop a B C u x = f x
  bv : ∀ x ∈ frontier U, u x = g x

lemma sol_iff {U : Set (Rd d)} (hU : IsOpen U) {a : Fin d → Fin d → Rd d → ℝ} {b c : Fin d → Rd d → ℝ}
    {e f g u : Rd d → ℝ}
    (hop : ∀ u : Rd d → ℝ, ∀ x ∈ U, ContDiffAt ℝ 2 u x → ellipticOp a b c e u x = Nop a (btilde a b c) (ctilde b e) u x) :
    IsClassicalSol U a b c e f g u ↔ Sol U a (btilde a b c) (ctilde b e) f g u := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hc : ∀ x ∈ U, ContDiffAt ℝ 2 u x := fun x hx => h1.contDiffAt (hU.mem_nhds hx)
    exact ⟨hc, h2, fun x hx => by rw [← hop u x hx (hc x hx)]; exact h3 x hx, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨fun x hx => (h1 x hx).contDiffWithinAt, h2, fun x hx => by rw [hop u x hx (h1 x hx)]; exact h3 x hx, h4⟩

lemma Sys.stab {lam L α : ℝ} {U : Set (Rd d)} {a : Fin d → Fin d → Rd d → ℝ} {B : Fin d → Rd d → ℝ}
    {C : Rd d → ℝ} (S : Sys lam L α U a B C) (hd : 1 ≤ d) : ∃ K : ℝ, 1 ≤ K ∧ ∀ V ⊆ U, IsOpen V →
      ∀ (z : Rd d → ℝ) (F G : ℝ), 0 ≤ F → 0 ≤ G → ContinuousOn z (closure V) → (∀ x ∈ V, ContDiffAt ℝ 2 z x) →
      (∀ x ∈ V, |Nop a B C z x| ≤ F) → (∀ x ∈ frontier V, |z x| ≤ G) → ∀ x ∈ closure V, |z x| ≤ K * (F + G) := by
  obtain ⟨K, h1, h⟩ := Eo6.stab S.op S.bd (⟨0, hd⟩ : Fin d) S.hl L S.hL.le
  exact ⟨K, h1, fun V hV hVo => h L a B C V hV hVo (fun x hx => S.ell x (hV hx)) (fun x hx => S.sC x (hV hx))
    (fun x hx => S.bB _ x (hV hx))⟩

lemma Sol.unique {lam L α : ℝ} {U : Set (Rd d)} {a : Fin d → Fin d → Rd d → ℝ} {B : Fin d → Rd d → ℝ}
    {C : Rd d → ℝ} (S : Sys lam L α U a B C) (hd : 1 ≤ d) {f g u w : Rd d → ℝ} (hu : Sol U a B C f g u)
    (hw : Sol U a B C f g w) : Set.EqOn w u (closure U) := by
  obtain ⟨K, -, h⟩ := S.stab hd
  intro x hx
  have := h U subset_rfl S.op (fun y => w y - u y) 0 0 le_rfl le_rfl (hw.cc.sub hu.cc)
    (fun y hy => (hw.c2 y hy).sub (hu.c2 y hy))
    (fun y hy => by rw [Nop_sub (hw.c2 y hy) (hu.c2 y hy), hw.eq y hy, hu.eq y hy]; simp)
    (fun y hy => by simp only [hw.bv y hy, hu.bv y hy]; simp) x hx
  rw [add_zero, mul_zero] at this
  exact sub_eq_zero.mp (abs_nonpos_iff.mp this)

/-- approximate solutions converge to a solution -/
lemma conv_to_sol {lam L α : ℝ} {U : Set (Rd d)} {a : Fin d → Fin d → Rd d → ℝ} {B : Fin d → Rd d → ℝ}
    {C : Rd d → ℝ} (S : Sys lam L α U a B C) (hd : 1 ≤ d) {f g u : Rd d → ℝ} (hu : Sol U a B C f g u)
    {us : ℕ → Rd d → ℝ} (hc2 : ∀ᶠ n in atTop, ∀ x ∈ U, ContDiffAt ℝ 2 (us n) x)
    (hcc : ∀ᶠ n in atTop, ContinuousOn (us n) (closure U))
    (hf : ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ x ∈ U, |Nop a B C (us n) x - f x| ≤ e)
    (hg : ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ x ∈ frontier U, |us n x - g x| ≤ e) :
    TendstoUniformlyOn us u atTop (closure U) := by
  obtain ⟨K, hK, h⟩ := S.stab hd
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hK0 : 0 < K := by linarith
  have he : 0 < ε / (4 * K) := by positivity
  filter_upwards [hc2, hcc, hf _ he, hg _ he] with n h1 h2 h3 h4 x hx
  have := h U subset_rfl S.op (fun y => us n y - u y) _ _ he.le he.le (h2.sub hu.cc)
    (fun y hy => (h1 y hy).sub (hu.c2 y hy))
    (fun y hy => by rw [Nop_sub (h1 y hy) (hu.c2 y hy), hu.eq y hy]; exact h3 y hy)
    (fun y hy => by simp only [hu.bv y hy]; exact h4 y hy) x hx
  rw [dist_comm, Real.dist_eq]
  have e : K * (ε / (4 * K) + ε / (4 * K)) = ε / 2 := by field_simp; ring
  rw [e] at this
  exact lt_of_le_of_lt this (by linarith)

/-- existence from approximate solutions -/
lemma exists_of_approx {lam L α : ℝ} {U : Set (Rd d)} {a : Fin d → Fin d → Rd d → ℝ} {B : Fin d → Rd d → ℝ}
    {C : Rd d → ℝ} (S : Sys lam L α U a B C) (hd : 1 ≤ d) {f g : Rd d → ℝ}
    {us : ℕ → Rd d → ℝ} (hc2 : ∀ n, ∀ x ∈ U, ContDiffAt ℝ 2 (us n) x)
    (hcc : ∀ n, ContinuousOn (us n) (closure U)) (hLH : ∀ n, LH α U (us n))
    (hf : ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ x ∈ U, |Nop a B C (us n) x - f x| ≤ e)
    (hg : ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ x ∈ frontier U, |us n x - g x| ≤ e)
    {H : ℝ} (hH0 : 0 ≤ H) (hH : ∀ n, ∀ x ∈ U, ∀ y ∈ U, |Nop a B C (us n) x - Nop a B C (us n) y| ≤ H * ‖x - y‖ ^ α) :
    ∃ u, Sol U a B C f g u ∧ LH α U u := by
  obtain ⟨K, hK, h⟩ := S.stab hd
  have hK0 : 0 < K := by linarith
  have cau : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ x ∈ closure U, |us m x - us n x| < ε := by
    intro ε hε
    have he : 0 < ε / (8 * K) := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hf _ he).and (hg _ he))
    refine ⟨N, fun m hm n hn x hx => ?_⟩
    have := h U subset_rfl S.op (fun y => us m y - us n y) (2 * (ε / (8 * K))) (2 * (ε / (8 * K))) (by positivity) (by positivity)
      ((hcc m).sub (hcc n)) (fun y hy => (hc2 m y hy).sub (hc2 n y hy))
      (fun y hy => by
        rw [Nop_sub (hc2 m y hy) (hc2 n y hy)]
        have a1 := abs_le.mp ((hN m hm).1 y hy)
        have a2 := abs_le.mp ((hN n hn).1 y hy)
        rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2])
      (fun y hy => by
        have a1 := abs_le.mp ((hN m hm).2 y hy)
        have a2 := abs_le.mp ((hN n hn).2 y hy)
        rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]) x hx
    have e : K * (2 * (ε / (8 * K)) + 2 * (ε / (8 * K))) = ε / 2 := by field_simp; ring
    rw [e] at this
    exact lt_of_le_of_lt this (by linarith)
  have ex : ∀ x, ∃ l : ℝ, x ∈ closure U → Tendsto (fun n => us n x) atTop (𝓝 l) := by
    intro x
    by_cases hx : x ∈ closure U
    · have : CauchySeq fun n => us n x := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := cau ε hε
        exact ⟨N, fun m hm n hn => by rw [Real.dist_eq]; exact hN m hm n hn x hx⟩
      obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete this
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose u hu using ex
  have hun : TendstoUniformlyOn us u atTop (closure U) := by
    refine UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto ?_ hu
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := cau ε hε
    exact ⟨N, fun m hm n hn z hz => by rw [Real.dist_eq]; exact hN m hm n hn z hz⟩
  have huc : ContinuousOn u (closure U) := hun.continuousOn (Frequently.of_forall hcc)
  obtain ⟨M, hM⟩ := S.bd.isCompact_closure.exists_bound_of_continuousOn huc
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hun 1 one_pos)
  have hshift : Tendsto (fun n : ℕ => n + N) atTop atTop := tendsto_add_atTop_nat N
  obtain ⟨c1, c2, c3⟩ := limit_sol S.op S.hl S.hL S.h0 S.h1 S.co (us := fun n => us (n + N)) (u := u) (f := f)
    (F := H) (M := M + 1) hH0 (fun n => hc2 (n + N)) (fun n z hz => by
      have a1 := hN (n + N) (by omega) z (subset_closure hz)
      have a2 := hM z (subset_closure hz)
      rw [Real.dist_eq] at a1
      rw [Real.norm_eq_abs] at a2
      have : us (n + N) z = u z - (u z - us (n + N) z) := by ring
      rw [this]; exact (abs_sub _ _).trans (by linarith))
    (fun n => hH (n + N)) (fun n => hLH (n + N))
    (by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      exact (hshift.eventually (Metric.tendstoUniformlyOn_iff.mp hun ε hε)).mono fun n hn x hx => hn x (subset_closure hx))
    (fun z hz => by
      refine Tendsto.comp (g := fun n => Nop a B C (us n) z) ?_ hshift
      rw [Metric.tendsto_atTop']
      intro ε hε
      obtain ⟨N', hN'⟩ := eventually_atTop.mp (hf (ε / 2) (by positivity))
      exact ⟨N', fun n hn => by rw [Real.dist_eq]; exact lt_of_le_of_lt (hN' n hn.le z hz) (by linarith)⟩)
  refine ⟨u, ⟨c1, huc, c2, fun x hx => ?_⟩, c3⟩
  refine tendsto_nhds_unique (hu x (frontier_subset_closure hx)) ?_
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨N', hN'⟩ := eventually_atTop.mp (hg (ε / 2) (by positivity))
  exact ⟨N', fun n hn => by rw [Real.dist_eq]; exact lt_of_le_of_lt (hN' n hn.le x hx) (by linarith)⟩

end E11

section M1
variable {d : ℕ}

structure GB (α : ℝ) (u : Rd d → ℝ) (K : ℝ) : Prop where
  c2 : ∀ z, ContDiffAt ℝ 2 u z
  b0 : ∀ z, |u z| ≤ K
  b1 : ∀ z, ‖fderiv ℝ u z‖ ≤ K
  b2 : ∀ z, ‖D2 u z‖ ≤ K
  h2 : ∀ z z', ‖D2 u z - D2 u z'‖ ≤ K * ‖z - z'‖ ^ α

structure YB (α : ℝ) (f : Rd d → ℝ) (K : ℝ) : Prop where
  b0 : ∀ z, |f z| ≤ K
  h : ∀ z z', |f z - f z'| ≤ K * ‖z - z'‖ ^ α

lemma YB.nn {α : ℝ} {f : Rd d → ℝ} {K : ℝ} (h : YB α f K) : 0 ≤ K := (abs_nonneg _).trans (h.b0 0)
lemma GB.nn {α : ℝ} {f : Rd d → ℝ} {K : ℝ} (h : GB α f K) : 0 ≤ K := (abs_nonneg _).trans (h.b0 0)

lemma YB.mono {α : ℝ} {f : Rd d → ℝ} {K K' : ℝ} (h : YB α f K) (hK : K ≤ K') : YB α f K' :=
  ⟨fun z => (h.b0 z).trans hK, fun z z' => (h.h z z').trans (by gcongr)⟩

lemma GB.mono {α : ℝ} {f : Rd d → ℝ} {K K' : ℝ} (h : GB α f K) (hK : K ≤ K') : GB α f K' :=
  ⟨h.c2, fun z => (h.b0 z).trans hK, fun z => (h.b1 z).trans hK, fun z => (h.b2 z).trans hK,
    fun z z' => (h.h2 z z').trans (by gcongr)⟩

lemma YB.add {α : ℝ} {f g : Rd d → ℝ} {K K' : ℝ} (h : YB α f K) (h' : YB α g K') :
    YB α (fun z => f z + g z) (K + K') where
  b0 z := (abs_add_le _ _).trans (add_le_add (h.b0 z) (h'.b0 z))
  h z z' := by
    have e : f z + g z - (f z' + g z') = (f z - f z') + (g z - g z') := by ring
    rw [e, add_mul]; exact (abs_add_le _ _).trans (add_le_add (h.h z z') (h'.h z z'))

lemma YB.smul {α : ℝ} {f : Rd d → ℝ} {K : ℝ} (h : YB α f K) (c : ℝ) :
    YB α (fun z => c * f z) (|c| * K) where
  b0 z := by rw [abs_mul]; gcongr; exact h.b0 z
  h z z' := by
    rw [← mul_sub, abs_mul, mul_assoc]; gcongr; exact h.h z z'

lemma YB.mul {α : ℝ} {f g : Rd d → ℝ} {K K' : ℝ} (h : YB α f K) (h' : YB α g K') :
    YB α (fun z => f z * g z) (2 * K * K') where
  b0 z := by
    have := h.nn; have := h'.nn
    rw [abs_mul]
    calc |f z| * |g z| ≤ K * K' := mul_le_mul (h.b0 z) (h'.b0 z) (abs_nonneg _) h.nn
      _ ≤ _ := by nlinarith [mul_nonneg h.nn h'.nn]
  h z z' := by
    have := h.nn; have := h'.nn
    have e : f z * g z - f z' * g z' = (f z - f z') * g z + f z' * (g z - g z') := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc _ ≤ (K * ‖z - z'‖ ^ α) * K' + K * (K' * ‖z - z'‖ ^ α) := by
          gcongr
          · exact h.h z z'
          · exact h'.b0 z
          · exact h.b0 z'
          · exact h'.h z z'
      _ = _ := by ring

lemma YB.sum {α : ℝ} {ι : Type*} (s : Finset ι) {f : ι → Rd d → ℝ} {K : ι → ℝ} (h : ∀ i, YB α (f i) (K i)) :
    YB α (fun z => ∑ i ∈ s, f i z) (∑ i ∈ s, K i) where
  b0 z := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (h i).b0 z)
  h z z' := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (h i).h z z')

lemma GB.sub {α : ℝ} {u w : Rd d → ℝ} {K K' : ℝ} (h : GB α u K) (h' : GB α w K') :
    GB α (fun z => u z - w z) (K + K') where
  c2 z := (h.c2 z).sub (h'.c2 z)
  b0 z := (abs_sub _ _).trans (add_le_add (h.b0 z) (h'.b0 z))
  b1 z := by rw [fd_sub (h.c2 z) (h'.c2 z)]; exact (norm_sub_le _ _).trans (add_le_add (h.b1 z) (h'.b1 z))
  b2 z := by rw [D2_sub (h.c2 z) (h'.c2 z)]; exact (nD _ _).trans (add_le_add (h.b2 z) (h'.b2 z))
  h2 z z' := by
    rw [D2_sub (h.c2 z) (h'.c2 z), D2_sub (h.c2 z') (h'.c2 z')]
    have e : D2 u z - D2 w z - (D2 u z' - D2 w z') = (D2 u z - D2 u z') - (D2 w z - D2 w z') := by abel
    rw [e, add_mul]; exact (nD _ _).trans (add_le_add (h.h2 z z') (h'.h2 z z'))

lemma GB.zero (α : ℝ) : GB α (fun _ : Rd d => (0:ℝ)) 0 where
  c2 z := contDiffAt_const
  b0 z := by simp
  b1 z := by simp
  b2 z := by rw [D2_const]; exact nD00.le
  h2 z z' := by rw [D2_const, D2_const, nDs]; simp

lemma hold_from_lip {K α : ℝ} (hK : 0 ≤ K) (h0 : 0 < α) (h1 : α < 1) {D t : ℝ} (ht : 0 ≤ t)
    (hb : D ≤ 2 * K) (hl : D ≤ K * t) : D ≤ 2 * K * t ^ α := by
  rcases le_total t 1 with h | h
  · have := rpow_self_le ht h h0 h1
    have h2 : 0 ≤ t ^ α := by positivity
    calc D ≤ K * t := hl
      _ ≤ K * t ^ α := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hK h2]
  · have := Real.one_le_rpow h h0.le
    calc D ≤ 2 * K * 1 := by linarith
      _ ≤ _ := by gcongr

/-- a C^{2,α} function: its value, gradient entries and second derivative entries are in C^α -/
lemma GB.yb0 {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {u : Rd d → ℝ} {K : ℝ} (h : GB α u K) : YB α u (2 * K) where
  b0 z := (h.b0 z).trans (by linarith [h.nn])
  h z z' := by
    refine hold_from_lip h.nn h0 h1 (norm_nonneg _) ((abs_sub _ _).trans (by linarith [h.b0 z, h.b0 z'])) ?_
    exact convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le (s := Set.univ)
      (fun y _ => (c2_fd (h.c2 y)).hasFDerivWithinAt) (fun y _ => h.b1 y) trivial trivial

lemma GB.yb1 {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {u : Rd d → ℝ} {K : ℝ} (h : GB α u K) (i : Fin d) :
    YB α (fun z => fderiv ℝ u z (ee i)) (2 * K) where
  b0 z := by
    have := (fderiv ℝ u z).le_opNorm (ee i); rw [ee_norm, mul_one] at this
    exact this.trans ((h.b1 z).trans (by linarith [h.nn]))
  h z z' := by
    have a1 := (fderiv ℝ u z - fderiv ℝ u z').le_opNorm (ee i)
    rw [ee_norm, mul_one] at a1
    refine a1.trans (hold_from_lip h.nn h0 h1 (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith [h.b1 z, h.b1 z'])) ?_)
    exact convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le (s := Set.univ)
      (fun y _ => (c2_fd2 (h.c2 y)).hasFDerivWithinAt) (fun y _ => h.b2 y) trivial trivial

lemma GB.yb2 {α : ℝ} {u : Rd d → ℝ} {K : ℝ} (h : GB α u K) (i j : Fin d) :
    YB α (fun z => D2 u z (ee i) (ee j)) (2 * K) where
  b0 z := by
    have := (D2 u z).le_opNorm₂ (ee i) (ee j); rw [ee_norm, ee_norm, mul_one, mul_one] at this
    exact this.trans ((h.b2 z).trans (by linarith [h.nn]))
  h z z' := by
    have a1 := (D2 u z - D2 u z').le_opNorm₂ (ee i) (ee j)
    rw [ee_norm, ee_norm, mul_one, mul_one] at a1
    refine a1.trans ((h.h2 z z').trans ?_)
    gcongr; linarith [h.nn]

/-- the operator maps C^{2,α} to C^α, coefficientwise bounds -/
lemma Nop_yb {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {a : Fin d → Fin d → Rd d → ℝ} {B : Fin d → Rd d → ℝ} {C : Rd d → ℝ}
    {L : ℝ} (ha : ∀ i j, YB α (a i j) L) (hB : ∀ i, YB α (B i) L) (hC : YB α C L) {u : Rd d → ℝ} {K : ℝ}
    (h : GB α u K) : YB α (Nop a B C u) (4 * L * (d ^ 2 + d + 1) * K) := by
  have t1 := YB.sum Finset.univ fun i => YB.sum Finset.univ fun j => (ha i j).mul (h.yb2 i j)
  have t2 := YB.sum Finset.univ fun i => (hB i).mul (h.yb1 h0 h1 i)
  have t3 := hC.mul (h.yb0 h0 h1)
  have := (t1.add t2).add t3
  refine YB.mono this (le_of_eq ?_)
  simp; ring

lemma sq_fd (γ : ℝ) (y : Rd d) : HasFDerivAt (fun x : Rd d => γ * ‖x‖ ^ 2) ((2 * γ) • iS y) y := by
  have a := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul γ
  refine a.congr_fderiv ?_
  ext w; simp [iS_apply]; ring

lemma sq_D2 (γ : ℝ) (y : Rd d) : D2 (fun x : Rd d => γ * ‖x‖ ^ 2) y = (2 * γ) • iS :=
  D2_eq (Eventually.of_forall (sq_fd γ)) ((iS (d := d)).hasFDerivAt.const_smul (2 * γ))

lemma tr2_iS (A : Fin d → Fin d → ℝ) : tr2 A iS = ∑ i, A i i := by
  simp only [tr2, iS_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [inner_ee]; simp [ee]
  · intro j _ hj; rw [inner_ee]; simp [ee, hj]
  · simp

/-- maximum principle for bounded functions on the whole space -/
lemma maxinf {lam L δ : ℝ} (hl : 0 < lam) (hL : 0 < L) (hδ : 0 < δ) {a : Fin d → Fin d → Rd d → ℝ} {B : Fin d → Rd d → ℝ}
    {C : Rd d → ℝ} (ha : ∀ x, Ell d lam L (fun i j => a i j x)) (hB : ∀ i x, |B i x| ≤ L) (hC : ∀ x, C x ≤ -δ)
    {z : Rd d → ℝ} {M F : ℝ} (hF : 0 ≤ F) (h2 : ∀ x, ContDiffAt ℝ 2 z x) (hM : ∀ x, z x ≤ M)
    (hN : ∀ x, -F ≤ Nop a B C z x) : ∀ x, z x ≤ F / δ := by
  intro x1
  by_contra hcon
  push Not at hcon
  set s := (z x1 - F / δ) / 2 with hs
  have hs0 : 0 < s := by rw [hs]; linarith
  have hFδ : 0 ≤ F / δ := by positivity
  have hM0 : 0 < M := by linarith [hM x1]
  set κ := δ * s / (8 * (d * L + 1)) with hκ
  have hκ0 : 0 < κ := by positivity
  set γ := min κ (min (κ ^ 2 / M) (s / (‖x1‖ ^ 2 + 1))) with hγ
  have hγ0 : 0 < γ := by positivity
  have g1 : γ ≤ κ := min_le_left _ _
  have g2 : γ * M ≤ κ ^ 2 := by
    rw [← le_div_iff₀ hM0]; exact (min_le_right _ _).trans (min_le_left _ _)
  have g3 : γ * ‖x1‖ ^ 2 ≤ s := by
    have : γ * (‖x1‖ ^ 2 + 1) ≤ s := by
      rw [← le_div_iff₀ (by positivity)]; exact (min_le_right _ _).trans (min_le_right _ _)
    linarith
  set c := F / δ + s / 2 with hc
  let q : Rd d → ℝ := fun x => γ * ‖x‖ ^ 2
  have hq2 : ∀ x, ContDiffAt ℝ 2 q x := fun x => contDiffAt_const.mul (contDiff_norm_sq ℝ).contDiffAt
  let w : Rd d → ℝ := fun x => (z x - q x) - c
  have hw2 : ∀ x, ContDiffAt ℝ 2 w x := fun x => ((h2 x).sub (hq2 x)).sub contDiffAt_const
  set R := ‖x1‖ + 1 + M / γ + 1 with hR
  have hMγ : 0 < M / γ := by positivity
  have hRb : M ≤ γ * R ^ 2 := by
    have h1 : M / γ ≤ R ^ 2 := by
      have : 1 ≤ R := by rw [hR]; linarith [norm_nonneg x1]
      have : M / γ ≤ R := by rw [hR]; linarith [norm_nonneg x1]
      nlinarith
    rw [div_le_iff₀ hγ0] at h1; linarith
  have hx1 : x1 ∈ Metric.ball (0 : Rd d) R := by rw [mem_ball_zero_iff, hR]; linarith
  have hwx1 : 0 < w x1 := by
    simp only [w, q]
    have : z x1 = F / δ + 2 * s := by rw [hs]; ring
    linarith
  obtain ⟨y, -, h1, hd1, hd2⟩ := touch Metric.isOpen_ball Metric.isBounded_ball (z := w)
    (fun x _ => (hw2 x).continuousAt.continuousWithinAt) (fun x _ => hw2 x) (by
      intro x hx
      have hx' : ‖x‖ = R := by
        have := Metric.frontier_ball_subset_sphere hx
        simpa using this
      simp only [w, q, hx']
      linarith [hM x]) (subset_closure hx1) hwx1
  have hwy : 0 < w y := lt_of_lt_of_le hwx1 h1
  have hy1 : c < z y := by
    simp only [w, q] at hwy
    have : 0 ≤ γ * ‖y‖ ^ 2 := by positivity
    linarith
  have hy2 : γ * ‖y‖ ^ 2 ≤ M := by
    simp only [w, q] at hwy; linarith [hM y]
  have hy3 : γ * ‖y‖ ≤ κ := by
    have : (γ * ‖y‖) ^ 2 ≤ κ ^ 2 := by
      calc (γ * ‖y‖) ^ 2 = γ * (γ * ‖y‖ ^ 2) := by ring
        _ ≤ γ * M := by gcongr
        _ ≤ _ := g2
    exact le_of_sq_le_sq this hκ0.le
  have dD : D2 z y = D2 w y + (2 * γ) • iS := D2g <| by
    simp only [w]
    rw [D2_subc c ((h2 y).sub (hq2 y)), D2_sub (h2 y) (hq2 y), sq_D2]
  have d1 : fderiv ℝ z y = (2 * γ) • iS y := by
    have : fderiv ℝ w y = fderiv ℝ z y - (2 * γ) • iS y := by
      simp only [w]
      rw [fd_sub ((h2 y).sub (hq2 y)) contDiffAt_const, fd_const, sub_zero, fd_sub (h2 y) (hq2 y), (sq_fd γ y).fderiv]
    rw [hd1] at this; exact (sub_eq_zero.mp this.symm)
  have t1 : tr2 (fun i j => a i j y) (D2 z y) ≤ 2 * γ * (d * L) := by
    rw [dD, tr2_add, tr2_smul, tr2_iS]
    have e1 := tr2_nonpos_ell hl (ha y) hd2
    have e2 : ∑ i, a i i y ≤ d * L :=
      (Finset.sum_le_sum fun i _ => (le_abs_self _).trans ((ha y).bd i i)).trans (by simp)
    have : 2 * γ * ∑ i, a i i y ≤ 2 * γ * (d * L) := by gcongr
    linarith
  have t2 : ∑ i, B i y * fderiv ℝ z y (ee i) ≤ 2 * κ * (d * L) := by
    refine (le_abs_self _).trans ((sum_bd (fun i => hB i y) _).trans ?_)
    have : ‖fderiv ℝ z y‖ ≤ 2 * κ := by
      rw [d1, norm_smul, iS_eq, innerSL_apply_norm, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    calc d * L * ‖fderiv ℝ z y‖ ≤ d * L * (2 * κ) := by gcongr
      _ = _ := by ring
  have t3 : C y * z y ≤ -F - δ * s / 2 := by
    have hzy : 0 < z y := by linarith
    calc C y * z y ≤ -δ * z y := by gcongr; exact hC y
      _ ≤ -δ * c := by nlinarith
      _ = _ := by rw [hc]; field_simp; ring
  have t4 := hN y
  unfold Nop at t4
  have t5 : 4 * κ * (d * L + 1) = δ * s / 2 := by rw [hκ]; field_simp; norm_num
  have t6 : 2 * γ * (d * L) ≤ 2 * κ * (d * L) := by gcongr
  nlinarith

/-- global a priori estimate -/
lemma apriori (d : ℕ) {lam L δ α : ℝ} (hl : 0 < lam) (hL : 0 < L) (hδ : 0 < δ) (h0 : 0 < α) (h1 : α < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a : Fin d → Fin d → Rd d → ℝ) (B : Fin d → Rd d → ℝ) (C : Rd d → ℝ),
      Coef lam L α Set.univ a B C → (∀ x, C x ≤ -δ) → ∀ (u : Rd d → ℝ) (K0 F : ℝ), GB α u K0 → 0 < F →
      YB α (Nop a B C u) F → GB α u (K * F) := by
  obtain ⟨C1, hC1, hs⟩ := schauder d hl hL h0 h1 one_pos le_rfl
  refine ⟨(1 / δ + 4 * C1 * (1 / δ + 1)), by positivity, ?_⟩
  intro a B C hco hC u K0 F hu hF hY
  have hsup : ∀ x, |u x| ≤ F / δ := by
    intro x
    rw [abs_le]
    constructor
    · have := maxinf hl hL hδ (z := fun y => (-1) * u y) (M := K0) (F := F) (fun x => hco.ell x trivial) (fun i x => hco.bB i x trivial) hC hF.le
        (fun x => contDiffAt_const.mul (hu.c2 x)) (fun x => by linarith [(abs_le.mp (hu.b0 x)).1])
        (fun x => by rw [Nop_cmul _ (hu.c2 x)]; linarith [(abs_le.mp (hY.b0 x)).2]) x
      linarith
    · exact maxinf hl hL hδ (M := K0) (fun x => hco.ell x trivial) (fun i x => hco.bB i x trivial) hC hF.le hu.c2
        (fun x => (abs_le.mp (hu.b0 x)).2) (fun x => (abs_le.mp (hY.b0 x)).1) x
  have loc := fun x0 => hs a B C x0 (hco.mono (Set.subset_univ _)) u (F / δ) F K0 hF (fun z _ => hu.c2 z)
    (fun z _ => hsup z) (fun z _ z' _ => hY.h z z') (fun z _ z' _ => hu.h2 z z')
  set Q := C1 * (F / δ + F) with hQ
  have hQ0 : 0 < Q := by positivity
  have hself : ∀ x0 : Rd d, x0 ∈ Metric.closedBall x0 (1 / 2 : ℝ) := fun x0 => Metric.mem_closedBall_self (by norm_num)
  have hKF : (1 / δ + 4 * C1 * (1 / δ + 1)) * F = F / δ + 4 * Q := by rw [hQ]; ring
  have hFδ : 0 < F / δ := by positivity
  rw [hKF]
  refine ⟨hu.c2, fun z => (hsup z).trans (by linarith), fun z => (((loc z).2 z (hself z)).2).trans (by linarith),
    fun z => (((loc z).2 z (hself z)).1).trans (by linarith), fun z z' => ?_⟩
  rcases le_total ‖z - z'‖ (1/2) with h | h
  · refine ((loc z').1 z (by rw [mem_closedBall_iff_norm]; exact h) z' (hself z')).trans ?_
    gcongr; linarith
  · have e1 : (1/2 : ℝ) ≤ ‖z - z'‖ ^ α := by
      calc (1/2 : ℝ) = (1/2) ^ (1:ℝ) := (Real.rpow_one _).symm
        _ ≤ (1/2) ^ α := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h1.le
        _ ≤ _ := Real.rpow_le_rpow (by norm_num) h h0.le
    calc ‖D2 u z - D2 u z'‖ ≤ 2 * Q := (nD _ _).trans (by linarith [((loc z).2 z (hself z)).1, ((loc z').2 z' (hself z')).1])
      _ ≤ (F / δ + 4 * Q) * (1/2) := by linarith
      _ ≤ _ := by gcongr

set_option maxHeartbeats 1000000 in
/-- limits of solutions on the whole space -/
lemma wlimit {α K : ℝ} (h0 : 0 < α) {a : Fin d → Fin d → Rd d → ℝ} {B : Fin d → Rd d → ℝ} {C : Rd d → ℝ}
    {us : ℕ → Rd d → ℝ} {u f : Rd d → ℝ} (hu : ∀ n, GB α (us n) K) (hun : TendstoUniformly us u atTop)
    (hf : ∀ z, Tendsto (fun n => Nop a B C (us n) z) atTop (𝓝 (f z))) :
    GB α u K ∧ ∀ z, Nop a B C u z = f z := by
  have hK := (hu 0).nn
  have key := fun x0 : Rd d => conv_derivs (x0 := x0) (r := 1) (L := K) h0 one_pos hK (us := us) (u := u)
    (fun n z _ => (hu n).c2 z) (hun.tendstoUniformlyOn) (fun n z _ => (hu n).b2 z) (fun n z _ z' _ => (hu n).h2 z z')
  have hm : ∀ x0 : Rd d, x0 ∈ Metric.ball x0 (1:ℝ) := fun x0 => Metric.mem_ball_self one_pos
  have t0 : ∀ z, Tendsto (fun n => us n z) atTop (𝓝 (u z)) := fun z => hun.tendsto_at z
  have t2 := fun z => ((key z).2 z (hm z)).1
  have t1 := fun z => ((key z).2 z (hm z)).2
  refine ⟨⟨fun z => (key z).1.contDiffAt (Metric.isOpen_ball.mem_nhds (hm z)),
    fun z => le_of_tendsto' (t0 z).abs fun n => (hu n).b0 z, fun z => le_of_tendsto' (t1 z).norm fun n => (hu n).b1 z,
    fun z => le_of_tendsto' (tn2 (t2 z)) fun n => (hu n).b2 z,
    fun z z' => le_of_tendsto' (ts2 (t2 z) (t2 z')) fun n => (hu n).h2 z z'⟩, fun z => ?_⟩
  exact tendsto_nhds_unique (Nop_tendsto (t2 z) (t1 z) (t0 z)) (hf z)

end M1

section M2
variable {d : ℕ}

lemma YB.continuous {α : ℝ} (h0 : 0 < α) {f : Rd d → ℝ} {K : ℝ} (h : YB α f K) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have t1 : Tendsto (fun y : Rd d => K * ‖y - x‖ ^ α) (𝓝 x) (𝓝 0) := by
    have : ContinuousAt (fun y : Rd d => K * ‖y - x‖ ^ α) x := by
      refine continuousAt_const.mul (ContinuousAt.rpow_const (by fun_prop) (Or.inr h0.le))
    have h2 := this.tendsto
    simpa [Real.zero_rpow h0.ne'] using h2
  exact squeeze_zero (fun y => norm_nonneg _) (fun y => h.h y x) t1

/-- mollification of a compactly supported Hölder function -/
lemma mollify {α : ℝ} (h0 : 0 < α) {f : Rd d → ℝ} {K : ℝ} (h : YB α f K) (hs : HasCompactSupport f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Rd d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧ HasCompactSupport g ∧ YB α g K ∧ ∀ x, |g x - f x| ≤ K * ε ^ α := by
  let φ : ContDiffBump (0 : Rd d) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  let ψ : Rd d → ℝ := φ.normed volume
  have hfc := h.continuous h0
  have hψc : Continuous ψ := φ.continuous_normed
  have hψs : HasCompactSupport ψ := φ.hasCompactSupport_normed
  have hψ0 : ∀ x, 0 ≤ ψ x := φ.nonneg_normed
  have hψ1 : ∫ x, ψ x = 1 := φ.integral_normed
  have hψi : Integrable ψ := hψc.integrable_of_hasCompactSupport hψs
  let g : Rd d → ℝ := MeasureTheory.convolution ψ f (ContinuousLinearMap.lsmul ℝ ℝ) volume
  have gval : ∀ x, g x = ∫ t, ψ t * f (x - t) := fun x => by
    simp only [g, MeasureTheory.convolution, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hint : ∀ x, Integrable fun t => ψ t * f (x - t) := fun x => by
    refine (Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_)
    exact hψs.mul_right
  refine ⟨g, hψs.contDiff_convolution_left _ φ.contDiff_normed hfc.locallyIntegrable, ?_, ⟨?_, ?_⟩, ?_⟩
  · exact hψs.convolution _ hs
  · intro x
    rw [gval, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hψi.mul_const K) (Eventually.of_forall fun t => ?_)).trans ?_
    · rw [norm_mul, Real.norm_of_nonneg (hψ0 t)]
      exact mul_le_mul_of_nonneg_left (h.b0 _) (hψ0 t)
    · rw [integral_mul_const, hψ1, one_mul]
  · intro x y
    rw [gval, gval, ← integral_sub (hint x) (hint y), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hψi.mul_const (K * ‖x - y‖ ^ α)) (Eventually.of_forall fun t => ?_)).trans ?_
    · rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hψ0 t)]
      refine mul_le_mul_of_nonneg_left ?_ (hψ0 t)
      have := h.h (x - t) (y - t)
      rwa [sub_sub_sub_cancel_right] at this
    · rw [integral_mul_const, hψ1, one_mul]
  · intro x
    have := φ.dist_normed_convolution_le (μ := volume) (g := f) (x₀ := x) (ε := K * ε ^ α) hfc.aestronglyMeasurable (by
      intro y hy
      rw [Real.dist_eq]
      refine (h.h y x).trans ?_
      have := h.nn
      gcongr
      exact (mem_ball_iff_norm.mp hy).le)
    rw [Real.dist_eq] at this
    exact this

open SchwartzMap FourierTransform Laplacian LineDeriv in
/-- solving `Δu - μ u = f` in the Schwartz space -/
lemma schwartz_solve {μ : ℝ} (hμ : 0 < μ) (f : 𝓢(Rd d, ℂ)) :
    ∃ u : 𝓢(Rd d, ℂ), Δ u - (μ : ℂ) • u = f := by
  let s : ℝ := 2 * Real.pi / Real.sqrt μ
  have hsq : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  let g0 : Rd d → ℝ := fun x => (1 + ‖s • x‖ ^ 2) ^ (-1 : ℝ)
  have hg0 : Function.HasTemperateGrowth g0 := by
    have h1 : Function.HasTemperateGrowth (fun x : Rd d => s • x) :=
      (s • ContinuousLinearMap.id ℝ (Rd d)).hasTemperateGrowth
    exact (Function.hasTemperateGrowth_one_add_norm_sq_rpow (Rd d) (-1)).comp h1
  let g : Rd d → ℝ := fun x => -(1 / μ) * g0 x
  have hg : Function.HasTemperateGrowth g := (Function.HasTemperateGrowth.const (-(1/μ))).fun_mul hg0
  have hn : Function.HasTemperateGrowth (fun x : Rd d => ‖x‖ ^ 2) := Function.hasTemperateGrowth_norm_sq (Rd d)
  let M := fun k : Rd d → ℝ => fourierMultiplierCLM (E := Rd d) ℂ k
  have hid : ∀ x, -(2 * Real.pi) ^ 2 * (‖x‖ ^ 2 * g x) - μ * g x = 1 := by
    intro x
    simp only [g, g0]
    rw [Real.rpow_neg_one]
    have e : ‖s‖ ^ 2 = (2 * Real.pi) ^ 2 / μ := by
      rw [Real.norm_eq_abs, sq_abs]; simp only [s]; rw [div_pow, Real.sq_sqrt hμ.le]
    have e' : ‖s • x‖ ^ 2 = (2 * Real.pi) ^ 2 / μ * ‖x‖ ^ 2 := by rw [norm_smul, mul_pow, e]
    rw [e']
    have : 0 < 1 + (2 * Real.pi) ^ 2 / μ * ‖x‖ ^ 2 := by positivity
    field_simp
    ring
  refine ⟨M g f, ?_⟩
  have hm : (fun x : Rd d => ‖x‖ ^ 2 * g x).HasTemperateGrowth := hn.fun_mul hg
  have h1 : Δ (M g f) = -(2 * Real.pi) ^ 2 • M (fun x => ‖x‖ ^ 2 * g x) f := by
    have := laplacian_eq_fourierMultiplierCLM (M g f)
    rw [this]
    congr 1
    exact fourierMultiplierCLM_fourierMultiplierCLM_apply hn hg f
  have h2 : (μ : ℂ) • M g f = μ • M g f := by
    ext x; simp
  rw [h1, h2]
  have h3 : M (fun x => -(2 * Real.pi) ^ 2 * (‖x‖ ^ 2 * g x) - μ * g x) f =
      -(2 * Real.pi) ^ 2 • M (fun x => ‖x‖ ^ 2 * g x) f - μ • M g f := by
    have e1 : M ((-(2 * Real.pi) ^ 2) • (fun x => ‖x‖ ^ 2 * g x)) = _ := fourierMultiplierCLM_smul hm (-(2 * Real.pi) ^ 2)
    have e2 : M (μ • g) = _ := fourierMultiplierCLM_smul hg μ
    ext x
    have e3 : ∀ k1 k2 : Rd d → ℝ, k1.HasTemperateGrowth → k2.HasTemperateGrowth → M (k1 - k2) f = M k1 f - M k2 f := by
      intro k1 k2 h1 h2
      simp only [M, fourierMultiplierCLM_apply, smulLeftCLM_sub h1 h2, _root_.sub_apply]
      exact map_sub (fourierInvCLM ℂ 𝓢(Rd d, ℂ)) _ _
    have e4 := e3 ((-(2 * Real.pi) ^ 2) • (fun x => ‖x‖ ^ 2 * g x)) (μ • g)
      ((Function.HasTemperateGrowth.const _).smul hm) ((Function.HasTemperateGrowth.const _).smul hg)
    rw [e1, e2] at e4
    have e5 := congrArg (fun F : 𝓢(Rd d, ℂ) => F x) e4
    exact e5
  rw [← h3]
  have h4 : (fun x : Rd d => -(2 * Real.pi) ^ 2 * (‖x‖ ^ 2 * g x) - μ * g x) = fun _ => 1 := funext hid
  rw [h4]
  simp only [M, fourierMultiplierCLM_const]; simp

lemma schwartz_bdd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : SchwartzMap (Rd d) F) :
    ∃ K : ℝ, ∀ x, ‖f x‖ ≤ K := by
  obtain ⟨K, -, h⟩ := f.decay 0 0
  exact ⟨K, fun x => by simpa using h x⟩

/-- the real part of a Schwartz function is globally C^{2,α} -/
lemma schwartz_GB {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (u : SchwartzMap (Rd d) ℂ) :
    (∃ K, GB α (fun x => (u x).re) K) ∧ ∀ x v w, D2 (fun x => (u x).re) x v w =
      (fderiv ℝ (fun y => fderiv ℝ u y w) x v).re := by
  let U1 := SchwartzMap.fderivCLM ℝ (Rd d) ℂ u
  let U2 := SchwartzMap.fderivCLM ℝ (Rd d) _ U1
  let U3 := SchwartzMap.fderivCLM ℝ (Rd d) _ U2
  obtain ⟨K0, hK0⟩ := schwartz_bdd u
  obtain ⟨K1, hK1⟩ := schwartz_bdd U1
  obtain ⟨K2, hK2⟩ := schwartz_bdd U2
  obtain ⟨K3, hK3⟩ := schwartz_bdd U3
  have f0 : ∀ x, HasFDerivAt u (U1 x) x := fun x => u.differentiableAt.hasFDerivAt
  have f1 : ∀ x, HasFDerivAt U1 (U2 x) x := fun x => U1.differentiableAt.hasFDerivAt
  have f2 : ∀ x, HasFDerivAt U2 (U3 x) x := fun x => U2.differentiableAt.hasFDerivAt
  have g0 : ∀ x, HasFDerivAt (fun x => (u x).re) (Complex.reCLM.comp (U1 x)) x := fun x =>
    (Complex.reCLM.hasFDerivAt).comp x (f0 x)
  let J : (Rd d →L[ℝ] ℂ) →L[ℝ] (Rd d →L[ℝ] ℝ) := ContinuousLinearMap.compL ℝ (Rd d) ℂ ℝ Complex.reCLM
  have g1 : ∀ x, HasFDerivAt (fun x => Complex.reCLM.comp (U1 x)) (J.comp (U2 x)) x := fun x =>
    (J.hasFDerivAt).comp x (f1 x)
  have hfd : ∀ x, fderiv ℝ (fun x => (u x).re) x = Complex.reCLM.comp (U1 x) := fun x => (g0 x).fderiv
  have hD : ∀ x, D2 (fun x => (u x).re) x = J.comp (U2 x) := fun x =>
    D2_eq (Eventually.of_forall g0) (g1 x)
  have ap : ∀ x v w, D2 (fun x => (u x).re) x v w = (U2 x v w).re := fun x v w => by rw [hD]; rfl
  constructor
  · set K := max (max K0 K1) (max K2 K3) with hK
    have k0 : K0 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
    have k1 : K1 ≤ K := (le_max_right _ _).trans (le_max_left _ _)
    have k2 : K2 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
    have k3 : K3 ≤ K := (le_max_right _ _).trans (le_max_right _ _)
    have hKn : 0 ≤ K := (norm_nonneg (u 0)).trans ((hK0 0).trans k0)
    have b2 : ∀ x, ‖D2 (fun x => (u x).re) x‖ ≤ K := by
      intro x
      refine ContinuousLinearMap.opNorm_le_bound₂ _ hKn fun v w => ?_
      rw [ap]
      calc ‖(U2 x v w).re‖ ≤ ‖U2 x v w‖ := Complex.abs_re_le_norm _
        _ ≤ ‖U2 x‖ * ‖v‖ * ‖w‖ := (U2 x).le_opNorm₂ v w
        _ ≤ _ := by gcongr; exact (hK2 x).trans k2
    refine ⟨2 * K, ⟨fun z => ?_, fun z => ?_, fun z => ?_, fun z => (b2 z).trans (by linarith), fun z z' => ?_⟩⟩
    · have : ContDiff ℝ 2 (fun x => (u x).re) := Complex.reCLM.contDiff.comp (u.smooth 2)
      exact this.contDiffAt
    · exact (Complex.abs_re_le_norm _).trans ((hK0 z).trans (by linarith))
    · rw [hfd]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      calc ‖(U1 z v).re‖ ≤ ‖U1 z v‖ := Complex.abs_re_le_norm _
        _ ≤ ‖U1 z‖ * ‖v‖ := (U1 z).le_opNorm v
        _ ≤ _ := by gcongr; exact (hK1 z).trans (by linarith)
    · refine hold_from_lip hKn h0 h1 (norm_nonneg _) ((nD _ _).trans (by linarith [b2 z, b2 z'])) ?_
      have l3 : ‖U2 z - U2 z'‖ ≤ K * ‖z - z'‖ :=
        convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le (s := Set.univ)
          (fun y _ => (f2 y).hasFDerivWithinAt) (fun y _ => (hK3 y).trans k3) trivial trivial
      refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun v w => ?_
      have e : (D2 (fun x => (u x).re) z - D2 (fun x => (u x).re) z') v w = ((U2 z - U2 z') v w).re := by
        simp only [_root_.sub_apply, ap, Complex.sub_re]
      rw [e]
      calc ‖((U2 z - U2 z') v w).re‖ ≤ ‖(U2 z - U2 z') v w‖ := Complex.abs_re_le_norm _
        _ ≤ ‖U2 z - U2 z'‖ * ‖v‖ * ‖w‖ := (U2 z - U2 z').le_opNorm₂ v w
        _ ≤ _ := by gcongr
  · intro x v w
    rw [ap]
    have : HasFDerivAt (fun y => fderiv ℝ u y w) ((ContinuousLinearMap.apply ℝ ℂ w).comp (U2 x)) x :=
      ((ContinuousLinearMap.apply ℝ ℂ w).hasFDerivAt).comp x (f1 x)
    rw [this.fderiv]; rfl

noncomputable def dl (i j : Fin d) (_ : Rd d) : ℝ := if i = j then 1 else 0

lemma tr2_dl (x : Rd d) (H : Rd d →L[ℝ] Rd d →L[ℝ] ℝ) : tr2 (fun i j => dl i j x) H = ∑ i, H (ee i) (ee i) := by
  simp [tr2, dl]

open SchwartzMap Laplacian LineDeriv in
lemma base_smooth {α μ : ℝ} (h0 : 0 < α) (h1 : α < 1) (hμ : 0 < μ) {f : Rd d → ℝ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hs : HasCompactSupport f) :
    ∃ (u : Rd d → ℝ) (K : ℝ), GB α u K ∧ ∀ z, Nop dl (fun _ _ => 0) (fun _ => -μ) u z = f z := by
  have hs' : HasCompactSupport (fun x => (f x : ℂ)) := hs.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)
  have hf' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => (f x : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  obtain ⟨u, hu⟩ := schwartz_solve (d := d) hμ (hs'.toSchwartzMap hf')
  obtain ⟨⟨K, hK⟩, hD⟩ := schwartz_GB h0 h1 u
  refine ⟨_, K, hK, fun z => ?_⟩
  have h2 := congrArg (fun F : 𝓢(Rd d, ℂ) => (F z).re) hu
  have h3 : (Δ u : 𝓢(Rd d, ℂ)) z = ∑ i, fderiv ℝ (fun y => fderiv ℝ u y (ee i)) z (ee i) := by
    rw [laplacian_eq_sum (EuclideanSpace.basisFun (Fin d) ℝ)]
    rw [SchwartzMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [EuclideanSpace.basisFun_apply]
    rfl
  unfold Nop
  rw [tr2_dl]
  simp only [hD, zero_mul, Finset.sum_const_zero, add_zero]
  have h4 : ((Δ u - (μ : ℂ) • u : 𝓢(Rd d, ℂ)) z).re = (∑ i, (fderiv ℝ (fun y => fderiv ℝ u y (ee i)) z (ee i)).re) - μ * (u z).re := by
    rw [SchwartzMap.sub_apply, h3, Complex.sub_re, Complex.re_sum]; simp
  have h5 : ((hs'.toSchwartzMap hf' : 𝓢(Rd d, ℂ)) z).re = f z := by simp
  rw [h4, h5] at h2
  linarith

end M2

section M3
variable {d : ℕ}

lemma GB.add {α : ℝ} {u w : Rd d → ℝ} {K K' : ℝ} (h : GB α u K) (h' : GB α w K') :
    GB α (fun z => u z + w z) (K + K') where
  c2 z := (h.c2 z).add (h'.c2 z)
  b0 z := (abs_add_le _ _).trans (add_le_add (h.b0 z) (h'.b0 z))
  b1 z := by rw [fd_add (h.c2 z) (h'.c2 z)]; exact (norm_add_le _ _).trans (add_le_add (h.b1 z) (h'.b1 z))
  b2 z := by
    rw [D2_add (h.c2 z) (h'.c2 z)]
    exact (ContinuousLinearMap.opNorm_add_le (D2 u z) (D2 w z)).trans (add_le_add (h.b2 z) (h'.b2 z))
  h2 z z' := by
    rw [D2_add (h.c2 z) (h'.c2 z), D2_add (h.c2 z') (h'.c2 z')]
    have e : D2 u z + D2 w z - (D2 u z' + D2 w z') = (D2 u z - D2 u z') + (D2 w z - D2 w z') := by abel
    rw [e, add_mul]
    exact (ContinuousLinearMap.opNorm_add_le _ _).trans (add_le_add (h.h2 z z') (h'.h2 z z'))

/-- completeness: solutions with uniformly converging data -/
lemma wcomplete {lam L δ α K : ℝ} (hl : 0 < lam) (hL : 0 < L) (hδ : 0 < δ) (h0 : 0 < α) {a : Fin d → Fin d → Rd d → ℝ} {B : Fin d → Rd d → ℝ}
    {C : Rd d → ℝ} (hco : Coef lam L α Set.univ a B C) (hC : ∀ x, C x ≤ -δ) {us : ℕ → Rd d → ℝ} {f : Rd d → ℝ}
    (hu : ∀ n, GB α (us n) K) (hf : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ z, |Nop a B C (us n) z - f z| ≤ ε) :
    ∃ u, GB α u K ∧ ∀ z, Nop a B C u z = f z := by
  have dif : ∀ m n (F : ℝ), 0 ≤ F → (∀ z, |Nop a B C (us m) z - Nop a B C (us n) z| ≤ F) → ∀ z, us m z - us n z ≤ F / δ := by
    intro m n F hF h
    refine maxinf hl hL hδ (z := fun z => us m z - us n z) (M := K + K) (fun x => hco.ell x trivial)
      (fun i x => hco.bB i x trivial) hC hF (fun x => ((hu m).c2 x).sub ((hu n).c2 x)) (fun x => (le_abs_self _).trans (((hu m).sub (hu n)).b0 x)) ?_
    intro x
    rw [Nop_sub ((hu m).c2 x) ((hu n).c2 x)]; exact (abs_le.mp (h x)).1
  have cau : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ z, |us m z - us n z| < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hf (δ * ε / 4) (by positivity)
    have key : ∀ m ≥ N, ∀ n ≥ N, ∀ z, us m z - us n z ≤ ε / 2 := by
      intro m hm n hn z
      refine (dif m n (δ * ε / 2) (by positivity) (fun z => ?_) z).trans (le_of_eq (by field_simp))
      have a1 := abs_le.mp (hN m hm z)
      have a2 := abs_le.mp (hN n hn z)
      rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    refine ⟨N, fun m hm n hn z => ?_⟩
    rw [abs_lt]; constructor <;> linarith [key m hm n hn z, key n hn m hm z]
  have ex : ∀ x, ∃ l : ℝ, Tendsto (fun n => us n x) atTop (𝓝 l) := by
    intro x
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := cau ε hε
    exact ⟨N, fun m hm n hn => by rw [Real.dist_eq]; exact hN m hm n hn x⟩
  choose u hu' using ex
  have hun : TendstoUniformly us u atTop := by
    rw [← tendstoUniformlyOn_univ]
    refine UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto ?_ (fun x _ => hu' x)
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := cau ε hε
    exact ⟨N, fun m hm n hn z _ => by rw [Real.dist_eq]; exact hN m hm n hn z⟩
  obtain ⟨g1, g2⟩ := wlimit h0 hu hun (a := a) (B := B) (C := C) (f := f) (fun z => by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hf (ε / 2) (by positivity)
    exact ⟨N, fun n hn => by rw [Real.dist_eq]; exact lt_of_le_of_lt (hN n hn z) (by linarith)⟩)
  exact ⟨u, g1, g2⟩

lemma dl_ell : ∀ x : Rd d, Ell d 1 1 (fun i j => dl i j x) := fun x => by
  refine ⟨fun i j => by simp [dl, eq_comm], fun ξ => ?_, fun i j => ?_⟩
  · refine le_of_eq ?_
    rw [one_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [dl]; ring
  · unfold dl; split_ifs <;> simp

lemma Ell.combo {lam L t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {A A' : Fin d → Fin d → ℝ}
    (h : Ell d lam L A) (h' : Ell d lam L A') : Ell d lam L (fun i j => (1 - t) * A i j + t * A' i j) := by
  refine ⟨fun i j => by simp only [h.sym i j, h'.sym i j], fun ξ => ?_, fun i j => ?_⟩
  · have e : ∑ i, ∑ j, ((1 - t) * A i j + t * A' i j) * ξ i * ξ j =
        (1 - t) * ∑ i, ∑ j, A i j * ξ i * ξ j + t * ∑ i, ∑ j, A' i j * ξ i * ξ j := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    have a1 := mul_le_mul_of_nonneg_left (h.ell ξ) (by linarith : 0 ≤ 1 - t)
    have a2 := mul_le_mul_of_nonneg_left (h'.ell ξ) h0
    linarith
  · have a1 := h.bd i j
    have a2 := h'.bd i j
    calc |(1 - t) * A i j + t * A' i j| ≤ |(1 - t) * A i j| + |t * A' i j| := abs_add_le _ _
      _ = (1 - t) * |A i j| + t * |A' i j| := by rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (by linarith : 0 ≤ 1 - t)]
      _ ≤ (1 - t) * L + t * L := by gcongr
      _ = L := by ring

lemma Ell.weaken {lam lam' L L' : ℝ} {A : Fin d → Fin d → ℝ} (h : Ell d lam L A) (hl : lam' ≤ lam) (hL : L ≤ L') :
    Ell d lam' L' A :=
  ⟨h.sym, fun ξ => (mul_le_mul_of_nonneg_right hl (by positivity)).trans (h.ell ξ), fun i j => (h.bd i j).trans hL⟩

lemma combo_bd {t x y L r : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hx : |x| ≤ L * r) (hy : |y| ≤ L * r) :
    |(1 - t) * x + t * y| ≤ L * r := by
  calc |(1 - t) * x + t * y| ≤ |(1 - t) * x| + |t * y| := abs_add_le _ _
    _ = (1 - t) * |x| + t * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (by linarith : 0 ≤ 1 - t)]
    _ ≤ (1 - t) * (L * r) + t * (L * r) := by gcongr
    _ = L * r := by ring

lemma Coef.combo {lam L α t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {W : Set (Rd d)} {a a' : Fin d → Fin d → Rd d → ℝ}
    {B B' : Fin d → Rd d → ℝ} {C C' : Rd d → ℝ} (h : Coef lam L α W a B C) (h' : Coef lam L α W a' B' C') :
    Coef lam L α W (fun i j x => (1 - t) * a i j x + t * a' i j x) (fun i x => (1 - t) * B i x + t * B' i x)
      (fun x => (1 - t) * C x + t * C' x) where
  ell x hx := (h.ell x hx).combo h0 h1 (h'.ell x hx)
  ha i j x hx y hy := by
    have := combo_bd h0 h1 (h.ha i j x hx y hy) (h'.ha i j x hx y hy)
    convert this using 2; ring
  bB i x hx := by
    have := combo_bd (r := 1) h0 h1 (by simpa using h.bB i x hx) (by simpa using h'.bB i x hx)
    simpa using this
  hB i x hx y hy := by
    have := combo_bd h0 h1 (h.hB i x hx y hy) (h'.hB i x hx y hy)
    convert this using 2; ring
  bC x hx := by
    have := combo_bd (r := 1) h0 h1 (by simpa using h.bC x hx) (by simpa using h'.bC x hx)
    simpa using this
  hC x hx y hy := by
    have := combo_bd h0 h1 (h.hC x hx y hy) (h'.hC x hx y hy)
    convert this using 2; ring

lemma Nop_combo {t : ℝ} {a a' : Fin d → Fin d → Rd d → ℝ}
    {B B' : Fin d → Rd d → ℝ} {C C' : Rd d → ℝ} (u : Rd d → ℝ) (x : Rd d) :
    Nop (fun i j x => (1 - t) * a i j x + t * a' i j x) (fun i x => (1 - t) * B i x + t * B' i x)
      (fun x => (1 - t) * C x + t * C' x) u x = (1 - t) * Nop a B C u x + t * Nop a' B' C' u x := by
  unfold Nop tr2
  simp only [mul_add, Finset.mul_sum]
  have e1 : ∑ i, ∑ j, ((1 - t) * a i j x + t * a' i j x) * D2 u x (ee i) (ee j) =
      ∑ i, ∑ j, (1 - t) * (a i j x * D2 u x (ee i) (ee j)) + ∑ i, ∑ j, t * (a' i j x * D2 u x (ee i) (ee j)) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ i, ((1 - t) * B i x + t * B' i x) * fderiv ℝ u x (ee i) =
      ∑ i, (1 - t) * (B i x * fderiv ℝ u x (ee i)) + ∑ i, t * (B' i x * fderiv ℝ u x (ee i)) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2]; ring

lemma base_coef {μ α L : ℝ} (hμ : 0 < μ) (h1L : 1 ≤ L) (hμL : μ ≤ L) :
    Coef 1 L α (Set.univ : Set (Rd d)) dl (fun _ _ => 0) (fun _ => -μ) where
  ell x _ := (dl_ell x).weaken le_rfl h1L
  ha i j x _ y _ := by simp only [dl, sub_self, abs_zero]; positivity
  bB i x _ := by simp; linarith
  hB i x _ y _ := by simp; positivity
  bC x _ := by rw [abs_neg, abs_of_pos hμ]; exact hμL
  hC x _ y _ := by simp; positivity

lemma Coef.weaken {lam lam' L L' α : ℝ} {W : Set (Rd d)} {a : Fin d → Fin d → Rd d → ℝ}
    {B : Fin d → Rd d → ℝ} {C : Rd d → ℝ} (h : Coef lam L α W a B C) (hl : lam' ≤ lam) (hL : L ≤ L') :
    Coef lam' L' α W a B C where
  ell x hx := (h.ell x hx).weaken hl hL
  ha i j x hx y hy := (h.ha i j x hx y hy).trans (by gcongr)
  bB i x hx := (h.bB i x hx).trans hL
  hB i x hx y hy := (h.hB i x hx y hy).trans (by gcongr)
  bC x hx := (h.bC x hx).trans hL
  hC x hx y hy := (h.hC x hx y hy).trans (by gcongr)

def Solv (α : ℝ) (a : Fin d → Fin d → Rd d → ℝ) (B : Fin d → Rd d → ℝ) (C : Rd d → ℝ) : Prop :=
  ∀ (f : Rd d → ℝ) (K : ℝ), YB α f K → HasCompactSupport f → ∃ (u : Rd d → ℝ) (K' : ℝ), GB α u K' ∧ ∀ z, Nop a B C u z = f z

lemma base_solve {α μ : ℝ} (h0 : 0 < α) (h1 : α < 1) (hμ : 0 < μ) :
    Solv α (dl (d := d)) (fun _ _ => 0) (fun _ => -μ) := by
  intro f K hf hs
  have hco : Coef 1 (max 1 μ) α (Set.univ : Set (Rd d)) dl (fun _ _ => 0) (fun _ => -μ) :=
    base_coef hμ (le_max_left _ _) (le_max_right _ _)
  obtain ⟨Ka, hKa, hap⟩ := apriori d (lam := 1) (L := max 1 μ) (δ := μ) one_pos (by positivity) hμ h0 h1
  have hK := hf.nn
  choose g g1 g2 g3 g4 using fun n : ℕ => mollify h0 hf hs (Nat.one_div_pos_of_nat (n := n) (α := ℝ))
  choose u Ku u1 u2 using fun n => base_smooth h0 h1 hμ (g1 n) (g2 n)
  have hu : ∀ n, GB α (u n) (Ka * (K + 1)) := fun n => by
    refine hap _ _ _ hco (fun x => le_rfl) (u n) (Ku n) (K + 1) (u1 n) (by linarith) ?_
    rw [funext (u2 n)]; exact (g3 n).mono (by linarith)
  obtain ⟨w, w1, w2⟩ := wcomplete one_pos (by positivity) hμ h0 hco (fun x => le_rfl) hu (f := f) (by
    intro ε hε
    have t1 : Tendsto (fun n : ℕ => K * (1 / ((n:ℝ) + 1)) ^ α) atTop (𝓝 (K * 0 ^ α)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.rpow_const (Or.inr h0.le)).const_mul _
    rw [Real.zero_rpow h0.ne', mul_zero] at t1
    obtain ⟨N, hN⟩ := eventually_atTop.mp (t1.eventually (gt_mem_nhds hε))
    exact ⟨N, fun n hn z => by rw [u2]; exact (g4 n z).trans (hN n hn).le⟩)
  exact ⟨w, _, w1, w2⟩

lemma supp_of_eq {S : Set (Rd d)} (hS : IsCompact S) {f : Rd d → ℝ} (h : ∀ x, x ∉ S → f x = 0) : HasCompactSupport f :=
  HasCompactSupport.intro hS h

set_option maxHeartbeats 1000000 in
/-- solvability by the method of continuity -/
theorem wsolve {lam L δ α μ : ℝ} (hl : 0 < lam) (hL : 0 < L) (hδ : 0 < δ) (hδμ : δ ≤ μ) (h0 : 0 < α) (h1 : α < 1)
    {a : Fin d → Fin d → Rd d → ℝ} {B : Fin d → Rd d → ℝ} {C : Rd d → ℝ} (hco : Coef lam L α Set.univ a B C)
    (hC : ∀ x, C x ≤ -δ) {S : Set (Rd d)} (hS : IsCompact S) (hSa : ∀ i j, ∀ x, x ∉ S → a i j x = dl i j x)
    (hSB : ∀ i, ∀ x, x ∉ S → B i x = 0) (hSC : ∀ x, x ∉ S → C x = -μ) : Solv α a B C := by
  have hμ : 0 < μ := by linarith
  set L' := max L (max 1 μ) with hL'
  set lam' := min lam 1 with hlam'
  have hL'0 : 0 < L' := lt_of_lt_of_le hL (le_max_left _ _)
  have hlam0 : 0 < lam' := by positivity
  have co1 : Coef lam' L' α Set.univ a B C := hco.weaken (min_le_left _ _) (le_max_left _ _)
  have co0 : Coef lam' L' α (Set.univ : Set (Rd d)) dl (fun _ _ => 0) (fun _ => -μ) :=
    (base_coef hμ ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))).weaken
      (min_le_right _ _) le_rfl
  let at' : ℝ → Fin d → Fin d → Rd d → ℝ := fun t i j x => (1 - t) * dl i j x + t * a i j x
  let Bt : ℝ → Fin d → Rd d → ℝ := fun t i x => (1 - t) * 0 + t * B i x
  let Ct : ℝ → Rd d → ℝ := fun t x => (1 - t) * (-μ) + t * C x
  have cot : ∀ t, 0 ≤ t → t ≤ 1 → Coef lam' L' α Set.univ (at' t) (Bt t) (Ct t) := fun t h0 h1 => co0.combo h0 h1 co1
  have Ctn : ∀ t, 0 ≤ t → t ≤ 1 → ∀ x, Ct t x ≤ -δ := by
    intro t h0 h1 x
    have := hC x
    simp only [Ct]
    nlinarith
  let M : (Rd d → ℝ) → Rd d → ℝ := fun u x => Nop a B C u x - Nop dl (fun _ _ => 0) (fun _ => -μ) u x
  have Nt : ∀ t u x, Nop (at' t) (Bt t) (Ct t) u x = Nop dl (fun _ _ => 0) (fun _ => -μ) u x + t * M u x := by
    intro t u x
    have := Nop_combo (t := t) (a := dl) (a' := a) (B := fun _ _ => 0) (B' := B) (C := fun _ => -μ) (C' := C) u x
    simp only [M]
    rw [show Nop (at' t) (Bt t) (Ct t) u x = _ from this]; ring
  have Ms : ∀ u, ∀ x, x ∉ S → M u x = 0 := by
    intro u x hx
    simp only [M, Nop, hSB _ x hx, hSC x hx, hSa _ _ x hx]; ring
  have yba : ∀ i j, YB α (a i j) L' := fun i j => ⟨fun x => (co1.ell x trivial).bd i j, fun x y => co1.ha i j x trivial y trivial⟩
  have ybB : ∀ i, YB α (B i) L' := fun i => ⟨fun x => co1.bB i x trivial, fun x y => co1.hB i x trivial y trivial⟩
  have ybC : YB α C L' := ⟨fun x => co1.bC x trivial, fun x y => co1.hC x trivial y trivial⟩
  have yba0 : ∀ i j, YB α (dl (d := d) i j) L' := fun i j => ⟨fun x => (co0.ell x trivial).bd i j, fun x y => co0.ha i j x trivial y trivial⟩
  have ybB0 : ∀ _i : Fin d, YB α (fun _ : Rd d => (0:ℝ)) L' := fun i => ⟨fun x => co0.bB i x trivial, fun x y => co0.hB i x trivial y trivial⟩
  have ybC0 : YB α (fun _ : Rd d => -μ) L' := ⟨fun x => co0.bC x trivial, fun x y => co0.hC x trivial y trivial⟩
  set cM := 2 * (4 * L' * ((d:ℝ) ^ 2 + d + 1)) with hcM
  have hcM0 : 0 < cM := by positivity
  have My : ∀ u K, GB α u K → YB α (M u) (cM * K) := by
    intro u K hu
    have := (Nop_yb h0 h1 yba ybB ybC hu).add ((Nop_yb h0 h1 yba0 ybB0 ybC0 hu).smul (-1))
    have e : M u = fun z => Nop a B C u z + -1 * Nop dl (fun _ _ => 0) (fun _ => -μ) u z := by
      funext z; simp only [M]; ring
    rw [e]
    refine this.mono (le_of_eq ?_)
    rw [abs_neg, abs_one, hcM]; ring
  have Msub : ∀ u w K K', GB α u K → GB α w K' → ∀ x, M (fun z => u z - w z) x = M u x - M w x := by
    intro u w K K' hu hw x
    simp only [M]
    rw [Nop_sub (hu.c2 x) (hw.c2 x), Nop_sub (hu.c2 x) (hw.c2 x)]; ring
  obtain ⟨Ka, hKa, hap⟩ := apriori d hlam0 hL'0 hδ h0 h1
  set θ := 1 / (2 * Ka * cM) with hθ
  have hθ0 : 0 < θ := by positivity
  have stp : ∀ s t, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 → |t - s| ≤ θ → Solv α (at' s) (Bt s) (Ct s) →
      Solv α (at' t) (Bt t) (Ct t) := by
    intro s t hs0 hs1 ht0 ht1 hst hsol f K hf hfs
    have Nts : ∀ u x, Nop (at' t) (Bt t) (Ct t) u x = Nop (at' s) (Bt s) (Ct s) u x + (t - s) * M u x := by
      intro u x; rw [Nt, Nt]; ring
    -- one iteration
    have it : ∀ u : {u : Rd d → ℝ // ∃ K, GB α u K}, ∃ w : {u : Rd d → ℝ // ∃ K, GB α u K},
        ∀ z, Nop (at' s) (Bt s) (Ct s) w.1 z = f z - (t - s) * M u.1 z := by
      rintro ⟨u, Ku, hu⟩
      have y1 := hf.add ((My u Ku hu).smul (-(t - s)))
      obtain ⟨w, Kw, w1, w2⟩ := hsol _ _ y1 (by
        refine hfs.add ?_
        exact supp_of_eq hS fun x hx => by rw [Ms u x hx, mul_zero])
      exact ⟨⟨w, Kw, w1⟩, fun z => by rw [w2]; ring⟩
    choose T hT using it
    let us : ℕ → {u : Rd d → ℝ // ∃ K, GB α u K} := fun n => Nat.rec ⟨fun _ => 0, 0, GB.zero α⟩ (fun _ u => T u) n
    have us0 : (us 0).1 = fun _ => 0 := rfl
    have uss : ∀ n, us (n + 1) = T (us n) := fun n => rfl
    obtain ⟨K1, hK1⟩ := (us 1).2
    set D := K1 + 1 with hD
    have hD0 : 0 < D := by have := hK1.nn; linarith
    let v : ℕ → Rd d → ℝ := fun n z => (us (n + 1)).1 z - (us n).1 z
    have hv : ∀ n, GB α (v n) (D * (1 / 2) ^ n) := by
      intro n
      induction n with
      | zero =>
        have : v 0 = (us 1).1 := by funext z; simp only [v, us0]; simp
        rw [this]; exact hK1.mono (by simp; linarith)
      | succ n ih =>
        obtain ⟨k1, h1'⟩ := (us (n + 1)).2
        obtain ⟨k2, h2'⟩ := (us n).2
        obtain ⟨k3, h3'⟩ := (us (n + 1 + 1)).2
        have e : ∀ z, Nop (at' s) (Bt s) (Ct s) (v (n + 1)) z = -(t - s) * M (v n) z := by
          intro z
          simp only [v]
          rw [Nop_sub (h3'.c2 z) (h1'.c2 z), Msub _ _ _ _ h1' h2', uss (n + 1), hT, uss n, hT]; ring
        have y1 := (My _ _ ih).smul (-(t - s))
        have := hap _ _ _ (cot s hs0 hs1) (Ctn s hs0 hs1) (v (n + 1)) _ (D * (1/2) ^ n / (2 * Ka)) (h3'.sub h1') (by positivity) (by
          rw [funext e]
          refine y1.mono ?_
          rw [abs_neg]
          calc |t - s| * (cM * (D * (1/2) ^ n)) ≤ θ * (cM * (D * (1/2) ^ n)) := by gcongr
            _ = _ := by rw [hθ]; field_simp)
        refine this.mono (le_of_eq ?_)
        rw [pow_succ]; field_simp
    have hus : ∀ n, GB α (us n).1 (2 * D * (1 - (1/2) ^ n)) := by
      intro n
      induction n with
      | zero => rw [us0]; simpa using GB.zero α
      | succ n ih =>
        have e : (us (n + 1)).1 = fun z => (us n).1 z + v n z := by funext z; simp only [v]; ring
        rw [e]
        refine (ih.add (hv n)).mono (le_of_eq ?_)
        rw [pow_succ]; ring
    obtain ⟨w, w1, w2⟩ := wcomplete hlam0 hL'0 hδ h0 (cot t ht0 ht1) (Ctn t ht0 ht1) (K := 2 * D) (us := fun n => (us (n + 1)).1) (f := f)
      (fun n => (hus (n + 1)).mono (by
        have : (0:ℝ) < (1/2) ^ (n + 1) := by positivity
        nlinarith)) (by
      intro ε hε
      have t1 : Tendsto (fun n : ℕ => D * (1/2:ℝ) ^ n) atTop (𝓝 (D * 0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
      rw [mul_zero] at t1
      obtain ⟨N, hN⟩ := eventually_atTop.mp (t1.eventually (gt_mem_nhds (by positivity : 0 < ε / (θ * cM))))
      refine ⟨N, fun n hn z => ?_⟩
      obtain ⟨k1, h1'⟩ := (us (n + 1)).2
      obtain ⟨k2, h2'⟩ := (us n).2
      have e : Nop (at' t) (Bt t) (Ct t) (us (n + 1)).1 z - f z = (t - s) * M (v n) z := by
        simp only [v]
        rw [Nts, Msub _ _ _ _ h1' h2', uss n, hT]; ring
      rw [e, abs_mul]
      calc |t - s| * |M (v n) z| ≤ θ * (cM * (D * (1/2) ^ n)) := by
            gcongr; exact (My _ _ (hv n)).b0 z
        _ ≤ θ * (cM * (ε / (θ * cM))) := by gcongr; exact (hN n hn).le
        _ = ε := by field_simp)
    exact ⟨w, _, w1, w2⟩
  have all : ∀ n : ℕ, Solv α (at' (min (n * θ) 1)) (Bt (min (n * θ) 1)) (Ct (min (n * θ) 1)) := by
    intro n
    induction n with
    | zero =>
      have e0 : min (((0:ℕ):ℝ) * θ) 1 = 0 := by simp
      rw [e0]
      intro f K hf hs
      obtain ⟨u, K', h1, h2⟩ := base_solve h0 h1 hμ f K hf hs
      exact ⟨u, K', h1, fun z => by rw [Nt, zero_mul, add_zero]; exact h2 z⟩
    | succ n ih =>
      refine stp _ _ (by positivity) (min_le_right _ _) (by positivity) (min_le_right _ _) ?_ ih
      rw [abs_of_nonneg]
      · push_cast
        rw [add_mul, one_mul, sub_le_iff_le_add]
        refine le_trans (min_le_min_left _ (by linarith : (1:ℝ) ≤ θ + 1)) ?_
        rw [add_comm (n * θ) θ, min_add_add_left]
      · push_cast
        rw [sub_nonneg]; gcongr; linarith
  obtain ⟨n, hn⟩ := exists_nat_ge (1 / θ)
  have e1 : min ((n:ℝ) * θ) 1 = 1 := min_eq_right (by rwa [div_le_iff₀ hθ0] at hn)
  have := all n
  rw [e1] at this
  intro f K hf hs
  obtain ⟨u, K', g1, g2⟩ := this f K hf hs
  refine ⟨u, K', g1, fun z => ?_⟩
  rw [← g2 z, Nt]; simp only [M]; ring

end M3

section M4
variable {d : ℕ}

open scoped Manifold ContDiff in
/-- smooth cutoff between a compact set and an open set -/
lemma cutoff {K O : Set (Rd d)} (hK : IsClosed K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ χ : Rd d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧ tsupport χ ⊆ O ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      ∀ x ∈ K, ∀ᶠ y in 𝓝 x, χ y = 1 := by
  obtain ⟨f, h1, h2, h3⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) 𝓘(ℝ, Rd d) hO.isClosed_compl hK
    (Set.disjoint_left.mpr fun x hx hx' => hx (hKO hx'))
  refine ⟨f, f.contMDiff.contDiff, fun x hx => ?_, h3, fun x hx => ?_⟩
  · by_contra hn
    have := (eventually_nhdsSet_iff_forall.mp h1) x hn
    exact (notMem_tsupport_iff_eventuallyEq.mpr this) hx
  · exact (eventually_nhdsSet_iff_forall.mp h2) x hx

lemma cutoff_seq {U : Set (Rd d)} (hd : 1 ≤ d) (hU : IsOpen U) (hb : Bornology.IsBounded U) :
    ∃ χ : ℕ → Rd d → ℝ, (∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ n)) ∧ (∀ n, tsupport (χ n) ⊆ U) ∧
      (∀ n, HasCompactSupport (χ n)) ∧ (∀ n x, 0 ≤ χ n x ∧ χ n x ≤ 1) ∧
      ∀ V, IsCompact V → V ⊆ U → ∀ᶠ n in atTop, ∀ x ∈ V, ∀ᶠ y in 𝓝 x, χ n y = 1 := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hne : (Uᶜ).Nonempty := by
    rw [Set.nonempty_compl]
    rintro rfl
    exact NormedSpace.unbounded_univ ℝ (Rd d) hb
  have hK : ∀ n : ℕ, IsClosed {x : Rd d | 1 / ((n:ℝ) + 1) ≤ Metric.infDist x Uᶜ} := fun n =>
    isClosed_le continuous_const (Metric.continuous_infDist_pt _)
  have hKU : ∀ n : ℕ, {x : Rd d | 1 / ((n:ℝ) + 1) ≤ Metric.infDist x Uᶜ} ⊆ U := by
    intro n x hx
    by_contra hn
    have h0 : Metric.infDist x Uᶜ = 0 := Metric.infDist_zero_of_mem hn
    rw [Set.mem_ofPred_eq, h0] at hx
    have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
    linarith
  choose χ h1 h2 h3 h4 using fun n => cutoff (hK n) hU (hKU n)
  refine ⟨χ, h1, h2, fun n => ?_, h3, fun V hV hVU => ?_⟩
  · exact (hb.isCompact_closure).of_isClosed_subset (isClosed_tsupport _) ((h2 n).trans subset_closure)
  · rcases V.eq_empty_or_nonempty with rfl | hVn
    · simp
    · obtain ⟨x0, hx0, hmin⟩ := hV.exists_isMinOn hVn (Metric.continuous_infDist_pt Uᶜ).continuousOn
      have hpos : 0 < Metric.infDist x0 Uᶜ :=
        (hU.isClosed_compl.notMem_iff_infDist_pos hne).mp (by simpa using hVU hx0)
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hpos
      filter_upwards [eventually_ge_atTop N] with n hn x hx
      refine h4 n x ?_
      have : Metric.infDist x0 Uᶜ ≤ Metric.infDist x Uᶜ := hmin hx
      have h5 : 1 / ((n:ℝ) + 1) ≤ 1 / ((N:ℝ) + 1) := by gcongr
      simp only [Set.mem_ofPred_eq]; linarith

/-- function bounded and locally Hölder on `U` with uniform constant -/
structure YL (α : ℝ) (U : Set (Rd d)) (f : Rd d → ℝ) (L : ℝ) : Prop where
  b0 : ∀ x ∈ U, |f x| ≤ L
  h : ∀ x0 ρ, ρ ≤ 1 → Metric.ball x0 ρ ⊆ U → ∀ x ∈ Metric.ball x0 ρ, ∀ y ∈ Metric.ball x0 ρ,
    |f x - f y| ≤ L * ‖x - y‖ ^ α

lemma YL.cut {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {U : Set (Rd d)} (hU : IsOpen U) {f : Rd d → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : YL α U f L) {χ : Rd d → ℝ} (c1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (c2 : tsupport χ ⊆ U)
    (c3 : HasCompactSupport χ) (c4 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) : ∃ K, YB α (fun x => χ x * f x) K := by
  obtain ⟨r, hr, hrU⟩ := c3.isCompact.exists_thickening_subset_open hU c2
  obtain ⟨Kx, hKx⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) c3 (c1.of_le (m := 1) (by simp)) (by simp)
  set ρ := min r 1 with hρ
  have hρ0 : 0 < ρ := by positivity
  have habs : ∀ x, |χ x| ≤ 1 := fun x => by rw [abs_of_nonneg (c4 x).1]; exact (c4 x).2
  have hz : ∀ x, x ∉ tsupport χ → χ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hbd : ∀ x, |χ x * f x| ≤ L := by
    intro x
    by_cases hx : x ∈ tsupport χ
    · rw [abs_mul]
      calc |χ x| * |f x| ≤ 1 * L := mul_le_mul (habs x) (hf.b0 x (c2 hx)) (abs_nonneg _) zero_le_one
        _ = L := one_mul L
    · rw [hz x hx]; simpa using hL
  set K := 2 * ((Kx : ℝ) + 1) * L + L + 2 * L / ρ ^ α with hK
  have hhalf : ∀ x y, x ∈ tsupport χ → |χ x * f x - χ y * f y| ≤ K * ‖x - y‖ ^ α := by
    intro x y hx
    have hxy : 0 ≤ ‖x - y‖ ^ α := by positivity
    rcases lt_or_ge ‖x - y‖ ρ with h | h
    · have hb : Metric.ball x ρ ⊆ U := by
        refine subset_trans ?_ hrU
        intro z hz
        rw [Metric.mem_thickening_iff]
        exact ⟨x, hx, lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _)⟩
      have e : χ x * f x - χ y * f y = (χ x - χ y) * f x + χ y * (f x - f y) := by ring
      have t1 : |χ x - χ y| ≤ 2 * ((Kx:ℝ) + 1) * ‖x - y‖ ^ α := by
        refine hold_from_lip (by positivity) h0 h1 (norm_nonneg _) ?_ ?_
        · exact (abs_sub _ _).trans (by linarith [habs x, habs y, Kx.coe_nonneg])
        · have := hKx.dist_le_mul x y
          rw [Real.dist_eq, dist_eq_norm] at this
          exact this.trans (by gcongr; linarith)
      have t2 := hf.h x ρ (min_le_right _ _) hb x (Metric.mem_ball_self hρ0) y (by
        rw [mem_ball_iff_norm, norm_sub_rev]; exact h)
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      calc |χ x - χ y| * |f x| + |χ y| * |f x - f y| ≤ (2 * ((Kx:ℝ) + 1) * ‖x - y‖ ^ α) * L + 1 * (L * ‖x - y‖ ^ α) := by
            gcongr
            · exact hf.b0 x (c2 hx)
            · exact habs y
        _ = (2 * ((Kx : ℝ) + 1) * L + L) * ‖x - y‖ ^ α := by ring
        _ ≤ _ := by gcongr; rw [hK]; have : 0 ≤ 2 * L / ρ ^ α := by positivity
                    linarith
    · have : ρ ^ α ≤ ‖x - y‖ ^ α := Real.rpow_le_rpow hρ0.le h h0.le
      calc |χ x * f x - χ y * f y| ≤ 2 * L := (abs_sub _ _).trans (by linarith [hbd x, hbd y])
        _ = 2 * L / ρ ^ α * ρ ^ α := by field_simp
        _ ≤ 2 * L / ρ ^ α * ‖x - y‖ ^ α := by gcongr
        _ ≤ _ := by gcongr; rw [hK]; have : 0 ≤ 2 * ((Kx : ℝ) + 1) * L + L := by positivity
                    linarith
  refine ⟨K, fun x => (hbd x).trans ?_, fun x y => ?_⟩
  · rw [hK]
    have : 0 ≤ 2 * ((Kx : ℝ) + 1) * L := by positivity
    have : 0 ≤ 2 * L / ρ ^ α := by positivity
    linarith
  · by_cases hx : x ∈ tsupport χ
    · exact hhalf x y hx
    · by_cases hy : y ∈ tsupport χ
      · have := hhalf y x hy
        rwa [abs_sub_comm, norm_sub_rev] at this
      · rw [hz x hx, hz y hy]
        have : 0 ≤ K := by rw [hK]; positivity
        simp; positivity

/-! the penalized operator -/
noncomputable def pa (χ : Rd d → ℝ) (a : Fin d → Fin d → Rd d → ℝ) (i j : Fin d) (x : Rd d) : ℝ :=
  (1 - χ x) * dl i j x + χ x * a i j x
noncomputable def pB (χ : Rd d → ℝ) (B : Fin d → Rd d → ℝ) (i : Fin d) (x : Rd d) : ℝ := χ x * B i x
noncomputable def pC (χ : Rd d → ℝ) (C : Rd d → ℝ) (n ν : ℝ) (x : Rd d) : ℝ := χ x * C x - n * (1 - χ x) - ν

lemma pNop (χ : Rd d → ℝ) (a : Fin d → Fin d → Rd d → ℝ) (B : Fin d → Rd d → ℝ) (C : Rd d → ℝ) (n ν : ℝ)
    (u : Rd d → ℝ) (x : Rd d) : Nop (pa χ a) (pB χ B) (pC χ C n ν) u x =
      (1 - χ x) * tr2 (fun i j => dl i j x) (D2 u x) +
      χ x * (tr2 (fun i j => a i j x) (D2 u x) + ∑ i, B i x * fderiv ℝ u x (ee i)) + pC χ C n ν x * u x := by
  unfold Nop pa pB tr2
  simp only [mul_add, Finset.mul_sum]
  have e1 : ∑ i, ∑ j, ((1 - χ x) * dl i j x + χ x * a i j x) * D2 u x (ee i) (ee j) =
      ∑ i, ∑ j, (1 - χ x) * (dl i j x * D2 u x (ee i) (ee j)) + ∑ i, ∑ j, χ x * (a i j x * D2 u x (ee i) (ee j)) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ i, χ x * B i x * fderiv ℝ u x (ee i) = ∑ i, χ x * (B i x * fderiv ℝ u x (ee i)) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2]; ring

lemma smooth_YB {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {χ : Rd d → ℝ} (c1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (c3 : HasCompactSupport χ) (c4 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) : ∃ K, YB α χ K := by
  obtain ⟨Kx, hKx⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) c3 (c1.of_le (m := 1) (by simp)) (by simp)
  have habs : ∀ x, |χ x| ≤ 1 := fun x => by rw [abs_of_nonneg (c4 x).1]; exact (c4 x).2
  refine ⟨2 * ((Kx:ℝ) + 1), fun x => (habs x).trans (by linarith [Kx.coe_nonneg]), fun x y => ?_⟩
  refine hold_from_lip (by positivity) h0 h1 (norm_nonneg _) ?_ ?_
  · exact (abs_sub _ _).trans (by linarith [habs x, habs y, Kx.coe_nonneg])
  · have := hKx.dist_le_mul x y
    rw [Real.dist_eq, dist_eq_norm] at this
    exact this.trans (by gcongr; linarith)

lemma Sys.yla {lam L α : ℝ} {U : Set (Rd d)} {a : Fin d → Fin d → Rd d → ℝ} {B : Fin d → Rd d → ℝ}
    {C : Rd d → ℝ} (S : Sys lam L α U a B C) (i j : Fin d) : YL α U (a i j) L :=
  ⟨fun x hx => (S.ell x hx).bd i j, fun x0 ρ hρ hb => (S.co x0 ρ hρ hb).ha i j⟩
lemma Sys.ylB {lam L α : ℝ} {U : Set (Rd d)} {a : Fin d → Fin d → Rd d → ℝ} {B : Fin d → Rd d → ℝ}
    {C : Rd d → ℝ} (S : Sys lam L α U a B C) (i : Fin d) : YL α U (B i) L :=
  ⟨S.bB i, fun x0 ρ hρ hb => (S.co x0 ρ hρ hb).hB i⟩
lemma Sys.ylC {lam L α : ℝ} {U : Set (Rd d)} {a : Fin d → Fin d → Rd d → ℝ} {B : Fin d → Rd d → ℝ}
    {C : Rd d → ℝ} (S : Sys lam L α U a B C) : YL α U C L :=
  ⟨S.bC, fun x0 ρ hρ hb => (S.co x0 ρ hρ hb).hC⟩

/-- solvability of the penalized problem -/
lemma pen_solve {lam L α : ℝ} {U : Set (Rd d)} {a : Fin d → Fin d → Rd d → ℝ} {B : Fin d → Rd d → ℝ}
    {C : Rd d → ℝ} (S : Sys lam L α U a B C) {χ : Rd d → ℝ} (c1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (c2 : tsupport χ ⊆ U)
    (c3 : HasCompactSupport χ) (c4 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) {n ν : ℝ} (hn : 0 ≤ n) (hν : 0 < ν) :
    ∃ L', 0 < L' ∧ Coef (min lam 1) L' α Set.univ (pa χ a) (pB χ B) (pC χ C n ν) ∧ (∀ x, pC χ C n ν x ≤ -ν) ∧
      Solv α (pa χ a) (pB χ B) (pC χ C n ν) := by
  have hz : ∀ x, x ∉ tsupport χ → χ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  obtain ⟨Kc, hKc⟩ := smooth_YB S.h0 S.h1 c1 c3 c4
  choose Ka hKa using fun i j => (S.yla i j).cut S.h0 S.h1 S.op S.hL.le c1 c2 c3 c4
  choose KB hKB using fun i => (S.ylB i).cut S.h0 S.h1 S.op S.hL.le c1 c2 c3 c4
  obtain ⟨KC, hKC⟩ := S.ylC.cut S.h0 S.h1 S.op S.hL.le c1 c2 c3 c4
  have sKa : ∀ i j, Ka i j ≤ ∑ i, ∑ j, Ka i j := fun i j =>
    (Finset.single_le_sum (f := fun j => Ka i j) (fun j _ => (hKa i j).nn) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, Ka i j) (fun i _ => Finset.sum_nonneg fun j _ => (hKa i j).nn) (Finset.mem_univ i))
  have sKB : ∀ i, KB i ≤ ∑ i, KB i := fun i => Finset.single_le_sum (fun i _ => (hKB i).nn) (Finset.mem_univ i)
  have sa0 : 0 ≤ ∑ i, ∑ j, Ka i j := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (hKa i j).nn
  have sB0 : 0 ≤ ∑ i, KB i := Finset.sum_nonneg fun i _ => (hKB i).nn
  set L' := max L 1 + (∑ i, ∑ j, Ka i j) + (∑ i, KB i) + KC + (n + 1) * Kc + n + ν with hL'
  have hm1 : 1 ≤ max L 1 := le_max_right _ _
  have hKC0 := hKC.nn
  have hKc0 := hKc.nn
  have hnK : 0 ≤ n * Kc := by positivity
  have hLe : max L 1 ≤ L' := by rw [hL']; nlinarith
  have hL'0 : 0 < L' := by linarith
  have yC : YB α (pC χ C n ν) L' := by
    have := (hKC.add (hKc.smul n))
    refine ⟨fun x => ?_, fun x y => ?_⟩
    · have e : pC χ C n ν x = χ x * C x - (n * (1 - χ x) + ν) := by unfold pC; ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      have h1 := hKC.b0 x
      have h2 : |n * (1 - χ x) + ν| ≤ n + ν := by
        have : 0 ≤ n * (1 - χ x) := mul_nonneg hn (by linarith [(c4 x).2])
        rw [abs_of_nonneg (by linarith)]
        have : n * (1 - χ x) ≤ n * 1 := by gcongr; linarith [(c4 x).1]
        linarith
      rw [hL']; nlinarith
    · have e : pC χ C n ν x - pC χ C n ν y = (χ x * C x + n * χ x) - (χ y * C y + n * χ y) := by unfold pC; ring
      rw [e]
      refine (this.h x y).trans ?_
      rw [abs_of_nonneg hn]
      gcongr
      rw [hL']; nlinarith
  have hE : ∀ x, Ell d (min lam 1) L' (fun i j => pa χ a i j x) := by
    intro x
    have e1 : Ell d (min lam 1) L' (fun i j => dl (d := d) i j x) := (dl_ell x).weaken (min_le_right _ _) (hm1.trans hLe)
    by_cases hx : x ∈ tsupport χ
    · exact e1.combo (c4 x).1 (c4 x).2 ((S.ell x (c2 hx)).weaken (min_le_left _ _) ((le_max_left _ _).trans hLe))
    · have : (fun i j => pa χ a i j x) = fun i j => dl i j x := by
        funext i j; simp [pa, hz x hx]
      rw [this]; exact e1
  have hco : Coef (min lam 1) L' α Set.univ (pa χ a) (pB χ B) (pC χ C n ν) := by
    refine ⟨fun x _ => hE x, fun i j x _ y _ => ?_, fun i x _ => ?_, fun i x _ y _ => ?_, fun x _ => yC.b0 x, fun x _ y _ => yC.h x y⟩
    · have e : pa χ a i j x - pa χ a i j y = (χ x * a i j x - χ y * a i j y) - dl i j x * (χ x - χ y) := by
        unfold pa dl; ring
      rw [e]
      have h1 := (hKa i j).h x y
      have h2 : |dl i j x * (χ x - χ y)| ≤ Kc * ‖x - y‖ ^ α := by
        rw [abs_mul]
        have : |dl i j x| ≤ 1 := (dl_ell x).bd i j
        calc _ ≤ 1 * (Kc * ‖x - y‖ ^ α) := mul_le_mul this (hKc.h x y) (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
      refine (abs_sub _ _).trans ((add_le_add h1 h2).trans ?_)
      rw [← add_mul]; gcongr
      rw [hL']; nlinarith [sKa i j]
    · exact ((hKB i).b0 x).trans (by rw [hL']; nlinarith [sKB i])
    · refine ((hKB i).h x y).trans ?_
      gcongr; rw [hL']; nlinarith [sKB i]
  have hCn : ∀ x, pC χ C n ν x ≤ -ν := by
    intro x
    unfold pC
    have h1 : 0 ≤ n * (1 - χ x) := mul_nonneg hn (by linarith [(c4 x).2])
    have h2 : χ x * C x ≤ 0 := by
      by_cases hx : x ∈ tsupport χ
      · exact mul_nonpos_of_nonneg_of_nonpos (c4 x).1 (S.sC x (c2 hx))
      · rw [hz x hx, zero_mul]
    linarith
  refine ⟨L', hL'0, hco, hCn, ?_⟩
  exact wsolve (μ := n + ν) (by have := S.hl; positivity) hL'0 hν (by linarith) S.h0 S.h1 hco hCn c3.isCompact
    (fun i j x hx => by simp [pa, hz x hx]) (fun i x hx => by simp [pB, hz x hx]) (fun x hx => by simp [pC, hz x hx]; ring)

/-- comparison of the penalized solutions with a barrier -/
lemma pen_comp {lam L α F : ℝ} {U : Set (Rd d)} {a : Fin d → Fin d → Rd d → ℝ} {B : Fin d → Rd d → ℝ}
    {C : Rd d → ℝ} (S : Sys lam L α U a B C) {f : Rd d → ℝ} (hF : ∀ x ∈ U, |f x| ≤ F)
    {χ : ℕ → Rd d → ℝ} (c1 : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ n)) (c2 : ∀ n, tsupport (χ n) ⊆ U)
    (c3 : ∀ n, HasCompactSupport (χ n)) (c4 : ∀ n x, 0 ≤ χ n x ∧ χ n x ≤ 1) {ν : ℕ → ℝ} (hν : ∀ n, 0 < ν n)
    {u : ℕ → Rd d → ℝ} {K : ℕ → ℝ} (hu : ∀ n, GB α (u n) (K n))
    (hN : ∀ (n : ℕ) z, Nop (pa (χ n) a) (pB (χ n) B) (pC (χ n) C n (ν n)) (u n) z = χ n z * f z)
    {w : Rd d → ℝ} (hw : ContDiff ℝ 2 w) (hw0 : ∀ x ∈ closure U, 0 ≤ w x)
    (hw1 : ∀ x ∈ U, tr2 (fun i j => a i j x) (D2 w x) + ∑ i, B i x * fderiv ℝ w x (ee i) ≤ -F)
    (hw2 : ∀ x ∈ U, tr2 (fun i j => dl i j x) (D2 w x) ≤ -F) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ U, |u n x| ≤ ε + w x := by
  obtain ⟨R, hR⟩ := S.bd.closure.subset_ball (0 : Rd d)
  obtain ⟨η, e1, e2, e3, e4⟩ := cutoff (K := closure U) (O := {x | -(ε / 2) < w x} ∩ Metric.ball 0 R) isClosed_closure
    ((isOpen_lt continuous_const hw.continuous).inter Metric.isOpen_ball)
    (fun x hx => ⟨by have := hw0 x hx; simp only [Set.mem_ofPred_eq]; linarith, hR hx⟩)
  have hz : ∀ x, x ∉ tsupport η → η x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  let q : Rd d → ℝ := fun x => η x * w x
  have e1' : ContDiff ℝ 2 η := by exact_mod_cast contDiff_infty.mp e1 2
  have hq : ContDiff ℝ 2 q := e1'.mul hw
  let V : Rd d → ℝ := fun x => ε + q x
  have hV : ContDiff ℝ 2 V := contDiff_const.add hq
  have hVp : ∀ x, ε / 2 ≤ V x := by
    intro x
    simp only [V, q]
    by_cases hx : x ∈ tsupport η
    · have h1 : -(ε / 2) < w x := (e2 hx).1
      have h2 := e3 x
      rcases le_total 0 (w x) with h | h
      · have := mul_nonneg h2.1 h; linarith
      · have : 1 * w x ≤ η x * w x := mul_le_mul_of_nonpos_right h2.2 h
        linarith
    · rw [hz x hx]; linarith
  -- bound of the Laplacian of V
  have hDc : Continuous (D2 V) := by
    have h1 : ContDiff ℝ 1 (fderiv ℝ V) := hV.fderiv_right (by norm_num)
    exact h1.continuous_fderiv (by norm_num)
  have htc : Continuous fun x => tr2 (fun i j => dl i j x) (D2 V x) := by
    simp only [tr2_dl]
    refine continuous_finsetSum _ fun i _ => ?_
    exact (hDc.clm_apply continuous_const).clm_apply continuous_const
  obtain ⟨T, hT⟩ := (isCompact_closedBall (0 : Rd d) R).exists_bound_of_continuousOn htc.continuousOn
  have hTb : ∀ x, tr2 (fun i j => dl i j x) (D2 V x) ≤ |T| := by
    intro x
    by_cases hx : x ∈ Metric.closedBall (0 : Rd d) R
    · exact (le_abs_self _).trans ((hT x hx).trans (le_abs_self _))
    · have hn : x ∉ tsupport η := fun h => hx (Metric.ball_subset_closedBall (e2 h).2)
      have hev : V =ᶠ[𝓝 x] fun _ => ε := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with y hy
        simp only [V, q, hy]; simp
      have : D2 V x = 0 := by
        have h1 : ∀ᶠ y in 𝓝 x, HasFDerivAt V (0 : Rd d →L[ℝ] ℝ) y :=
          hev.eventually_nhds.mono fun y hy => (hasFDerivAt_const ε y).congr_of_eventuallyEq hy
        exact D2_eq h1 (hasFDerivAt_const _ _)
      rw [this]; simp [tr2]
  obtain ⟨N, hN'⟩ := exists_nat_ge (2 * |T| / ε)
  have hlam : 0 < min lam 1 := by have := S.hl; positivity
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨L', hL', hco, hCn, -⟩ := pen_solve S (c1 n) (c2 n) (c3 n) (c4 n) (n := (n:ℝ)) (Nat.cast_nonneg n) (hν n)
  have hnz : ∀ x, x ∉ U → χ n x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (c2 n h)
  -- supersolution property
  have sup : ∀ x, Nop (pa (χ n) a) (pB (χ n) B) (pC (χ n) C n (ν n)) V x ≤ -|χ n x * f x| := by
    intro x
    rw [pNop]
    have hCV : pC (χ n) C n (ν n) x * V x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg ((hCn x).trans (by linarith [hν n])) (by linarith [hVp x])
    by_cases hx : x ∈ U
    · have hev : V =ᶠ[𝓝 x] fun y => ε + w y := by
        filter_upwards [e4 x (subset_closure hx)] with y hy
        simp only [V, q, hy, one_mul]
      have h1 : fderiv ℝ V x = fderiv ℝ w x := by
        rw [hev.fderiv_eq, fd_add contDiffAt_const hw.contDiffAt, fd_const, zero_add]
      have h2 : D2 V x = D2 w x := by
        have : D2 V x = D2 (fun y => ε + w y) x := by
          unfold D2; exact hev.fderiv.fderiv_eq
        rw [this, D2_cadd _ hw.contDiffAt]
      rw [h1, h2]
      have a1 := mul_le_mul_of_nonneg_left (hw1 x hx) (c4 n x).1
      have a2 := mul_le_mul_of_nonneg_left (hw2 x hx) (by linarith [(c4 n x).2] : 0 ≤ 1 - χ n x)
      have a3 : |χ n x * f x| ≤ F := by
        rw [abs_mul, abs_of_nonneg (c4 n x).1]
        have hF0 : 0 ≤ F := (abs_nonneg _).trans (hF x hx)
        calc χ n x * |f x| ≤ 1 * F := mul_le_mul (c4 n x).2 (hF x hx) (abs_nonneg _) zero_le_one
          _ = F := one_mul F
      linarith
    · have h0 := hnz x hx
      have hC' : pC (χ n) C n (ν n) x = -(n + ν n) := by simp [pC, h0]; ring
      rw [hC', h0]
      have h1 := hTb x
      have h2 := hVp x
      have h3 : 2 * |T| / ε ≤ n := hN'.trans (by exact_mod_cast hn)
      rw [div_le_iff₀ hε] at h3
      have h4 : (n + ν n) * V x ≥ n * (ε / 2) := by
        have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
        have := hν n
        nlinarith [mul_nonneg hn0 (by linarith : 0 ≤ V x - ε / 2), mul_nonneg this.le (by linarith : 0 ≤ V x)]
      simp
      linarith
  have cmp : ∀ s : ℝ, |s| = 1 → ∀ x, s * u n x - V x ≤ 0 := by
    intro s hs x
    have := maxinf hlam hL' (hν n) (z := fun x => s * u n x - V x) (M := K n) (F := 0) (fun x => hco.ell x trivial) (fun i x => hco.bB i x trivial)
      hCn le_rfl (fun x => (contDiffAt_const.mul ((hu n).c2 x)).sub hV.contDiffAt) (fun x => by
        have : s * u n x ≤ K n := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul, hs, one_mul]; exact (hu n).b0 x
        linarith [hVp x]) (fun x => by
        rw [Nop_sub (contDiffAt_const.mul ((hu n).c2 x)) hV.contDiffAt, Nop_cmul _ ((hu n).c2 x), hN n x]
        have a1 := sup x
        have a2 : -|χ n x * f x| ≤ s * (χ n x * f x) := by
          have := neg_abs_le (s * (χ n x * f x))
          rwa [abs_mul, hs, one_mul] at this
        linarith) x
    simpa using this
  intro x hx
  have hVx : V x = ε + w x := by simp only [V, q, (e4 x (subset_closure hx)).self_of_nhds, one_mul]
  have p1 := cmp 1 (by simp) x
  have p2 := cmp (-1) (by simp) x
  rw [hVx] at p1 p2
  rw [abs_le]; constructor <;> linarith

end M4

section M5
variable {d : ℕ}

noncomputable def gs (κ : ℝ) (y x : Rd d) : ℝ := Real.exp (-(κ * ‖x - y‖ ^ 2))

lemma gs_cd (κ : ℝ) (y : Rd d) : ContDiff ℝ 2 (gs κ y) := by
  unfold gs
  have h1 : ContDiff ℝ 2 (fun x : Rd d => ‖x - y‖ ^ 2) := (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  exact ((contDiff_const.mul h1).neg).exp

lemma gs_fd (κ : ℝ) (y x : Rd d) : HasFDerivAt (gs κ y) ((-(2 * κ) * gs κ y x) • iS (x - y)) x := by
  have a : HasFDerivAt (fun x : Rd d => ‖x - y‖ ^ 2) ((2:ℝ) • iS (x - y)) x := by
    have h1 := (hasStrictFDerivAt_norm_sq (x - y)).hasFDerivAt
    have h2 : HasFDerivAt (fun x : Rd d => x - y) (ContinuousLinearMap.id ℝ (Rd d)) x := (hasFDerivAt_id x).sub_const y
    refine (HasFDerivAt.comp (g := fun z : Rd d => ‖z‖ ^ 2) x h1 h2).congr_fderiv ?_
    ext w; simp [iS_apply]
  refine ((a.const_mul κ).fun_neg.exp).congr_fderiv ?_
  ext w; simp only [gs, _root_.smul_apply, _root_.neg_apply, smul_eq_mul]; ring

lemma gs_D2 (κ : ℝ) (y x v w : Rd d) : D2 (gs κ y) x v w =
    gs κ y x * ((2 * κ) ^ 2 * (inner ℝ (x - y) v * inner ℝ (x - y) w) - 2 * κ * inner ℝ v w) := by
  have b1 : HasFDerivAt (fun x : Rd d => iS (x - y)) (iS (d := d)) x := by
    have h2 : HasFDerivAt (fun x : Rd d => x - y) (ContinuousLinearMap.id ℝ (Rd d)) x := (hasFDerivAt_id x).sub_const y
    exact (HasFDerivAt.comp (g := fun z : Rd d => iS z) x ((iS (d := d)).hasFDerivAt) h2).congr_fderiv (by ext v w; rfl)
  have h2 : HasFDerivAt (fun x => (-(2 * κ) * gs κ y x) • iS (x - y))
      ((-(2 * κ) * gs κ y x) • iS + ((-(2 * κ)) • ((-(2 * κ) * gs κ y x) • iS (x - y))).smulRight (iS (x - y))) x := by
    exact HasFDerivAt.fun_smul (HasFDerivAt.const_mul (gs_fd κ y x) (-(2 * κ))) b1
  rw [D2_eq (Eventually.of_forall (gs_fd κ y)) h2]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, iS_apply, smul_eq_mul]
  ring

/-- exterior ball barrier -/
lemma barrier {lam L R R1 F : ℝ} (hl : 0 < lam) (hL : 0 < L) (hR : 0 < R) (hR1 : 0 ≤ R1) (hF : 0 ≤ F) (y : Rd d) :
    ∃ w : Rd d → ℝ, ContDiff ℝ 2 w ∧ (∀ x, R ≤ ‖x - y‖ → 0 ≤ w x) ∧ (∀ x, ‖x - y‖ = R → w x = 0) ∧
      ∀ (A : Fin d → Fin d → ℝ) (B : Fin d → ℝ), Ell d lam L A → (∀ i, |B i| ≤ L) → ∀ x, R ≤ ‖x - y‖ → ‖x - y‖ ≤ R1 →
        tr2 A (D2 w x) + ∑ i, B i * fderiv ℝ w x (ee i) ≤ -F := by
  set κ := (d * L * (1 + R1) + 1) / (2 * lam * R ^ 2) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκe : 2 * κ * lam * R ^ 2 = d * L * (1 + R1) + 1 := by rw [hκ]; field_simp
  set P := F / (2 * κ * Real.exp (-(κ * R1 ^ 2))) with hP
  have hP0 : 0 ≤ P := by positivity
  refine ⟨fun x => (-P) * gs κ y x + P * Real.exp (-(κ * R ^ 2)), (contDiff_const.mul (gs_cd κ y)).add contDiff_const, ?_, ?_, ?_⟩
  · intro x hx
    have h1 : gs κ y x ≤ Real.exp (-(κ * R ^ 2)) := Real.exp_le_exp.mpr (by gcongr)
    have := mul_le_mul_of_nonneg_left h1 hP0
    linarith
  · intro x hx; simp only [gs, hx]; ring
  · intro A B hA hB x hx1 hx2
    have gc := (gs_cd κ y).contDiffAt (x := x)
    have e1 : fderiv ℝ (fun x => (-P) * gs κ y x + P * Real.exp (-(κ * R ^ 2))) x = (-P) • fderiv ℝ (gs κ y) x := by
      rw [fd_add (contDiffAt_const.mul gc) contDiffAt_const, fd_cmul (-P) gc, fd_const, add_zero]
    have e2 : D2 (fun x => (-P) * gs κ y x + P * Real.exp (-(κ * R ^ 2))) x = (-P) • D2 (gs κ y) x := by
      rw [D2_addc _ (contDiffAt_const.mul gc), D2_cmul (-P) gc]
    have g0 : 0 < gs κ y x := Real.exp_pos _
    have t1 : tr2 A (D2 (gs κ y) x) = gs κ y x * ((2 * κ) ^ 2 * (∑ i, ∑ j, A i j * (x - y) i * (x - y) j) - 2 * κ * ∑ i, A i i) := by
      have e : D2 (gs κ y) x = (gs κ y x * (2 * κ) ^ 2) • (iS (x - y)).smulRight (iS (x - y)) - (gs κ y x * (2 * κ)) • iS := by
        ext v w; rw [gs_D2]
        simp only [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, iS_apply, smul_eq_mul]; ring
      rw [e, tr2_sub, tr2_smul, tr2_smul, tr2_iS]
      have : tr2 A ((iS (x - y)).smulRight (iS (x - y))) = ∑ i, ∑ j, A i j * (x - y) i * (x - y) j := by
        unfold tr2
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [_root_.smul_apply, ContinuousLinearMap.smulRight_apply, iS_apply, smul_eq_mul, inner_ee]; ring
      rw [this]; ring
    have t2 : ∑ i, B i * fderiv ℝ (gs κ y) x (ee i) = gs κ y x * (-(2 * κ) * ∑ i, B i * (x - y) i) := by
      rw [(gs_fd κ y x).fderiv]
      simp only [_root_.smul_apply, iS_apply, smul_eq_mul, inner_ee, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have b1 : lam * ‖x - y‖ ^ 2 ≤ ∑ i, ∑ j, A i j * (x - y) i * (x - y) j := by
      have := hA.ell (fun i => (x - y) i); rwa [nsq] at this
    have b2 : ∑ i, A i i ≤ d * L :=
      (Finset.sum_le_sum fun i _ => (le_abs_self _).trans (hA.bd i i)).trans (by simp)
    have b3 : ∑ i, B i * (x - y) i ≤ d * L * R1 := by
      calc ∑ i, B i * (x - y) i ≤ ∑ _i : Fin d, L * R1 := Finset.sum_le_sum fun i _ => by
            refine (le_abs_self _).trans ?_
            rw [abs_mul]
            exact mul_le_mul (hB i) ((abs_co _ i).trans hx2) (abs_nonneg _) hL.le
        _ = _ := by simp; ring
    have b4 : R ^ 2 ≤ ‖x - y‖ ^ 2 := by gcongr
    have key : 2 * κ * gs κ y x ≤ tr2 A (D2 (gs κ y) x) + ∑ i, B i * fderiv ℝ (gs κ y) x (ee i) := by
      rw [t1, t2, ← mul_add]
      have c1 : 1 ≤ 2 * κ * (∑ i, ∑ j, A i j * (x - y) i * (x - y) j) - ∑ i, A i i - ∑ i, B i * (x - y) i := by
        have : 2 * κ * lam * R ^ 2 ≤ 2 * κ * (∑ i, ∑ j, A i j * (x - y) i * (x - y) j) := by
          calc 2 * κ * lam * R ^ 2 = 2 * κ * (lam * R ^ 2) := by ring
            _ ≤ 2 * κ * (lam * ‖x - y‖ ^ 2) := by gcongr
            _ ≤ _ := by gcongr
        rw [hκe] at this
        nlinarith
      calc 2 * κ * gs κ y x = gs κ y x * (2 * κ * 1) := by ring
        _ ≤ gs κ y x * (2 * κ * (2 * κ * (∑ i, ∑ j, A i j * (x - y) i * (x - y) j) - ∑ i, A i i - ∑ i, B i * (x - y) i)) := by gcongr
        _ = _ := by ring
    have g1 : Real.exp (-(κ * R1 ^ 2)) ≤ gs κ y x := Real.exp_le_exp.mpr (by gcongr)
    have hPF : P * (2 * κ * Real.exp (-(κ * R1 ^ 2))) = F := by rw [hP]; field_simp
    have fin : F ≤ P * (tr2 A (D2 (gs κ y) x) + ∑ i, B i * fderiv ℝ (gs κ y) x (ee i)) := by
      rw [← hPF]; refine mul_le_mul_of_nonneg_left (le_trans ?_ key) hP0; gcongr
    rw [e1, e2]
    have s2 : ∑ i, B i * ((-P) • fderiv ℝ (gs κ y) x) (ee i) = -(P * ∑ i, B i * fderiv ℝ (gs κ y) x (ee i)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [_root_.smul_apply, smul_eq_mul]; ring
    rw [tr2_smul, s2]; linarith

def ExtS (U : Set (Rd d)) : Prop := ∀ x₀ ∈ frontier U, ∃ y : Rd d, ∃ R > 0, Metric.closedBall y R ∩ closure U = {x₀}

lemma ExtS.use {U : Set (Rd d)} (h : ExtS U) (hU : IsOpen U) {x0 : Rd d} (hx : x0 ∈ frontier U) :
    ∃ (y : Rd d) (R : ℝ), 0 < R ∧ ‖x0 - y‖ = R ∧ ∀ x ∈ closure U, R ≤ ‖x - y‖ := by
  obtain ⟨y, R, hR, he⟩ := h x0 hx
  have hx0 : x0 ∈ Metric.closedBall y R ∩ closure U := by rw [he]; rfl
  have huniq : ∀ x ∈ closure U, ‖x - y‖ ≤ R → x = x0 := fun x hx1 hx2 => by
    have : x ∈ Metric.closedBall y R ∩ closure U := ⟨by rwa [mem_closedBall_iff_norm], hx1⟩
    rw [he] at this; exact this
  refine ⟨y, ‖x0 - y‖, ?_, rfl, fun x hx' => ?_⟩
  · rw [norm_pos_iff, sub_ne_zero]
    rintro rfl
    obtain ⟨z, hz, hzU⟩ := mem_closure_iff_nhds.mp hx0.2 _ (Metric.ball_mem_nhds x0 hR)
    have := huniq z (subset_closure hzU) (by rw [← mem_closedBall_iff_norm]; exact Metric.ball_subset_closedBall hz)
    rw [this] at hzU
    rw [hU.frontier_eq] at hx; exact hx.2 hzU
  · by_contra hn
    push Not at hn
    have := huniq x hx' (hn.le.trans (by rw [← mem_closedBall_iff_norm]; exact hx0.1))
    rw [this] at hn; exact lt_irrefl _ hn

set_option maxHeartbeats 1000000 in
/-- existence for zero boundary data -/
theorem zero_exist {lam L α Kf : ℝ} {U : Set (Rd d)} (hd : 1 ≤ d) {a : Fin d → Fin d → Rd d → ℝ} {B : Fin d → Rd d → ℝ}
    {C : Rd d → ℝ} (S : Sys lam L α U a B C) (hE : ExtS U) {f : Rd d → ℝ} (hKf : 0 ≤ Kf) (hf : YL α U f Kf) :
    ∃ u, Sol U a B C f (fun _ => 0) u ∧ LH α U u := by
  obtain ⟨χ, c1, c2, c3, c4, c5⟩ := cutoff_seq hd S.op S.bd
  let ν : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 1)
  have hν : ∀ n, 0 < ν n := fun n => by simp only [ν]; positivity
  have hν1 : ∀ n, ν n ≤ 1 := fun n => by
    simp only [ν]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hν0 : Tendsto ν atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ex : ∀ n : ℕ, ∃ (u : Rd d → ℝ) (K : ℝ), GB α u K ∧ ∀ z, Nop (pa (χ n) a) (pB (χ n) B) (pC (χ n) C n (ν n)) u z = χ n z * f z := by
    intro n
    obtain ⟨L', -, -, -, hs⟩ := pen_solve S (c1 n) (c2 n) (c3 n) (c4 n) (n := (n:ℝ)) (Nat.cast_nonneg n) (hν n)
    obtain ⟨K, hK⟩ := hf.cut S.h0 S.h1 S.op hKf (c1 n) (c2 n) (c3 n) (c4 n)
    exact hs _ _ hK ((c3 n).mul_right)
  choose u K hu hN using ex
  have hlam : 0 < min lam 1 := by have := S.hl; positivity
  have hLm : 0 < max L 1 := by positivity
  obtain ⟨R0, hR0, hR0b⟩ : ∃ R0 : ℝ, 0 < R0 ∧ ∀ x ∈ closure U, ‖x‖ ≤ R0 := by
    obtain ⟨R, hR⟩ := S.bd.closure.exists_norm_le
    exact ⟨max R 1, by positivity, fun x hx => (hR x hx).trans (le_max_left _ _)⟩
  -- use of the barrier
  have bar : ∀ (y : Rd d) (R : ℝ), 0 < R → (∀ x ∈ closure U, R ≤ ‖x - y‖) → ∃ w : Rd d → ℝ, ContDiff ℝ 2 w ∧
      (∀ x, ‖x - y‖ = R → w x = 0) ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ U, |u n x| ≤ ε + w x := by
    intro y R hR hy
    obtain ⟨w, w1, w2, w3, w4⟩ := barrier hlam hLm hR (by positivity : 0 ≤ R0 + ‖y‖) hKf y
    have hle : ∀ x ∈ closure U, ‖x - y‖ ≤ R0 + ‖y‖ := fun x hx => (norm_sub_le x y).trans (by linarith [hR0b x hx])
    refine ⟨w, w1, w3, fun ε hε => ?_⟩
    refine pen_comp S (F := Kf) hf.b0 c1 c2 c3 c4 hν hu hN w1 (fun x hx => w2 x (hy x hx)) (fun x hx => ?_) (fun x hx => ?_) hε
    · exact w4 _ _ ((S.ell x hx).weaken (min_le_left _ _) (le_max_left _ _)) (fun i => (S.bB i x hx).trans (le_max_left _ _)) x
        (hy x (subset_closure hx)) (hle x (subset_closure hx))
    · have := w4 _ (fun _ => 0) ((dl_ell x).weaken (min_le_right _ _) (le_max_right _ _)) (fun i => by simp) x
        (hy x (subset_closure hx)) (hle x (subset_closure hx))
      simpa using this
  -- uniform bound
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, ∀ x ∈ U, |u n x| ≤ M := by
    let y : Rd d := (R0 + 1) • ee ⟨0, hd⟩
    have hy : ∀ x ∈ closure U, 1 ≤ ‖x - y‖ := by
      intro x hx
      have h1 : ‖y‖ = R0 + 1 := by simp only [y]; rw [norm_smul, ee_norm, mul_one, Real.norm_of_nonneg (by positivity)]
      have h2 := norm_sub_norm_le y x
      rw [norm_sub_rev] at h2
      linarith [hR0b x hx]
    obtain ⟨w, w1, -, w3⟩ := bar y 1 one_pos hy
    obtain ⟨Mw, hMw⟩ := S.bd.isCompact_closure.exists_bound_of_continuousOn w1.continuous.continuousOn
    refine ⟨1 + |Mw|, by positivity, (w3 1 one_pos).mono fun n hn x hx => (hn x hx).trans ?_⟩
    have := (le_abs_self _).trans ((hMw x (subset_closure hx)).trans (le_abs_self _))
    linarith
  -- boundary strip
  have strip : ∀ ε : ℝ, 0 < ε → ∃ O : Set (Rd d), IsOpen O ∧ frontier U ⊆ O ∧ ∀ᶠ n in atTop, ∀ x ∈ O ∩ U, |u n x| ≤ ε := by
    intro ε hε
    have hfc : IsCompact (frontier U) := S.bd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
    refine hfc.induction_on (p := fun T => ∃ O : Set (Rd d), IsOpen O ∧ T ⊆ O ∧ ∀ᶠ n in atTop, ∀ x ∈ O ∩ U, |u n x| ≤ ε)
      ⟨∅, isOpen_empty, subset_rfl, by simp⟩ ?_ ?_ ?_
    · rintro T T' hT ⟨O, h1, h2, h3⟩; exact ⟨O, h1, hT.trans h2, h3⟩
    · rintro T T' ⟨O, h1, h2, h3⟩ ⟨O', h1', h2', h3'⟩
      refine ⟨O ∪ O', h1.union h1', Set.union_subset_union h2 h2', ?_⟩
      filter_upwards [h3, h3'] with n hn hn' x hx
      rcases hx.1 with h | h
      · exact hn x ⟨h, hx.2⟩
      · exact hn' x ⟨h, hx.2⟩
    · intro x0 hx0
      obtain ⟨y, R, hR, hxy, hy⟩ := hE.use S.op hx0
      obtain ⟨w, w1, w2, w3⟩ := bar y R hR hy
      have hop : IsOpen {x | w x < ε / 2} := isOpen_lt w1.continuous continuous_const
      refine ⟨{x | w x < ε / 2}, mem_nhdsWithin_of_mem_nhds (hop.mem_nhds ?_), _, hop, subset_rfl, ?_⟩
      · simp only [Set.mem_ofPred_eq, w2 x0 hxy]; positivity
      · filter_upwards [w3 (ε / 2) (by positivity)] with n hn x hx
        have h1 := hn x hx.2
        have h2 : w x < ε / 2 := hx.1
        linarith
  -- the equation where the cutoff equals one
  have eqn : ∀ n x, χ n x = 1 → tr2 (fun i j => a i j x) (D2 (u n) x) + ∑ i, B i x * fderiv ℝ (u n) x (ee i) + (C x - ν n) * u n x = f x := by
    intro n x hx
    have := hN n x
    rw [pNop] at this
    simp only [pC, hx] at this
    linarith
  have eqn' : ∀ n x, χ n x = 1 → Nop a B C (u n) x = f x + ν n * u n x := by
    intro n x hx
    have := eqn n x hx
    unfold Nop; linarith
  -- Cauchy
  obtain ⟨Ks, hKs, hst⟩ := S.stab hd
  have cau : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ x ∈ U, |u m x - u n x| < ε := by
    intro ε hε
    set η := ε / (8 * Ks) with hη
    have hη0 : 0 < η := by positivity
    have hηε : η ≤ ε / 8 := by
      rw [hη]; exact div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith)
    obtain ⟨O, o1, o2, o3⟩ := strip η hη0
    have hKc : IsCompact (closure U \ O) := S.bd.isCompact_closure.diff o1
    have hKU : closure U \ O ⊆ U := by
      intro x hx
      by_contra hn
      exact hx.2 (o2 (by rw [S.op.frontier_eq]; exact ⟨hx.1, hn⟩))
    obtain ⟨V, v1, v2, v3, v4⟩ := exists_open_between_and_isCompact_closure hKc S.op hKU
    have e1 : ∀ᶠ n in atTop, ν n < η / M := hν0.eventually (gt_mem_nhds (by positivity))
    obtain ⟨N, hN'⟩ := eventually_atTop.mp ((o3.and (c5 _ v4 v3)).and (hM.and e1))
    refine ⟨N, fun m hm n hn x hx => ?_⟩
    obtain ⟨⟨m1, m2⟩, m3, m4⟩ := hN' m hm
    obtain ⟨⟨n1, n2⟩, n3, n4⟩ := hN' n hn
    have hO : ∀ z ∈ O ∩ U, |u m z - u n z| ≤ 2 * η := fun z hz => (abs_sub _ _).trans (by linarith [m1 z hz, n1 z hz])
    by_cases hxO : x ∈ O
    · exact (hO x ⟨hxO, hx⟩).trans_lt (by linarith)
    · have hxV : x ∈ closure V := subset_closure (v2 ⟨subset_closure hx, hxO⟩)
      have hVU : V ⊆ U := subset_closure.trans v3
      have small : ∀ k z, z ∈ U → (∀ x ∈ U, |u k x| ≤ M) → ν k < η / M → |ν k * u k z| ≤ η := by
        intro k z hz h1 h2
        rw [abs_mul, abs_of_pos (hν k)]
        calc ν k * |u k z| ≤ η / M * M := by gcongr; exact h1 z hz
          _ = η := by field_simp
      have := hst V hVU v1 (fun z => u m z - u n z) (2 * η) (2 * η) (by positivity) (by positivity)
        (fun z _ => (((hu m).c2 z).sub ((hu n).c2 z)).continuousAt.continuousWithinAt)
        (fun z _ => ((hu m).c2 z).sub ((hu n).c2 z)) (fun z hz => by
          rw [Nop_sub ((hu m).c2 z) ((hu n).c2 z), eqn' m z (m2 z (subset_closure hz)).self_of_nhds,
            eqn' n z (n2 z (subset_closure hz)).self_of_nhds]
          have e : f z + ν m * u m z - (f z + ν n * u n z) = ν m * u m z - ν n * u n z := by ring
          rw [e]
          exact (abs_sub _ _).trans (by linarith [small m z (hVU hz) m3 m4, small n z (hVU hz) n3 n4])) (fun z hz => by
          have hz1 := frontier_subset_closure hz
          refine hO z ⟨?_, v3 hz1⟩
          by_contra hzO
          have : z ∈ V := v2 ⟨subset_closure (v3 hz1), hzO⟩
          rw [v1.frontier_eq] at hz; exact hz.2 this) x hxV
      have e : Ks * (2 * η + 2 * η) = ε / 2 := by rw [hη]; field_simp; ring
      rw [e] at this
      exact this.trans_lt (by linarith)
  have ex : ∀ x, ∃ l : ℝ, (x ∈ U → Tendsto (fun n => u n x) atTop (𝓝 l)) ∧ (x ∉ U → l = 0) := by
    intro x
    by_cases hx : x ∈ U
    · have : CauchySeq fun n => u n x := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := cau ε hε
        exact ⟨N, fun m hm n hn => by rw [Real.dist_eq]; exact hN m hm n hn x hx⟩
      obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete this
      exact ⟨l, fun _ => hl, fun h => absurd hx h⟩
    · exact ⟨0, fun h => absurd h hx, fun _ => rfl⟩
  choose v hv hv0 using ex
  have hun : TendstoUniformlyOn u v atTop U := by
    refine UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto ?_ hv
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := cau ε hε
    exact ⟨N, fun m hm n hn z hz => by rw [Real.dist_eq]; exact hN m hm n hn z hz⟩
  -- interior regularity
  have key : ∀ x0 ∈ U, ContDiffAt ℝ 2 v x0 ∧ Nop a B C v x0 = f x0 ∧ ∃ ρ > 0, ∃ K : ℝ, ∀ z ∈ Metric.ball x0 ρ,
      ∀ z' ∈ Metric.ball x0 ρ, ‖D2 v z - D2 v z'‖ ≤ K * ‖z - z'‖ ^ α := by
    intro x0 hx0
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp S.op x0 hx0
    set ρ := min (r / 2) 1 with hρ
    have hρ0 : 0 < ρ := by positivity
    have hcb : Metric.closedBall x0 ρ ⊆ U :=
      (Metric.closedBall_subset_ball (by have := min_le_left (r/2) 1; linarith)).trans hb
    have hs := Metric.ball_subset_closedBall.trans hcb
    obtain ⟨C1, hC1, hsch⟩ := schauder d S.hl (by have := S.hL; positivity : 0 < L + 1) S.h0 S.h1 hρ0 (min_le_right _ _)
    obtain ⟨N, hN'⟩ := eventually_atTop.mp (hM.and (c5 _ (isCompact_closedBall x0 ρ) hcb))
    have est : ∀ n, _ := fun n => hsch a B (fun x => C x - ν (n + N)) x0 (by
        have h1 := S.co x0 ρ (min_le_right _ _) hs
        have h2 := h1.weaken le_rfl (by linarith : L ≤ L + 1)
        refine ⟨h2.ell, h2.ha, h2.bB, h2.hB, fun x hx => ?_, fun x hx y hy => ?_⟩
        · refine (abs_sub _ _).trans (add_le_add (h1.bC x hx) ?_)
          rw [abs_of_pos (hν _)]; exact hν1 _
        · have := h2.hC x hx y hy
          rwa [sub_sub_sub_cancel_right]) (u (n + N)) M (Kf + 1) (K (n + N)) (by linarith) (fun z _ => (hu _).c2 z)
        (fun z hz => (hN' (n + N) (by omega)).1 z (hs hz)) (fun z hz z' hz' => by
          have q : ∀ z ∈ Metric.ball x0 ρ, Nop a B (fun x => C x - ν (n + N)) (u (n + N)) z = f z := fun z hz =>
            eqn _ z ((hN' (n + N) (by omega)).2 z (Metric.ball_subset_closedBall hz)).self_of_nhds
          rw [q z hz, q z' hz']
          exact (hf.h x0 ρ (min_le_right _ _) hs z hz z' hz').trans (by gcongr; linarith))
        (fun z _ z' _ => (hu _).h2 z z')
    set Q := C1 * (M + (Kf + 1)) with hQ
    have hQ0 : 0 ≤ Q := by positivity
    have e2 : 2 * (ρ / 4) = ρ / 2 := by ring
    have hs2 : Metric.closedBall x0 (2 * (ρ / 4)) ⊆ U := (Metric.closedBall_subset_closedBall (by linarith)).trans hcb
    have hshift : Tendsto (fun n : ℕ => n + N) atTop atTop := tendsto_add_atTop_nat N
    obtain ⟨k1, k2⟩ := conv_derivs (x0 := x0) (r := ρ / 4) (L := Q) S.h0 (by positivity) hQ0 (us := fun n => u (n + N)) (u := v)
      (fun n z _ => (hu _).c2 z) (by
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        exact (hshift.eventually (Metric.tendstoUniformlyOn_iff.mp hun ε hε)).mono fun n hn x hx => hn x (hs2 hx))
      (fun n z hz => ((est n).2 z (by rwa [e2] at hz)).1) (fun n z hz z' hz' => (est n).1 z (by rwa [e2] at hz) z' (by rwa [e2] at hz'))
    have hm : x0 ∈ Metric.ball x0 (ρ / 4) := Metric.mem_ball_self (by positivity)
    have t0 : Tendsto (fun n => u (n + N) x0) atTop (𝓝 (v x0)) := (hv x0 hx0).comp hshift
    have t1 := Nop_tendsto (a := a) (B := B) (C := C) (k2 x0 hm).1 (k2 x0 hm).2 t0
    have t2 : Tendsto (fun n => Nop a B C (u (n + N)) x0) atTop (𝓝 (f x0)) := by
      have h3 : Tendsto (fun n => f x0 + ν (n + N) * u (n + N) x0) atTop (𝓝 (f x0 + 0 * v x0)) :=
        ((hν0.comp hshift).mul t0).const_add _
      rw [zero_mul, add_zero] at h3
      refine h3.congr fun n => ?_
      exact (eqn' _ x0 ((hN' (n + N) (by omega)).2 x0 (Metric.mem_closedBall_self hρ0.le)).self_of_nhds).symm
    refine ⟨k1.contDiffAt (Metric.isOpen_ball.mem_nhds hm), tendsto_nhds_unique t1 t2, ρ / 4, by positivity, Q, fun z hz z' hz' => ?_⟩
    have hbs : Metric.ball x0 (ρ / 4) ⊆ Metric.closedBall x0 (ρ / 2) :=
      Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))
    exact le_of_tendsto' (ts2 (k2 z hz).1 (k2 z' hz').1) fun n => (est n).1 z (hbs hz) z' (hbs hz')
  refine ⟨v, ⟨fun x hx => (key x hx).1, fun x hx => ?_, fun x hx => (key x hx).2.1, fun x hx => ?_⟩, fun x hx => (key x hx).2.2⟩
  · by_cases hxU : x ∈ U
    · exact (key x hxU).1.continuousAt.continuousWithinAt
    · have hxf : x ∈ frontier U := by rw [S.op.frontier_eq]; exact ⟨hx, hxU⟩
      rw [ContinuousWithinAt, hv0 x hxU, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨O, o1, o2, o3⟩ := strip (ε / 2) (by positivity)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (o1.mem_nhds (o2 hxf))] with z hz
      rw [Real.dist_eq, sub_zero]
      by_cases hzU : z ∈ U
      · exact (le_of_tendsto (hv z hzU).abs (o3.mono fun n hn => hn z ⟨hz, hzU⟩)).trans_lt (by linarith)
      · rw [hv0 z hzU, abs_zero]; exact hε
  · rw [S.op.frontier_eq] at hx; exact hv0 x hx.2

end M5

section M6
variable {d : ℕ}

lemma YL.add {α : ℝ} {U : Set (Rd d)} {f g : Rd d → ℝ} {K K' : ℝ} (h : YL α U f K) (h' : YL α U g K') :
    YL α U (fun z => f z + g z) (K + K') where
  b0 z hz := (abs_add_le _ _).trans (add_le_add (h.b0 z hz) (h'.b0 z hz))
  h x0 ρ hρ hb z hz z' hz' := by
    have e : f z + g z - (f z' + g z') = (f z - f z') + (g z - g z') := by ring
    rw [e, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h.h x0 ρ hρ hb z hz z' hz') (h'.h x0 ρ hρ hb z hz z' hz'))

lemma YL.mul {α : ℝ} {U : Set (Rd d)} {f g : Rd d → ℝ} {K K' : ℝ} (hK : 0 ≤ K) (hK' : 0 ≤ K')
    (h : YL α U f K) (h' : YL α U g K') : YL α U (fun z => f z * g z) (2 * K * K') where
  b0 z hz := by
    rw [abs_mul]
    calc |f z| * |g z| ≤ K * K' := mul_le_mul (h.b0 z hz) (h'.b0 z hz) (abs_nonneg _) hK
      _ ≤ _ := by nlinarith [mul_nonneg hK hK']
  h x0 ρ hρ hb z hz z' hz' := by
    have e : f z * g z - f z' * g z' = (f z - f z') * g z + f z' * (g z - g z') := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc _ ≤ (K * ‖z - z'‖ ^ α) * K' + K * (K' * ‖z - z'‖ ^ α) := by
          gcongr
          · exact h.h x0 ρ hρ hb z hz z' hz'
          · exact h'.b0 z (hb hz)
          · exact h.b0 z' (hb hz')
          · exact h'.h x0 ρ hρ hb z hz z' hz'
      _ = _ := by ring

lemma YL.sum {α : ℝ} {U : Set (Rd d)} {ι : Type*} (s : Finset ι) {f : ι → Rd d → ℝ} {K : ι → ℝ} (h : ∀ i, YL α U (f i) (K i)) :
    YL α U (fun z => ∑ i ∈ s, f i z) (∑ i ∈ s, K i) where
  b0 z hz := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (h i).b0 z hz)
  h x0 ρ hρ hb z hz z' hz' := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (h i).h x0 ρ hρ hb z hz z' hz')

lemma YB.yl {α : ℝ} {f : Rd d → ℝ} {K : ℝ} (h : YB α f K) (U : Set (Rd d)) : YL α U f K :=
  ⟨fun x _ => h.b0 x, fun _ _ _ _ x _ y _ => h.h x y⟩

lemma Nop_yl {lam L α : ℝ} {U : Set (Rd d)} {a : Fin d → Fin d → Rd d → ℝ} {B : Fin d → Rd d → ℝ}
    {C : Rd d → ℝ} (S : Sys lam L α U a B C) {u : Rd d → ℝ} {K : ℝ} (h : GB α u K) :
    ∃ K', 0 ≤ K' ∧ YL α U (Nop a B C u) K' := by
  have hL := S.hL.le
  have hK : 0 ≤ 2 * K := by linarith [h.nn]
  have t1 := YL.sum Finset.univ fun i => YL.sum Finset.univ fun j => (S.yla i j).mul hL hK ((h.yb2 i j).yl U)
  have t2 := YL.sum Finset.univ fun i => (S.ylB i).mul hL hK ((h.yb1 S.h0 S.h1 i).yl U)
  have t3 := S.ylC.mul hL hK ((h.yb0 S.h0 S.h1).yl U)
  exact ⟨_, by positivity, (t1.add t2).add t3⟩

lemma approx_smooth {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {U : Set (Rd d)} (hb : Bornology.IsBounded U) {G : Rd d → ℝ} (hG : Continuous G)
    {ε : ℝ} (hε : 0 < ε) : ∃ (P : Rd d → ℝ) (K : ℝ), GB α P K ∧ ∀ x ∈ closure U, |P x - G x| ≤ ε := by
  obtain ⟨R, hR⟩ := hb.closure.subset_ball (0 : Rd d)
  obtain ⟨χ, e1, e2, e3, e4⟩ := cutoff (K := closure U) (O := Metric.ball 0 R) isClosed_closure Metric.isOpen_ball hR
  have hs : HasCompactSupport χ :=
    (isCompact_closedBall (0 : Rd d) R).of_isClosed_subset (isClosed_tsupport _) (e2.trans Metric.ball_subset_closedBall)
  have huc : UniformContinuous (fun x => χ x * G x) :=
    Continuous.uniformContinuous_of_tendsto_cocompact (x := 0) (e1.continuous.mul hG) (hs.mul_right).is_zero_at_infty
  obtain ⟨g, g1, g2⟩ := huc.exists_contDiff_dist_le hε
  have s1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => χ x * g x) := e1.mul g1
  have s2 : HasCompactSupport (fun x => χ x * g x) := hs.mul_right
  have hs' : HasCompactSupport (fun x => ((χ x * g x : ℝ) : ℂ)) := s2.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)
  have hf' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => ((χ x * g x : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp s1
  obtain ⟨⟨K, hK⟩, -⟩ := schwartz_GB h0 h1 (hs'.toSchwartzMap hf')
  refine ⟨_, K, hK, fun x hx => ?_⟩
  have h1 : ((hs'.toSchwartzMap hf') x).re = χ x * g x := Complex.ofReal_re _
  have h2 := (e4 x hx).self_of_nhds
  have h3 := (g2 x).le
  rw [Real.dist_eq, h2, one_mul] at h3
  rw [h1, h2, one_mul]; exact h3

/-- classical solvability of the Dirichlet problem -/
theorem dirichlet {lam L α : ℝ} {U : Set (Rd d)} (hd : 1 ≤ d) {a : Fin d → Fin d → Rd d → ℝ} {B : Fin d → Rd d → ℝ}
    {C : Rd d → ℝ} (S : Sys lam L α U a B C) (hE : ExtS U) {f g : Rd d → ℝ} (hf : IsHolderCk 0 α U f)
    (hg : ContinuousOn g (frontier U)) : ∃ u, Sol U a B C f g u := by
  obtain ⟨Kf, hKf, f1, f2⟩ := hol0 hf
  have hfl : YL α U f Kf := ⟨f1, fun x0 ρ _ hb x hx y hy => f2 x (hb hx) y (hb hy)⟩
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq (Y := ℝ) isClosed_frontier ⟨_, hg.restrict⟩
  have hGg : ∀ x ∈ frontier U, G x = g x := fun x hx => by
    have := congrArg (fun F : C(frontier U, ℝ) => F ⟨x, hx⟩) hG
    exact this
  choose P K p1 p2 using fun n : ℕ => approx_smooth S.h0 S.h1 S.bd G.continuous (Nat.one_div_pos_of_nat (n := n) (α := ℝ))
  have ex : ∀ n, ∃ v, Sol U a B C (fun x => f x + (-1) * Nop a B C (P n) x) (fun _ => 0) v ∧ LH α U v := by
    intro n
    obtain ⟨K', k1, k2⟩ := Nop_yl S (p1 n)
    have c : YL α U (fun _ => (-1:ℝ)) 1 := ⟨fun x _ => by simp, fun _ _ _ _ x _ y _ => by simp; positivity⟩
    exact zero_exist hd S hE (by positivity) (hfl.add (c.mul zero_le_one k1 k2))
  choose v v1 v2 using ex
  have hN : ∀ n, ∀ x ∈ U, Nop a B C (fun x => v n x + P n x) x = f x := fun n x hx => by
    rw [Nop_add ((v1 n).c2 x hx) ((p1 n).c2 x), (v1 n).eq x hx]; ring
  obtain ⟨u, hu, -⟩ := exists_of_approx S hd (f := f) (g := g) (us := fun n x => v n x + P n x) (H := Kf)
    (fun n x hx => ((v1 n).c2 x hx).add ((p1 n).c2 x))
    (fun n => (v1 n).cc.add fun x _ => ((p1 n).c2 x).continuousAt.continuousWithinAt) (fun n x0 hx0 => by
      obtain ⟨ρ, hρ, Kv, hKv⟩ := v2 n x0 hx0
      obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp S.op x0 hx0
      refine ⟨min ρ r, by positivity, Kv + K n, fun z hz z' hz' => ?_⟩
      have hzU := hb (Metric.ball_subset_ball (min_le_right _ _) hz)
      have hzU' := hb (Metric.ball_subset_ball (min_le_right _ _) hz')
      rw [D2_add ((v1 n).c2 z hzU) ((p1 n).c2 z), D2_add ((v1 n).c2 z' hzU') ((p1 n).c2 z')]
      have e : D2 (v n) z + D2 (P n) z - (D2 (v n) z' + D2 (P n) z') = (D2 (v n) z - D2 (v n) z') + (D2 (P n) z - D2 (P n) z') := by abel
      rw [e, add_mul]
      exact (ContinuousLinearMap.opNorm_add_le _ _).trans (add_le_add
        (hKv z (Metric.ball_subset_ball (min_le_left _ _) hz) z' (Metric.ball_subset_ball (min_le_left _ _) hz')) ((p1 n).h2 z z')))
    (fun e he => Eventually.of_forall fun n x hx => by rw [hN n x hx]; simp [he.le])
    (fun e he => by
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds he)] with n hn x hx
      have := p2 n x (frontier_subset_closure hx)
      rw [hGg x hx] at this
      simp only [(v1 n).bv x hx, zero_add]
      exact this.trans hn.le) hKf (fun n x hx y hy => by rw [hN n x hx, hN n y hy]; exact f2 x hx y hy)
  exact ⟨u, hu⟩

theorem milestone {d : ℕ} (hd : 1 ≤ d) (U : Set (Rd d)) (hU : IsBoundedDomain U)
    (lam0 v : ℝ) (bt : Fin d → Rd d → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (a : Fin d → Fin d → Rd d → ℝ) (b c : Fin d → Rd d → ℝ)
      (e f g : Rd d → ℝ) (Lam : ℝ), EllipticAssumption α U a b c e f g lam0 Lam v →
      (∀ x ∈ U, ctilde b e x ≤ 0) → (∀ i, ∀ x ∈ U, btilde a b c i x = bt i x) →
      (∃ u, IsClassicalSol U a b c e f g u ∧
        ∀ w, IsClassicalSol U a b c e f g w → Set.EqOn w u (closure U)) ∧
      ∀ u, IsClassicalSol U a b c e f g u → ∀ h : Rd d → ℝ, ContDiffOn ℝ 2 h U →
        ContinuousOn h (closure U) → IsHolderCk 0 α U (ellipticOp a b c e h) →
        IsHolderCk 0 α (frontier U) h →
        supNorm U (u - h) ≤ ENNReal.ofReal C *
          (supNorm U (f - ellipticOp a b c e h) + supNorm (frontier U) (g - h)) := by
  by_cases hcase : 0 < lam0 ∧ ∃ β : ℝ, 0 ≤ β ∧ ∀ x ∈ U, |bt ⟨0, hd⟩ x| ≤ β
  swap
  · refine ⟨1, one_pos, fun α a b c e f g Lam hA hct hbt => absurd ?_ hcase⟩
    obtain ⟨⟨L, S⟩, -⟩ := sys_of hU hA hct
    exact ⟨S.hl, L, S.hL.le, fun x hx => by rw [← hbt _ x hx]; exact S.bB _ x hx⟩
  obtain ⟨hl, β, hβ, hβ'⟩ := hcase
  obtain ⟨K, hK, hst⟩ := stab hU.2.1 hU.1 (⟨0, hd⟩ : Fin d) hl β hβ
  refine ⟨K, by linarith, fun α a b c e f g Lam hA hct hbt => ?_⟩
  obtain ⟨⟨L, S⟩, hop⟩ := sys_of hU hA hct
  have hiff := fun u : Rd d → ℝ => sol_iff (f := f) (g := g) (u := u) hU.2.1 hop
  constructor
  · have hA' := hA
    obtain ⟨-, -, -, -, -, -, -, -, -, hf, hg, hE, -⟩ := hA'
    obtain ⟨u, hu⟩ := dirichlet hd S hE hf hg.1.continuousOn
    exact ⟨u, (hiff u).mpr hu, fun w hw => Sol.unique S hd hu ((hiff w).mp hw)⟩
  · intro u hu h h2 hc _ _
    have hu' := (hiff u).mp hu
    have hh2 : ∀ x ∈ U, ContDiffAt ℝ 2 h x := fun x hx => h2.contDiffAt (hU.2.1.mem_nhds hx)
    by_cases htop : supNorm U (f - ellipticOp a b c e h) = ⊤ ∨ supNorm (frontier U) (g - h) = ⊤
    · have : supNorm U (f - ellipticOp a b c e h) + supNorm (frontier U) (g - h) = ⊤ := by
        rcases htop with h | h <;> simp [h]
      rw [this, ENNReal.mul_top (by simp; linarith)]
      exact le_top
    push Not at htop
    obtain ⟨t1, t2⟩ := htop
    set F := (supNorm U (f - ellipticOp a b c e h)).toReal with hF
    set G := (supNorm (frontier U) (g - h)).toReal with hG
    have hF0 : 0 ≤ F := ENNReal.toReal_nonneg
    have hG0 : 0 ≤ G := ENNReal.toReal_nonneg
    have main := hst L a (btilde a b c) (ctilde b e) U subset_rfl hU.2.1 S.ell S.sC (fun x hx => by rw [hbt _ x hx]; exact hβ' x hx)
      (fun x => u x - h x) F G hF0 hG0 (hu'.cc.sub hc) (fun x hx => (hu'.c2 x hx).sub (hh2 x hx))
      (fun x hx => by
        rw [Nop_sub (hu'.c2 x hx) (hh2 x hx), hu'.eq x hx, ← hop h x hx (hh2 x hx)]
        exact sup_bd (lt_top_iff_ne_top.mpr t1) x hx)
      (fun x hx => by
        simp only [hu'.bv x hx]
        exact sup_bd (lt_top_iff_ne_top.mpr t2) x hx)
    rw [← ENNReal.ofReal_toReal t1, ← ENNReal.ofReal_toReal t2, ← ENNReal.ofReal_add hF0 hG0,
      ← ENNReal.ofReal_mul (by linarith)]
    refine iSup₂_le fun x hx => ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (main x (subset_closure hx))

end M6

end Eo6

open PINNConvergence

theorem solution {d : ℕ} (hd : 1 ≤ d) (U : Set (Rd d)) (hU : IsBoundedDomain U)
    (lam0 v : ℝ) (bt : Fin d → Rd d → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (a : Fin d → Fin d → Rd d → ℝ) (b c : Fin d → Rd d → ℝ)
      (e f g : Rd d → ℝ) (Lam : ℝ), EllipticAssumption α U a b c e f g lam0 Lam v →
      (∀ x ∈ U, ctilde b e x ≤ 0) → (∀ i, ∀ x ∈ U, btilde a b c i x = bt i x) →
      (∃ u, IsClassicalSol U a b c e f g u ∧
        ∀ w, IsClassicalSol U a b c e f g w → Set.EqOn w u (closure U)) ∧
      ∀ u, IsClassicalSol U a b c e f g u → ∀ h : Rd d → ℝ, ContDiffOn ℝ 2 h U →
        ContinuousOn h (closure U) → IsHolderCk 0 α U (ellipticOp a b c e h) →
        IsHolderCk 0 α (frontier U) h →
        supNorm U (u - h) ≤ ENNReal.ofReal C *
          (supNorm U (f - ellipticOp a b c e h) + supNorm (frontier U) (g - h)) :=
  Eo6.milestone hd U hU lam0 v bt
