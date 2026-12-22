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

section E9
variable {d : ℕ}

lemma summ_sqrt {q c : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 < c) {N : ℕ → ℕ}
    (hN : ∀ m : ℕ, 1 ≤ m → c * Real.sqrt m ≤ N m) : Summable fun m : ℕ => q ^ N m := by
  set t := -Real.log q * c with ht
  have ht0 : 0 < t := by have := Real.log_neg hq0 hq1; nlinarith
  have hs : Summable fun m : ℕ => 24 / t ^ 4 * (1 / (m:ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num)).mul_left _
  refine Summable.of_norm_bounded_eventually_nat hs ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h1 : q ^ N m = Real.exp (-(-Real.log q * N m)) := by
    rw [neg_mul, neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hq0]
  have h2 : t * Real.sqrt m ≤ -Real.log q * N m := by
    have : 0 < -Real.log q := by linarith [Real.log_neg hq0 hq1]
    rw [ht, mul_assoc]; exact mul_le_mul_of_nonneg_left (hN m hm) this.le
  have h3 : 0 < t * Real.sqrt m := by positivity
  have h4 : (t * Real.sqrt m) ^ 4 / 24 ≤ Real.exp (t * Real.sqrt m) := by
    have := Real.pow_div_factorial_le_exp (t * Real.sqrt m) h3.le 4
    simpa [Nat.factorial] using this
  have h5 : (t * Real.sqrt m) ^ 4 = t ^ 4 * m ^ 2 := by
    rw [mul_pow]; congr 1
    calc Real.sqrt m ^ 4 = (Real.sqrt m ^ 2) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hm0.le]
  rw [h5] at h4
  calc q ^ N m ≤ Real.exp (-(t * Real.sqrt m)) := by rw [h1]; exact Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp (t * Real.sqrt m))⁻¹ := Real.exp_neg _
    _ ≤ (t ^ 4 * m ^ 2 / 24)⁻¹ := by gcongr
    _ = _ := by field_simp

open Classical in
/-- Chernoff bound for the number of samples in a set of positive measure -/
lemma chernoff {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] {P : Set E}
    (hP : MeasurableSet P) (hpos : 0 < μ P) :
    ∃ η q : ℝ, 0 < η ∧ 0 < q ∧ q < 1 ∧ ∀ N : ℕ,
      (Measure.pi fun _ : Fin N => μ) {x | ((Finset.univ.filter fun i => x i ∈ P).card : ℝ) ≤ η * N} ≤
        ENNReal.ofReal (q ^ N) := by
  classical
  set p := (μ P).toReal with hp
  have hPt : μ P ≠ ⊤ := measure_ne_top _ _
  have hp0 : 0 < p := ENNReal.toReal_pos hpos.ne' hPt
  have hp1 : p ≤ 1 := by
    have : μ P ≤ 1 := prob_le_one
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top this
  set r := 1 - p / 2 with hr
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  have hlr : Real.log r < 0 := Real.log_neg hr0 hr1
  refine ⟨-Real.log r / (2 * Real.log 2), Real.sqrt r, by have := Real.log_pos (by norm_num : (1:ℝ) < 2)
                                                          apply div_pos <;> linarith, by positivity,
    by rw [Real.sqrt_lt' one_pos]; simpa using hr1, ?_⟩
  intro N
  set η := -Real.log r / (2 * Real.log 2) with hη
  let φ : E → ENNReal := fun x => if x ∈ P then 2⁻¹ else 1
  have hφ : Measurable φ := Measurable.ite hP measurable_const measurable_const
  have hint : ∫⁻ x, φ x ∂μ = ENNReal.ofReal r := by
    have e : φ = fun x => P.indicator (fun _ => (2:ENNReal)⁻¹) x + Pᶜ.indicator (fun _ => 1) x := by
      funext x; by_cases hx : x ∈ P <;> simp [φ, hx]
    rw [e, lintegral_add_left (measurable_const.indicator hP), lintegral_indicator_const hP,
      lintegral_indicator_const hP.compl, one_mul, prob_compl_eq_one_sub hP]
    have : μ P = ENNReal.ofReal p := (ENNReal.ofReal_toReal hPt).symm
    rw [this, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hp0.le,
      show (2:ENNReal)⁻¹ = ENNReal.ofReal (1/2) by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by linarith)]
    congr 1; rw [hr]; ring
  have hprod : ∫⁻ x : Fin N → E, ∏ i, φ (x i) ∂(Measure.pi fun _ : Fin N => μ) = ENNReal.ofReal r ^ N := by
    have hind : ProbabilityTheory.iIndepFun (fun (i : Fin N) (x : Fin N → E) => φ (x i)) (Measure.pi fun _ : Fin N => μ) :=
      ProbabilityTheory.iIndepFun_pi (X := fun _ => φ) (fun i => hφ.aemeasurable)
    rw [ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hind
      (fun i => hφ.comp (measurable_pi_apply i))]
    have : ∀ i : Fin N, ∫⁻ x : Fin N → E, φ (x i) ∂(Measure.pi fun _ : Fin N => μ) = ENNReal.ofReal r := by
      intro i
      rw [← hint]
      exact (measurePreserving_eval (fun _ : Fin N => μ) i).lintegral_comp hφ
    simp [this]
  have hval : ∀ x : Fin N → E, ∏ i, φ (x i) = ENNReal.ofReal ((1/2) ^ (Finset.univ.filter fun i => x i ∈ P).card) := by
    intro x
    simp only [φ]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, ENNReal.ofReal_pow (by norm_num)]
    congr 1
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  have hsub : {x : Fin N → E | ((Finset.univ.filter fun i => x i ∈ P).card : ℝ) ≤ η * N} ⊆
      {x | ENNReal.ofReal ((1/2:ℝ) ^ (η * N)) ≤ ∏ i, φ (x i)} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [hval]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hx
  refine (measure_mono hsub).trans ?_
  have hεp : 0 < (1/2:ℝ) ^ (η * N) := by positivity
  refine (meas_ge_le_lintegral_div (Measurable.aemeasurable (by fun_prop))
    (by simpa using hεp) ENNReal.ofReal_ne_top).trans ?_
  rw [hprod, ← ENNReal.ofReal_pow hr0.le, ← ENNReal.ofReal_div_of_pos hεp]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have e1 : (1/2:ℝ) ^ (η * N) = Real.sqrt r ^ N := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hr0]
    congr 1
    have : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    rw [hη, one_div, Real.log_inv]; field_simp
  rw [e1, div_eq_iff (by positivity), ← mul_pow, Real.mul_self_sqrt hr0.le]

lemma cube_diam {z y y' : Rd d} {ε : ℝ} (hy : y ∈ cube z ε) (hy' : y' ∈ cube z ε) : ‖y - y'‖ ≤ d * ε := by
  have h : ∀ i, |(y - y') i| ≤ ε := by
    intro i
    have a1 := abs_le.mp (hy i)
    have a2 := abs_le.mp (hy' i)
    rw [PiLp.sub_apply, abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  calc ‖y - y'‖ = ‖∑ i, (y - y') i • (EuclideanSpace.single i (1:ℝ) : Rd d)‖ := by
        congr 1; ext j; simp [Finset.sum_apply, Pi.single_apply]
    _ ≤ ∑ i, ‖(y - y') i • (EuclideanSpace.single i (1:ℝ) : Rd d)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, ε := Finset.sum_le_sum fun i _ => by rw [norm_smul]; simpa using h i
    _ = d * ε := by simp

/-- almost surely every small ball around a point of `S` contains a positive proportion of samples -/
lemma freq {S : Set (Rd d)} {μ : Measure (Rd d)} [IsProbabilityMeasure μ] {c : ℝ} {s : ℕ} (hc : 0 < c) (hs : 1 ≤ s)
    (hcp : HasCubePartitions S μ c s) {Smp : Type*} [MeasurableSpace Smp] (P : Measure Smp)
    {N : ℕ → ℕ} {c' : ℝ} (hc' : 0 < c') (hN : ∀ m : ℕ, 1 ≤ m → c' * Real.sqrt m ≤ N m)
    (X : ∀ m, Smp → Fin (N m) → Rd d)
    (law : ∀ m, 1 ≤ m → ∀ A, MeasurableSet A → P {ω | X m ω ∈ A} ≤ (Measure.pi fun _ : Fin (N m) => μ) A) :
    ∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∀ᶠ m in atTop, ∀ x ∈ S, ∃ T : Finset (Fin (N m)),
      η * N m ≤ T.card ∧ ∀ i ∈ T, X m ω i ∈ S ∧ ‖X m ω i - x‖ ≤ δ := by
  classical
  -- one scale
  have one : ∀ k : ℕ, ∀ᵐ ω ∂P, ∃ η : ℝ, 0 < η ∧ ∀ᶠ m in atTop, ∀ x ∈ S, ∃ T : Finset (Fin (N m)),
      η * N m ≤ T.card ∧ ∀ i ∈ T, X m ω i ∈ S ∧ ‖X m ω i - x‖ ≤ 1 / ((k:ℝ) + 1) := by
    intro k
    set ε := 1 / (((k:ℝ) + 1) * (d + 1) * (c + 1)) with hε
    have hε0 : 0 < ε := by positivity
    have hge : (1:ℝ) ≤ ((k:ℝ) + 1) * (d + 1) * (c + 1) := by
      have a1 : (1:ℝ) ≤ (k:ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have a2 : (1:ℝ) ≤ (d:ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
      have a3 : (1:ℝ) ≤ c + 1 := by linarith
      have a4 := one_le_mul_of_one_le_of_one_le a1 a2
      exact one_le_mul_of_one_le_of_one_le a4 a3
    have hε1 : ε ≤ 1 := by rw [hε, div_le_one (by positivity)]; exact hge
    have hcε : c * ε ^ s ≤ 1 := by
      have h1 : ε ^ s ≤ ε := by
        calc ε ^ s ≤ ε ^ 1 := pow_le_pow_of_le_one hε0.le hε1 hs
          _ = ε := pow_one _
      have h2 : ε ≤ 1 / (c + 1) := by
        rw [hε]; apply one_div_le_one_div_of_le (by positivity)
        have a1 : (1:ℝ) ≤ (k:ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have a2 : (1:ℝ) ≤ (d:ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
        exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le a1 a2)
      calc c * ε ^ s ≤ c * (1 / (c + 1)) := by gcongr; exact h1.trans h2
        _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
    have hdε : d * ε ≤ 1 / ((k:ℝ) + 1) := by
      rw [hε, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have a2 : (d:ℝ) ≤ (d + 1) * (c + 1) := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
      calc (d:ℝ) * ((k:ℝ) + 1) ≤ ((d + 1) * (c + 1)) * ((k:ℝ) + 1) := by gcongr
        _ = _ := by ring
    obtain ⟨K, Q, z, hQm, -, hQU, hQ⟩ := hcp ε hε0 hcε
    have hQp : ∀ j, 0 < μ (Q j) := fun j =>
      lt_of_lt_of_le (by simpa using by positivity) (hQ j).2.2
    choose η q hη hq0 hq1 hch using fun j => chernoff μ (hQm j) (hQp j)
    have ev : ∀ᵐ ω ∂P, ∀ j, ∀ᶠ m in atTop,
        η j * N m < ((Finset.univ.filter fun i => X m ω i ∈ Q j).card : ℝ) := by
      rw [ae_all_iff]; intro j
      let A : ℕ → Set Smp := fun m => if 1 ≤ m then
        {ω | X m ω ∈ {x : Fin (N m) → Rd d | ((Finset.univ.filter fun i => x i ∈ Q j).card : ℝ) ≤ η j * N m}} else ∅
      have hA : (∑' m, P (A m)) ≠ ⊤ := by
        have hsum := summ_sqrt (hq0 j) (hq1 j) hc' hN
        refine ne_top_of_le_ne_top (hsum.tsum_ofReal_ne_top) (ENNReal.tsum_le_tsum fun m => ?_)
        simp only [A]
        split_ifs with hm
        · refine (law m hm _ ?_).trans (hch j (N m))
          have : Measurable fun x : Fin (N m) → Rd d => ((Finset.univ.filter fun i => x i ∈ Q j).card : ℝ) := by
            have e : (fun x : Fin (N m) → Rd d => ((Finset.univ.filter fun i => x i ∈ Q j).card : ℝ)) =
                fun x => ∑ i, (Q j).indicator (fun _ => (1:ℝ)) (x i) := by
              funext x
              rw [Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases h : x i ∈ Q j <;> simp [h]
            rw [e]
            exact Finset.measurable_sum _ fun i _ => (measurable_const.indicator (hQm j)).comp (measurable_pi_apply i)
          exact measurableSet_le this measurable_const
        · simp
      filter_upwards [ae_eventually_notMem hA] with ω hω
      filter_upwards [hω, eventually_ge_atTop 1] with m hm hm1
      simp only [A, if_pos hm1, Set.mem_ofPred_eq, not_le] at hm
      exact hm
    filter_upwards [ev] with ω hω
    rcases isEmpty_or_nonempty (Fin K) with hK | hK
    · refine ⟨1, one_pos, Eventually.of_forall fun m x hx => ?_⟩
      rw [← hQU, Set.mem_iUnion] at hx
      exact (hK.false hx.choose).elim
    · refine ⟨Finset.univ.inf' Finset.univ_nonempty η, by simpa [Finset.lt_inf'_iff] using hη, ?_⟩
      filter_upwards [eventually_all.mpr hω] with m hm x hx
      have hx' := hx
      rw [← hQU, Set.mem_iUnion] at hx'
      obtain ⟨j, hj⟩ := hx'
      refine ⟨Finset.univ.filter fun i => X m ω i ∈ Q j, le_trans ?_ (hm j).le, fun i hi => ?_⟩
      · gcongr; exact Finset.inf'_le _ (Finset.mem_univ j)
      · have hi := (Finset.mem_filter.mp hi).2
        exact ⟨hQU ▸ Set.mem_iUnion.mpr ⟨j, hi⟩, (cube_diam ((hQ j).2.1 hi) ((hQ j).2.1 hj)).trans hdε⟩
  filter_upwards [ae_all_iff.mpr one] with ω hω δ hδ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  obtain ⟨η, hη, h⟩ := hω k
  refine ⟨η, hη, h.mono fun m hm x hx => ?_⟩
  obtain ⟨T, h1, h2⟩ := hm x hx
  exact ⟨T, h1, fun i hi => ⟨(h2 i hi).1, (h2 i hi).2.trans hk.le⟩⟩

/-- small empirical mean square plus uniform Hölder bound gives uniform smallness -/
lemma unif_small {S : Set (Rd d)} {N : ℕ → ℕ} {x : ∀ m, Fin (N m) → Rd d} (hN : ∀ᶠ m in atTop, 1 ≤ N m)
    (hx : ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∀ᶠ m in atTop, ∀ y ∈ S, ∃ T : Finset (Fin (N m)),
      η * N m ≤ T.card ∧ ∀ i ∈ T, x m i ∈ S ∧ ‖x m i - y‖ ≤ δ)
    {φ : ℕ → Rd d → ℝ} {H α : ℝ} (h0 : 0 < α) (hH : 0 ≤ H)
    (hφ : ∀ᶠ m in atTop, ∀ y ∈ S, ∀ y' ∈ S, |φ m y - φ m y'| ≤ H * ‖y - y'‖ ^ α)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hsm : ∀ᶠ m in atTop, 1 / (N m : ℝ) * ∑ i, φ m (x m i) ^ 2 ≤ ε m) :
    ∀ e : ℝ, 0 < e → ∀ᶠ m in atTop, ∀ y ∈ S, |φ m y| ≤ e := by
  intro e he
  set δ := (e / (2 * (H + 1))) ^ (1 / α) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδα : H * δ ^ α ≤ e / 2 := by
    rw [hδ, ← Real.rpow_mul (by positivity), one_div_mul_cancel h0.ne', Real.rpow_one]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨η, hη, hT⟩ := hx δ hδ0
  filter_upwards [hN, hφ, hsm, hT, hε.eventually (gt_mem_nhds (by positivity : 0 < η * (e / 2) ^ 2))]
    with m h1 h2 h3 h4 h5 y hy
  obtain ⟨T, hT1, hT2⟩ := h4 y hy
  have hNm : (0:ℝ) < N m := by exact_mod_cast h1
  have : ∃ i ∈ T, |φ m (x m i)| ≤ e / 2 := by
    by_contra hcon
    push Not at hcon
    have a1 : (T.card : ℝ) * (e / 2) ^ 2 ≤ ∑ i, φ m (x m i) ^ 2 := by
      calc (T.card : ℝ) * (e / 2) ^ 2 = ∑ _i ∈ T, (e / 2) ^ 2 := by simp
        _ ≤ ∑ i ∈ T, φ m (x m i) ^ 2 := Finset.sum_le_sum fun i hi => by
            rw [← sq_abs (φ m (x m i))]; gcongr; exact (hcon i hi).le
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    have a2 : η * N m * (e / 2) ^ 2 ≤ ∑ i, φ m (x m i) ^ 2 := le_trans (by gcongr) a1
    have a3 : ∑ i, φ m (x m i) ^ 2 ≤ ε m * N m := by
      rw [one_div_mul_eq_div, div_le_iff₀ hNm] at h3; exact h3
    have : η * (e / 2) ^ 2 * N m ≤ ε m * N m := by linarith
    have := le_of_mul_le_mul_right this hNm
    linarith
  obtain ⟨i, hi, hi2⟩ := this
  have b1 := h2 y hy (x m i) (hT2 i hi).1
  have b2 : ‖y - x m i‖ ^ α ≤ δ ^ α := by
    rw [norm_sub_rev]; exact Real.rpow_le_rpow (norm_nonneg _) (hT2 i hi).2 h0.le
  have b3 : H * ‖y - x m i‖ ^ α ≤ H * δ ^ α := by gcongr
  rw [abs_le] at *
  constructor <;> linarith [b1.1, b1.2, hi2.1, hi2.2]

end E9

section E10
variable {d : ℕ}

lemma mb_lower {d : ℕ} (hd : 2 ≤ d) {mb : ℕ → ℕ} (hmb : ∀ m, 1 ≤ mb m)
    (hrate : ∃ K : ℝ, ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ K * (mb m : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1))) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m → c * Real.sqrt m ≤ mb m := by
  obtain ⟨K, hK⟩ := hrate
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  set K' := max K 1 with hK'
  have hK0 : 0 < K' := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨(Real.sqrt K')⁻¹, by positivity, fun m hm => ?_⟩
  have h1 : (1:ℝ) ≤ mb m := by exact_mod_cast hmb m
  have h2 : (mb m : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)) ≤ (mb m : ℝ) ^ 2 := by
    rw [← Real.rpow_two]
    refine Real.rpow_le_rpow_of_exponent_le h1 ?_
    rw [div_le_iff₀ (by linarith)]; linarith
  have h3 : (m : ℝ) ≤ K' * (mb m : ℝ) ^ 2 :=
    (hK m hm).trans (mul_le_mul (le_max_left _ _) h2 (by positivity) hK0.le)
  have h4 : Real.sqrt m ≤ Real.sqrt K' * mb m := by
    calc Real.sqrt m ≤ Real.sqrt (K' * (mb m : ℝ) ^ 2) := Real.sqrt_le_sqrt h3
      _ = _ := by rw [Real.sqrt_mul hK0.le, Real.sqrt_sq (by positivity)]
  rw [inv_mul_le_iff₀ (by positivity)]; exact h4

lemma weights {d : ℕ} (hd : 2 ≤ d) {α lr lb cr Cr cb Cb : ℝ} (h0 : 0 < α) (hlr : 0 < lr) (hlb : 0 < lb)
    (hcr : 0 < cr) (hCr : 0 < Cr) (hcb : 0 < cb) (hCb : 0 < Cb) {mb : ℕ → ℕ} (hmb : ∀ m, 1 ≤ mb m)
    (hrate : ∃ K : ℝ, ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ K * (mb m : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)))
    (hrate' : ∃ K : ℝ, ∀ m : ℕ, 1 ≤ m → (mb m : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)) ≤ K * m)
    {lrR lbR : ℕ → ℝ} (hR : RegWeightCondition d α lr lb cr Cr cb Cb mb lrR lbR) :
    ∃ (t : ℕ → ℝ) (k1 k2 K3 : ℝ), Tendsto t atTop (𝓝 0) ∧ 0 < k1 ∧ 0 < k2 ∧ 0 < K3 ∧ ∀ m : ℕ, 1 ≤ m →
      0 < t m ∧ k1 * t m ≤ lrR m ∧ k2 * t m ≤ lbR m ∧ lrR m ≤ K3 * t m ∧ lbR m ≤ K3 * t m := by
  obtain ⟨hlow, K, hK⟩ := hR
  obtain ⟨K1, hK1⟩ := hrate
  obtain ⟨K2, hK2⟩ := hrate'
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  have hd1 : (0:ℝ) < (d:ℝ) - 1 := by linarith
  set Cm : ℕ → ℝ := fun m => constCm d cr Cr cb Cb m (mb m) with hCm
  set Ar := 3 * lr * Real.sqrt d ^ (2 * α) * cr ^ (-(2 * α) / d) with hAr
  set Ab := 3 * lb * Real.sqrt d ^ (2 * α) * cb ^ (-(2 * α) / ((d : ℝ) - 1)) with hAb
  have hAr0 : 0 < Ar := by positivity
  have hAb0 : 0 < Ab := by positivity
  set c0 := 3 * (Cr / cr * Real.sqrt d ^ d) with hc0
  have hc00 : 0 < c0 := by positivity
  have hCml : ∀ m : ℕ, c0 * Real.sqrt m ≤ Cm m := by
    intro m
    have := le_max_left (Cr / cr * Real.sqrt d ^ d * Real.sqrt m) (Cb / cb * Real.sqrt d ^ (d - 1) * Real.sqrt (mb m))
    simp only [hCm, constCm]; rw [hc0]; linarith
  have hCm0 : ∀ m : ℕ, 1 ≤ m → 0 < Cm m := fun m hm => lt_of_lt_of_le (by
    have : (0:ℝ) < m := by exact_mod_cast hm
    positivity) (hCml m)
  set K1' := max K1 1
  set K2' := max K2 1
  have hK10 : 0 < K1' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hK20 : 0 < K2' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set t : ℕ → ℝ := fun m => (m:ℝ) ^ (-α / d) / Cm m with ht
  have hneg : -α / (d:ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd0.le
  have hRe : ∀ m : ℕ, lamHatR d α lr cr Cr cb Cb m (mb m) = Ar * t m := by
    intro m; simp only [lamHatR, ht, hCm, hAr]; ring
  have hBe : ∀ m : ℕ, lamHatB d α lb cr Cr cb Cb m (mb m) = Ab * (((mb m : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1))) ^ (-α / d) / Cm m) := by
    intro m
    have : ((mb m : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1))) ^ (-α / d) = (mb m : ℝ) ^ (-α / ((d : ℝ) - 1)) := by
      rw [← Real.rpow_mul (by positivity)]; congr 1; field_simp
    rw [this]; simp only [lamHatB, hCm, hAb]; ring
  have hB1 : ∀ m : ℕ, 1 ≤ m → Ab * K2' ^ (-α / d) * t m ≤ lamHatB d α lb cr Cr cb Cb m (mb m) := by
    intro m hm
    have hm0 : (0:ℝ) < m := by exact_mod_cast hm
    have hb0 : (0:ℝ) < mb m := by exact_mod_cast hmb m
    have h1 : (mb m : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)) ≤ K2' * m := (hK2 m hm).trans (by gcongr; exact le_max_left _ _)
    have h2 : (K2' * m) ^ (-α / d) ≤ ((mb m : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1))) ^ (-α / d) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h1 hneg
    rw [Real.mul_rpow hK20.le hm0.le] at h2
    rw [hBe, ht]
    have := hCm0 m hm
    calc Ab * K2' ^ (-α / d) * ((m:ℝ) ^ (-α / d) / Cm m) = Ab * (K2' ^ (-α / d) * (m:ℝ) ^ (-α / d) / Cm m) := by ring
      _ ≤ _ := by gcongr
  have hB2 : ∀ m : ℕ, 1 ≤ m → lamHatB d α lb cr Cr cb Cb m (mb m) ≤ Ab * K1'⁻¹ ^ (-α / d) * t m := by
    intro m hm
    have hm0 : (0:ℝ) < m := by exact_mod_cast hm
    have hb0 : (0:ℝ) < mb m := by exact_mod_cast hmb m
    have h1 : K1'⁻¹ * m ≤ (mb m : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)) := by
      rw [inv_mul_le_iff₀ hK10]; exact (hK1 m hm).trans (by gcongr; exact le_max_left _ _)
    have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) h1 hneg
    rw [Real.mul_rpow (by positivity) hm0.le] at h2
    rw [hBe, ht]
    have := hCm0 m hm
    calc _ ≤ Ab * (K1'⁻¹ ^ (-α / d) * (m:ℝ) ^ (-α / d) / Cm m) := by gcongr
      _ = _ := by ring
  have htp : ∀ m : ℕ, 1 ≤ m → 0 < t m := fun m hm => by
    have : (0:ℝ) < m := by exact_mod_cast hm
    exact div_pos (by positivity) (hCm0 m hm)
  set k2 := Ab * K2' ^ (-α / d) with hk2
  set k3 := Ab * K1'⁻¹ ^ (-α / d) with hk3
  have hk20 : 0 < k2 := by positivity
  have hk30 : 0 < k3 := by positivity
  have hup : ∀ m : ℕ, 1 ≤ m → max (lrR m) (lbR m) ≤ (|K| + 1) * (Ar + k3) * t m := by
    intro m hm
    have h1 : max (lamHatR d α lr cr Cr cb Cb m (mb m)) (lamHatB d α lb cr Cr cb Cb m (mb m)) ≤ (Ar + k3) * t m := by
      have := htp m hm
      refine max_le ?_ ?_
      · rw [hRe]; nlinarith
      · refine (hB2 m hm).trans ?_; nlinarith
    have h2 : 0 ≤ max (lamHatR d α lr cr Cr cb Cb m (mb m)) (lamHatB d α lb cr Cr cb Cb m (mb m)) :=
      le_max_of_le_left (by rw [hRe]; have := htp m hm; positivity)
    calc _ ≤ K * max (lamHatR d α lr cr Cr cb Cb m (mb m)) (lamHatB d α lb cr Cr cb Cb m (mb m)) := hK m hm
      _ ≤ (|K| + 1) * max (lamHatR d α lr cr Cr cb Cb m (mb m)) (lamHatB d α lb cr Cr cb Cb m (mb m)) := by
          gcongr; linarith [le_abs_self K]
      _ ≤ (|K| + 1) * ((Ar + k3) * t m) := by gcongr
      _ = _ := by ring
  refine ⟨t, Ar, k2, (|K| + 1) * (Ar + k3), ?_, hAr0, hk20, by positivity, fun m hm => ⟨htp m hm, ?_, ?_, ?_, ?_⟩⟩
  · have hz : Tendsto (fun m : ℕ => 1 / (c0 * Real.sqrt m)) atTop (𝓝 0) := by
      refine Tendsto.div_atTop tendsto_const_nhds (Tendsto.const_mul_atTop hc00 ?_)
      exact Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    refine squeeze_zero' ?_ ?_ hz
    · filter_upwards [eventually_ge_atTop 1] with m hm using (htp m hm).le
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
      have h1 : (m:ℝ) ^ (-α / d) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hm1 hneg
      have h2 : 0 < c0 * Real.sqrt m := by positivity
      exact div_le_div₀ zero_le_one h1 h2 (hCml m)
  · rw [← hRe]; exact (hlow m hm).1
  · exact (hB1 m hm).trans (hlow m hm).2
  · exact (le_max_left _ _).trans (hup m hm)
  · exact (le_max_right _ _).trans (hup m hm)

/-- consequences of a loss bound -/
lemma loss_conseq {U Gam : Set (Rd d)} {Lop Bop : (Rd d → ℝ) → Rd d → ℝ} {f g : Rd d → ℝ}
    {lr lb lrR lbR α : ℝ} (hlr : 0 < lr) (hlb : 0 < lb) {mr mb : ℕ} {xr : Fin mr → Rd d} {xb : Fin mb → Rd d}
    {h us : Rd d → ℝ} {t k1 k2 K3 : ℝ} (ht : 0 < t) (hk1 : 0 < k1) (hk2 : 0 < k2) (hK3 : 0 < K3)
    (w1 : k1 * t ≤ lrR) (w2 : k2 * t ≤ lbR) (w3 : lrR ≤ K3 * t) (w4 : lbR ≤ K3 * t)
    (hus : pinnLossEmp Lop Bop f g lr lb xr xb us = 0) {S1 S2 : ENNReal} (hS1 : S1 < ⊤) (hS2 : S2 < ⊤)
    (b1 : holderConst α U (Lop us) ≤ S1) (b2 : holderConst α Gam (Bop us) ≤ S2)
    (hle : holderRegLoss α U Gam Lop Bop f g lr lb lrR lbR xr xb h ≤
      holderRegLoss α U Gam Lop Bop f g lr lb lrR lbR xr xb us) :
    let q := (S1 ^ 2 + S2 ^ 2).toReal
    1 / (mr : ℝ) * ∑ i, (Lop h (xr i) - f (xr i)) ^ 2 ≤ K3 * q / lr * t ∧
    1 / (mb : ℝ) * ∑ i, (Bop h (xb i) - g (xb i)) ^ 2 ≤ K3 * q / lb * t ∧
    holderConst α U (Lop h) ≤ ENNReal.ofReal (Real.sqrt (K3 * q / k1)) ∧
    holderConst α Gam (Bop h) ≤ ENNReal.ofReal (Real.sqrt (K3 * q / k2)) := by
  intro q
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have hQt : S1 ^ 2 + S2 ^ 2 ≠ ⊤ := by
    simp [ENNReal.pow_eq_top_iff, hS1.ne, hS2.ne]
  have hQ : S1 ^ 2 + S2 ^ 2 = ENNReal.ofReal q := (ENNReal.ofReal_toReal hQt).symm
  have hB : holderRegLoss α U Gam Lop Bop f g lr lb lrR lbR xr xb us ≤ ENNReal.ofReal (K3 * t * q) := by
    unfold holderRegLoss
    rw [hus, ENNReal.ofReal_zero, zero_add, ENNReal.ofReal_mul (by positivity), ← hQ, mul_add]
    gcongr
  have hh := hle.trans hB
  unfold holderRegLoss at hh
  have h1 : ENNReal.ofReal (pinnLossEmp Lop Bop f g lr lb xr xb h) ≤ ENNReal.ofReal (K3 * t * q) :=
    le_trans (le_add_right (le_add_right le_rfl)) hh
  have h2 : ENNReal.ofReal lrR * holderConst α U (Lop h) ^ 2 ≤ ENNReal.ofReal (K3 * t * q) :=
    le_trans (le_add_right (le_add_left le_rfl)) hh
  have h3 : ENNReal.ofReal lbR * holderConst α Gam (Bop h) ^ 2 ≤ ENNReal.ofReal (K3 * t * q) :=
    le_trans (le_add_left le_rfl) hh
  have h1' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  unfold pinnLossEmp at h1'
  have p1 : 0 ≤ lr / mr * ∑ i, (Lop h (xr i) - f (xr i)) ^ 2 := by positivity
  have p2 : 0 ≤ lb / mb * ∑ i, (Bop h (xb i) - g (xb i)) ^ 2 := by positivity
  have gen : ∀ (k w : ℝ) (H : ENNReal), 0 < k → k * t ≤ w → ENNReal.ofReal w * H ^ 2 ≤ ENNReal.ofReal (K3 * t * q) →
      H ≤ ENNReal.ofReal (Real.sqrt (K3 * q / k)) := by
    intro k w H hk hw hH
    by_contra hcon
    push Not at hcon
    have a1 := ENNReal.pow_lt_pow_left (n := 2) (two_ne_zero) hcon
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)] at a1
    have a2 : ENNReal.ofReal (k * t) * ENNReal.ofReal (K3 * q / k) < ENNReal.ofReal (k * t) * H ^ 2 :=
      ENNReal.mul_lt_mul_right (by simpa using by positivity) ENNReal.ofReal_ne_top a1
    rw [← ENNReal.ofReal_mul (by positivity)] at a2
    have a3 : k * t * (K3 * q / k) = K3 * t * q := by field_simp
    rw [a3] at a2
    have a4 : ENNReal.ofReal (k * t) * H ^ 2 ≤ ENNReal.ofReal w * H ^ 2 := by gcongr
    exact absurd (a4.trans hH) (not_le.mpr a2)
  refine ⟨?_, ?_, gen k1 lrR _ hk1 w1 h2, gen k2 lbR _ hk2 w2 h3⟩
  · have : 1 / (mr : ℝ) * ∑ i, (Lop h (xr i) - f (xr i)) ^ 2 = (lr / mr * ∑ i, (Lop h (xr i) - f (xr i)) ^ 2) / lr := by
      field_simp
    rw [this, div_le_iff₀ hlr]
    have e : K3 * q / lr * t * lr = K3 * t * q := by field_simp
    rw [e]; linarith
  · have : 1 / (mb : ℝ) * ∑ i, (Bop h (xb i) - g (xb i)) ^ 2 = (lb / mb * ∑ i, (Bop h (xb i) - g (xb i)) ^ 2) / lb := by
      field_simp
    rw [this, div_le_iff₀ hlb]
    have e : K3 * q / lb * t * lb = K3 * t * q := by field_simp
    rw [e]; linarith

lemma hold_le {S : Set (Rd d)} {f : Rd d → ℝ} {α r : ℝ} (hr : 0 ≤ r)
    (h : holderConst α S f ≤ ENNReal.ofReal r) :
    ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ r * ‖x - y‖ ^ α := by
  intro x hx y hy
  have := hold_bd (lt_of_le_of_lt h ENNReal.ofReal_lt_top) x hx y hy
  refine this.trans ?_
  gcongr
  exact ENNReal.toReal_le_of_le_ofReal hr h

end E10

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

section E12
theorem goal {d : ℕ} (hd : 2 ≤ d) (U : Set (Rd d))
    (μr μb : Measure (Rd d)) (cr Cr cb Cb : ℝ)
    (hA1 : DataDistAssumption U (frontier U) μr μb cr Cr cb Cb)
    (α : ℝ) (a : Fin d → Fin d → Rd d → ℝ) (b c : Fin d → Rd d → ℝ) (e f g : Rd d → ℝ)
    (lam0 Lam v : ℝ) (hA3 : EllipticAssumption α U a b c e f g lam0 Lam v)
    (hct : ∀ x ∈ U, ctilde b e x ≤ 0)
    (lr lb : ℝ) (hl : 0 < lr ∧ 0 < lb) (mb : ℕ → ℕ) (hmb : ∀ m, 1 ≤ mb m)
    (hrate : ∃ K : ℝ, ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ K * (mb m : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)))
    (hrate' : ∃ K : ℝ, ∀ m : ℕ, 1 ≤ m → (mb m : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)) ≤ K * m)
    (lrR lbR : ℕ → ℝ) (hR : RegWeightCondition d α lr lb cr Cr cb Cb mb lrR lbR)
    {Smp : Type*} [MeasurableSpace Smp] (P : Measure Smp) [IsProbabilityMeasure P]
    (XR : ∀ m : ℕ, Smp → Fin m → Rd d) (XB : ∀ m : ℕ, Smp → Fin (mb m) → Rd d)
    (hX : IsIIDSampling P μr μb mb XR XB)
    (σ : ℝ → ℝ) (hσ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) σ) (H : ℕ → Smp → Set (Rd d → ℝ))
    (hA2 : NetClassAssumption σ 2 α U (frontier U) (ellipticOp a b c e) id f g lr lb mb XR XB H)
    (h : ℕ → Smp → Rd d → ℝ)
    (hmin : ∀ m : ℕ, 1 ≤ m → ∀ ω, h m ω ∈ H m ω ∧ ∀ h' ∈ H m ω,
      holderRegLoss α U (frontier U) (ellipticOp a b c e) id f g lr lb (lrR m) (lbR m)
          (XR m ω) (XB m ω) (h m ω) ≤
        holderRegLoss α U (frontier U) (ellipticOp a b c e) id f g lr lb (lrR m) (lbR m)
          (XR m ω) (XB m ω) h') :
    (∃ u, IsClassicalSol U a b c e f g u ∧
      ∀ w, IsClassicalSol U a b c e f g w → Set.EqOn w u (closure U)) ∧
    ∀ u, IsClassicalSol U a b c e f g u →
      ∀ᵐ ω ∂P, TendstoUniformlyOn (fun m => h m ω) u atTop U := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨⟨hdom, -⟩, hGc, hGf, hμr, hμb, -, -, hcr, hCr, hcb, hCb, hpr, hpb, -, -⟩ := hA1
  obtain ⟨⟨L, S⟩, hop⟩ := sys_of hdom hA3 hct
  have hsol : ∀ u, IsClassicalSol U a b c e f g u ↔ Sol U a (btilde a b c) (ctilde b e) f g u :=
    fun u => sol_iff S.op hop
  set B := btilde a b c
  set C := ctilde b e
  obtain ⟨-, -, hfH, hgH, hnet, hus⟩ := hA2
  obtain ⟨Kf, hKf0, -, hKf⟩ := hol0 hfH
  obtain ⟨Kg, hKg0, -, hKg⟩ := hol0 hgH
  obtain ⟨t, k1, k2, K3, ht, hk1, hk2, hK3, hw⟩ := weights hd S.h0 hl.1 hl.2 hcr hCr hcb hCb hmb hrate hrate' hR
  obtain ⟨cm, hcm0, hcm⟩ := mb_lower hd hmb hrate
  -- regularity of the minimizers
  have rc2 : ∀ m : ℕ, 1 ≤ m → ∀ ω, ∀ x ∈ U, ContDiffAt ℝ 2 (h m ω) x := fun m hm ω x hx =>
    (hnet m ω _ (hmin m hm ω).1).2.1.1.contDiffAt (S.op.mem_nhds hx)
  have rcc : ∀ m : ℕ, 1 ≤ m → ∀ ω, ContinuousOn (h m ω) (closure U) := fun m hm ω =>
    (hnet m ω _ (hmin m hm ω).1).2.2.1.1.continuousOn
  have rLH : ∀ m : ℕ, 1 ≤ m → ∀ ω, LH α U (h m ω) := by
    intro m hm ω x0 hx0
    obtain ⟨K, hK⟩ := hol2 S.op (hnet m ω _ (hmin m hm ω).1).2.1
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp S.op x0 hx0
    exact ⟨r, hr, K, fun z hz z' hz' => hK z (hb hz) z' (hb hz')⟩
  -- laws of the samples
  have lawR : ∀ m, 1 ≤ m → ∀ A, MeasurableSet A → P {ω | XR m ω ∈ A} ≤ (Measure.pi fun _ : Fin m => μr) A := by
    intro m hm A hA
    obtain ⟨h1, h2⟩ := hX m hm
    have := congrArg (fun ν => ν (A ×ˢ Set.univ)) h2
    simp only [Measure.prod_prod, measure_univ, mul_one] at this
    rw [Measure.map_apply_of_aemeasurable h1 (hA.prod MeasurableSet.univ)] at this
    rw [← this]
    exact measure_mono fun ω hω => ⟨hω, trivial⟩
  have lawB : ∀ m, 1 ≤ m → ∀ A, MeasurableSet A → P {ω | XB m ω ∈ A} ≤ (Measure.pi fun _ : Fin (mb m) => μb) A := by
    intro m hm A hA
    obtain ⟨h1, h2⟩ := hX m hm
    have := congrArg (fun ν => ν (Set.univ ×ˢ A)) h2
    simp only [Measure.prod_prod, measure_univ, one_mul] at this
    rw [Measure.map_apply_of_aemeasurable h1 (MeasurableSet.univ.prod hA)] at this
    rw [← this]
    exact measure_mono fun ω hω => ⟨trivial, hω⟩
  have fr1 := freq hcr hd1 hpr P (N := fun m => m) (c' := 1) one_pos (fun m hm => by
    have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
    rw [one_mul, Real.sqrt_le_left (by positivity)]; nlinarith) XR lawR
  have fr2 := freq hcb (by omega : 1 ≤ d - 1) hpb P (N := mb) hcm0 hcm XB lawB
  have good : ∀ᵐ ω ∂P, (∀ e' : ℝ, 0 < e' → ∀ᶠ m in atTop, ∀ x ∈ U, |ellipticOp a b c e (h m ω) x - f x| ≤ e') ∧
      (∀ e' : ℝ, 0 < e' → ∀ᶠ m in atTop, ∀ x ∈ frontier U, |h m ω x - g x| ≤ e') ∧
      ∃ H' : ℝ, 0 ≤ H' ∧ ∀ m : ℕ, 1 ≤ m → ∀ x ∈ U, ∀ y ∈ U,
        |ellipticOp a b c e (h m ω) x - ellipticOp a b c e (h m ω) y| ≤ H' * ‖x - y‖ ^ α := by
    filter_upwards [fr1, fr2] with ω h1 h2
    obtain ⟨us, us1, us2, us3⟩ := hus ω
    have cons := fun (m : ℕ) (hm : 1 ≤ m) => loss_conseq (α := α) (U := U) (Gam := frontier U)
      (Lop := ellipticOp a b c e) (Bop := id) hl.1 hl.2 (hw m hm).1 hk1 hk2 hK3 (hw m hm).2.1 (hw m hm).2.2.1 (hw m hm).2.2.2.1
      (hw m hm).2.2.2.2 (us1 m hm).2 us2 us3
      (le_iSup₂ (f := fun (m : ℕ) (_ : 1 ≤ m) => holderConst α U (ellipticOp a b c e (us m))) m hm)
      (le_iSup₂ (f := fun (m : ℕ) (_ : 1 ≤ m) => holderConst α (frontier U) (id (us m))) m hm)
      ((hmin m hm ω).2 (us m) (us1 m hm).1)
    set q := ((⨆ (m : ℕ) (_ : 1 ≤ m), holderConst α U (ellipticOp a b c e (us m))) ^ 2 +
      (⨆ (m : ℕ) (_ : 1 ≤ m), holderConst α (frontier U) (id (us m))) ^ 2).toReal with hq
    set r1 := Real.sqrt (K3 * q / k1)
    set r2 := Real.sqrt (K3 * q / k2)
    have hol1 : ∀ m : ℕ, 1 ≤ m → ∀ x ∈ U, ∀ y ∈ U,
        |ellipticOp a b c e (h m ω) x - ellipticOp a b c e (h m ω) y| ≤ r1 * ‖x - y‖ ^ α := fun m hm =>
      hold_le (Real.sqrt_nonneg _) (cons m hm).2.2.1
    have hol2 : ∀ m : ℕ, 1 ≤ m → ∀ x ∈ frontier U, ∀ y ∈ frontier U,
        |h m ω x - h m ω y| ≤ r2 * ‖x - y‖ ^ α := fun m hm =>
      hold_le (Real.sqrt_nonneg _) (cons m hm).2.2.2
    refine ⟨?_, ?_, r1, Real.sqrt_nonneg _, hol1⟩
    · refine unif_small (N := fun m => m) (x := fun m => XR m ω) (H := r1 + Kf) (α := α)
        (ε := fun m => K3 * q / lr * t m) (eventually_ge_atTop 1) h1 S.h0 (by positivity) ?_ ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with m hm x hx y hy
        have e1 : ellipticOp a b c e (h m ω) x - f x - (ellipticOp a b c e (h m ω) y - f y) =
          (ellipticOp a b c e (h m ω) x - ellipticOp a b c e (h m ω) y) - (f x - f y) := by ring
        rw [e1, add_mul]
        exact (abs_sub _ _).trans (add_le_add (hol1 m hm x hx y hy) (hKf x hx y hy))
      · simpa using ht.const_mul (K3 * q / lr)
      · filter_upwards [eventually_ge_atTop 1] with m hm using (cons m hm).1
    · refine unif_small (N := mb) (x := fun m => XB m ω) (H := r2 + Kg) (α := α)
        (ε := fun m => K3 * q / lb * t m) (Eventually.of_forall hmb) h2 S.h0 (by positivity) ?_ ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with m hm x hx y hy
        have e1 : h m ω x - g x - (h m ω y - g y) = (h m ω x - h m ω y) - (g x - g y) := by ring
        rw [e1, add_mul]
        exact (abs_sub _ _).trans (add_le_add (hol2 m hm x hx y hy) (hKg x hx y hy))
      · simpa using ht.const_mul (K3 * q / lb)
      · filter_upwards [eventually_ge_atTop 1] with m hm using (cons m hm).2.1
  constructor
  · obtain ⟨ω, g1, g2, H', hH', g3⟩ := good.exists
    have hsh : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
    obtain ⟨u, hu, -⟩ := exists_of_approx S hd1 (f := f) (g := g) (us := fun n => h (n + 1) ω)
      (fun n => rc2 (n + 1) (by omega) ω) (fun n => rcc (n + 1) (by omega) ω) (fun n => rLH (n + 1) (by omega) ω)
      (fun ε hε => (hsh.eventually (g1 ε hε)).mono fun n hn x hx => by
        rw [← hop _ x hx (rc2 (n + 1) (by omega) ω x hx)]; exact hn x hx)
      (fun ε hε => hsh.eventually (g2 ε hε)) hH'
      (fun n x hx y hy => by
        rw [← hop _ x hx (rc2 (n + 1) (by omega) ω x hx), ← hop _ y hy (rc2 (n + 1) (by omega) ω y hy)]
        exact g3 (n + 1) (by omega) x hx y hy)
    exact ⟨u, (hsol u).mpr hu, fun w hw => Sol.unique S hd1 hu ((hsol w).mp hw)⟩
  · intro u hu
    filter_upwards [good] with ω hω
    refine (conv_to_sol S hd1 ((hsol u).mp hu) (us := fun m => h m ω) ?_ ?_ ?_ hω.2.1).mono subset_closure
    · filter_upwards [eventually_ge_atTop 1] with m hm using rc2 m hm ω
    · filter_upwards [eventually_ge_atTop 1] with m hm using rcc m hm ω
    · intro ε hε
      filter_upwards [hω.1 ε hε, eventually_ge_atTop 1] with m hm hm1 x hx
      rw [← hop _ x hx (rc2 m hm1 ω x hx)]; exact hm x hx

end E12

end Eo6

open PINNConvergence

theorem solution {d : ℕ} (hd : 2 ≤ d) (U : Set (Rd d))
    (μr μb : Measure (Rd d)) (cr Cr cb Cb : ℝ)
    (hA1 : DataDistAssumption U (frontier U) μr μb cr Cr cb Cb)
    (α : ℝ) (a : Fin d → Fin d → Rd d → ℝ) (b c : Fin d → Rd d → ℝ) (e f g : Rd d → ℝ)
    (lam0 Lam v : ℝ) (hA3 : EllipticAssumption α U a b c e f g lam0 Lam v)
    (hct : ∀ x ∈ U, ctilde b e x ≤ 0)
    (lr lb : ℝ) (hl : 0 < lr ∧ 0 < lb) (mb : ℕ → ℕ) (hmb : ∀ m, 1 ≤ mb m)
    (hrate : ∃ K : ℝ, ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ K * (mb m : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)))
    (hrate' : ∃ K : ℝ, ∀ m : ℕ, 1 ≤ m → (mb m : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)) ≤ K * m)
    (lrR lbR : ℕ → ℝ) (hR : RegWeightCondition d α lr lb cr Cr cb Cb mb lrR lbR)
    {Smp : Type*} [MeasurableSpace Smp] (P : Measure Smp) [IsProbabilityMeasure P]
    (XR : ∀ m : ℕ, Smp → Fin m → Rd d) (XB : ∀ m : ℕ, Smp → Fin (mb m) → Rd d)
    (hX : IsIIDSampling P μr μb mb XR XB)
    (σ : ℝ → ℝ) (hσ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) σ) (H : ℕ → Smp → Set (Rd d → ℝ))
    (hA2 : NetClassAssumption σ 2 α U (frontier U) (ellipticOp a b c e) id f g lr lb mb XR XB H)
    (h : ℕ → Smp → Rd d → ℝ)
    (hmin : ∀ m : ℕ, 1 ≤ m → ∀ ω, h m ω ∈ H m ω ∧ ∀ h' ∈ H m ω,
      holderRegLoss α U (frontier U) (ellipticOp a b c e) id f g lr lb (lrR m) (lbR m)
          (XR m ω) (XB m ω) (h m ω) ≤
        holderRegLoss α U (frontier U) (ellipticOp a b c e) id f g lr lb (lrR m) (lbR m)
          (XR m ω) (XB m ω) h') :
    (∃ u, IsClassicalSol U a b c e f g u ∧
      ∀ w, IsClassicalSol U a b c e f g w → Set.EqOn w u (closure U)) ∧
    ∀ u, IsClassicalSol U a b c e f g u →
      ∀ᵐ ω ∂P, TendstoUniformlyOn (fun m => h m ω) u atTop U :=
  Eo6.goal hd U μr μb cr Cr cb Cb hA1 α a b c e f g lam0 Lam v hA3 hct lr lb hl mb hmb hrate hrate' lrR lbR hR
    P XR XB hX σ hσ H hA2 h hmin
