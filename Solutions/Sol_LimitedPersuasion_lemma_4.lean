import Mathlib
import Definitions.Def_LimitedPersuasion_PointCollection

open LimitedPersuasion

set_option linter.unusedSectionVars false

namespace LP4Aux

variable {T : Type*} [Fintype T] [DecidableEq T] {n k : ℕ}

theorem hull_weights (I : Instance T n) (C : Finset T) (x : ℝ × ℝ)
    (hx : x ∈ convexHull ℝ (I.pts C)) :
    ∃ w : T → ℝ, (∀ c, 0 ≤ w c) ∧ ∑ c ∈ C, w c = 1 ∧
      ∑ c ∈ C, w c • (I.ρ c, I.ξ c) = x := by
  have hsub : convexHull ℝ ((fun t => (I.ρ t, I.ξ t)) '' (C : Set T)) ⊆
      {x | ∃ w : T → ℝ, (∀ c, 0 ≤ w c) ∧ ∑ c ∈ C, w c = 1 ∧
        ∑ c ∈ C, w c • (I.ρ c, I.ξ c) = x} := by
    apply convexHull_min
    · intro y hy
      obtain ⟨c, hc, rfl⟩ := hy
      have hc' : c ∈ C := Finset.mem_coe.1 hc
      refine ⟨fun t => if t = c then 1 else 0, fun t => by by_cases h : t = c <;> simp [h], ?_, ?_⟩
      · simp [hc']
      · simp [ite_smul, hc']
    · intro y1 hy1 y2 hy2 a b ha hb hab
      obtain ⟨w1, h1, s1, rfl⟩ := hy1
      obtain ⟨w2, h2, s2, rfl⟩ := hy2
      refine ⟨fun t => a * w1 t + b * w2 t, fun t => ?_, ?_, ?_⟩
      · have := h1 t; have := h2 t; positivity
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, s1, s2, mul_one, hab]
      · simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
  exact hsub hx

noncomputable def lam (I : Instance T n) (P : Finset T → ℝ × ℝ) (C : Finset T) : T → ℝ := by
  classical
  exact if h : ∃ w : T → ℝ, (∀ c, 0 ≤ w c) ∧ ∑ c ∈ C, w c = 1 ∧
      ∑ c ∈ C, w c • (I.ρ c, I.ξ c) = P C then h.choose else fun _ => 1 / (C.card : ℝ)

theorem lam_nonneg (I : Instance T n) (P : Finset T → ℝ × ℝ) (C : Finset T) (t : T) :
    0 ≤ lam I P C t := by
  unfold lam
  split_ifs with h
  · exact h.choose_spec.1 t
  · positivity

theorem lam_sum (I : Instance T n) (P : Finset T → ℝ × ℝ) (C : Finset T) (hC : C.Nonempty) :
    ∑ c ∈ C, lam I P C c = 1 := by
  unfold lam
  split_ifs with h
  · exact h.choose_spec.2.1
  · rw [Finset.sum_const, nsmul_eq_mul]
    have : (C.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 hC).ne'
    rw [mul_one_div_cancel this]

theorem lam_pt (I : Instance T n) (P : Finset T → ℝ × ℝ) (C : Finset T)
    (h : ∃ w : T → ℝ, (∀ c, 0 ≤ w c) ∧ ∑ c ∈ C, w c = 1 ∧
      ∑ c ∈ C, w c • (I.ρ c, I.ξ c) = P C) :
    ∑ c ∈ C, lam I P C c • (I.ρ c, I.ξ c) = P C := by
  unfold lam
  rw [dif_pos h]
  exact h.choose_spec.2.2

noncomputable def phi (I : Instance T n) (hkn : k ≤ n) (P : Finset T → ℝ × ℝ) :
    (Fin n → T) → Fin k → ℝ := fun θ j => by
  classical
  exact if Function.Injective (fun m : Fin k => θ (Fin.castLE hkn m)) then
    lam I P (typesK hkn θ) (θ (Fin.castLE hkn j)) else 1 / (k : ℝ)

theorem phi_nonneg (I : Instance T n) (hkn : k ≤ n) (P : Finset T → ℝ × ℝ)
    (θ : Fin n → T) (j : Fin k) : 0 ≤ phi I hkn P θ j := by
  unfold phi
  split_ifs
  · exact lam_nonneg _ _ _ _
  · positivity

theorem sum_typesK {M : Type*} [AddCommMonoid M] (hkn : k ≤ n) (θ : Fin n → T)
    (hinj : Function.Injective (fun m : Fin k => θ (Fin.castLE hkn m))) (f : T → M) :
    ∑ m : Fin k, f (θ (Fin.castLE hkn m)) = ∑ c ∈ typesK hkn θ, f c := by
  unfold typesK
  rw [Finset.sum_image (fun x _ y _ h => hinj h)]

theorem typesK_nonempty (hk : 0 < k) (hkn : k ≤ n) (θ : Fin n → T) :
    (typesK hkn θ).Nonempty := by
  unfold typesK
  exact ⟨θ (Fin.castLE hkn ⟨0, hk⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

theorem phi_sum (I : Instance T n) (hk : 0 < k) (hkn : k ≤ n) (P : Finset T → ℝ × ℝ)
    (θ : Fin n → T) : ∑ j, phi I hkn P θ j = 1 := by
  unfold phi
  split_ifs with hinj
  · rw [sum_typesK hkn θ hinj (lam I P (typesK hkn θ))]
    exact lam_sum I P _ (typesK_nonempty hk hkn θ)
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    rw [mul_one_div_cancel this]

theorem phi_isScheme (I : Instance T n) (hk : 0 < k) (hkn : k ≤ n) (P : Finset T → ℝ × ℝ) :
    IsScheme (phi I hkn P) :=
  ⟨fun θ j => phi_nonneg I hkn P θ j, fun θ => phi_sum I hk hkn P θ⟩

theorem typesK_comp (hkn : k ≤ n) (θ : Fin n → T) (π : Equiv.Perm (Fin n))
    (τ : Equiv.Perm (Fin k)) (h : ∀ m, π (Fin.castLE hkn m) = Fin.castLE hkn (τ m)) :
    typesK hkn (θ ∘ π) = typesK hkn θ := by
  unfold typesK
  ext t
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, h]
  constructor
  · rintro ⟨m, rfl⟩; exact ⟨τ m, rfl⟩
  · rintro ⟨m, rfl⟩; exact ⟨τ.symm m, by simp⟩

theorem phi_comp (I : Instance T n) (hkn : k ≤ n) (P : Finset T → ℝ × ℝ) (θ : Fin n → T)
    (π : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin k))
    (h : ∀ m, π (Fin.castLE hkn m) = Fin.castLE hkn (τ m)) (m : Fin k) :
    phi I hkn P (θ ∘ π) m = phi I hkn P θ (τ m) := by
  have hfun : (fun m : Fin k => (θ ∘ π) (Fin.castLE hkn m)) =
      (fun m : Fin k => θ (Fin.castLE hkn m)) ∘ τ := by
    funext m; simp [h]
  have hinj : Function.Injective (fun m : Fin k => (θ ∘ π) (Fin.castLE hkn m)) ↔
      Function.Injective (fun m : Fin k => θ (Fin.castLE hkn m)) := by
    rw [hfun]; exact EquivLike.injective_comp τ _
  unfold phi
  by_cases hI : Function.Injective (fun m : Fin k => θ (Fin.castLE hkn m))
  · rw [if_pos (hinj.2 hI), if_pos hI, typesK_comp hkn θ π τ h]
    simp [h]
  · rw [if_neg (fun h' => hI (hinj.1 h')), if_neg hI]

theorem sum_comp_perm (I : Instance T n) (hsym : I.IsSymmetric) (π : Equiv.Perm (Fin n))
    (F : (Fin n → T) → ℝ) : ∑ θ, I.q θ * F θ = ∑ θ, I.q θ * F (θ ∘ π) := by
  let e : (Fin n → T) ≃ (Fin n → T) :=
    ⟨fun θ => θ ∘ π, fun θ => θ ∘ π.symm, fun θ => by funext i; simp,
      fun θ => by funext i; simp⟩
  symm
  calc ∑ θ, I.q θ * F (θ ∘ π) = ∑ θ, I.q (e θ) * F (e θ) := by
        refine Finset.sum_congr rfl (fun θ _ => ?_)
        show I.q θ * F (θ ∘ π) = I.q (θ ∘ π) * F (θ ∘ π)
        rw [hsym π θ]
    _ = ∑ θ, I.q θ * F θ := Equiv.sum_comp e (fun θ => I.q θ * F θ)

theorem w_perm (I : Instance T n) (hsym : I.IsSymmetric) (hkn : k ≤ n) (P : Finset T → ℝ × ℝ)
    (π : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin k))
    (h : ∀ m, π (Fin.castLE hkn m) = Fin.castLE hkn (τ m)) (m : Fin k) (i : Fin n) :
    I.w (phi I hkn P) m i = I.w (phi I hkn P) (τ m) (π i) := by
  unfold Instance.w
  simp_rw [mul_assoc]
  rw [sum_comp_perm I hsym π]
  refine Finset.sum_congr rfl (fun θ _ => ?_)
  rw [phi_comp I hkn P θ π τ h m]
  rfl

theorem J_perm (I : Instance T n) (hsym : I.IsSymmetric) (hkn : k ≤ n) (P : Finset T → ℝ × ℝ)
    (π : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin k))
    (h : ∀ m, π (Fin.castLE hkn m) = Fin.castLE hkn (τ m)) (t : T) (i : Fin n) (m : Fin k) :
    I.J (phi I hkn P) t i m = I.J (phi I hkn P) t (π i) (τ m) := by
  unfold Instance.J
  simp_rw [mul_assoc]
  rw [sum_comp_perm I hsym π]
  refine Finset.sum_congr rfl (fun θ _ => ?_)
  rw [phi_comp I hkn P θ π τ h m]
  rfl

theorem Pσ_perm (I : Instance T n) (hsym : I.IsSymmetric) (hkn : k ≤ n) (P : Finset T → ℝ × ℝ)
    (π : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin k))
    (h : ∀ m, π (Fin.castLE hkn m) = Fin.castLE hkn (τ m)) (m : Fin k) :
    I.Pσ (phi I hkn P) m = I.Pσ (phi I hkn P) (τ m) := by
  unfold Instance.Pσ
  rw [sum_comp_perm I hsym π]
  refine Finset.sum_congr rfl (fun θ _ => ?_)
  rw [phi_comp I hkn P θ π τ h m]

theorem swap_compat (hkn : k ≤ n) (a b : Fin k) (m : Fin k) :
    Equiv.swap (Fin.castLE hkn a) (Fin.castLE hkn b) (Fin.castLE hkn m) =
      Fin.castLE hkn (Equiv.swap a b m) :=
  (Fin.castLE_injective hkn).swap_apply a b m

theorem swap_out_compat (hkn : k ≤ n) (i i' : Fin n) (hi : k ≤ (i : ℕ)) (hi' : k ≤ (i' : ℕ))
    (m : Fin k) :
    Equiv.swap i i' (Fin.castLE hkn m) = Fin.castLE hkn ((Equiv.refl (Fin k)) m) := by
  have hm := m.isLt
  have h1 : Fin.castLE hkn m ≠ i := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have h2 : Fin.castLE hkn m ≠ i' := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; rfl

theorem swap_fix_out (hkn : k ≤ n) (j j' : Fin k) (i : Fin n) (hi : k ≤ (i : ℕ)) :
    Equiv.swap (Fin.castLE hkn j) (Fin.castLE hkn j') i = i := by
  have hj := j.isLt
  have hj' := j'.isLt
  apply Equiv.swap_apply_of_ne_of_ne
  · intro h; have := congrArg Fin.val h; simp at this; omega
  · intro h; have := congrArg Fin.val h; simp at this; omega

theorem phi_symm (I : Instance T n) (hk : 0 < k) (hkn : k ≤ n) (hsym : I.IsSymmetric)
    (P : Finset T → ℝ × ℝ) : I.IsSymmetricScheme hkn (phi I hkn P) := by
  have hP : ∀ j j' : Fin k, I.Pσ (phi I hkn P) j = I.Pσ (phi I hkn P) j' := by
    intro j j'
    rw [Pσ_perm I hsym hkn P _ _ (swap_compat hkn j j') j, Equiv.swap_apply_left]
  refine ⟨phi_isScheme I hk hkn P, ?_, ?_, ?_⟩
  · intro t j j'
    have e1 : I.J (phi I hkn P) t (Fin.castLE hkn j) j =
        I.J (phi I hkn P) t (Fin.castLE hkn j') j' := by
      rw [J_perm I hsym hkn P _ _ (swap_compat hkn j j') t (Fin.castLE hkn j) j,
        swap_compat hkn j j' j, Equiv.swap_apply_left]
    rw [e1, hP j j']
  · intro t i j i' j' hij hij'
    have e1 : I.J (phi I hkn P) t (Fin.castLE hkn i) j =
        I.J (phi I hkn P) t (Fin.castLE hkn (Equiv.swap j j' i)) j' := by
      rw [J_perm I hsym hkn P _ _ (swap_compat hkn j j') t (Fin.castLE hkn i) j,
        swap_compat hkn j j' i, Equiv.swap_apply_left]
    have hne : Equiv.swap j j' i ≠ j' := by
      rw [Ne, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]; exact hij
    have e2 : I.J (phi I hkn P) t (Fin.castLE hkn (Equiv.swap j j' i)) j' =
        I.J (phi I hkn P) t (Fin.castLE hkn i') j' := by
      rw [J_perm I hsym hkn P _ _ (swap_compat hkn (Equiv.swap j j' i) i') t
          (Fin.castLE hkn (Equiv.swap j j' i)) j',
        swap_compat hkn (Equiv.swap j j' i) i' (Equiv.swap j j' i), Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (Ne.symm hne) (Ne.symm hij')]
    rw [e1, e2, hP j j']
  · intro t i i' j j' hi hi'
    have e1 : I.J (phi I hkn P) t i j = I.J (phi I hkn P) t i j' := by
      rw [J_perm I hsym hkn P _ _ (swap_compat hkn j j') t i j, swap_fix_out hkn j j' i hi,
        Equiv.swap_apply_left]
    have e2 : I.J (phi I hkn P) t i j' = I.J (phi I hkn P) t i' j' := by
      rw [J_perm I hsym hkn P _ _ (swap_out_compat hkn i i' hi hi') t i j',
        Equiv.swap_apply_left, Equiv.refl_apply]
    rw [e1, e2, hP j j']

theorem qC_ne (I : Instance T n) (hkn : k ≤ n) (θ : Fin n → T) (hθ : I.q θ ≠ 0) :
    I.qC hkn (typesK hkn θ) ≠ 0 := by
  unfold Instance.qC
  have h1 : I.q θ ≤ ∑ θ' ∈ Finset.univ.filter (fun θ' => typesK hkn θ' = typesK hkn θ),
      I.q θ' :=
    Finset.single_le_sum (f := I.q) (fun θ' _ => I.q_nonneg θ') (by simp)
  have h2 : 0 < I.q θ := lt_of_le_of_ne (I.q_nonneg θ) (Ne.symm hθ)
  exact (lt_of_lt_of_le h2 h1).ne'

theorem point_sum (I : Instance T n) (hkn : k ≤ n) (hdist : I.DistinctTypes)
    (P : Finset T → ℝ × ℝ) (hPC : I.IsPointCollection hkn P)
    (θ : Fin n → T) (hθ : I.q θ ≠ 0) :
    ∑ m : Fin k, phi I hkn P θ m • (I.ρ (θ (Fin.castLE hkn m)), I.ξ (θ (Fin.castLE hkn m))) =
      P (typesK hkn θ) := by
  have hinj : Function.Injective (fun m : Fin k => θ (Fin.castLE hkn m)) :=
    (hdist θ hθ).comp (Fin.castLE_injective hkn)
  have hphi : ∀ m, phi I hkn P θ m = lam I P (typesK hkn θ) (θ (Fin.castLE hkn m)) := by
    intro m; unfold phi; rw [if_pos hinj]
  simp_rw [hphi]
  refine (sum_typesK hkn θ hinj
    (fun c => lam I P (typesK hkn θ) c • (I.ρ c, I.ξ c))).trans ?_
  exact lam_pt I P _ (hull_weights I _ _ (hPC _ (qC_ne I hkn θ hθ)))

theorem fiber_sum (I : Instance T n) (hkn : k ≤ n) (g : Finset T → ℝ) :
    ∑ θ, I.q θ * g (typesK hkn θ) = ∑ C, I.qC hkn C * g C := by
  rw [← Finset.sum_fiberwise Finset.univ (typesK hkn) (fun θ => I.q θ * g (typesK hkn θ))]
  refine Finset.sum_congr rfl (fun C _ => ?_)
  unfold Instance.qC
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun θ hθ => ?_)
  rw [(Finset.mem_filter.1 hθ).2]

theorem follow_eq (I : Instance T n) (hkn : k ≤ n) (hdist : I.DistinctTypes)
    (P : Finset T → ℝ × ℝ) (hPC : I.IsPointCollection hkn P) :
    I.followS (phi I hkn P) (Fin.castLE hkn) = I.uSP hkn P ∧
    I.followR (phi I hkn P) (Fin.castLE hkn) = I.uRP hkn P := by
  have keyS : ∀ θ, I.q θ * ∑ m : Fin k, phi I hkn P θ m * I.ξ (θ (Fin.castLE hkn m)) =
      I.q θ * (P (typesK hkn θ)).2 := by
    intro θ
    by_cases hθ : I.q θ = 0
    · simp [hθ]
    · have := congrArg Prod.snd (point_sum I hkn hdist P hPC θ hθ)
      simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul] at this
      rw [this]
  have keyR : ∀ θ, I.q θ * ∑ m : Fin k, phi I hkn P θ m * I.ρ (θ (Fin.castLE hkn m)) =
      I.q θ * (P (typesK hkn θ)).1 := by
    intro θ
    by_cases hθ : I.q θ = 0
    · simp [hθ]
    · have := congrArg Prod.fst (point_sum I hkn hdist P hPC θ hθ)
      simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul] at this
      rw [this]
  constructor
  · unfold Instance.followS Instance.v
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    simp_rw [keyS]
    exact fiber_sum I hkn (fun C => (P C).2)
  · unfold Instance.followR Instance.w
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    simp_rw [keyR]
    exact fiber_sum I hkn (fun C => (P C).1)

theorem recPt_eq (I : Instance T n) (hkn : k ≤ n) (hdist : I.DistinctTypes)
    (P : Finset T → ℝ × ℝ) (hPC : I.IsPointCollection hkn P) (C : Finset T)
    (hC : I.qC hkn C ≠ 0) : I.recPt hkn (phi I hkn P) C = P C := by
  unfold Instance.recPt
  have hs : ∑ θ ∈ Finset.univ.filter (fun θ : Fin n → T => typesK hkn θ = C),
      I.q θ • ∑ j : Fin k, phi I hkn P θ j •
        (I.ρ (θ (Fin.castLE hkn j)), I.ξ (θ (Fin.castLE hkn j))) =
      ∑ θ ∈ Finset.univ.filter (fun θ : Fin n → T => typesK hkn θ = C), I.q θ • P C := by
    refine Finset.sum_congr rfl (fun θ hθ => ?_)
    by_cases hq : I.q θ = 0
    · simp [hq]
    · rw [point_sum I hkn hdist P hPC θ hq, (Finset.mem_filter.1 hθ).2]
  have hq : ∑ θ ∈ Finset.univ.filter (fun θ : Fin n → T => typesK hkn θ = C), I.q θ =
      I.qC hkn C := rfl
  rw [hs, ← Finset.sum_smul, smul_smul, hq, inv_mul_cancel₀ hC, one_smul]

theorem sum_w (I : Instance T n) (hk : 0 < k) (hkn : k ≤ n) (P : Finset T → ℝ × ℝ)
    (i : Fin n) : ∑ j : Fin k, I.w (phi I hkn P) j i = ∑ θ, I.q θ * I.ρ (θ i) := by
  unfold Instance.w
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun θ _ => ?_)
  rw [← Finset.sum_mul, ← Finset.mul_sum, phi_sum I hk hkn P θ, mul_one]

theorem prior_le [NeZero n] (I : Instance T n) (i : Fin n) :
    ∑ θ, I.q θ * I.ρ (θ i) ≤ I.rhoE := by
  unfold Instance.rhoE
  exact Finset.le_sup' (fun i : Fin n => ∑ θ, I.q θ * I.ρ (θ i)) (Finset.mem_univ i)

theorem phi_persuasive [NeZero n] (I : Instance T n) (hk : 2 ≤ k) (hkn : k ≤ n)
    (hsym : I.IsSymmetric) (hdist : I.DistinctTypes) (P : Finset T → ℝ × ℝ)
    (hPC : I.IsPointCollection hkn P) (hRE : I.rhoE ≤ I.uRP hkn P) :
    I.Persuasive (phi I hkn P) (Fin.castLE hkn) := by
  have hk0 : 0 < k := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hY : ∀ j j' : Fin k, I.w (phi I hkn P) j (Fin.castLE hkn j) =
      I.w (phi I hkn P) j' (Fin.castLE hkn j') := by
    intro j j'
    rw [w_perm I hsym hkn P _ _ (swap_compat hkn j j') j (Fin.castLE hkn j),
      swap_compat hkn j j' j, Equiv.swap_apply_left]
  intro σ i
  have hYk : (k : ℝ) * I.w (phi I hkn P) σ (Fin.castLE hkn σ) = I.uRP hkn P := by
    rw [← (follow_eq I hkn hdist P hPC).2]
    unfold Instance.followR
    rw [Finset.sum_congr rfl (fun j _ => hY j σ), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  by_cases hi : (i : ℕ) < k
  · obtain ⟨i0, rfl⟩ : ∃ i0 : Fin k, i = Fin.castLE hkn i0 := ⟨⟨i, hi⟩, Fin.ext (by simp)⟩
    by_cases h0 : i0 = σ
    · subst h0; exact le_refl _
    · have hZ : ∀ i1 : Fin k, i1 ≠ σ → I.w (phi I hkn P) σ (Fin.castLE hkn i1) =
          I.w (phi I hkn P) σ (Fin.castLE hkn i0) := by
        intro i1 h1
        rw [w_perm I hsym hkn P _ _ (swap_compat hkn i1 i0) σ (Fin.castLE hkn i1),
          swap_compat hkn i1 i0 i1, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne (Ne.symm h1) (Ne.symm h0)]
      have hX : ∑ i1 : Fin k, I.w (phi I hkn P) σ (Fin.castLE hkn i1) =
          I.w (phi I hkn P) σ (Fin.castLE hkn σ) +
            ((k : ℝ) - 1) * I.w (phi I hkn P) σ (Fin.castLE hkn i0) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ σ)]
        congr 1
        rw [Finset.sum_congr rfl (fun i1 hi1 => hZ i1 (Finset.ne_of_mem_erase hi1)),
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ σ), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      have hXeq : ∀ j j' : Fin k, ∑ i1 : Fin k, I.w (phi I hkn P) j (Fin.castLE hkn i1) =
          ∑ i1 : Fin k, I.w (phi I hkn P) j' (Fin.castLE hkn i1) := by
        intro j j'
        calc ∑ i1 : Fin k, I.w (phi I hkn P) j (Fin.castLE hkn i1)
            = ∑ i1 : Fin k, I.w (phi I hkn P) j' (Fin.castLE hkn (Equiv.swap j j' i1)) := by
              refine Finset.sum_congr rfl (fun i1 _ => ?_)
              rw [w_perm I hsym hkn P _ _ (swap_compat hkn j j') j (Fin.castLE hkn i1),
                swap_compat hkn j j' i1, Equiv.swap_apply_left]
          _ = ∑ i1 : Fin k, I.w (phi I hkn P) j' (Fin.castLE hkn i1) :=
              Equiv.sum_comp (Equiv.swap j j') (fun i1 => I.w (phi I hkn P) j' (Fin.castLE hkn i1))
      have hXk : (k : ℝ) * ∑ i1 : Fin k, I.w (phi I hkn P) σ (Fin.castLE hkn i1) ≤
          (k : ℝ) * I.rhoE := by
        calc (k : ℝ) * ∑ i1 : Fin k, I.w (phi I hkn P) σ (Fin.castLE hkn i1)
            = ∑ j : Fin k, ∑ i1 : Fin k, I.w (phi I hkn P) j (Fin.castLE hkn i1) := by
              rw [Finset.sum_congr rfl (fun j _ => hXeq j σ), Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = ∑ i1 : Fin k, ∑ θ, I.q θ * I.ρ (θ (Fin.castLE hkn i1)) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl (fun i1 _ => sum_w I hk0 hkn P _)
          _ ≤ ∑ _i1 : Fin k, I.rhoE := Finset.sum_le_sum (fun i1 _ => prior_le I _)
          _ = (k : ℝ) * I.rhoE := by simp
      rw [hX] at hXk
      have e3 : (k : ℝ) * I.rhoE ≤ (k : ℝ) * ((k : ℝ) * I.w (phi I hkn P) σ (Fin.castLE hkn σ)) := by
        rw [hYk]; exact mul_le_mul_of_nonneg_left hRE hkR.le
      have hfin : (k : ℝ) * ((k : ℝ) - 1) * I.w (phi I hkn P) σ (Fin.castLE hkn i0) ≤
          (k : ℝ) * ((k : ℝ) - 1) * I.w (phi I hkn P) σ (Fin.castLE hkn σ) := by
        nlinarith [hXk, e3]
      have hpos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) := by
        have : (2 : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith
      exact le_of_mul_le_mul_left hfin hpos
  · replace hi : k ≤ (i : ℕ) := not_lt.1 hi
    have hWeq : ∀ j : Fin k, I.w (phi I hkn P) j i = I.w (phi I hkn P) σ i := by
      intro j
      rw [w_perm I hsym hkn P _ _ (swap_compat hkn j σ) j i, swap_fix_out hkn j σ i hi,
        Equiv.swap_apply_left]
    have h1 : (k : ℝ) * I.w (phi I hkn P) σ i = ∑ θ, I.q θ * I.ρ (θ i) := by
      rw [← sum_w I hk0 hkn P i, Finset.sum_congr rfl (fun j _ => hWeq j), Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 := prior_le I i
    have h3 : (k : ℝ) * I.w (phi I hkn P) σ i ≤
        (k : ℝ) * I.w (phi I hkn P) σ (Fin.castLE hkn σ) := by linarith
    exact le_of_mul_le_mul_left h3 hkR

end LP4Aux

theorem solution {T : Type*} [Fintype T] [DecidableEq T] {n k : ℕ} [NeZero n]
    (I : Instance T n) (hk : 2 ≤ k) (hkn : k ≤ n) (hsym : I.IsSymmetric)
    (hdist : I.DistinctTypes) (s : ℝ) (P : Finset T → ℝ × ℝ) (hP : I.IsSPareto hkn s P) :
    ∃ φ : (Fin n → T) → Fin k → ℝ,
      I.IsSymmetricScheme hkn φ ∧ I.Persuasive φ (Fin.castLE hkn) ∧
        I.followS φ (Fin.castLE hkn) = I.uSP hkn P ∧
        ∀ C : Finset T, I.qC hkn C ≠ 0 → I.recPt hkn φ C = P C := by
  refine ⟨LP4Aux.phi I hkn P, LP4Aux.phi_symm I (by omega) hkn hsym P,
    LP4Aux.phi_persuasive I hk hkn hsym hdist P hP.2.1 hP.2.2.2,
    (LP4Aux.follow_eq I hkn hdist P hP.2.1).1, ?_⟩
  intro C hC
  exact LP4Aux.recPt_eq I hkn hdist P hP.2.1 C hC
