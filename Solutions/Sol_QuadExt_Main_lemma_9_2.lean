import Mathlib
import Definitions.Def_SSNonExt_TV
import Definitions.Def_QuadExt_Main_Sources
import Definitions.Def_QuadExt_Main_Closeness
import Definitions.Def_QuadExt_Main_Pure

open QuadExt.Main

namespace L92

lemma two_eq_zero : (2 : ZMod 2) = 0 := rfl

lemma mono_cases {σ : Type*} (m : σ →₀ ℕ) (hm : m.degree ≤ 2) :
    m = 0 ∨ (∃ i, m = Finsupp.single i 1) ∨ (∃ i j, m = Finsupp.single i 1 + Finsupp.single j 1) := by
  have step : ∀ m : σ →₀ ℕ, m ≠ 0 → ∃ i m', m = m' + Finsupp.single i 1 ∧ m'.degree + 1 = m.degree := by
    intro m hm0
    obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra h; push_neg at h; exact hm0 (Finsupp.ext h)
    refine ⟨i, m - Finsupp.single i 1, ?_, ?_⟩
    · rw [tsub_add_cancel_of_le]
      rw [Finsupp.single_le_iff]; omega
    · have hle : Finsupp.single i 1 ≤ m := by rw [Finsupp.single_le_iff]; omega
      conv_rhs => rw [← tsub_add_cancel_of_le hle]
      rw [map_add, Finsupp.degree_single]
  by_cases h0 : m = 0
  · exact Or.inl h0
  obtain ⟨i, m', rfl, hd⟩ := step m h0
  by_cases h1 : m' = 0
  · right; left; exact ⟨i, by simp [h1]⟩
  obtain ⟨j, m'', rfl, hd'⟩ := step m' h1
  have : m''.degree = 0 := by omega
  rw [Finsupp.degree_eq_zero_iff] at this
  subst this
  right; right; exact ⟨j, i, by simp⟩

/-- third difference in characteristic two -/
def Q3 {σ : Type*} (e : (σ → ZMod 2) → ZMod 2) : Prop :=
  ∀ x a b c, e (x + a + b + c) + e (x + a + b) + e (x + a + c) + e (x + b + c) +
    e (x + a) + e (x + b) + e (x + c) + e x = 0

lemma q3_mono {σ : Type*} (m : σ →₀ ℕ) (hm : m.degree ≤ 2) (c0 : ZMod 2) :
    Q3 (fun x : σ → ZMod 2 => MvPolynomial.eval x (MvPolynomial.monomial m c0)) := by
  intro x a b c
  simp only [MvPolynomial.eval_monomial]
  rcases mono_cases m hm with rfl | ⟨i, rfl⟩ | ⟨i, j, rfl⟩
  · simp only [Finsupp.prod_zero_index]
    linear_combination (4 * c0) * two_eq_zero
  · simp only [Finsupp.prod_single_index, pow_zero, pow_one, Pi.add_apply]
    linear_combination (4 * c0 * x i + 2 * c0 * (a i + b i + c i)) * two_eq_zero
  · rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add])]
    rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add])]
    rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add])]
    rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add])]
    rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add])]
    rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add])]
    rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add])]
    rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add])]
    simp only [Finsupp.prod_single_index, pow_zero, pow_one, Pi.add_apply]
    ring_nf
    reduce_mod_char

lemma q3_poly {σ : Type*} (p : MvPolynomial σ (ZMod 2)) (hp : p.totalDegree ≤ 2) :
    Q3 (fun x : σ → ZMod 2 => MvPolynomial.eval x p) := by
  intro x a b c
  conv_lhs => rw [p.as_sum]
  simp only [map_sum]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun v hv => ?_
  exact q3_mono v (le_trans (MvPolynomial.le_totalDegree hv) hp) _ x a b c


def Dd {σ : Type*} (e : (σ → ZMod 2) → ZMod 2) (y a b : σ → ZMod 2) : ZMod 2 :=
  e (y + a + b) + e (y + a) + e (y + b) + e y

lemma D_inv {σ : Type*} {e : (σ → ZMod 2) → ZMod 2} (h : Q3 e) (x d a b : σ → ZMod 2) :
    Dd e (x + d) a b = Dd e x a b := by
  unfold Dd
  have := h x a b d
  rw [show x + d + a + b = x + a + b + d by abel, show x + d + a = x + a + d by abel,
      show x + d + b = x + b + d by abel]
  linear_combination this - (e (x + a + b) + e (x + a) + e (x + b) + e x) * two_eq_zero

lemma S_eq {σ : Type*} (e : (σ → ZMod 2) → ZMod 2) (x a b c : σ → ZMod 2) :
    e (x + a + b + c) + e (x + a) + e (x + b) + e (x + c) =
      Dd e (x + a) b c + Dd e x a b + Dd e x a c := by
  unfold Dd
  linear_combination (-(e (x + a + b) + e (x + a + c) + e (x + a) + e x)) * two_eq_zero

lemma S_inv {σ : Type*} {e : (σ → ZMod 2) → ZMod 2} (h : Q3 e) (x y a b c : σ → ZMod 2) :
    e (x + a + b + c) + e (x + a) + e (x + b) + e (x + c) =
      e (y + a + b + c) + e (y + a) + e (y + b) + e (y + c) := by
  have hy : y = x + (y - x) := by abel
  rw [S_eq, S_eq e y, hy, show x + (y - x) + a = x + a + (y - x) by abel,
    D_inv h (x + a) (y - x) b c, D_inv h x (y - x) a b, D_inv h x (y - x) a c]

lemma quad_S {σ : Type} {n : ℕ} {f : (σ → ZMod 2) → (Fin n → ZMod 2)} (hf : IsQuadraticMap f)
    (x y a b c : σ → ZMod 2) :
    f (x + a + b + c) + f (x + a) + f (x + b) + f (x + c) =
      f (y + a + b + c) + f (y + a) + f (y + b) + f (y + c) := by
  funext i
  obtain ⟨p, hp, hpe⟩ := hf i
  simp only [Pi.add_apply, hpe]
  exact S_inv (q3_poly p hp) x y a b c

lemma v_add_self {σ : Type*} (v : σ → ZMod 2) : v + v = 0 := by
  funext i
  simp only [Pi.add_apply, Pi.zero_apply]
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (v i) with h | h <;> rw [h] <;> decide

lemma char2_eq {σ : Type*} (a s : σ → ZMod 2) (h : a + s = 0) : a = s := by
  calc a = a + s + s := by rw [add_assoc, v_add_self, add_zero]
    _ = s := by rw [h, zero_add]

def Aff3 {α β : Type*} [Add α] [Add β] (g : α → β) : Prop :=
  ∀ x y z, g (x + y + z) = g x + g y + g z

lemma isAffine_of_aff3 {σ τ : Type} (g : (σ → ZMod 2) → (τ → ZMod 2)) (h : Aff3 g) :
    IsAffineMap g := by
  have hadd : ∀ x y, g (x + y) + g 0 = (g x + g 0) + (g y + g 0) := by
    intro x y
    have := h x y 0
    rw [add_zero] at this
    rw [this]; abel
  refine ⟨(AddMonoidHom.mk' (fun x => g x + g 0) hadd).toZModLinearMap 2, g 0, fun x => ?_⟩
  simp only [AddMonoidHom.coe_toZModLinearMap, AddMonoidHom.mk'_apply]
  rw [add_assoc, v_add_self, add_zero]

lemma map_toReal {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (p : PMF α) (f : α → β)
    (b : β) : (p.map f b).toReal = ∑ a, if f a = b then (p a).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : f a = b
    · simp [h]
    · simp [h, Ne.symm h]
  · intro a _
    split_ifs
    · exact PMF.apply_ne_top p a
    · simp

lemma unifJ (s : ℕ) (c : Fin s → ZMod 2) :
    ((PMF.uniformOfFintype (Fin s → ZMod 2)) c).toReal = 1 / 2 ^ s := by
  simp [PMF.uniformOfFintype_apply, ZMod.card]

lemma src_apply {s n : ℕ} (G : (Fin s → ZMod 2) → (Fin n → ZMod 2)) (y : Fin n → ZMod 2) :
    ((source G) y).toReal = ((Finset.univ.filter (fun c => G c = y)).card : ℝ) / 2 ^ s := by
  rw [source, map_toReal]
  simp_rw [unif, unifJ]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  ring

lemma sum_toReal {β : Type*} [Fintype β] (p : PMF β) : ∑ a, (p a).toReal = 1 := by
  have := PMF.tsum_coe p
  rw [tsum_fintype] at this
  rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top p a), this]
  simp

lemma bind_toReal {α β : Type} [Fintype α] (p : PMF α) (F : α → PMF β) (b : β) :
    ((p.bind F) b).toReal = ∑ a, (p a).toReal * (F a b).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · simp [ENNReal.toReal_mul]
  · intro a _; exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

lemma abs_sub_le_add {β : Type*} [Fintype β] (P Q : PMF β) :
    ∑ x, |(P x).toReal - (Q x).toReal| ≤ 2 := by
  have h1 := sum_toReal P
  have h2 := sum_toReal Q
  have : ∑ x, |(P x).toReal - (Q x).toReal| ≤ ∑ x, ((P x).toReal + (Q x).toReal) :=
    Finset.sum_le_sum fun x _ => by
      have a1 : 0 ≤ (P x).toReal := ENNReal.toReal_nonneg
      have a2 : 0 ≤ (Q x).toReal := ENNReal.toReal_nonneg
      rw [abs_le]; constructor <;> linarith
  rw [Finset.sum_add_distrib] at this
  linarith

lemma tv_le_one {β : Type*} [Fintype β] (P Q : PMF β) : SSNonExt.TV P Q ≤ 1 := by
  unfold SSNonExt.TV IsingLTL.BeliefProp.tvDist
  have := abs_sub_le_add P Q
  linarith

lemma minEnt_lb {β : Type} [Fintype β] [Nonempty β] (P : PMF β) (M : ℝ)
    (hM : ∀ y, (P y).toReal ≤ M) (y0 : β) (hy0 : 0 < (P y0).toReal) :
    -Real.logb 2 M ≤ SSNonExt.minEntropy P := by
  unfold SSNonExt.minEntropy
  have hS : Finset.univ.sup' Finset.univ_nonempty (fun x => (P x).toReal) ≤ M :=
    Finset.sup'_le _ _ fun x _ => hM x
  have hSpos : 0 < Finset.univ.sup' Finset.univ_nonempty (fun x => (P x).toReal) :=
    lt_of_lt_of_le hy0 (Finset.le_sup' (fun x => (P x).toReal) (Finset.mem_univ y0))
  have := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hSpos hS
  linarith

lemma le_of_minEnt {β : Type} [Fintype β] [Nonempty β] (P : PMF β) (k : ℝ)
    (h : k ≤ SSNonExt.minEntropy P) (y : β) : (P y).toReal ≤ (2:ℝ) ^ (-k) := by
  unfold SSNonExt.minEntropy at h
  have hy : (P y).toReal ≤ Finset.univ.sup' Finset.univ_nonempty (fun x => (P x).toReal) :=
    Finset.le_sup' (fun x => (P x).toReal) (Finset.mem_univ y)
  rcases eq_or_lt_of_le (le_trans ENNReal.toReal_nonneg hy) with h0 | hpos
  · rw [← h0] at hy; exact hy.trans (by positivity)
  · have : Real.logb 2 (Finset.univ.sup' Finset.univ_nonempty (fun x => (P x).toReal)) ≤ -k := by
      linarith
    rw [Real.logb_le_iff_le_rpow (by norm_num) hpos] at this
    exact hy.trans this

end L92

open L92

theorem solution :
    ∀ A : ℝ, 0 < A → ∃ B : ℝ, 0 < B ∧
    ∀ (n k ℓ : ℕ) (ε q : ℝ) (f : (Fin (k + ℓ) → ZMod 2) → (Fin n → ZMod 2)),
      0 < ε → (ℓ : ℝ) ≤ A * Real.logb 2 (1 / ε) →
      IsQuadraticMap f → SmoothMinEntropyGE ε (source f) k → ¬ IsPure q f →
      CloseToMixture (B * ε) (source f) fun Q =>
        IsAffineSource Q ∧ q - B * Real.logb 2 (1 / ε) ≤ SSNonExt.minEntropy Q := by
  intro A hA
  refine ⟨A + 4, by linarith, ?_⟩
  intro n k ℓ ε q f hε hℓ hf hX hP
  classical
  unfold IsPure at hP
  rw [not_not] at hP
  obtain ⟨V, ⟨Lm, bv, hV⟩, hq⟩ := hP
  set Lg := Real.logb 2 (1 / ε) with hLg
  have hL0 : 0 ≤ Lg := by
    have : (0:ℝ) ≤ A * Lg := le_trans (Nat.cast_nonneg ℓ) hℓ
    by_contra hneg
    push_neg at hneg
    nlinarith
  have hqn : q ≤ n := by
    refine hq.trans ?_
    have := Submodule.finrank_le ((affineSpan (ZMod 2) (f '' (V : Set _))).direction)
    rw [Module.finrank_fin_fun] at this
    exact_mod_cast this
  have hunifE : (n:ℝ) ≤ SSNonExt.minEntropy (PMF.uniformOfFintype (Fin n → ZMod 2)) := by
    have := minEnt_lb (PMF.uniformOfFintype (Fin n → ZMod 2)) (1 / 2 ^ n)
      (fun y => by rw [unifJ]) 0 (by rw [unifJ]; positivity)
    have h2 : -Real.logb 2 (1 / 2 ^ n) = n := by
      rw [one_div, Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      ring
    linarith
  have hunifA : IsAffineSource (PMF.uniformOfFintype (Fin n → ZMod 2)) :=
    ⟨n, id, ⟨LinearMap.id, 0, fun x => by simp⟩, by simp [source, unif, PMF.map_id]⟩
  by_cases hε2 : 1 / 2 < ε
  · refine ⟨Unit, inferInstance, PMF.pure (), fun _ => PMF.uniformOfFintype _,
      fun _ => ⟨hunifA, by nlinarith⟩, ?_⟩
    rw [PMF.pure_bind]
    exact (tv_le_one _ _).trans (by nlinarith)
  push_neg at hε2
  have hL1 : 1 ≤ Lg := by
    rw [hLg, Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one,
      le_div_iff₀ hε]
    linarith
  -- the direction of V and a parametrisation
  set V0 := V.direction with hV0
  set D := Module.finrank (ZMod 2) V0 with hD
  let bs := Module.finBasis (ZMod 2) V0
  let φ : (Fin D → ZMod 2) →ₗ[ZMod 2] (Fin (k + ℓ) → ZMod 2) :=
    V0.subtype ∘ₗ bs.equivFun.symm.toLinearMap
  have hφinj : Function.Injective φ :=
    V0.injective_subtype.comp bs.equivFun.symm.injective
  have hφmem : ∀ u, φ u ∈ V0 := fun u => (bs.equivFun.symm u).2
  have hqD : q ≤ D := by
    refine hq.trans ?_
    have hsub : (affineSpan (ZMod 2) (f '' (V : Set _))).direction ≤ V0.map Lm := by
      rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
      rintro _ ⟨_, ⟨x1, hx1, rfl⟩, _, ⟨x2, hx2, rfl⟩, rfl⟩
      refine ⟨x1 -ᵥ x2, AffineSubspace.vsub_mem_direction hx1 hx2, ?_⟩
      rw [vsub_eq_sub]
      show Lm (x1 - x2) = f x1 - f x2
      rw [hV x1 hx1, hV x2 hx2, map_sub]
      abel
    have h1 := Submodule.finrank_mono hsub
    have h2 := Submodule.finrank_map_le Lm V0
    exact_mod_cast h1.trans h2
  -- affineness on cosets
  have hS0 : ∀ a b c, a ∈ V0 → b ∈ V0 → c ∈ V0 → ∀ x,
      f (x + a + b + c) + f (x + a) + f (x + b) + f (x + c) = 0 := by
    intro a b c ha hb hc x
    by_cases hne : (V : Set (Fin (k + ℓ) → ZMod 2)).Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      rw [quad_S hf x x0 a b c]
      have m1 : x0 + a + b + c ∈ V := by
        have := AffineSubspace.vadd_mem_of_mem_direction
          (V0.add_mem (V0.add_mem ha hb) hc) hx0
        rwa [vadd_eq_add, show a + b + c + x0 = x0 + a + b + c by abel] at this
      have m2 : x0 + a ∈ V := by
        have := AffineSubspace.vadd_mem_of_mem_direction ha hx0
        rwa [vadd_eq_add, add_comm a x0] at this
      have m3 : x0 + b ∈ V := by
        have := AffineSubspace.vadd_mem_of_mem_direction hb hx0
        rwa [vadd_eq_add, add_comm b x0] at this
      have m4 : x0 + c ∈ V := by
        have := AffineSubspace.vadd_mem_of_mem_direction hc hx0
        rwa [vadd_eq_add, add_comm c x0] at this
      rw [hV _ m1, hV _ m2, hV _ m3, hV _ m4]
      simp only [map_add]
      funext i
      simp only [Pi.add_apply, Pi.zero_apply]
      ring_nf
      reduce_mod_char
    · have hVb : V = ⊥ := by
        rwa [AffineSubspace.nonempty_iff_ne_bot, not_not] at hne
      have h0 : V0 = ⊥ := by rw [hV0, hVb, AffineSubspace.direction_bot]
      rw [h0, Submodule.mem_bot] at ha hb hc
      subst ha hb hc
      simp only [add_zero]
      rw [v_add_self, zero_add, v_add_self]
  let g : (Fin (k + ℓ) → ZMod 2) → (Fin D → ZMod 2) → (Fin n → ZMod 2) := fun x u => f (x + φ u)
  have haff3 : ∀ x, Aff3 (g x) := by
    intro x u v w
    have := hS0 (φ u) (φ v) (φ w) (hφmem u) (hφmem v) (hφmem w) x
    have e1 : g x (u + v + w) = f (x + φ u + φ v + φ w) := by
      simp only [g, map_add, add_assoc]
    rw [e1]
    rw [show f (x + φ u + φ v + φ w) + f (x + φ u) + f (x + φ v) + f (x + φ w)
      = f (x + φ u + φ v + φ w) + (f (x + φ u) + f (x + φ v) + f (x + φ w)) by abel] at this
    exact char2_eq _ _ this
  have haff : ∀ x, IsAffineMap (g x) := fun x => isAffine_of_aff3 _ (haff3 x)
  have hfib : ∀ x y, (Finset.univ.filter (fun u => g x u = y)).card ≤
      (Finset.univ.filter (fun x' => f x' = f x)).card := by
    intro x y
    by_cases hy : ∃ u0, g x u0 = y
    · obtain ⟨u0, rfl⟩ := hy
      calc (Finset.univ.filter (fun u => g x u = g x u0)).card
          ≤ (Finset.univ.filter (fun u => g x u = g x 0)).card := by
            apply Finset.card_le_card_of_injOn (fun u => u + u0)
            · intro u hu
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hu ⊢
              have := haff3 x u u0 0
              rw [add_zero] at this
              rw [this, hu, v_add_self, zero_add]
            · intro u1 _ u2 _ h
              simpa using h
        _ ≤ (Finset.univ.filter (fun x' => f x' = f x)).card := by
            apply Finset.card_le_card_of_injOn (fun u => x + φ u)
            · intro u hu
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hu ⊢
              simpa [g] using hu
            · intro u1 _ u2 _ h
              exact hφinj (add_left_cancel h)
    · push_neg at hy
      rw [Finset.filter_false_of_mem (fun u _ => hy u)]
      simp
  have hcount : ∀ y, ∑ x, (Finset.univ.filter (fun u => g x u = y)).card =
      2 ^ D * (Finset.univ.filter (fun x => f x = y)).card := by
    intro y
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have : ∀ u, ∑ x, (if g x u = y then 1 else 0) = ∑ x, (if f x = y then 1 else 0) :=
      fun u => Fintype.sum_equiv (Equiv.addRight (φ u)) _ _ (fun x => rfl)
    rw [Finset.sum_congr rfl (fun u _ => this u), Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, ZMod.card, Fintype.card_fin, smul_eq_mul]
  -- smooth min-entropy
  obtain ⟨Qs, hQk, hTV⟩ := hX
  have hQle : ∀ y, (Qs y).toReal ≤ (2:ℝ) ^ (-(k:ℝ)) := le_of_minEnt Qs k hQk
  set c0 : ℝ := 2 * (2:ℝ) ^ (-(k:ℝ)) / ε with hc0
  set P := source f with hPdef
  let bad : (Fin (k + ℓ) → ZMod 2) → Prop := fun x => c0 < (P (f x)).toReal
  have hTV2 : ∑ y, |(P y).toReal - (Qs y).toReal| ≤ 2 * ε := by
    unfold SSNonExt.TV IsingLTL.BeliefProp.tvDist at hTV
    linarith
  have hbad : ((Finset.univ.filter bad).card : ℝ) / 2 ^ (k + ℓ) ≤ 3 * ε := by
    set H := Finset.univ.filter (fun y => c0 < (P y).toReal) with hH
    have hc1 : (Finset.univ.filter bad).card =
        ∑ y ∈ H, (Finset.univ.filter (fun x => f x = y)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := H)]
      · refine Finset.sum_congr rfl fun y hy => ?_
        congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, bad]
        constructor
        · exact fun h => h.2
        · intro h; refine ⟨?_, h⟩
          rw [h]; simpa [hH] using hy
      · intro x hx
        simpa [hH, bad] using hx
    have hc2 : ((Finset.univ.filter bad).card : ℝ) / 2 ^ (k + ℓ) = ∑ y ∈ H, (P y).toReal := by
      rw [hc1, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hPdef, src_apply]
    have hterm : ∀ y ∈ H, (P y).toReal ≤
        |(P y).toReal - (Qs y).toReal| + ε / 2 * (P y).toReal := by
      intro y hy
      simp only [hH, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have h1 := hQle y
      have h2 : (2:ℝ) ^ (-(k:ℝ)) = c0 * ε / 2 := by
        rw [hc0]; field_simp
      have h3 : (Qs y).toReal ≤ ε / 2 * (P y).toReal := by
        rw [h2] at h1; nlinarith
      have := le_abs_self ((P y).toReal - (Qs y).toReal)
      linarith
    have hs1 : ∑ y ∈ H, |(P y).toReal - (Qs y).toReal| ≤ ∑ y, |(P y).toReal - (Qs y).toReal| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)
    have hs2 : ∑ y ∈ H, (P y).toReal ≤ ∑ y, (P y).toReal :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => ENNReal.toReal_nonneg)
    rw [sum_toReal] at hs2
    rw [hc2]
    calc ∑ y ∈ H, (P y).toReal
        ≤ ∑ y ∈ H, (|(P y).toReal - (Qs y).toReal| + ε / 2 * (P y).toReal) :=
          Finset.sum_le_sum hterm
      _ = ∑ y ∈ H, |(P y).toReal - (Qs y).toReal| + ε / 2 * ∑ y ∈ H, (P y).toReal := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 2 * ε + ε / 2 * 1 := by gcongr; linarith
      _ ≤ 3 * ε := by linarith
  -- the mixture
  let Qm : (Fin (k + ℓ) → ZMod 2) → PMF (Fin n → ZMod 2) := fun x =>
    if bad x then PMF.uniformOfFintype (Fin n → ZMod 2) else source (g x)
  refine ⟨Fin (k + ℓ) → ZMod 2, inferInstance, PMF.uniformOfFintype _, Qm, ?_, ?_⟩
  · intro x
    by_cases hb : bad x
    · simp only [Qm, hb, if_true]
      exact ⟨hunifA, by nlinarith⟩
    · simp only [Qm, hb, if_false]
      refine ⟨⟨D, g x, haff x, rfl⟩, ?_⟩
      have hM : ∀ y, ((source (g x)) y).toReal ≤ c0 * 2 ^ (k + ℓ) / 2 ^ D := by
        intro y
        rw [src_apply]
        have h1 : ((Finset.univ.filter (fun u => g x u = y)).card : ℝ) ≤
            (Finset.univ.filter (fun x' => f x' = f x)).card := by exact_mod_cast hfib x y
        have h2 : ((Finset.univ.filter (fun x' => f x' = f x)).card : ℝ) / 2 ^ (k + ℓ) ≤ c0 := by
          have := not_lt.mp hb
          rw [hPdef, src_apply] at this
          exact this
        rw [div_le_iff₀ (by positivity)] at h2
        exact div_le_div_of_nonneg_right (h1.trans h2) (by positivity)
      have hpos : 0 < ((source (g x)) (g x 0)).toReal := by
        rw [src_apply]
        apply div_pos _ (by positivity)
        exact_mod_cast Finset.card_pos.2 ⟨0, by simp⟩
      have hlb := minEnt_lb _ _ hM (g x 0) hpos
      have e1 : c0 * 2 ^ (k + ℓ) / 2 ^ D = (2:ℝ) ^ ((1:ℝ) + ℓ - D + Lg) := by
        rw [Real.rpow_add two_pos, Real.rpow_sub two_pos, Real.rpow_add two_pos,
          Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_one,
          Real.rpow_natCast, Real.rpow_natCast, hc0, Real.rpow_neg (by norm_num),
          Real.rpow_natCast, pow_add]
        field_simp
      rw [e1, Real.logb_rpow two_pos (by norm_num)] at hlb
      nlinarith
  · -- distance
    have hmixP : ∀ y, (P y).toReal = ∑ x, (1 / 2 ^ (k + ℓ)) * ((source (g x)) y).toReal := by
      intro y
      rw [hPdef, src_apply]
      simp_rw [src_apply]
      have : ∑ x, (1 / (2:ℝ) ^ (k + ℓ)) *
          (((Finset.univ.filter (fun u => g x u = y)).card : ℝ) / 2 ^ D) =
          (1 / 2 ^ (k + ℓ)) * (1 / 2 ^ D) *
            ((∑ x, (Finset.univ.filter (fun u => g x u = y)).card : ℕ) : ℝ) := by
        rw [Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        ring
      rw [this, hcount]
      push_cast
      field_simp
    have hmixQ : ∀ y, (((PMF.uniformOfFintype (Fin (k + ℓ) → ZMod 2)).bind Qm) y).toReal =
        ∑ x, (1 / 2 ^ (k + ℓ)) * (Qm x y).toReal := by
      intro y
      rw [bind_toReal]
      simp_rw [unifJ]
    have hx : ∀ x, ∑ y, |((source (g x)) y).toReal - (Qm x y).toReal| ≤
        if bad x then 2 else 0 := by
      intro x
      by_cases hb : bad x
      · simp only [hb, if_true]; exact abs_sub_le_add _ _
      · simp [Qm, hb]
    unfold SSNonExt.TV IsingLTL.BeliefProp.tvDist
    have hmain : ∑ y, |(P y).toReal -
        (((PMF.uniformOfFintype (Fin (k + ℓ) → ZMod 2)).bind Qm) y).toReal| ≤
        ∑ x, (1 / (2:ℝ) ^ (k + ℓ)) * (if bad x then 2 else 0) := by
      calc _ ≤ ∑ y, ∑ x, (1 / (2:ℝ) ^ (k + ℓ)) *
              |((source (g x)) y).toReal - (Qm x y).toReal| := by
            refine Finset.sum_le_sum fun y _ => ?_
            rw [hmixP, hmixQ, ← Finset.sum_sub_distrib]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
        _ = ∑ x, (1 / (2:ℝ) ^ (k + ℓ)) * ∑ y, |((source (g x)) y).toReal - (Qm x y).toReal| := by
            rw [Finset.sum_comm]
            simp_rw [Finset.mul_sum]
        _ ≤ _ := Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (hx x) (by positivity)
    have hsum : ∑ x, (1 / (2:ℝ) ^ (k + ℓ)) * (if bad x then 2 else 0) =
        2 * (((Finset.univ.filter bad).card : ℝ) / 2 ^ (k + ℓ)) := by
      simp_rw [mul_ite, mul_zero]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsum] at hmain
    have : (0:ℝ) ≤ A * ε := by positivity
    linarith
