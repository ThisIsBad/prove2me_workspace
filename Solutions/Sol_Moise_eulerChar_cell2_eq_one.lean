import Mathlib
import Definitions.Def_Moise_EuclideanComplex
import Definitions.Def_Moise_Ch0_Ch1_Extra
import Definitions.Def_Moise_Surfaces

open Set Module

namespace MoiseChi

structure RO {V : Type*} [AddCommGroup V] [Module ℝ V] (C : Set V) (W : Submodule ℝ V) : Prop where
  ne : C.Nonempty
  conv : Convex ℝ C
  sub : ∀ x ∈ C, ∀ y ∈ C, y - x ∈ W
  opn : ∀ x ∈ C, ∀ w ∈ W, ∃ ε : ℝ, 0 < ε ∧ x + ε • w ∈ C

open Classical in
noncomputable def ind {X : Type*} (C : Set X) (x : X) : ℤ := if x ∈ C then 1 else 0

lemma ind_mem {X : Type*} {C : Set X} {x : X} (h : x ∈ C) : ind C x = 1 := by simp [ind, h]
lemma ind_not {X : Type*} {C : Set X} {x : X} (h : x ∉ C) : ind C x = 0 := by simp [ind, h]

lemma exists_right (P : Finset ℝ) (t : ℝ) : ∃ u, t < u ∧ ∀ p ∈ P, t < p → u < p := by
  induction P using Finset.induction_on with
  | empty => exact ⟨t + 1, by linarith, by simp⟩
  | insert a P ha ih =>
    obtain ⟨u, hu, h⟩ := ih
    by_cases hta : t < a
    · refine ⟨min u ((t + a) / 2), lt_min hu (by linarith), ?_⟩
      intro p hp htp
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
      · exact lt_of_le_of_lt (min_le_left _ _) (h p hp htp)
    · refine ⟨u, hu, ?_⟩
      intro p hp htp
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact absurd htp hta
      · exact h p hp htp

lemma one_dim {ι : Type*} (s : Finset ι) (a e : ι → ℤ) (I : ι → Set ℝ)
    (h : ∀ i ∈ s, (∃ p, I i = {p} ∧ e i = 1) ∨ (∃ p q, p < q ∧ I i = Ioo p q ∧ e i = -1))
    (h0 : ∀ t, ∑ i ∈ s, a i * ind (I i) t = 0) : ∑ i ∈ s, a i * e i = 0 := by
  classical
  have h' : ∀ i, ∃ p q : ℝ, i ∈ s → (I i = {p} ∧ e i = 1) ∨ (p < q ∧ I i = Ioo p q ∧ e i = -1) := by
    intro i
    by_cases hi : i ∈ s
    · rcases h i hi with ⟨p, hp⟩ | ⟨p, q, hp⟩
      · exact ⟨p, 0, fun _ => Or.inl hp⟩
      · exact ⟨p, q, fun _ => Or.inr hp⟩
    · exact ⟨0, 0, fun h => absurd h hi⟩
  choose p q hpq using h'
  set P : Finset ℝ := s.image p ∪ s.image q with hP
  choose u hu1 hu2 using exists_right P
  have key : ∀ i ∈ s, ∑ t ∈ P, (ind (I i) t - ind (I i) (u t)) = e i := by
    intro i hi
    have hpP : p i ∈ P := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)
    have hqP : q i ∈ P := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)
    rw [Finset.sum_eq_single (p i)]
    · rcases hpq i hi with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · rw [ind_mem (by rw [h1]; rfl), ind_not (by rw [h1]; exact (hu1 (p i)).ne'), h2]; rfl
      · rw [ind_not (by rw [h2]; simp), ind_mem (by rw [h2]; exact ⟨hu1 _, hu2 _ _ hqP h1⟩), h3]; rfl
    · intro t ht htp
      rcases hpq i hi with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · rw [ind_not (by rw [h1]; exact htp), ind_not]; · rfl
        rw [h1]
        intro h
        have h : u t = p i := h
        have h4 := hu1 t
        have := hu2 t (p i) hpP (by rw [← h]; exact h4)
        exact absurd h this.ne
      · by_cases ht1 : t ∈ Ioo (p i) (q i)
        · rw [ind_mem (by rw [h2]; exact ht1), ind_mem (by rw [h2]; exact ⟨ht1.1.trans (hu1 t), hu2 _ _ hqP ht1.2⟩)]; rfl
        · rw [ind_not (by rw [h2]; exact ht1), ind_not]; · rfl
          rw [h2]
          rintro ⟨h4, h5⟩
          rcases lt_or_gt_of_ne htp with h6 | h6
          · exact absurd (hu2 t _ hpP h6) (not_lt.2 h4.le)
          · exact ht1 ⟨h6, (hu1 t).trans h5⟩
    · exact fun h => absurd hpP h
  calc ∑ i ∈ s, a i * e i = ∑ i ∈ s, a i * ∑ t ∈ P, (ind (I i) t - ind (I i) (u t)) :=
        Finset.sum_congr rfl fun i hi => by rw [key i hi]
    _ = ∑ t ∈ P, (∑ i ∈ s, a i * ind (I i) t - ∑ i ∈ s, a i * ind (I i) (u t)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by simp [h0]

lemma cons_comb {n : ℕ} (a b t u : ℝ) (y z : Fin n → ℝ) :
    a • (Fin.cons t y : Fin (n+1) → ℝ) + b • (Fin.cons u z : Fin (n+1) → ℝ)
      = Fin.cons (a * t + b * u) (a • y + b • z) := by
  funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- inclusion of the hyperplane -/
def inc (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin (n+1) → ℝ) where
  toFun y := Fin.cons 0 y
  map_add' y z := by
    funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' a y := by
    funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

lemma inc_apply {n : ℕ} (y : Fin n → ℝ) : inc n y = Fin.cons 0 y := rfl

lemma inc_inj (n : ℕ) : Function.Injective (inc n) := by
  intro y z h
  simpa [inc_apply] using h

lemma slice_RO {n : ℕ} {C : Set (Fin (n+1) → ℝ)} {W : Submodule ℝ (Fin (n+1) → ℝ)} (h : RO C W)
    (t : ℝ) (ht : ∃ y : Fin n → ℝ, (Fin.cons t y : Fin (n+1) → ℝ) ∈ C) :
    RO {y : Fin n → ℝ | (Fin.cons t y : Fin (n+1) → ℝ) ∈ C} (W.comap (inc n)) where
  ne := ht
  conv := by
    intro y hy z hz a b ha hb hab
    have := h.conv hy hz ha hb hab
    rw [cons_comb] at this
    show Fin.cons t _ ∈ C
    rwa [← add_mul, hab, one_mul] at this
  sub := by
    intro x hx y hy
    have := h.sub _ hx _ hy
    show inc n (y - x) ∈ W
    convert this using 1
    funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [inc_apply]
  opn := by
    intro x hx w hw
    obtain ⟨ε, h1, h2⟩ := h.opn _ hx _ hw
    refine ⟨ε, h1, ?_⟩
    show Fin.cons t _ ∈ C
    convert h2 using 1
    funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [inc_apply]

lemma mem_cons_tail {n : ℕ} {C : Set (Fin (n+1) → ℝ)} {x : Fin (n+1) → ℝ} (h : x ∈ C) :
    (Fin.cons (x 0) (Fin.tail x) : Fin (n+1) → ℝ) ∈ C := by rwa [Fin.cons_self_tail]

lemma proj_cases {n : ℕ} {C : Set (Fin (n+1) → ℝ)} {W : Submodule ℝ (Fin (n+1) → ℝ)} (h : RO C W)
    (hb : ∃ R : ℝ, ∀ x ∈ C, ∀ i, |x i| ≤ R) :
    ((∃ p, {t : ℝ | ∃ y : Fin n → ℝ, (Fin.cons t y : Fin (n+1) → ℝ) ∈ C} = {p}) ∧
      finrank ℝ W = finrank ℝ (W.comap (inc n))) ∨
    ((∃ p q, p < q ∧ {t : ℝ | ∃ y : Fin n → ℝ, (Fin.cons t y : Fin (n+1) → ℝ) ∈ C} = Ioo p q) ∧
      finrank ℝ W = finrank ℝ (W.comap (inc n)) + 1) := by
  set I := {t : ℝ | ∃ y : Fin n → ℝ, (Fin.cons t y : Fin (n+1) → ℝ) ∈ C} with hI
  obtain ⟨x0, hx0⟩ := h.ne
  have hx0I : x0 0 ∈ I := ⟨_, mem_cons_tail hx0⟩
  -- the kernel of the first coordinate on W
  let φ : W →ₗ[ℝ] ℝ := (LinearMap.proj 0 : (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ).comp W.subtype
  have hker : finrank ℝ (LinearMap.ker φ) = finrank ℝ (W.comap (inc n)) := by
    have e1 : (LinearMap.ker φ).map W.subtype = (W.comap (inc n)).map (inc n) := by
      ext x
      simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.mem_comap]
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hw0 : (w : Fin (n+1) → ℝ) 0 = 0 := hw
        have : inc n (Fin.tail (w : Fin (n+1) → ℝ)) = w := by
          rw [inc_apply, ← hw0, Fin.cons_self_tail]
        exact ⟨Fin.tail (w : Fin (n+1) → ℝ), by rw [this]; exact w.2, this⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨_, hy⟩, by show (inc n y) 0 = 0; simp [inc_apply], rfl⟩
    rw [(Submodule.equivMapOfInjective _ W.injective_subtype _).finrank_eq, e1,
      ← (Submodule.equivMapOfInjective _ (inc_inj n) _).finrank_eq]
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  by_cases hw : ∃ w ∈ W, w 0 ≠ 0
  · right
    obtain ⟨w, hwW, hw0⟩ := hw
    have hsurj : LinearMap.range φ = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro r
      refine ⟨(r / w 0) • ⟨w, hwW⟩, ?_⟩
      show (r / w 0) * w 0 = r
      field_simp
    rw [hsurj, finrank_top, finrank_self, hker] at hrn
    refine ⟨?_, by omega⟩
    have mv : ∀ t ∈ I, (∃ u ∈ I, u < t) ∧ (∃ u ∈ I, t < u) := by
      rintro t ⟨y, hy⟩
      have aux : ∀ v ∈ W, ∃ ε : ℝ, 0 < ε ∧ t + ε * v 0 ∈ I := by
        intro v hv
        obtain ⟨ε, h1, h2⟩ := h.opn _ hy _ hv
        refine ⟨ε, h1, ?_⟩
        have := mem_cons_tail h2
        refine ⟨_, by simpa using this⟩
      obtain ⟨a, ha, ha'⟩ := aux _ hwW
      obtain ⟨b, hb, hb'⟩ := aux _ (W.neg_mem hwW)
      rcases lt_or_gt_of_ne hw0 with h3 | h3
      · refine ⟨⟨_, ha', by nlinarith⟩, ⟨_, hb', ?_⟩⟩
        simp only [Pi.neg_apply]; nlinarith
      · refine ⟨⟨_, hb', ?_⟩, ⟨_, ha', by nlinarith⟩⟩
        simp only [Pi.neg_apply]; nlinarith
    have hconv : ∀ a ∈ I, ∀ b ∈ I, ∀ t, a < t → t < b → t ∈ I := by
      rintro a ⟨y, hy⟩ b ⟨z, hz⟩ t h1 h2
      have hab : 0 < b - a := by linarith
      have := h.conv hy hz (a := (b - t) / (b - a)) (b := (t - a) / (b - a))
        (div_nonneg (by linarith) hab.le) (div_nonneg (by linarith) hab.le)
        (by field_simp; ring)
      rw [cons_comb] at this
      have ht : (b - t) / (b - a) * a + (t - a) / (b - a) * b = t := by field_simp; ring
      rw [ht] at this
      exact ⟨_, this⟩
    obtain ⟨R, hR⟩ := hb
    have hba : BddAbove I := ⟨R, by rintro t ⟨y, hy⟩; exact (abs_le.1 (by simpa using hR _ hy 0)).2⟩
    have hbb : BddBelow I := ⟨-R, by rintro t ⟨y, hy⟩; exact (abs_le.1 (by simpa using hR _ hy 0)).1⟩
    have hlt : ∀ t ∈ I, sInf I < t ∧ t < sSup I := by
      intro t ht
      obtain ⟨⟨u, hu, hu'⟩, ⟨v, hv, hv'⟩⟩ := mv t ht
      exact ⟨(csInf_le hbb hu).trans_lt hu', hv'.trans_le (le_csSup hba hv)⟩
    refine ⟨sInf I, sSup I, (hlt _ hx0I).1.trans (hlt _ hx0I).2, ?_⟩
    ext t
    refine ⟨fun ht => hlt t ht, ?_⟩
    rintro ⟨h1, h2⟩
    obtain ⟨a, ha, ha'⟩ := exists_lt_of_csInf_lt ⟨_, hx0I⟩ h1
    obtain ⟨b, hb, hb'⟩ := exists_lt_of_lt_csSup ⟨_, hx0I⟩ h2
    exact hconv a ha b hb t ha' hb'
  · left
    push Not at hw
    have hz : LinearMap.range φ = ⊥ := by
      rw [LinearMap.range_eq_bot]
      ext w; exact hw _ w.2
    rw [hz, finrank_bot, hker] at hrn
    refine ⟨⟨x0 0, ?_⟩, by omega⟩
    ext t
    constructor
    · rintro ⟨y, hy⟩
      have := hw _ (h.sub _ hx0 _ hy)
      simp only [Pi.sub_apply, Fin.cons_zero] at this
      exact sub_eq_zero.1 this
    · rintro rfl; exact hx0I

theorem core (n : ℕ) : ∀ {ι : Type} (s : Finset ι) (c : ι → ℤ) (C : ι → Set (Fin n → ℝ))
    (W : ι → Submodule ℝ (Fin n → ℝ)), (∀ i ∈ s, RO (C i) (W i)) →
    (∀ i ∈ s, ∃ R : ℝ, ∀ x ∈ C i, ∀ j, |x j| ≤ R) →
    (∀ x, ∑ i ∈ s, c i * ind (C i) x = 0) → ∑ i ∈ s, c i * (-1) ^ finrank ℝ (W i) = 0 := by
  induction n with
  | zero =>
    intro ι s c C W h _ h0
    rw [← h0 0]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨x, hx⟩ := (h i hi).ne
    rw [ind_mem (by rwa [Subsingleton.elim 0 x]), finrank_zero_of_subsingleton, pow_zero]
  | succ n ih =>
    intro ι s c C W h hb h0
    classical
    let I : ι → Set ℝ := fun i => {t : ℝ | ∃ y : Fin n → ℝ, (Fin.cons t y : Fin (n+1) → ℝ) ∈ C i}
    let d : ι → ℕ := fun i => finrank ℝ ((W i).comap (inc n))
    let e : ι → ℤ := fun i => (-1) ^ finrank ℝ (W i) * (-1) ^ d i
    have hsq : ∀ k : ℕ, ((-1 : ℤ) ^ k) * (-1) ^ k = 1 := fun k => by
      rw [← mul_pow]; simp
    have := one_dim s (fun i => c i * (-1) ^ d i) e I ?_ ?_
    · rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [e]
      linear_combination -(c i * (-1) ^ finrank ℝ (W i)) * hsq (d i)
    · intro i hi
      rcases proj_cases (h i hi) (hb i hi) with ⟨h1, h2⟩ | ⟨⟨p, q, h1, h3⟩, h2⟩
      · left
        obtain ⟨p, hp⟩ := h1
        exact ⟨p, hp, by simp only [e, d]; rw [h2, hsq]⟩
      · right
        refine ⟨p, q, h1, h3, ?_⟩
        simp only [e, d]; rw [h2, pow_succ]
        linear_combination - hsq (d i)
    · intro t
      have := ih (s.filter fun i => t ∈ I i) c
        (fun i => {y | (Fin.cons t y : Fin (n+1) → ℝ) ∈ C i}) (fun i => (W i).comap (inc n)) ?_ ?_ ?_
      · rw [← this, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases ht : t ∈ I i
        · rw [ind_mem ht, if_pos ht, mul_one]
        · rw [ind_not ht, if_neg ht, mul_zero]
      · intro i hi
        rw [Finset.mem_filter] at hi
        exact slice_RO (h i hi.1) t hi.2
      · intro i hi
        rw [Finset.mem_filter] at hi
        obtain ⟨R, hR⟩ := hb i hi.1
        exact ⟨R, fun x hx j => by simpa using hR _ hx j.succ⟩
      · intro x
        rw [← h0 (Fin.cons t x), Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases ht : t ∈ I i
        · rw [if_pos ht]; rfl
        · rw [if_neg ht, ind_not (fun h => ht ⟨x, h⟩), mul_zero]


open Moise

/-- the open simplex -/
def pos {n : ℕ} (σ : Simplex n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, (∀ v ∈ σ.vertices, 0 < w v) ∧
    ∑ v ∈ σ.vertices, w v = 1 ∧ ∑ v ∈ σ.vertices, w v • v = x}

lemma mem_carrier {n : ℕ} (σ : Simplex n) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ σ.carrier ↔ ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, (∀ v ∈ σ.vertices, 0 ≤ w v) ∧
      ∑ v ∈ σ.vertices, w v = 1 ∧ ∑ v ∈ σ.vertices, w v • v = x := by
  unfold Simplex.carrier
  rw [Finset.mem_convexHull']

lemma pos_sub {n : ℕ} (σ : Simplex n) : pos σ ⊆ σ.carrier := by
  rintro x ⟨w, h1, h2, h3⟩
  exact (mem_carrier σ x).2 ⟨w, fun v hv => (h1 v hv).le, h2, h3⟩

lemma span_coef {n : ℕ} (s : Finset (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n))
    (hw : w ∈ vectorSpan ℝ (s : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ c : EuclideanSpace ℝ (Fin n) → ℝ, ∑ v ∈ s, c v = 0 ∧ ∑ v ∈ s, c v • v = w := by
  classical
  unfold vectorSpan at hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    have ha : a ∈ s := ha
    have hb : b ∈ s := hb
    refine ⟨fun v => (if v = a then 1 else 0) - (if v = b then 1 else 0), ?_, ?_⟩
    · simp [ha, hb]
    · simp [sub_smul, ha, hb]
  | zero => exact ⟨0, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, h1, h2⟩ := hx
    obtain ⟨d, h3, h4⟩ := hy
    exact ⟨c + d, by simp [Finset.sum_add_distrib, h1, h3],
      by simp [add_smul, Finset.sum_add_distrib, h2, h4]⟩
  | smul a x _ hx =>
    obtain ⟨c, h1, h2⟩ := hx
    exact ⟨a • c, by simp [← Finset.mul_sum, h1], by simp [mul_smul, ← Finset.smul_sum, h2]⟩

lemma exists_small {α : Type*} (s : Finset α) (w c : α → ℝ) (h : ∀ v ∈ s, 0 < w v) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v ∈ s, 0 < w v + ε * c v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨ε, h1, h2⟩ := ih fun v hv => h v (Finset.mem_insert_of_mem hv)
    have hwa := h a (Finset.mem_insert_self _ _)
    have hc : 0 < |c a| + 1 := by positivity
    refine ⟨min ε (w a / (|c a| + 1)), lt_min h1 (div_pos hwa hc), ?_⟩
    have hε : 0 < min ε (w a / (|c a| + 1)) := lt_min h1 (div_pos hwa hc)
    intro v hv
    rcases Finset.mem_insert.1 hv with rfl | hv
    · have h3 : min ε (w v / (|c v| + 1)) * (|c v| + 1) ≤ w v := by
        rw [← le_div_iff₀ hc]; exact min_le_right _ _
      nlinarith [neg_abs_le (c v)]
    · have h3 := h2 v hv
      have h4 : min ε (w a / (|c a| + 1)) ≤ ε := min_le_left _ _
      have h5 := h v (Finset.mem_insert_of_mem hv)
      rcases le_or_gt 0 (c v) with h6 | h6
      · positivity
      · nlinarith

lemma pos_RO {n : ℕ} (σ : Simplex n) :
    RO (pos σ) (vectorSpan ℝ (σ.vertices : Set (EuclideanSpace ℝ (Fin n)))) where
  ne := by
    have hc : (0 : ℝ) < σ.vertices.card := by exact_mod_cast σ.nonempty.card_pos
    refine ⟨_, fun _ => (σ.vertices.card : ℝ)⁻¹, fun v _ => inv_pos.2 hc, ?_, rfl⟩
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
  conv := by
    rintro x ⟨w, h1, h2, h3⟩ y ⟨u, k1, k2, k3⟩ a b ha hb hab
    refine ⟨fun v => a * w v + b * u v, ?_, ?_, ?_⟩
    · intro v hv
      have := h1 v hv; have := k1 v hv
      rcases ha.eq_or_lt with rfl | ha
      · have : b = 1 := by linarith
        subst this; simpa using k1 v hv
      · have : 0 ≤ b * u v := by positivity
        have : 0 < a * w v := by positivity
        linarith
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h2, k2]; linarith
    · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, h3, k3]
  sub := by
    intro x hx y hy
    have h1 := convexHull_subset_affineSpan (𝕜 := ℝ) _ (pos_sub σ hx)
    have h2 := convexHull_subset_affineSpan (𝕜 := ℝ) _ (pos_sub σ hy)
    have := AffineSubspace.vsub_mem_direction h2 h1
    rwa [direction_affineSpan] at this
  opn := by
    rintro x ⟨w, h1, h2, h3⟩ y hy
    obtain ⟨c, k1, k2⟩ := span_coef _ _ hy
    obtain ⟨ε, h4, h5⟩ := exists_small σ.vertices w c h1
    refine ⟨ε, h4, fun v => w v + ε * c v, h5, ?_, ?_⟩
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, h2, k1]; simp
    · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, h3, k2]

lemma simplex_ext {n : ℕ} {σ τ : Simplex n} (h : σ.vertices = τ.vertices) : σ = τ := by
  cases σ; cases τ; cases h; rfl

lemma dim_eq {n : ℕ} (σ : Simplex n) :
    finrank ℝ (vectorSpan ℝ (σ.vertices : Set (EuclideanSpace ℝ (Fin n)))) = σ.dim := by
  have hc : Fintype.card σ.vertices = σ.dim + 1 := by
    rw [Fintype.card_coe]
    have := σ.nonempty.card_pos
    unfold Simplex.dim; omega
  have := σ.affineIndep.finrank_vectorSpan hc
  rwa [Subtype.range_coe_subtype] at this

lemma dim_le {n : ℕ} (σ : Simplex n) : σ.dim ≤ n := by
  rw [← dim_eq]
  exact (Submodule.finrank_le _).trans (by simp)

/-- a point of an open simplex that lies in a face forces the face to be everything -/
lemma face_eq {n : ℕ} (σ τ : Simplex n) (h : τ.IsFace σ) (x : EuclideanSpace ℝ (Fin n))
    (hx : x ∈ pos σ) (hx' : x ∈ τ.carrier) : τ = σ := by
  classical
  obtain ⟨w, h1, h2, h3⟩ := hx
  obtain ⟨u, k1, k2, k3⟩ := (mem_carrier _ _).1 hx'
  apply simplex_ext
  refine Finset.Subset.antisymm h fun v hv => ?_
  by_contra hvt
  have hai := σ.affineIndep
  rw [affineIndependent_iff] at hai
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun v => w v - if v ∈ τ.vertices then u v else 0
  have hu1 : ∑ v ∈ σ.vertices, (if v ∈ τ.vertices then u v else 0) = 1 := by
    rw [← k2, ← Finset.sum_filter]
    congr 1
    ext y; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun hy => ⟨h hy, hy⟩⟩
  have hu2 : ∑ v ∈ σ.vertices, (if v ∈ τ.vertices then u v else 0) • v = x := by
    rw [← k3]
    simp only [ite_smul, zero_smul]
    rw [← Finset.sum_filter]
    congr 1
    ext y; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun hy => ⟨h hy, hy⟩⟩
  have := hai Finset.univ (fun v => g v)
    (by
      rw [Finset.sum_coe_sort σ.vertices g]
      simp only [g]; rw [Finset.sum_sub_distrib, h2, hu1]; simp)
    (by
      rw [Finset.sum_coe_sort σ.vertices (fun v => g v • v)]
      simp only [g, sub_smul]; rw [Finset.sum_sub_distrib, h3, hu2]; simp)
    ⟨v, hv⟩ (Finset.mem_univ _)
  simp only [g, if_neg hvt, sub_zero] at this
  exact absurd this (h1 v hv).ne'

lemma exists_pos {n : ℕ} (K : EuclideanComplex n) (x : EuclideanSpace ℝ (Fin n))
    (hx : x ∈ K.polyhedron) : ∃ σ ∈ K.simplices, x ∈ pos σ := by
  classical
  simp only [EuclideanComplex.polyhedron, mem_iUnion] at hx
  obtain ⟨σ, hσ, hx⟩ := hx
  obtain ⟨w, h1, h2, h3⟩ := (mem_carrier _ _).1 hx
  set t := σ.vertices.filter fun v => w v ≠ 0 with ht
  have hts : t ⊆ σ.vertices := Finset.filter_subset _ _
  have ht1 : ∑ v ∈ t, w v = 1 := by rw [← h2, ht, Finset.sum_filter_ne_zero]
  have hne : t.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h
    rw [h] at ht1; simp at ht1
  let τ : Simplex n := ⟨t, hne, σ.affineIndep.mono hts⟩
  refine ⟨τ, K.face_closed hσ hts, w, ?_, ht1, ?_⟩
  · intro v hv
    have := Finset.mem_filter.1 hv
    exact lt_of_le_of_ne (h1 v this.1) (Ne.symm this.2)
  · rw [← h3]
    show ∑ v ∈ t, w v • v = _
    rw [ht, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : w v = 0 <;> simp [h]

lemma pos_unique {n : ℕ} (K : EuclideanComplex n) (x : EuclideanSpace ℝ (Fin n)) {σ τ : Simplex n}
    (hσ : σ ∈ K.simplices) (hτ : τ ∈ K.simplices) (h1 : x ∈ pos σ) (h2 : x ∈ pos τ) : σ = τ := by
  obtain ⟨ρ, _, h3, h4, h5⟩ := K.inter_face hσ hτ ⟨x, pos_sub _ h1, pos_sub _ h2⟩
  have hx : x ∈ ρ.carrier := by rw [h5]; exact ⟨pos_sub _ h1, pos_sub _ h2⟩
  rw [← face_eq σ ρ h3 x h1 hx, face_eq τ ρ h4 x h2 hx]

lemma sum_ind {n : ℕ} (K : EuclideanComplex n) (hK : K.IsFinite) (x : EuclideanSpace ℝ (Fin n)) :
    ∑ σ ∈ hK.toFinset, ind (pos σ) x = ind K.polyhedron x := by
  by_cases hx : x ∈ K.polyhedron
  · obtain ⟨σ, hσ, h⟩ := exists_pos K x hx
    rw [ind_mem hx, Finset.sum_eq_single σ, ind_mem h]
    · intro τ hτ hne
      exact ind_not fun h' => hne (pos_unique K x (hK.mem_toFinset.1 hτ) hσ h' h)
    · exact fun h => absurd (hK.mem_toFinset.2 hσ) h
  · rw [ind_not hx]
    refine Finset.sum_eq_zero fun σ hσ => ind_not fun h => hx ?_
    simp only [EuclideanComplex.polyhedron, mem_iUnion]
    exact ⟨σ, hK.mem_toFinset.1 hσ, pos_sub _ h⟩

lemma eulerChar_eq {n : ℕ} (K : EuclideanComplex n) (hK : K.IsFinite) :
    eulerChar K = ∑ σ ∈ hK.toFinset, (-1 : ℤ) ^ σ.dim := by
  classical
  unfold eulerChar
  rw [← Finset.sum_fiberwise_of_maps_to (s := hK.toFinset) (t := Finset.range (n+1))
    (g := fun σ => σ.dim) (fun σ _ => Finset.mem_range.2 (Nat.lt_succ_of_le (dim_le σ)))]
  refine Finset.sum_congr rfl fun d _ => ?_
  have : {σ ∈ K.simplices | σ.dim = d} = (hK.toFinset.filter fun σ => σ.dim = d : Finset _) := by
    ext σ; simp [hK.mem_toFinset]
  rw [this, Set.ncard_coe_finset, Finset.sum_congr rfl (g := fun _ => (-1 : ℤ) ^ d)
    (fun σ hσ => by rw [(Finset.mem_filter.1 hσ).2])]
  simp [mul_comm]

end MoiseChi

namespace MoiseHom

abbrev F := ZMod 2
abbrev L (X : Type*) := List X →₀ F

section lists
variable {X : Type*}

lemma add_self' {M : Type*} [AddCommGroup M] [Module F M] (a : M) : a + a = 0 := by
  have : (1 + 1 : F) • a = 0 := by rw [show (1 + 1 : F) = 0 from rfl, zero_smul]
  rwa [add_smul, one_smul] at this

noncomputable def one' {Y : Type*} (l : Y) : Y →₀ F := Finsupp.single l 1

lemma lc_one {Y M : Type*} [AddCommGroup M] [Module F M] (f : Y → M) (l : Y) :
    Finsupp.linearCombination F f (one' l) = f l := by simp [one']

lemma hom_ext' {Y M : Type*} [AddCommGroup M] [Module F M] {f g : (Y →₀ F) →ₗ[F] M}
    (h : ∀ y, f (one' y) = g (one' y)) : f = g := by
  refine Finsupp.lhom_ext' fun y => LinearMap.ext_ring ?_
  exact h y

lemma lc_supp {Y M : Type*} [AddCommGroup M] [Module F M] (f : Y → M) (A : Set Y) (N : Submodule F M)
    (h : ∀ y ∈ A, f y ∈ N) {c : Y →₀ F} (hc : c ∈ Finsupp.supported F F A) :
    Finsupp.linearCombination F f c ∈ N := by
  rw [Finsupp.linearCombination_apply]
  exact Submodule.sum_mem _ fun y hy => N.smul_mem _ (h y (hc hy))

lemma one_mem {Y : Type*} {A : Set Y} {y : Y} (h : y ∈ A) : one' y ∈ Finsupp.supported F F A :=
  Finsupp.single_mem_supported F 1 h

lemma lc_congr {Y M : Type*} [AddCommGroup M] [Module F M] (f g : (Y →₀ F) →ₗ[F] M) (A : Set Y)
    (h : ∀ y ∈ A, f (one' y) = g (one' y)) {c : Y →₀ F} (hc : c ∈ Finsupp.supported F F A) :
    f c = g c := by
  have : c ∈ LinearMap.ker (f - g) := by
    have h1 := lc_supp one' A (LinearMap.ker (f - g)) (fun y hy => by simp [h y hy]) hc
    have h2 : Finsupp.linearCombination F (one' : Y → (Y →₀ F)) c = c := by
      conv_rhs => rw [← Finsupp.sum_single c]
      rw [Finsupp.linearCombination_apply]
      refine Finsupp.sum_congr fun y _ => ?_
      simp [one']
    rwa [h2] at h1
  simpa [sub_eq_zero] using this

noncomputable def cons' (x : X) : L X →ₗ[F] L X := Finsupp.linearCombination F fun l => one' (x :: l)

noncomputable def d : List X → L X
  | [] => 0
  | x :: l => one' l + cons' x (d l)

noncomputable def bd : L X →ₗ[F] L X := Finsupp.linearCombination F d

noncomputable def mp {Y : Type*} (f : X → Y) : L X →ₗ[F] L Y :=
  Finsupp.linearCombination F fun l => one' (l.map f)

@[simp] lemma cons_one (x : X) (l : List X) : cons' x (one' l) = one' (x :: l) := lc_one _ _
@[simp] lemma bd_one (l : List X) : bd (one' l) = d l := lc_one _ _
@[simp] lemma mp_one {Y : Type*} (f : X → Y) (l : List X) : mp f (one' l) = one' (l.map f) := lc_one _ _

lemma bd_cons (x : X) (c : L X) : bd (cons' x c) = c + cons' x (bd c) := by
  have : bd ∘ₗ cons' x = LinearMap.id + cons' x ∘ₗ bd := hom_ext' fun l => by simp [d]
  exact LinearMap.congr_fun this c

lemma mp_cons {Y : Type*} (f : X → Y) (x : X) (c : L X) : mp f (cons' x c) = cons' (f x) (mp f c) := by
  have : mp f ∘ₗ cons' x = cons' (f x) ∘ₗ mp f := hom_ext' fun l => by simp
  exact LinearMap.congr_fun this c

lemma bd_mp {Y : Type*} (f : X → Y) (c : L X) : bd (mp f c) = mp f (bd c) := by
  have : bd ∘ₗ mp f = mp f ∘ₗ bd := hom_ext' fun l => by
    induction l with
    | nil => simp [d]
    | cons x l ih =>
      simp only [LinearMap.comp_apply, mp_one, bd_one] at ih ⊢
      simp [d, mp_cons, ih]
  exact LinearMap.congr_fun this c

noncomputable def pr (f g : X → X) : List X → L X
  | [] => 0
  | x :: l => one' (f x :: g x :: l.map g) + cons' (f x) (pr f g l)

noncomputable def P (f g : X → X) : L X →ₗ[F] L X := Finsupp.linearCombination F (pr f g)

@[simp] lemma P_one (f g : X → X) (l : List X) : P f g (one' l) = pr f g l := lc_one _ _

lemma P_cons (f g : X → X) (x : X) (c : L X) :
    P f g (cons' x c) = cons' (f x) (cons' (g x) (mp g c)) + cons' (f x) (P f g c) := by
  have : P f g ∘ₗ cons' x = cons' (f x) ∘ₗ cons' (g x) ∘ₗ mp g + cons' (f x) ∘ₗ P f g :=
    hom_ext' fun l => by simp [pr]
  exact LinearMap.congr_fun this c

lemma prism_one (f g : X → X) (l : List X) :
    bd (pr f g l) + P f g (d l) = one' (l.map f) + one' (l.map g) := by
  induction l with
  | nil => simp [pr, d, add_self']
  | cons x l ih =>
    have e1 : (one' (f x :: g x :: l.map g) : L X) = cons' (f x) (cons' (g x) (mp g (one' l))) := by simp
    simp only [pr, d, map_add, P_cons, P_one, bd_cons, e1, bd_mp, bd_one]
    have h2 := congrArg (cons' (f x)) ih
    simp only [map_add, cons_one] at h2
    simp only [mp_one, cons_one, List.map_cons]
    have a1 := add_self' (pr f g l)
    have a2 := add_self' (cons' (f x) (cons' (g x) (mp g (d l))))
    have a3 := add_self' (one' (f x :: l.map g) : L X)
    have : ∀ p q r s t u v w : L X, p + p = 0 → q + q = 0 → r + r = 0 → s + t = u + r →
        v + (r + q) + (p + s) + (p + (q + t)) = u + v := by
      intro p q r s t u v w h1 h2 h3 h4
      have : v + (r + q) + (p + s) + (p + (q + t)) = (p + p) + (q + q) + v + r + (s + t) := by abel
      rw [this, h4, h1, h2, zero_add, zero_add, show v + r + (u + r) = u + v + (r + r) by abel, h3, add_zero]
    exact this _ _ _ _ _ _ _ 0 a1 a2 a3 h2

lemma prism (f g : X → X) (c : L X) : bd (P f g c) + P f g (bd c) = mp f c + mp g c := by
  have : bd ∘ₗ P f g + P f g ∘ₗ bd = mp f + mp g := hom_ext' fun l => by
    simpa using prism_one f g l
  exact LinearMap.congr_fun this c

lemma cons_supp (x : X) (A B : Set (List X)) (h : ∀ l ∈ A, x :: l ∈ B) {c : L X}
    (hc : c ∈ Finsupp.supported F F A) : cons' x c ∈ Finsupp.supported F F B :=
  lc_supp _ A _ (fun l hl => one_mem (h l hl)) hc

lemma mp_supp {Y : Type*} (f : X → Y) (A : Set (List X)) (B : Set (List Y)) (h : ∀ l ∈ A, l.map f ∈ B) {c : L X}
    (hc : c ∈ Finsupp.supported F F A) : mp f c ∈ Finsupp.supported F F B :=
  lc_supp _ A _ (fun l hl => one_mem (h l hl)) hc

lemma pr_supp (f g : X → X) (l : List X) : pr f g l ∈ Finsupp.supported F F
    {l' : List X | l'.length = l.length + 1 ∧ ∀ y ∈ l', ∃ x ∈ l, y = f x ∨ y = g x} := by
  induction l with
  | nil => exact Submodule.zero_mem _
  | cons x l ih =>
    refine Submodule.add_mem _ (one_mem ⟨by simp, ?_⟩) (cons_supp _ _ _ ?_ ih)
    · intro y hy
      simp only [List.mem_cons, List.mem_map] at hy
      rcases hy with rfl | rfl | ⟨z, hz, rfl⟩
      · exact ⟨x, by simp, Or.inl rfl⟩
      · exact ⟨x, by simp, Or.inr rfl⟩
      · exact ⟨z, by simp [hz], Or.inr rfl⟩
    · rintro l' ⟨h1, h2⟩
      refine ⟨by simp [h1], ?_⟩
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨x, by simp, Or.inl rfl⟩
      · obtain ⟨z, hz, h⟩ := h2 y hy
        exact ⟨z, by simp [hz], h⟩

/-- the filling lemma -/
lemma fill (N : ℕ) (h : ℕ → X → X) (p : X) (A B : Set (List X)) (h0 : ∀ l ∈ A, ∀ x ∈ l, h 0 x = x)
    (hN : ∀ l ∈ A, ∀ x ∈ l, h N x = p)
    (hs : ∀ l ∈ A, ∀ j < N, ∀ l' : List X, l'.length = l.length + 1 →
      (∀ y ∈ l', ∃ x ∈ l, y = h j x ∨ y = h (j+1) x) → l' ∈ B)
    (hp : ∀ l ∈ A, List.replicate (l.length + 1) p ∈ B)
    (c : L X) (hc : c ∈ Finsupp.supported F F A) (hz : bd c = 0) :
    ∃ w ∈ Finsupp.supported F F B, bd w = c := by
  refine ⟨∑ j ∈ Finset.range N, P (h j) (h (j+1)) c + cons' p (mp (h N) c), ?_, ?_⟩
  · refine Submodule.add_mem _ (Submodule.sum_mem _ fun j hj => ?_) ?_
    · refine lc_supp _ A _ (fun l hl => ?_) hc
      refine Finsupp.supported_mono ?_ (pr_supp _ _ l)
      rintro l' ⟨h1, h2⟩
      exact hs l hl j (Finset.mem_range.1 hj) l' h1 h2
    · refine cons_supp p {l' | p :: l' ∈ B} _ (fun _ h => h) (mp_supp _ A _ (fun l hl => ?_) hc)
      have : l.map (h N) = List.replicate l.length p := by
        rw [List.eq_replicate_iff]
        refine ⟨by simp, fun y hy => ?_⟩
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        exact hN l hl x hx
      show p :: l.map (h N) ∈ B
      rw [this, ← List.replicate_succ]
      exact hp l hl
  · have h1 : ∀ j, bd (P (h j) (h (j+1)) c) = mp (h j) c + mp (h (j+1)) c := fun j => by
      have := prism (h j) (h (j+1)) c
      rwa [hz, map_zero, add_zero] at this
    have h2 : ∀ n, ∑ j ∈ Finset.range n, (mp (h j) c + mp (h (j+1)) c) = mp (h 0) c + mp (h n) c := by
      intro n
      induction n with
      | zero => simp [add_self']
      | succ n ih =>
        rw [Finset.sum_range_succ, ih,
          show ∀ a b e : L X, a + b + (b + e) = a + e + (b + b) from fun a b e => by abel, add_self', add_zero]
    have h3 : mp (h 0) c = c := by
      refine lc_congr (mp (h 0)) LinearMap.id A (fun l hl => ?_) hc
      have : l.map (h 0) = l := by
        conv_rhs => rw [← List.map_id l]
        exact List.map_congr_left fun x hx => h0 l hl x hx
      simp [this]
    rw [map_add, map_sum, Finset.sum_congr rfl fun j _ => h1 j, h2, h3, bd_cons, bd_mp, hz]
    simp [add_assoc, add_self']

end lists

section finsets
variable {X : Type*} [DecidableEq X]

noncomputable def cn (x : X) : (Finset X →₀ F) →ₗ[F] (Finset X →₀ F) :=
  Finsupp.linearCombination F fun s => if x ∈ s then 0 else one' (insert x s)

noncomputable def df (s : Finset X) : Finset X →₀ F := ∑ v ∈ s, one' (s.erase v)

noncomputable def D : (Finset X →₀ F) →ₗ[F] (Finset X →₀ F) := Finsupp.linearCombination F df

@[simp] lemma D_one (s : Finset X) : D (one' s) = df s := lc_one _ _
lemma cn_one (x : X) (s : Finset X) : cn x (one' s) = if x ∈ s then 0 else one' (insert x s) := lc_one _ _

lemma D_cn (x : X) (c : Finset X →₀ F) : D (cn x c) = c + cn x (D c) := by
  have : D ∘ₗ cn x = LinearMap.id + cn x ∘ₗ D := hom_ext' fun s => by
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, D_one, df, map_sum, cn_one]
    by_cases hx : x ∈ s
    · rw [if_pos hx, map_zero, Finset.sum_eq_single x]
      · rw [if_neg (Finset.notMem_erase x s), Finset.insert_erase hx, add_self']
      · intro v _ hv
        rw [if_pos (Finset.mem_erase.2 ⟨hv.symm, hx⟩)]
      · exact fun h => absurd hx h
    · rw [if_neg hx, D_one, df, Finset.sum_insert hx, Finset.erase_insert hx]
      congr 1
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvx : x ≠ v := fun h => hx (h ▸ hv)
      rw [if_neg (fun h => hx (Finset.mem_of_mem_erase h)), Finset.erase_insert_of_ne hvx]
  exact LinearMap.congr_fun this c

lemma D_D (c : Finset X →₀ F) : D (D c) = 0 := by
  have : D ∘ₗ D = (0 : (Finset X →₀ F) →ₗ[F] _) := hom_ext' fun s => by
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    induction s using Finset.induction_on with
    | empty => simp [df]
    | insert x s hx ih =>
      have : one' (insert x s) = cn x (one' s) := by rw [cn_one, if_neg hx]
      rw [this, D_cn, map_add, D_cn, ih, map_zero, add_zero, add_self']
  exact LinearMap.congr_fun this c

noncomputable def ql : List X → (Finset X →₀ F)
  | [] => one' ∅
  | x :: l => cn x (ql l)

noncomputable def q : L X →ₗ[F] (Finset X →₀ F) := Finsupp.linearCombination F ql

@[simp] lemma q_one (l : List X) : q (one' l) = ql l := lc_one _ _

lemma q_cons (x : X) (c : L X) : q (cons' x c) = cn x (q c) := by
  have : q ∘ₗ cons' x = cn x ∘ₗ q := hom_ext' fun l => by simp [ql]
  exact LinearMap.congr_fun this c

lemma D_q (c : L X) : D (q c) = q (bd c) := by
  have : D ∘ₗ q = q ∘ₗ (bd : L X →ₗ[F] L X) := hom_ext' fun l => by
    simp only [LinearMap.comp_apply, q_one, bd_one]
    induction l with
    | nil => simp [ql, d, df]
    | cons x l ih => simp [ql, d, D_cn, ih, q_cons]
  exact LinearMap.congr_fun this c

lemma ql_supp (l : List X) : ql l ∈ Finsupp.supported F F {s | s = l.toFinset ∧ s.card = l.length} := by
  induction l with
  | nil => exact one_mem (by simp)
  | cons x l ih =>
    refine lc_supp _ _ _ ?_ ih
    rintro s ⟨rfl, h2⟩
    split_ifs with h
    · exact Submodule.zero_mem _
    · exact one_mem ⟨by simp, by rw [Finset.card_insert_of_notMem h, h2]; rfl⟩

lemma df_ne (s : Finset X) (hs : s.Nonempty) : df s ≠ 0 := by
  obtain ⟨v, hv⟩ := hs
  intro h
  have := DFunLike.congr_fun h (s.erase v)
  unfold df at this
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single v] at this
  · simp [one'] at this
  · intro w hw hwv
    refine Finsupp.single_eq_of_ne ?_
    intro h
    have : v ∈ s.erase w := Finset.mem_erase.2 ⟨hwv.symm, hv⟩
    rw [← h] at this
    exact Finset.notMem_erase v s this
  · exact fun h => absurd hv h

lemma rn {K : Type*} [Field K] (V V' : Type*) [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
    [FiniteDimensional K V] (f : V →ₗ[K] V') :
    finrank K (LinearMap.range f) + finrank K (LinearMap.ker f) = finrank K V :=
  LinearMap.finrank_range_add_finrank_ker f

lemma aux1 : ∀ i : ZMod 2, i = i + 1 → False := by decide
lemma aux2 : ∀ a i : ZMod 2, ¬ a = i → a = i + 1 := by decide

/-- counting: exactness implies equality of even and odd counts -/
lemma count (K : Set (Finset X)) (hK : K.Finite) (hdown : ∀ s ∈ K, ∀ t ⊆ s, t ∈ K)
    (hex : ∀ z ∈ Finsupp.supported F F K, D z = 0 → ∃ w ∈ Finsupp.supported F F K, D w = z) :
    ∑ s ∈ hK.toFinset, (-1 : ℤ) ^ s.card = 0 := by
  classical
  let A : ZMod 2 → Set (Finset X) := fun i => {s | s ∈ K ∧ (s.card : ZMod 2) = i}
  let V : ZMod 2 → Submodule F (Finset X →₀ F) := fun i => Finsupp.supported F F (A i)
  have hAf : ∀ i, (A i).Finite := fun i => hK.subset fun s hs => hs.1
  have hVK : ∀ i, V i ≤ Finsupp.supported F F K := fun i => Finsupp.supported_mono fun s hs => hs.1
  have hdim : ∀ i, finrank F (V i) = (hAf i).toFinset.card := by
    intro i
    have : Fintype (A i) := (hAf i).fintype
    rw [(Finsupp.supportedEquivFinsupp (M := F) (R := F) (A i)).finrank_eq, finrank_finsupp_self,
      ← Set.toFinset_card]
    congr 1; ext; simp
  have hfd : ∀ i, FiniteDimensional F (V i) := by
    intro i
    have : Fintype (A i) := (hAf i).fintype
    exact Module.Finite.equiv (Finsupp.supportedEquivFinsupp (M := F) (R := F) (A i)).symm
  have hDV : ∀ i, ∀ c ∈ V i, D c ∈ V (i + 1) := by
    intro i c hc
    refine lc_supp _ (A i) _ (fun s hs => ?_) hc
    refine Submodule.sum_mem _ fun v hv => one_mem ⟨hdown s hs.1 _ (Finset.erase_subset _ _), ?_⟩
    have h1 := Finset.card_erase_add_one hv
    have h2 : (((s.erase v).card : ZMod 2) + 1) = i := by rw [← hs.2, ← h1]; push_cast; ring
    rw [← h2, add_assoc, show (1 + 1 : ZMod 2) = 0 from rfl, add_zero]
  have hdisj : ∀ i, ∀ c ∈ V i, c ∈ V (i+1) → c = 0 := by
    intro i c h1 h2
    have : c ∈ V i ⊓ V (i+1) := ⟨h1, h2⟩
    rw [← Finsupp.supported_inter] at this
    have he : A i ∩ A (i+1) = ∅ := by
      ext s; simp only [A, mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, h3⟩, _, h4⟩
      rw [h3] at h4
      exact aux1 i h4
    rw [he, Finsupp.supported_empty] at this
    exact this
  have hker : ∀ i, (LinearMap.ker (D.domRestrict (V i))).map (V i).subtype = (V (i+1)).map D := by
    intro i
    ext z
    constructor
    · rintro ⟨⟨z, hz⟩, h1, rfl⟩
      have h1 : D z = 0 := h1
      obtain ⟨w, hw, rfl⟩ := hex z (hVK i hz) h1
      let w0 := w.filter (fun s => (s.card : ZMod 2) = i)
      let w1 := w.filter (fun s => ¬ (s.card : ZMod 2) = i)
      have hw01 : w0 + w1 = w := Finsupp.filter_add_filter_not _ _
      have h0 : w0 ∈ V i := by
        intro s hs
        have hs := Finsupp.mem_support_iff.1 hs
        have h3 : (s.card : ZMod 2) = i := by
          by_contra h; exact hs (Finsupp.filter_apply_neg _ _ h)
        refine ⟨hw ?_, h3⟩
        rw [Finsupp.filter_apply_pos (fun s : Finset X => (s.card : ZMod 2) = i) _ h3] at hs
        exact Finsupp.mem_support_iff.2 hs
      have h1' : w1 ∈ V (i+1) := by
        intro s hs
        have hs := Finsupp.mem_support_iff.1 hs
        have h3 : ¬ (s.card : ZMod 2) = i := by
          intro h; exact hs (Finsupp.filter_apply_neg (fun s : Finset X => ¬ (s.card : ZMod 2) = i) _ (not_not.2 h))
        refine ⟨hw ?_, ?_⟩
        · rw [Finsupp.filter_apply_pos (fun s : Finset X => ¬ (s.card : ZMod 2) = i) _ h3] at hs
          exact Finsupp.mem_support_iff.2 hs
        · exact aux2 _ _ h3
      have h2 : D w0 = 0 := by
        refine hdisj i _ ?_ (hDV i _ h0)
        have h4 : D w0 = D w - D w1 := by rw [← hw01, map_add]; abel
        rw [h4]
        refine Submodule.sub_mem _ hz ?_
        have := hDV _ _ h1'
        rwa [add_assoc, show (1 + 1 : ZMod 2) = 0 from rfl, add_zero] at this
      refine ⟨w1, h1', ?_⟩
      show D w1 = D w
      rw [← hw01, map_add, h2, zero_add]
    · rintro ⟨w, hw, rfl⟩
      have := hDV _ _ hw
      rw [add_assoc, show (1 + 1 : ZMod 2) = 0 from rfl, add_zero] at this
      exact ⟨⟨_, this⟩, D_D w, rfl⟩
  have hrk : ∀ i, finrank F (V i) = finrank F ((V i).map D) + finrank F ((V (i+1)).map D) := by
    intro i
    have := rn (V i) (Finset X →₀ F) (D.domRestrict (V i))
    rw [← this, LinearMap.range_domRestrict, ← hker i,
      ← (Submodule.equivMapOfInjective _ (V i).injective_subtype _).finrank_eq]
  have heq : (hAf 0).toFinset.card = (hAf 1).toFinset.card := by
    rw [← hdim, ← hdim, hrk 0, hrk 1, show (1 + 1 : ZMod 2) = 0 from rfl, zero_add, add_comm]
  have hpar : ∀ s : Finset X, (-1 : ℤ) ^ s.card = if (s.card : ZMod 2) = 0 then 1 else -1 := by
    intro s
    by_cases h : Even s.card
    · rw [if_pos ((ZMod.natCast_eq_zero_iff_even).2 h), h.neg_one_pow]
    · rw [if_neg (fun h' => h ((ZMod.natCast_eq_zero_iff_even).1 h')), (Nat.not_even_iff_odd.1 h).neg_one_pow]
  simp only [hpar]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
  have e1 : hK.toFinset.filter (fun s => (s.card : ZMod 2) = 0) = (hAf 0).toFinset := by
    ext s; simp [A]
  have e2 : hK.toFinset.filter (fun s => ¬ (s.card : ZMod 2) = 0) = (hAf 1).toFinset := by
    ext s
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, A, mem_ofPred_eq]
    refine and_congr_right fun _ => ?_
    generalize (s.card : ZMod 2) = a
    revert a; decide
  rw [e1, e2, heq]; simp

end finsets

end MoiseHom

namespace MoiseCell
open MoiseChi MoiseHom Moise

lemma exists_max_lt {α : Type*} (T : Finset α) (f : α → ℝ) (ε : ℝ) (h : ∀ t ∈ T, f t < ε) :
    ∃ m < ε, ∀ t ∈ T, f t ≤ m := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨ε - 1, by linarith, by simp⟩
  | insert a T ha ih =>
    obtain ⟨m, h1, h2⟩ := ih fun t ht => h t (Finset.mem_insert_of_mem ht)
    refine ⟨max m (f a), max_lt h1 (h a (Finset.mem_insert_self _ _)), fun t ht => ?_⟩
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact le_max_right _ _
    · exact (h2 t ht).trans (le_max_left _ _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- small lists in a set -/
def sm (C : Set E) (ε : ℝ) (k : ℕ) : Set (List E) :=
  {l | l.length = k ∧ (∀ x ∈ l, x ∈ C) ∧ ∀ x ∈ l, ∀ y ∈ l, dist x y < ε}

lemma sm_replicate {C : Set E} {ε : ℝ} (hε : 0 < ε) {p : E} (hp : p ∈ C) (k : ℕ) :
    List.replicate k p ∈ sm C ε k := by
  refine ⟨by simp, ?_, ?_⟩
  · intro x hx; rw [List.eq_of_mem_replicate hx]; exact hp
  · intro x hx y hy
    rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy, dist_self]; exact hε

lemma convex_fill (C : Set E) (hC : Convex ℝ C) (hb : Bornology.IsBounded C) (p : E) (hp : p ∈ C)
    (ε : ℝ) (hε : 0 < ε) (k : ℕ) (c : L E) (hc : c ∈ Finsupp.supported F F (sm C ε k)) (hz : bd c = 0) :
    ∃ w ∈ Finsupp.supported F F (sm C ε (k+1)), bd w = c := by
  classical
  obtain ⟨m, hm, hm'⟩ := exists_max_lt (c.support.biUnion fun l => l.toFinset ×ˢ l.toFinset)
    (fun t => dist t.1 t.2) ε (by
      rintro ⟨x, y⟩ h
      simp only [Finset.mem_biUnion, Finset.mem_product, List.mem_toFinset] at h
      obtain ⟨l, hl, hx, hy⟩ := h
      exact (hc hl).2.2 x hx y hy)
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  have hR0 : 0 ≤ R := (norm_nonneg p).trans (hR p hp)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * R / (ε - m))
  have hεm : 0 < ε - m := by linarith
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hNe : 2 * R / N < ε - m := by
    rw [div_lt_iff₀ hεm] at hN; rw [div_lt_iff₀ hN0]; linarith
  let h : ℕ → E → E := fun j x => AffineMap.lineMap x p ((j : ℝ) / N)
  have hmem : ∀ j ≤ N, ∀ x ∈ C, h j x ∈ C := fun j hj x hx =>
    hC.lineMap_mem hx hp ⟨by positivity, by
      rw [div_le_one hN0]; exact_mod_cast hj⟩
  have hd : ∀ i j : ℕ, i ≤ N → |(i : ℝ) - j| ≤ 1 → ∀ x ∈ C, ∀ y ∈ C, ∀ hxy : dist x y ≤ m,
      dist (h i x) (h j y) < ε := by
    intro i j hi hij x hx y hy hxy
    have hi' : (i : ℝ) / N ≤ 1 := by rw [div_le_one hN0]; exact_mod_cast hi
    have hi0 : (0 : ℝ) ≤ (i : ℝ) / N := by positivity
    have e : h i x - h j y = (1 - (i : ℝ) / N) • (x - y) + (((i : ℝ) - j) / N) • (p - y) := by
      simp only [h, AffineMap.lineMap_apply_module', sub_div]
      module
    have h1 : ‖p - y‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith [hR p hp, hR y hy])
    have h2 : ‖(1 - (i : ℝ) / N) • (x - y)‖ ≤ m := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm]
      calc _ ≤ 1 * dist x y := by gcongr; linarith
        _ ≤ m := by linarith
    have h3 : ‖(((i : ℝ) - j) / N) • (p - y)‖ ≤ 2 * R / N := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hN0, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hN0.le
      calc |(i : ℝ) - j| * ‖p - y‖ ≤ 1 * (2 * R) := mul_le_mul hij h1 (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    rw [dist_eq_norm, e]
    calc _ ≤ _ := norm_add_le _ _
      _ < ε := by linarith
  refine fill N h p (c.support : Set (List E)) (sm C ε (k+1)) ?_ ?_ ?_ ?_ c (fun _ h => h) hz
  · intro l _ x _; simp [h]
  · intro l _ x _; simp [h, div_self hN0.ne']
  · intro l hl j hj l' h1 h2
    have hl' := hc hl
    refine ⟨by rw [h1, hl'.1], ?_, ?_⟩
    · intro y hy
      obtain ⟨x, hx, rfl | rfl⟩ := h2 y hy
      · exact hmem j hj.le x (hl'.2.1 x hx)
      · exact hmem (j+1) hj x (hl'.2.1 x hx)
    · intro a ha b hb
      obtain ⟨x, hx, hax⟩ := h2 a ha
      obtain ⟨y, hy, hby⟩ := h2 b hb
      have hxy : dist x y ≤ m := hm' (x, y) (by
        simp only [Finset.mem_biUnion, Finset.mem_product, List.mem_toFinset]
        exact ⟨l, hl, hx, hy⟩)
      have hxC := hl'.2.1 x hx
      have hyC := hl'.2.1 y hy
      rcases hax with rfl | rfl <;> rcases hby with rfl | rfl
      · exact hd _ _ hj.le (by simp) x hxC y hyC hxy
      · exact hd _ _ hj.le (by push_cast; simp) x hxC y hyC hxy
      · exact hd _ _ hj (by push_cast; simp) x hxC y hyC hxy
      · exact hd _ _ hj (by simp) x hxC y hyC hxy
  · intro l hl
    rw [(hc hl).1]
    exact sm_replicate hε hp _

lemma contraction {n : ℕ} (S : Set E) (hS : IsCompact S)
    (φ : S ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε > 0, ∃ N : ℕ, ∃ h : ℕ → E → E, ∃ p ∈ S, (∀ x ∈ S, h 0 x = x) ∧ (∀ x ∈ S, h N x = p) ∧
      ∀ x ∈ S, ∀ y ∈ S, dist x y < ε → ∀ j < N, ∀ a b, (a = h j x ∨ a = h (j+1) x) →
        (b = h j y ∨ b = h (j+1) y) → a ∈ S ∧ dist a b < δ := by
  classical
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  let H : unitInterval × S → S := fun q => φ.symm ⟨(1 - (q.1 : ℝ)) • (φ q.2 : EuclideanSpace ℝ (Fin n)), by
    have h1 := (φ q.2).2
    rw [mem_closedBall_zero_iff] at h1 ⊢
    rw [norm_smul, Real.norm_of_nonneg (by linarith [q.1.2.2])]
    have := q.1.2.1; have := q.1.2.2
    nlinarith [norm_nonneg (φ q.2 : EuclideanSpace ℝ (Fin n))]⟩
  have hH : Continuous H := by
    refine φ.symm.continuous.comp (Continuous.subtype_mk ?_ _)
    fun_prop
  have hU := CompactSpace.uniformContinuous_of_continuous hH
  rw [Metric.uniformContinuous_iff] at hU
  obtain ⟨ε, hε, hU⟩ := hU δ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hNε : 1 / (N : ℝ) < ε := by
    rw [div_lt_iff₀ hN0]; rw [div_lt_iff₀ hε] at hN; linarith
  let τ : ℕ → unitInterval := fun j => Set.projIcc 0 1 zero_le_one ((j : ℝ) / N)
  have hτ : ∀ j ≤ N, (τ j : ℝ) = (j : ℝ) / N := fun j hj => by
    simp only [τ]
    rw [Set.projIcc_of_mem zero_le_one ⟨by positivity, by rw [div_le_one hN0]; exact_mod_cast hj⟩]
  let h : ℕ → E → E := fun j x => if hx : x ∈ S then (H (τ j, ⟨x, hx⟩) : E) else x
  have hh : ∀ j x (hx : x ∈ S), h j x = H (τ j, ⟨x, hx⟩) := fun j x hx => by simp only [h, dif_pos hx]
  let p : S := φ.symm ⟨0, by simp⟩
  refine ⟨ε, hε, N, h, p, p.2, ?_, ?_, ?_⟩
  · intro x hx
    rw [hh _ _ hx]
    have : (τ 0 : ℝ) = 0 := by rw [hτ 0 (Nat.zero_le _)]; simp
    have h2 : H (τ 0, ⟨x, hx⟩) = ⟨x, hx⟩ := by
      simp only [H]
      rw [Homeomorph.symm_apply_eq]
      apply Subtype.ext
      simp [this]
    rw [h2]
  · intro x hx
    rw [hh _ _ hx]
    have : (τ N : ℝ) = 1 := by rw [hτ N le_rfl, div_self hN0.ne']
    congr 1
    simp only [H, p]
    congr 1
    apply Subtype.ext
    simp [this]
  · intro x hx y hy hxy j hj a b ha hb
    have key : ∀ i k : ℕ, i ≤ N → k ≤ N → |(i : ℝ) - k| ≤ 1 → dist (h i x) (h k y) < δ := by
      intro i k hi hk hik
      rw [hh _ _ hx, hh _ _ hy]
      refine hU ?_
      rw [Prod.dist_eq]
      refine max_lt ?_ hxy
      show dist (τ i : ℝ) (τ k : ℝ) < ε
      rw [hτ i hi, hτ k hk, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hN0]
      exact lt_of_le_of_lt (by gcongr) hNε
    refine ⟨?_, ?_⟩
    · rcases ha with rfl | rfl <;> rw [hh _ _ hx] <;> exact Subtype.coe_prop _
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact key _ _ hj.le hj.le (by simp)
      · exact key _ _ hj.le hj (by push_cast; simp)
      · exact key _ _ hj hj.le (by push_cast; simp)
      · exact key _ _ hj hj (by simp)

lemma carrier_sub {n : ℕ} (K : EuclideanComplex n) {σ : Simplex n} (hσ : σ ∈ K.simplices) :
    σ.carrier ⊆ K.polyhedron := fun x hx => by
  simp only [EuclideanComplex.polyhedron, mem_iUnion]; exact ⟨σ, hσ, hx⟩

lemma carrier_compact {n : ℕ} (σ : Simplex n) : IsCompact σ.carrier :=
  σ.vertices.finite_toSet.isCompact_convexHull (𝕜 := ℝ)

lemma poly_compact {n : ℕ} (K : EuclideanComplex n) (hK : K.IsFinite) : IsCompact K.polyhedron :=
  hK.isCompact_biUnion fun σ _ => carrier_compact σ

lemma vertex_map {n : ℕ} (K : EuclideanComplex n) (hK : K.IsFinite) :
    ∃ δ > 0, ∃ v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      (∀ σ ∈ K.simplices, ∀ x ∈ σ.carrier, v x ∈ σ.vertices) ∧
      (∀ x ∈ K.polyhedron, ∀ y, dist y x < δ → ∀ σ ∈ K.simplices, y ∈ σ.carrier → v x ∈ σ.vertices) := by
  classical
  let U : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)) := fun v =>
    (⋃ σ ∈ {σ ∈ K.simplices | v ∉ σ.vertices}, σ.carrier)ᶜ
  have hU : ∀ v, IsOpen (U v) := fun v => by
    refine (Set.Finite.isClosed_biUnion (hK.subset fun σ h => h.1) fun σ _ => ?_).isOpen_compl
    exact (carrier_compact σ).isClosed
  have hcov : K.polyhedron ⊆ ⋃ v, U v := by
    intro x hx
    obtain ⟨σ, hσ, hxσ⟩ := exists_pos K x hx
    obtain ⟨v, hv⟩ := σ.nonempty
    refine mem_iUnion.2 ⟨v, ?_⟩
    intro h
    simp only [mem_iUnion] at h
    obtain ⟨τ, ⟨hτ, hvτ⟩, hxτ⟩ := h
    obtain ⟨ρ, _, h3, h4, h5⟩ := K.inter_face hσ hτ ⟨x, pos_sub _ hxσ, hxτ⟩
    have h6 : ρ = σ := face_eq σ ρ h3 x hxσ (by rw [h5]; exact ⟨pos_sub _ hxσ, hxτ⟩)
    subst h6
    exact hvτ (h4 hv)
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (poly_compact K hK) hU hcov
  have h' : ∀ x, ∃ v, x ∈ K.polyhedron → Metric.ball x δ ⊆ U v := by
    intro x
    by_cases hx : x ∈ K.polyhedron
    · obtain ⟨v, hv⟩ := h x hx; exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose v hv using h'
  have key : ∀ x ∈ K.polyhedron, ∀ y, dist y x < δ → ∀ σ ∈ K.simplices, y ∈ σ.carrier → v x ∈ σ.vertices := by
    intro x hx y hy σ hσ hyσ
    by_contra hn
    refine hv x hx (Metric.mem_ball.2 hy) ?_
    simp only [mem_iUnion]
    exact ⟨σ, ⟨hσ, hn⟩, hyσ⟩
  exact ⟨δ, hδ, v, fun σ hσ x hx => key x (carrier_sub K hσ hx) x (by simpa using hδ) σ hσ hx, key⟩

lemma T_supp {X : Type*} [DecidableEq X] (v : X → X) (A : Set (List X)) (N : Submodule F (Finset X →₀ F))
    (h : ∀ l ∈ A, ql (l.map v) ∈ N) {c : L X} (hc : c ∈ Finsupp.supported F F A) : q (mp v c) ∈ N := by
  have e : q ∘ₗ mp v = Finsupp.linearCombination F fun l : List X => ql (l.map v) :=
    hom_ext' fun l => by simp [lc_one]
  have := lc_supp _ A N h hc
  rw [← e] at this
  exact this

lemma f2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

open Classical in
theorem exact_complex {n m : ℕ} (K : EuclideanComplex n) (hK : K.IsFinite)
    (φ : K.polyhedron ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)
    (KK : Set (Finset (EuclideanSpace ℝ (Fin n))))
    (hKK : KK = {s | s = ∅ ∨ ∃ σ ∈ K.simplices, σ.vertices = s})
    (z : Finset (EuclideanSpace ℝ (Fin n)) →₀ F)
    (hz : z ∈ Finsupp.supported F F KK) (hDz : D z = 0) :
    ∃ w ∈ Finsupp.supported F F KK, D w = z := by
  have hdown : ∀ s ∈ KK, ∀ t ⊆ s, t ∈ KK := by
    rw [hKK]
    rintro s hs t hts
    rcases t.eq_empty_or_nonempty with rfl | ht
    · exact Or.inl rfl
    rcases hs with rfl | ⟨σ, hσ, rfl⟩
    · exact absurd (Finset.subset_empty.1 hts) ht.ne_empty
    · exact Or.inr ⟨⟨t, ht, σ.affineIndep.mono hts⟩, K.face_closed hσ hts, rfl⟩
  have hhull : ∀ s ∈ KK, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin n))) ⊆ K.polyhedron := by
    rw [hKK]
    rintro s (rfl | ⟨σ, hσ, rfl⟩)
    · simp
    · exact carrier_sub K hσ
  obtain ⟨δ, hδ, v, hv1, hv2⟩ := vertex_map K hK
  obtain ⟨ε, hε, N, h, p, hp, h0, hN, hh⟩ := contraction K.polyhedron (poly_compact K hK) φ δ hδ
  -- the singular lift
  have hS : ∀ k : ℕ, ∃ Φ : Finset (EuclideanSpace ℝ (Fin n)) → L (EuclideanSpace ℝ (Fin n)),
      Φ ∅ = one' [] ∧ ∀ s ∈ KK, s.card ≤ k →
        Φ s ∈ Finsupp.supported F F (sm (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin n)))) ε s.card) ∧
        bd (Φ s) = Finsupp.linearCombination F Φ (df s) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ => one' [], rfl, fun s _ hs => ?_⟩
      have : s = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hs)
      subst this
      exact ⟨one_mem ⟨by simp, by simp, by simp⟩, by simp [df, d]⟩
    | succ k ih =>
      obtain ⟨Φ, h1, h2⟩ := ih
      have hstep : ∀ s, ∃ w, (s ∈ KK → s.card = k + 1 →
          w ∈ Finsupp.supported F F (sm (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin n)))) ε s.card) ∧
          bd w = Finsupp.linearCombination F Φ (df s)) := by
        intro s
        by_cases hs : s ∈ KK ∧ s.card = k + 1
        swap
        · exact ⟨0, fun h h' => absurd ⟨h, h'⟩ hs⟩
        obtain ⟨hs, hcard⟩ := hs
        have hne : s.Nonempty := Finset.card_pos.1 (by omega)
        have hdf : df s ∈ Finsupp.supported F F {t | t ∈ KK ∧ t.card = k ∧ t ⊆ s} := by
          refine Submodule.sum_mem _ fun u hu => one_mem ⟨hdown s hs _ (Finset.erase_subset _ _), ?_,
            Finset.erase_subset _ _⟩
          rw [Finset.card_erase_of_mem hu, hcard]; rfl
        have hzc : bd (Finsupp.linearCombination F Φ (df s)) = 0 := by
          have e : (bd ∘ₗ Finsupp.linearCombination F Φ) (df s) =
              (Finsupp.linearCombination F Φ ∘ₗ D) (df s) := by
            refine lc_congr _ _ _ (fun t ht => ?_) hdf
            simp only [LinearMap.comp_apply, lc_one, D_one]
            exact (h2 t ht.1 ht.2.1.le).2
          have e2 : D (df s) = 0 := by rw [← D_one, D_D]
          simpa [e2] using e
        obtain ⟨u, hu⟩ := hne
        obtain ⟨w, hw1, hw2⟩ := convex_fill (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin n))))
          (convex_convexHull ℝ _) (isBounded_convexHull.2 s.finite_toSet.isBounded) u
          (subset_convexHull ℝ _ hu) ε hε k (Finsupp.linearCombination F Φ (df s))
          (by
            refine lc_supp _ _ _ (fun t ht => ?_) hdf
            refine Finsupp.supported_mono ?_ (h2 t ht.1 ht.2.1.le).1
            rintro l ⟨l1, l2, l3⟩
            exact ⟨l1.trans ht.2.1, fun x hx => convexHull_mono (by exact_mod_cast ht.2.2) (l2 x hx), l3⟩) hzc
        exact ⟨w, fun _ _ => ⟨by rw [hcard]; exact hw1, hw2⟩⟩
      choose W hW using hstep
      let Φ' : Finset (EuclideanSpace ℝ (Fin n)) → L (EuclideanSpace ℝ (Fin n)) :=
        fun s => if s.card ≤ k then Φ s else W s
      have hΦ : ∀ s, s.card ≤ k → Φ' s = Φ s := fun s hs => if_pos hs
      have hlc : ∀ s : Finset (EuclideanSpace ℝ (Fin n)), s.card ≤ k + 1 →
          Finsupp.linearCombination F Φ' (df s) = Finsupp.linearCombination F Φ (df s) := by
        intro s hs
        simp only [df, map_sum, lc_one]
        refine Finset.sum_congr rfl fun u hu => hΦ _ ?_
        rw [Finset.card_erase_of_mem hu]; omega
      refine ⟨Φ', by rw [hΦ _ (by simp), h1], fun s hs hsk => ?_⟩
      rw [hlc s hsk]
      by_cases hk : s.card ≤ k
      · rw [hΦ s hk]; exact h2 s hs hk
      · have : Φ' s = W s := if_neg hk
        rw [this]; exact hW s hs (by omega)
  obtain ⟨Φ, hΦ0, hΦ⟩ := hS (n + 1)
  have hcard : ∀ s ∈ KK, s.card ≤ n + 1 := by
    rw [hKK]
    rintro s (rfl | ⟨σ, hσ, rfl⟩)
    · simp
    · have := dim_le σ
      unfold Simplex.dim at this
      omega
  replace hΦ := fun s hs => hΦ s hs (hcard s hs)
  let S := Finsupp.linearCombination F Φ
  let T := (q : L (EuclideanSpace ℝ (Fin n)) →ₗ[F] _) ∘ₗ mp v
  have hDT : ∀ c, D (T c) = T (bd c) := fun c => by simp only [T, LinearMap.comp_apply, D_q, bd_mp]
  have hbS : ∀ c ∈ Finsupp.supported F F KK, bd (S c) = S (D c) := by
    intro c hc
    refine lc_congr (bd ∘ₗ S) (S ∘ₗ D) KK (fun s hs => ?_) hc
    simp only [LinearMap.comp_apply, S, lc_one, D_one]
    exact (hΦ s hs).2
  have hTS1 : ∀ k, ∀ s ∈ KK, s.card = k → T (Φ s) = one' s := by
    intro k
    induction k with
    | zero =>
      intro s hs hk
      have : s = ∅ := Finset.card_eq_zero.1 hk
      subst this
      simp [hΦ0, T, ql]
    | succ k ih =>
      intro s hs hk
      have hne : s.Nonempty := Finset.card_pos.1 (by omega)
      have hsupp : T (Φ s) ∈ Finsupp.supported F F {s} := by
        refine T_supp v _ _ ?_ (hΦ s hs).1
        rintro l ⟨l1, l2, l3⟩
        refine Finsupp.supported_mono ?_ (ql_supp _)
        rintro t ⟨rfl, ht⟩
        refine Finset.eq_of_subset_of_card_le ?_ (by rw [ht, List.length_map, l1])
        intro y hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
        have hs' := hs
        rw [hKK] at hs'
        rcases hs' with rfl | ⟨σ, hσ, rfl⟩
        · exact absurd rfl hne.ne_empty
        · exact hv1 σ hσ x (l2 x hx)
      obtain ⟨a, ha⟩ : ∃ a : F, T (Φ s) = a • one' s := by
        rw [Finsupp.supported_eq_span_single, image_singleton, Submodule.mem_span_singleton] at hsupp
        obtain ⟨a, ha⟩ := hsupp
        exact ⟨a, ha.symm⟩
      have h1 : D (T (Φ s)) = df s := by
        rw [hDT, (hΦ s hs).2]
        simp only [df, map_sum, lc_one]
        refine Finset.sum_congr rfl fun u hu => ih _ (hdown s hs _ (Finset.erase_subset _ _)) ?_
        rw [Finset.card_erase_of_mem hu, hk]; rfl
      have ha' : a = 0 ∨ a = 1 := f2 a
      rcases ha' with rfl | rfl
      · rw [ha, zero_smul, map_zero] at h1
        exact absurd h1.symm (df_ne s hne)
      · rw [ha, one_smul]
  have hTS : T (S z) = z := by
    refine lc_congr (T ∘ₗ S) LinearMap.id KK (fun s hs => ?_) hz
    simp only [LinearMap.comp_apply, S, lc_one, LinearMap.id_apply]
    exact hTS1 _ s hs rfl
  let A : Set (List (EuclideanSpace ℝ (Fin n))) :=
    {l | (∀ x ∈ l, x ∈ K.polyhedron) ∧ ∀ x ∈ l, ∀ y ∈ l, dist x y < ε}
  let B : Set (List (EuclideanSpace ℝ (Fin n))) :=
    {l | (∀ x ∈ l, x ∈ K.polyhedron) ∧ ∀ x ∈ l, ∀ y ∈ l, dist x y < δ}
  obtain ⟨w, hw1, hw2⟩ := fill N h p A B (fun l hl x hx => h0 x (hl.1 x hx))
    (fun l hl x hx => hN x (hl.1 x hx))
    (by
      intro l hl j hj l' _ h2
      refine ⟨fun a ha => ?_, fun a ha b hb => ?_⟩
      · obtain ⟨x, hx, hax⟩ := h2 a ha
        exact (hh x (hl.1 x hx) x (hl.1 x hx) (by simpa using hε) j hj a _ hax (Or.inl rfl)).1
      · obtain ⟨x, hx, hax⟩ := h2 a ha
        obtain ⟨y, hy, hby⟩ := h2 b hb
        exact (hh x (hl.1 x hx) y (hl.1 y hy) (hl.2 x hx y hy) j hj a b hax hby).2)
    (by
      intro l _
      have := sm_replicate hδ hp (l.length + 1)
      exact ⟨this.2.1, this.2.2⟩)
    (S z)
    (by
      refine lc_supp _ KK _ (fun s hs => ?_) hz
      refine Finsupp.supported_mono ?_ (hΦ s hs).1
      rintro l ⟨_, l2, l3⟩
      exact ⟨fun x hx => hhull s hs (l2 x hx), l3⟩)
    (by rw [hbS z hz, hDz, map_zero])
  refine ⟨T w, ?_, by rw [hDT, hw2, hTS]⟩
  refine T_supp v B _ ?_ hw1
  rintro l ⟨l1, l2⟩
  refine Finsupp.supported_mono ?_ (ql_supp _)
  rintro t ⟨rfl, -⟩
  rcases l with _ | ⟨x, l⟩
  · rw [hKK]; exact Or.inl (by simp)
  · have hx := l1 x (by simp)
    obtain ⟨σ, hσ, hxσ⟩ := exists_pos K x hx
    refine hdown σ.vertices (by rw [hKK]; exact Or.inr ⟨σ, hσ, rfl⟩) _ ?_
    intro y hy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
    exact hv2 u (l1 u hu) x (l2 x (by simp) u hu) σ hσ (pos_sub _ hxσ)

theorem cell_chi {n m : ℕ} (K : EuclideanComplex n) (hK : K.IsFinite)
    (φ : K.polyhedron ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) : eulerChar K = 1 := by
  classical
  let KK : Set (Finset (EuclideanSpace ℝ (Fin n))) := {s | s = ∅ ∨ ∃ σ ∈ K.simplices, σ.vertices = s}
  have hKKe : KK = insert ∅ (Simplex.vertices '' K.simplices) := by
    ext s; simp only [KK, mem_insert_iff, mem_image]; rfl
  have hfin : KK.Finite := by rw [hKKe]; exact (hK.image _).insert _
  have hdown : ∀ s ∈ KK, ∀ t ⊆ s, t ∈ KK := by
    rintro s hs t hts
    rcases t.eq_empty_or_nonempty with rfl | ht
    · exact Or.inl rfl
    rcases hs with rfl | ⟨σ, hσ, rfl⟩
    · exact absurd (Finset.subset_empty.1 hts) ht.ne_empty
    · exact Or.inr ⟨⟨t, ht, σ.affineIndep.mono hts⟩, K.face_closed hσ hts, rfl⟩
  have h1 := count KK hfin hdown (fun z hz hD => exact_complex K hK φ KK rfl z hz hD)
  have h2 : hfin.toFinset = insert ∅ (hK.toFinset.image Simplex.vertices) := by
    ext s; simp only [Set.Finite.mem_toFinset, Finset.mem_insert, Finset.mem_image]
    rw [hKKe]
    simp only [mem_insert_iff, mem_image]
    exact or_congr_right (exists_congr fun σ => and_congr_left fun _ => (hK.mem_toFinset).symm)
  rw [h2, Finset.sum_insert, Finset.sum_image] at h1
  · rw [eulerChar_eq K hK]
    have h3 : ∀ σ ∈ hK.toFinset, (-1 : ℤ) ^ σ.vertices.card = - (-1) ^ σ.dim := by
      intro σ _
      have := σ.nonempty.card_pos
      have h4 : σ.vertices.card = σ.dim + 1 := by unfold Simplex.dim; omega
      rw [h4, pow_succ]; ring
    rw [Finset.sum_congr rfl h3, Finset.sum_neg_distrib] at h1
    simp only [Finset.card_empty, pow_zero] at h1
    linarith
  · intro σ _ τ _ h
    exact simplex_ext h
  · intro h
    obtain ⟨σ, _, h⟩ := Finset.mem_image.1 h
    exact σ.nonempty.ne_empty h

end MoiseCell

open Moise in
theorem solution {n : ℕ} (K : EuclideanComplex n)
    (hfin : K.IsFinite) (hcell : IsCell 2 K.polyhedron) :
    eulerChar K = 1 := by
  obtain ⟨φ⟩ := hcell
  exact MoiseCell.cell_chi K hfin φ
