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

lemma RO_map {n m : ℕ} (A : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] (Fin m → ℝ))
    {C : Set (EuclideanSpace ℝ (Fin n))} {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (h : RO C W) :
    RO (A '' C) (W.map A.linear) where
  ne := h.ne.image A
  conv := h.conv.affine_image A
  sub := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨y - x, h.sub x hx y hy, by simpa using A.linearMap_vsub y x⟩
  opn := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨w, hw, rfl⟩
    obtain ⟨ε, h1, h2⟩ := h.opn x hx w hw
    refine ⟨ε, h1, _, h2, ?_⟩
    have := A.map_vadd x (ε • w)
    simp only [vadd_eq_add, map_smul] at this
    rw [add_comm x, this, add_comm]

lemma RO_finrank {n m : ℕ} (A : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] (Fin m → ℝ))
    {C : Set (EuclideanSpace ℝ (Fin n))} {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (h : RO C W)
    (hA : InjOn A C) : finrank ℝ (W.map A.linear) = finrank ℝ W := by
  have hinj : Function.Injective (A.linear.domRestrict W) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨w, hw⟩ h0
    have h0 : A.linear w = 0 := h0
    obtain ⟨x, hx⟩ := h.ne
    obtain ⟨ε, h1, h2⟩ := h.opn x hx w hw
    have := hA h2 hx (by
      have := A.map_vadd x (ε • w)
      simp only [vadd_eq_add, map_smul, h0, smul_zero, zero_add] at this
      rw [add_comm x, this])
    have h3 : ε • w = 0 := by simpa using this
    exact Subtype.ext ((smul_eq_zero.1 h3).resolve_left h1.ne')
  have := LinearMap.finrank_range_of_inj hinj
  rwa [LinearMap.range_domRestrict] at this

theorem pl_poly {n m : ℕ} (K : EuclideanComplex n) (L : EuclideanComplex m)
    (hK : K.IsFinite) (hL : L.IsFinite) (g : K.polyhedron ≃ L.polyhedron)
    (hg : ∀ σ ∈ K.simplices, ∃ A : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin m),
      ∀ x : K.polyhedron, x.1 ∈ σ.carrier → (g x : EuclideanSpace ℝ (Fin m)) = A x.1) :
    eulerChar K = eulerChar L := by
  classical
  let e := WithLp.linearEquiv 2 ℝ (Fin m → ℝ)
  have hg' : ∀ σ : Simplex n, ∃ A : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin m),
      σ ∈ K.simplices → ∀ x : K.polyhedron, x.1 ∈ σ.carrier →
        (g x : EuclideanSpace ℝ (Fin m)) = A x.1 := by
    intro σ
    by_cases h : σ ∈ K.simplices
    · obtain ⟨A, hA⟩ := hg σ h; exact ⟨A, fun _ => hA⟩
    · exact ⟨AffineMap.const ℝ _ 0, fun h' => absurd h' h⟩
  choose A hA using hg'
  have hin : ∀ σ ∈ K.simplices, σ.carrier ⊆ K.polyhedron := fun σ hσ x hx => by
    simp only [EuclideanComplex.polyhedron, mem_iUnion]; exact ⟨σ, hσ, hx⟩
  let el : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] (Fin m → ℝ) := (e : _ →ₗ[ℝ] _).toAffineMap
  let s : Finset (Simplex n ⊕ Simplex m) := hK.toFinset.disjSum hL.toFinset
  let C : Simplex n ⊕ Simplex m → Set (Fin m → ℝ) :=
    Sum.elim (fun σ => (el.comp (A σ)) '' pos σ) (fun σ => el '' pos σ)
  let W : Simplex n ⊕ Simplex m → Submodule ℝ (Fin m → ℝ) :=
    Sum.elim (fun σ => (vectorSpan ℝ (σ.vertices : Set (EuclideanSpace ℝ (Fin n)))).map
        (el.comp (A σ)).linear)
      (fun σ => (vectorSpan ℝ (σ.vertices : Set (EuclideanSpace ℝ (Fin m)))).map el.linear)
  have hel : Function.Injective el := e.injective
  have hinj : ∀ σ ∈ K.simplices, InjOn (el.comp (A σ)) (pos σ) := by
    intro σ hσ x hx y hy hxy
    have hx' := hin σ hσ (pos_sub _ hx)
    have hy' := hin σ hσ (pos_sub _ hy)
    have h1 := hA σ hσ ⟨x, hx'⟩ (pos_sub _ hx)
    have h2 := hA σ hσ ⟨y, hy'⟩ (pos_sub _ hy)
    have h3 : A σ x = A σ y := hel hxy
    have := g.injective (Subtype.ext (h1.trans (h3.trans h2.symm)))
    exact congrArg Subtype.val this
  have hbd : ∀ {k : ℕ} (σ : Simplex k) (B : EuclideanSpace ℝ (Fin k) →ᵃ[ℝ] (Fin m → ℝ)),
      ∃ R : ℝ, ∀ x ∈ B '' pos σ, ∀ j, |x j| ≤ R := by
    intro k σ B
    have hc : IsCompact (B '' σ.carrier) := by
      refine IsCompact.image ?_ B.continuous_of_finiteDimensional
      exact σ.vertices.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
    obtain ⟨R, hR⟩ := hc.isBounded.exists_norm_le
    refine ⟨R, fun x hx j => (norm_le_pi_norm x j).trans (hR _ (image_mono (pos_sub _) hx))⟩
  have hr : Function.Injective el := hel
  have := core m s (Sum.elim (fun _ => 1) (fun _ => -1)) C W ?_ ?_ ?_
  · rw [Finset.sum_disjSum] at this
    simp only [Sum.elim_inl, Sum.elim_inr, one_mul, neg_mul, Finset.sum_neg_distrib, W] at this
    rw [eulerChar_eq K hK, eulerChar_eq L hL]
    have e1 : ∀ σ ∈ hK.toFinset, (-1 : ℤ) ^ finrank ℝ ((vectorSpan ℝ
        (σ.vertices : Set (EuclideanSpace ℝ (Fin n)))).map (el.comp (A σ)).linear) =
        (-1) ^ σ.dim := fun σ hσ => by
      rw [RO_finrank _ (pos_RO σ) (hinj σ (hK.mem_toFinset.1 hσ)), dim_eq]
    have e2 : ∀ σ ∈ hL.toFinset, (-1 : ℤ) ^ finrank ℝ ((vectorSpan ℝ
        (σ.vertices : Set (EuclideanSpace ℝ (Fin m)))).map el.linear) =
        (-1) ^ σ.dim := fun σ hσ => by
      rw [RO_finrank _ (pos_RO σ) hr.injOn, dim_eq]
    have e3 := Finset.sum_congr rfl e1
    have e4 := Finset.sum_congr rfl e2
    exact (e3.symm.trans (add_neg_eq_zero.1 this)).trans e4
  · rintro (σ | σ) _
    · exact RO_map _ (pos_RO σ)
    · exact RO_map _ (pos_RO σ)
  · rintro (σ | σ) _
    · exact hbd σ _
    · exact hbd σ _
  · intro z
    obtain ⟨y, rfl⟩ : ∃ y, el y = z := e.surjective z
    rw [Finset.sum_disjSum]
    simp only [Sum.elim_inl, Sum.elim_inr, one_mul, neg_mul, Finset.sum_neg_distrib, C]
    have e2 : ∀ σ ∈ hL.toFinset, ind (el '' pos σ) (el y) = ind (pos σ) y := fun σ _ => by
      by_cases hy : y ∈ pos σ
      · rw [ind_mem hy, ind_mem (mem_image_of_mem _ hy)]
      · rw [ind_not hy, ind_not]
        rintro ⟨y', h1, h2⟩
        exact hy (hel h2 ▸ h1)
    rw [Finset.sum_congr rfl e2, sum_ind]
    by_cases hy : y ∈ L.polyhedron
    · have e1 : ∀ σ ∈ hK.toFinset, ind ((el.comp (A σ)) '' pos σ) (el y) =
          ind (pos σ) (g.symm ⟨y, hy⟩ : EuclideanSpace ℝ (Fin n)) := fun σ hσ => by
        have hσ := hK.mem_toFinset.1 hσ
        by_cases hx : (g.symm ⟨y, hy⟩ : EuclideanSpace ℝ (Fin n)) ∈ pos σ
        · rw [ind_mem hx, ind_mem]
          refine ⟨_, hx, ?_⟩
          have := hA σ hσ (g.symm ⟨y, hy⟩) (pos_sub _ hx)
          rw [Equiv.apply_symm_apply] at this
          show el (A σ _) = _
          rw [← this]
        · rw [ind_not hx, ind_not]
          rintro ⟨x, h1, h2⟩
          have h3 : A σ x = y := hel h2
          have h4 := hA σ hσ ⟨x, hin σ hσ (pos_sub _ h1)⟩ (pos_sub _ h1)
          have h5 : g ⟨x, hin σ hσ (pos_sub _ h1)⟩ = ⟨y, hy⟩ := Subtype.ext (h4.trans h3)
          apply hx
          rw [← h5, Equiv.symm_apply_apply]
          exact h1
      rw [Finset.sum_congr rfl e1, sum_ind, ind_mem hy, ind_mem (Subtype.coe_prop _)]; rfl
    · rw [ind_not hy, Finset.sum_eq_zero]; · rfl
      intro σ hσ
      have hσ := hK.mem_toFinset.1 hσ
      refine ind_not ?_
      rintro ⟨x, h1, h2⟩
      have h3 : A σ x = y := hel h2
      have h4 := hA σ hσ ⟨x, hin σ hσ (pos_sub _ h1)⟩ (pos_sub _ h1)
      apply hy
      rw [← h3, ← h4]
      exact Subtype.coe_prop _

theorem same_poly {n : ℕ} (K L : EuclideanComplex n) (hK : K.IsFinite) (hL : L.IsFinite)
    (h : K.polyhedron = L.polyhedron) : eulerChar K = eulerChar L :=
  pl_poly K L hK hL (Equiv.setCongr h) fun _ _ => ⟨AffineMap.id ℝ _, fun _ _ => rfl⟩

lemma sub_finite {n : ℕ} (K' K : EuclideanComplex n) (hK : K.IsFinite)
    (h : K'.polyhedron = K.polyhedron) : K'.IsFinite := by
  have hc : IsCompact K'.polyhedron := by
    rw [h]
    exact hK.isCompact_biUnion fun σ _ => σ.vertices.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have h1 := K'.locallyFinite.finite_nonempty_inter_compact hc
  have h2 : {i : K'.simplices | (i.1.carrier ∩ K'.polyhedron).Nonempty} = univ := by
    refine eq_univ_of_forall fun i => ?_
    obtain ⟨x, hx⟩ := (pos_RO i.1).ne
    refine ⟨x, pos_sub _ hx, ?_⟩
    simp only [EuclideanComplex.polyhedron, mem_iUnion]
    exact ⟨i.1, i.2, pos_sub _ hx⟩
  rw [h2] at h1
  have := Set.finite_univ_iff.1 h1
  exact Set.toFinite K'.simplices

end MoiseChi

open Moise in
theorem solution {n m : ℕ}
    (K₁ : EuclideanComplex n) (K₂ : EuclideanComplex m)
    (h₁ : K₁.IsFinite) (h₂ : K₂.IsFinite)
    (heq : IsCombinatoriallyEquivalent K₁ K₂) :
    eulerChar K₁ = eulerChar K₂ := by
  obtain ⟨K₁', K₂', s₁, s₂, f, hf, hg⟩ := heq
  have f₁ := MoiseChi.sub_finite K₁' K₁ h₁ s₁.1
  have f₂ := MoiseChi.sub_finite K₂' K₂ h₂ s₂.1
  rw [← MoiseChi.same_poly K₁' K₁ f₁ h₁ s₁.1, ← MoiseChi.same_poly K₂' K₂ f₂ h₂ s₂.1]
  refine MoiseChi.pl_poly K₁' K₂' f₁ f₂ f.toEquiv fun σ hσ => ?_
  obtain ⟨τ, _, A, _, hA⟩ := hf σ hσ
  exact ⟨A, hA⟩
