import Mathlib
import Definitions.Def_RTStringIndex_Main_Leaves

set_option autoImplicit false
set_option linter.all false
open RTStringIndex.Main

namespace Ec6

section Str
variable {α : Type} [DecidableEq α]

lemma lcp_left (x : List α) : ∀ y : List α, lcpStr x y <+: x := by
  induction x with
  | nil => intro y; simp [lcpStr]
  | cons a x ih =>
    intro y
    cases y with
    | nil => simp [lcpStr]
    | cons b y =>
      unfold lcpStr
      split_ifs with h
      · exact (List.prefix_cons_inj a).2 (ih y)
      · simp

lemma lcp_right (x : List α) : ∀ y : List α, lcpStr x y <+: y := by
  induction x with
  | nil => intro y; simp [lcpStr]
  | cons a x ih =>
    intro y
    cases y with
    | nil => simp [lcpStr]
    | cons b y =>
      unfold lcpStr
      split_ifs with h
      · subst h; exact (List.prefix_cons_inj a).2 (ih y)
      · simp

lemma le_lcp (z : List α) : ∀ x y : List α, z <+: x → z <+: y → z <+: lcpStr x y := by
  induction z with
  | nil => intro x y _ _; simp
  | cons c z ih =>
    intro x y hx hy
    cases x with
    | nil => simp at hx
    | cons a x =>
      cases y with
      | nil => simp at hy
      | cons b y =>
        rw [List.cons_prefix_cons] at hx hy
        obtain ⟨rfl, hx⟩ := hx
        obtain ⟨rfl, hy⟩ := hy
        simp only [lcpStr, if_true]
        exact (List.prefix_cons_inj c).2 (ih x y hx hy)

lemma lcp_cases (x : List α) : ∀ y : List α, x <+: y ∨ y <+: x ∨
    ∃ a b, a ≠ b ∧ lcpStr x y ++ [a] <+: x ∧ lcpStr x y ++ [b] <+: y := by
  induction x with
  | nil => intro y; simp
  | cons a x ih =>
    intro y
    cases y with
    | nil => simp
    | cons b y =>
      by_cases h : a = b
      · subst h
        rcases ih y with h | h | ⟨c, d, h, h1, h2⟩
        · left; exact (List.prefix_cons_inj a).2 h
        · right; left; exact (List.prefix_cons_inj a).2 h
        · right; right
          refine ⟨c, d, h, ?_, ?_⟩
          · simpa [lcpStr] using h1
          · simpa [lcpStr] using h2
      · right; right
        refine ⟨a, b, h, ?_, ?_⟩ <;> simp [lcpStr, h]

lemma pre_eq {a b : List α} (h : a <+: b) (h' : b.length ≤ a.length) : a = b :=
  h.eq_of_length_le h'

lemma pre_antisymm {a b : List α} (h : a <+: b) (h' : b <+: a) : a = b :=
  h.eq_of_length_le h'.length_le

lemma pre_tot {a b t : List α} (h : a <+: t) (h' : b <+: t) : a <+: b ∨ b <+: a :=
  List.prefix_or_prefix_of_prefix h h'

lemma pre_lt {a b : List α} (h : a <+: b) (h' : a ≠ b) : a.length < b.length := by
  rcases Nat.lt_or_ge a.length b.length with h1 | h1
  · exact h1
  · exact absurd (pre_eq h h1) h'

/-- the next location towards `b` -/
lemma next_loc {a b : List α} (h : a <+: b) (h' : a ≠ b) : ∃ c, a ++ [c] <+: b := by
  obtain ⟨t, rfl⟩ := h
  cases t with
  | nil => simp at h'
  | cons c t => exact ⟨c, t, by simp⟩

end Str

lemma lex_side (w s : List Chr) (h1 : ¬ w <+: s) (h2 : ¬ s <+: w) :
    (∀ t, w <+: t → s < t) ∨ (∀ t, w <+: t → t < s) := by
  rcases lcp_cases w s with h | h | ⟨a, b, hab, ha, hb⟩
  · exact absurd h h1
  · exact absurd h h2
  · obtain ⟨p, hp⟩ : ∃ p, p = lcpStr w s := ⟨_, rfl⟩
    rw [← hp] at ha hb
    obtain ⟨sb, rfl⟩ := hb
    have key : ∀ (c d : Chr) (x y : List Chr), c < d → p ++ [c] ++ x < p ++ [d] ++ y := by
      intro c d x y hcd
      rw [List.append_assoc, List.append_assoc]
      exact List.append_left_lt (List.cons_lt_cons_iff.2 (Or.inl hcd))
    rcases lt_or_gt_of_ne hab with h | h
    · right
      intro t ht
      obtain ⟨r, rfl⟩ := ha.trans ht
      exact key _ _ _ _ h
    · left
      intro t ht
      obtain ⟨r, rfl⟩ := ha.trans ht
      exact key _ _ _ _ h

/-! suffix set -/

lemma term_eq (x : List ℕ) : term x = x.map (WithTop.some : ℕ → Chr) ++ [⊤] := by
  unfold term
  congr 1
  induction x with
  | nil => rfl
  | cons a x ih => simpa using ih

lemma term_ne (x : List ℕ) : term x ≠ [] := by simp [term]

lemma mem_suf {x : List ℕ} {y : List Chr} : y ∈ sufSet x ↔ ∃ j ≤ x.length, term (x.drop j) = y := by
  simp [sufSet, Nat.lt_succ_iff]

lemma suf_len {x : List ℕ} {y z : List Chr} (hy : y ∈ sufSet x) (hz : z ∈ sufSet x)
    (h : y.length = z.length) : y = z := by
  obtain ⟨i, hi, rfl⟩ := mem_suf.1 hy
  obtain ⟨j, hj, rfl⟩ := mem_suf.1 hz
  simp [term] at h
  have : i = j := by omega
  rw [this]

lemma suf_ne {x : List ℕ} {y : List Chr} (hy : y ∈ sufSet x) : y ≠ [] := by
  obtain ⟨i, hi, rfl⟩ := mem_suf.1 hy
  exact term_ne _

lemma term_drop (x : List ℕ) (j : ℕ) (hj : j ≤ x.length) : (term x).drop j = term (x.drop j) := by
  rw [term_eq, term_eq, List.drop_append_of_le_length (by simpa using hj), List.map_drop]

lemma suf_suf {x : List ℕ} {s z : List Chr} (h : s ++ z ∈ sufSet x) (hz : z ≠ []) :
    z ∈ sufSet x := by
  obtain ⟨i, hi, h⟩ := mem_suf.1 h
  have hl : s.length + z.length = (x.length - i) + 1 := by
    have := congrArg List.length h
    simp [term] at this
    omega
  have hz' : 0 < z.length := List.length_pos_iff.2 hz
  refine mem_suf.2 ⟨i + s.length, by omega, ?_⟩
  have h2 : (term (x.drop i)).drop s.length = z := by rw [h]; simp
  rw [term_drop _ _ (by simp; omega), List.drop_drop] at h2
  exact h2

lemma top_last {x : List ℕ} {y : List Chr} (hy : y ∈ sufSet x) {z : List Chr} (h : z <+: y)
    (h' : (⊤ : Chr) ∈ z) : z = y := by
  obtain ⟨i, hi, rfl⟩ := mem_suf.1 hy
  obtain ⟨t, ht⟩ := h
  rcases List.eq_nil_or_concat t with rfl | ⟨t', b, rfl⟩
  · simpa using ht
  · exfalso
    rw [term_eq] at ht
    rw [List.concat_eq_append, ← List.append_assoc] at ht
    have := (List.append_inj' ht rfl).1
    have h3 : (⊤ : Chr) ∈ (x.drop i).map (WithTop.some : ℕ → Chr) := by rw [← this]; exact List.mem_append_left _ h'
    obtain ⟨a, _, ha⟩ := List.mem_map.1 h3
    exact absurd ha WithTop.coe_ne_top

lemma suf_pf {x : List ℕ} {y z : List Chr} (hz : z ∈ sufSet x) (hy : y ∈ sufSet x)
    (h : z <+: y) : z = y := by
  apply top_last hy h
  obtain ⟨i, hi, rfl⟩ := mem_suf.1 hz
  simp [term]

/-! nodes -/
section Nodes
variable {Y : List ℕ}

lemma loc_of_pre {S : Finset (List Chr)} {a b : List Chr} (h : a <+: b) (hb : IsLoc S b) :
    IsLoc S a := by
  obtain ⟨y, hy, h'⟩ := hb
  exact ⟨y, hy, h.trans h'⟩

lemma leaf_node {S : Finset (List Chr)} {l : List Chr} (h : l ∈ S) : IsNode S l :=
  ⟨⟨l, h, List.prefix_refl _⟩, Or.inr (Or.inl h)⟩

lemma root_node {S : Finset (List Chr)} {x : List Chr} (h : IsLoc S x) : IsNode S [] :=
  ⟨loc_of_pre List.nil_prefix h, Or.inl rfl⟩

lemma node_lcp {S : Finset (List Chr)} {x y : List Chr} (hx : IsNode S x) (hy : IsNode S y) :
    IsNode S (lcpStr x y) := by
  rcases lcp_cases x y with h | h | ⟨a, b, hab, ha, hb⟩
  · rw [pre_antisymm (lcp_left x y) (le_lcp _ _ _ (List.prefix_refl _) h)]; exact hx
  · rw [pre_antisymm (lcp_right x y) (le_lcp _ _ _ h (List.prefix_refl _))]; exact hy
  · exact ⟨loc_of_pre (lcp_left _ _) hx.1,
      Or.inr (Or.inr ⟨a, b, hab, loc_of_pre ha hx.1, loc_of_pre hb hy.1⟩)⟩

lemma first_node {S : Finset (List Chr)} {a n : List Chr} (hn : IsNode S n) (h : a <+: n) :
    ∃ z, IsNode S z ∧ a <+: z ∧ ∀ m, IsNode S m → a <+: m → z <+: m := by
  classical
  have hex : ∃ k, ∃ z, IsNode S z ∧ a <+: z ∧ z.length = k := ⟨_, n, hn, h, rfl⟩
  obtain ⟨z, hz, haz, hk⟩ := Nat.find_spec hex
  refine ⟨z, hz, haz, fun m hm ham => ?_⟩
  have h1 := Nat.find_min' hex ⟨lcpStr z m, node_lcp hz hm, le_lcp _ _ _ haz ham, rfl⟩
  rw [← hk] at h1
  have := pre_eq (lcp_left z m) h1
  rw [← this]
  exact lcp_right _ _

lemma suf_loc {s z : List Chr} (h : IsLoc (sufSet Y) (s ++ z)) (hz : z ≠ []) :
    IsLoc (sufSet Y) z := by
  obtain ⟨y, hy, t, rfl⟩ := h
  rw [List.append_assoc] at hy
  exact ⟨z ++ t, suf_suf hy (by simp [hz]), List.prefix_append _ _⟩

lemma suf_node {s z : List Chr} (h : IsNode (sufSet Y) (s ++ z)) (hz : z ≠ []) :
    IsNode (sufSet Y) z := by
  refine ⟨suf_loc h.1 hz, ?_⟩
  rcases h.2 with h | h | ⟨a, b, hab, ha, hb⟩
  · simp at h; exact absurd h.2 hz
  · exact Or.inr (Or.inl (suf_suf h hz))
  · rw [List.append_assoc] at ha hb
    exact Or.inr (Or.inr ⟨a, b, hab, suf_loc ha (by simp), suf_loc hb (by simp)⟩)

lemma suf_weight {s z : List Chr} (hz : z ≠ []) :
    weight (sufSet Y) (s ++ z) ≤ weight (sufSet Y) z := by
  classical
  unfold weight
  apply Finset.card_le_card_of_injOn (fun y => y.drop s.length)
  · intro y hy
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hy ⊢
    obtain ⟨hy, t, rfl⟩ := hy
    rw [List.append_assoc] at hy
    simp only [List.append_assoc, List.drop_left]
    exact ⟨suf_suf hy (by simp [hz]), List.prefix_append _ _⟩
  · intro y hy y' hy' h
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hy hy'
    obtain ⟨hy, t, rfl⟩ := hy
    obtain ⟨hy', t', rfl⟩ := hy'
    simp only [List.append_assoc, List.drop_left] at h
    rw [List.append_assoc, h, ← List.append_assoc]

lemma weight_pos {S : Finset (List Chr)} {v : List Chr} (h : IsLoc S v) : 0 < weight S v := by
  classical
  obtain ⟨y, hy, h⟩ := h
  exact Finset.card_pos.2 ⟨y, by simp [hy, h]⟩

lemma weight_mono {S : Finset (List Chr)} {v w : List Chr} (h : v <+: w) :
    weight S w ≤ weight S v := by
  classical
  unfold weight
  apply Finset.card_le_card
  intro y hy
  simp only [Finset.mem_filter] at hy ⊢
  exact ⟨hy.1, h.trans hy.2⟩

end Nodes
end Ec6
namespace Ec6

/-! centroid paths -/
section Paths
variable {S : Finset (List Chr)} {τ : ℝ} {Big : Set (List Chr)} {D : Finset CPath}
  {lev : CPath → ℕ}

lemma inpath_iff {h : CPath} {ν : List Chr} :
    InPath h ν ↔ (∀ p, h.1 = some p → p <+: ν ∧ p ≠ ν) ∧ ν <+: h.2 := by
  obtain ⟨o, t⟩ := h
  cases o <;> simp [InPath]

lemma convex {h : CPath} {a b : List Chr} (ha : InPath h a) (hab : a <+: b) (hb : b <+: h.2) :
    InPath h b := by
  rw [inpath_iff] at ha ⊢
  refine ⟨fun p hp => ?_, hb⟩
  obtain ⟨h1, h2⟩ := ha.1 p hp
  refine ⟨h1.trans hab, ?_⟩
  rintro rfl
  exact h2 (pre_antisymm h1 hab)

lemma in_le {h : CPath} {a : List Chr} (ha : InPath h a) : a <+: h.2 := (inpath_iff.1 ha).2

lemma tail_in (hA : Admissible S τ Big D lev) {h : CPath} (hh : h ∈ D) : InPath h h.2 := by
  rw [inpath_iff]
  exact ⟨fun p hp => (hA.2.2.1 h hh p hp).2, List.prefix_refl _⟩

lemma big_node (hA : Admissible S τ Big D lev) {x : List Chr} (h : x ∈ Big) : IsNode S x :=
  hA.1.1 x h

lemma tail_big (hA : Admissible S τ Big D lev) {h : CPath} (hh : h ∈ D) : h.2 ∈ Big :=
  hA.2.1 h hh

lemma big_up (hA : Admissible S τ Big D lev) {x y : List Chr} (h : x ∈ Big) (hy : IsNode S y)
    (hyx : y <+: x) : y ∈ Big := hA.1.2.2.2 x h y hy hyx

/-- the first node below a big location is on every path containing the location -/
lemma first_in (hA : Admissible S τ Big D lev) {h : CPath} (hh : h ∈ D) {a z : List Chr}
    (ha : InPath h a) (haz : a <+: z) (hz : ∀ m, IsNode S m → a <+: m → z <+: m) :
    InPath h z :=
  convex ha haz (hz _ (big_node hA (tail_big hA hh)) (in_le ha))

lemma uniq_loc (hA : Admissible S τ Big D lev) {g h : CPath} (hg : g ∈ D) (hh : h ∈ D)
    {a : List Chr} (h1 : InPath g a) (h2 : InPath h a) : g = h := by
  obtain ⟨z, hz, haz, hm⟩ := first_node (big_node hA (tail_big hA hg)) (in_le h1)
  have hzg := first_in hA hg h1 haz hm
  have hzh := first_in hA hh h2 haz hm
  have hzB : z ∈ Big := big_up hA (tail_big hA hg) hz (in_le hzg)
  exact (hA.2.2.2.2.1 z hzB).unique ⟨hg, hzg⟩ ⟨hh, hzh⟩

lemma cover (hA : Admissible S τ Big D lev) {a x : List Chr} (hx : x ∈ Big) (hax : a <+: x) :
    ∃ h ∈ D, InPath h a := by
  obtain ⟨z, hz, haz, hm⟩ := first_node (big_node hA hx) hax
  have hzB : z ∈ Big := big_up hA hx hz (hm _ (big_node hA hx) hax)
  obtain ⟨h, ⟨hh, hzh⟩, -⟩ := hA.2.2.2.2.1 z hzB
  refine ⟨h, hh, ?_⟩
  rw [inpath_iff] at hzh ⊢
  refine ⟨fun p hp => ?_, haz.trans hzh.2⟩
  obtain ⟨h1, h2⟩ := hzh.1 p hp
  have hpB := (hA.2.2.1 h hh p hp).1
  rcases pre_tot h1 haz with h3 | h3
  · refine ⟨h3, ?_⟩
    rintro rfl
    exact h2 (pre_antisymm h1 (hm _ (big_node hA hpB) h3))
  · exact absurd (pre_antisymm h1 (hm _ (big_node hA hpB) h3)) h2

lemma up {h : CPath} {a b : List Chr}
    (hb : InPath h b) (hab : a <+: b) : InPath h a ∨ ∃ p, h.1 = some p ∧ a <+: p := by
  rw [inpath_iff] at hb
  by_cases hc : ∃ p, h.1 = some p ∧ a <+: p
  · exact Or.inr hc
  · left
    rw [inpath_iff]
    refine ⟨fun p hp => ?_, hab.trans hb.2⟩
    have hn : ¬ a <+: p := fun h => hc ⟨p, hp, h⟩
    rcases pre_tot (hb.1 p hp).1 hab with h3 | h3
    · exact ⟨h3, fun h => hn (h ▸ List.prefix_refl _)⟩
    · exact absurd h3 hn

lemma top_big (hA : Admissible S τ Big D lev) {h : CPath} (hh : h ∈ D) {p : List Chr}
    (hp : h.1 = some p) : p ∈ Big := (hA.2.2.1 h hh p hp).1

lemma parent_ex (hA : Admissible S τ Big D lev) {h : CPath} (hh : h ∈ D) {p : List Chr}
    (hp : h.1 = some p) : ∃ g, IsPathParent D g h ∧ InPath g p := by
  obtain ⟨g, hg, hgp⟩ := cover hA (top_big hA hh hp) (List.prefix_refl _)
  exact ⟨g, ⟨hg, hh, p, hp, hgp⟩, hgp⟩

lemma anc_of_le (hA : Admissible S τ Big D lev) {g : CPath} (hg : g ∈ D) {a : List Chr}
    (ha : InPath g a) : ∀ (n : ℕ) (b : List Chr) (h : CPath), b.length ≤ n → h ∈ D →
      InPath h b → a <+: b → PathAnc D g h := by
  intro n
  induction n with
  | zero =>
    intro b h hn hh hb hab
    have : a = b := pre_eq hab (by omega)
    subst this
    rw [uniq_loc hA hg hh ha hb]
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    intro b h hn hh hb hab
    rcases up hb hab with h1 | ⟨p, hp, hap⟩
    · rw [uniq_loc hA hg hh ha h1]
      exact Relation.ReflTransGen.refl
    · obtain ⟨g', hg', hgp⟩ := parent_ex hA hh hp
      have h3 := (inpath_iff.1 hb).1 p hp
      have := pre_lt h3.1 h3.2
      exact (ih p g' (by omega) hg'.1 hgp hap).tail hg'

lemma anc_le (hA : Admissible S τ Big D lev) {g h : CPath} (hg : g ∈ D) (hh : h ∈ D)
    {a b : List Chr} (ha : InPath g a) (hb : InPath h b) (hab : a <+: b) : PathAnc D g h :=
  anc_of_le hA hg ha _ b h le_rfl hh hb hab

lemma parent_lt {c : CPath} {p b : List Chr} (hp : c.1 = some p) (hb : InPath c b) :
    p <+: b ∧ p ≠ b := (inpath_iff.1 hb).1 p hp

lemma anc_up {g h : CPath} (hgh : PathAnc D g h) {b : List Chr} (hb : InPath h b) :
    ∃ a, InPath g a ∧ a <+: b := by
  induction hgh generalizing b with
  | refl => exact ⟨b, hb, List.prefix_refl _⟩
  | tail _ h2 ih =>
    obtain ⟨_, _, p, hp, hgp⟩ := h2
    obtain ⟨a, ha, hap⟩ := ih hgp
    exact ⟨a, ha, hap.trans ((inpath_iff.1 hb).1 p hp).1⟩

lemma anc_lev (hA : Admissible S τ Big D lev) {g h : CPath} (hgh : PathAnc D g h) :
    g = h ∨ lev h < lev g := by
  induction hgh with
  | refl => exact Or.inl rfl
  | tail _ h2 ih =>
    right
    obtain ⟨hg, hc, p, hp, hgp⟩ := h2
    have := hA.2.2.2.2.2.2.2 _ hc p hp _ hg hgp
    rcases ih with rfl | ih <;> omega

lemma parent_lev (hA : Admissible S τ Big D lev) {g c : CPath} (h2 : IsPathParent D g c) :
    lev c < lev g := by
  obtain ⟨hg, hc, p, hp, hgp⟩ := h2
  have := hA.2.2.2.2.2.2.2 _ hc p hp _ hg hgp
  omega

lemma anc_antisymm (hA : Admissible S τ Big D lev) {g h : CPath} (hgh : PathAnc D g h)
    (hhg : PathAnc D h g) : g = h := by
  rcases anc_lev hA hgh with h1 | h1
  · exact h1
  · rcases anc_lev hA hhg with h2 | h2
    · exact h2.symm
    · omega

lemma anc_mem {g h : CPath} (hgh : PathAnc D g h) (hh : h ∈ D) : g ∈ D := by
  induction hgh with
  | refl => exact hh
  | tail _ h2 ih => exact ih h2.1

lemma anc_mem' {g h : CPath} (hgh : PathAnc D g h) (hg : g ∈ D) : h ∈ D := by
  cases hgh with
  | refl => exact hg
  | tail _ h2 => exact h2.2.1

lemma parent_uniq (hA : Admissible S τ Big D lev) {g g' c : CPath} (h1 : IsPathParent D g c)
    (h2 : IsPathParent D g' c) : g = g' := by
  obtain ⟨hg, hc, p, hp, hgp⟩ := h1
  obtain ⟨hg', _, p', hp', hgp'⟩ := h2
  rw [hp] at hp'
  cases hp'
  exact uniq_loc hA hg hg' hgp hgp'

lemma anc_chain (hA : Admissible S τ Big D lev) {g g' h : CPath} (h1 : PathAnc D g h)
    (h2 : PathAnc D g' h) : PathAnc D g g' ∨ PathAnc D g' g := by
  induction h1 with
  | refl => exact Or.inr h2
  | tail h3 h4 ih =>
    rcases Relation.ReflTransGen.cases_tail h2 with rfl | ⟨c, hc, hc'⟩
    · exact Or.inl (h3.tail h4)
    · rw [parent_uniq hA hc' h4] at hc
      exact ih hc

/-- `a` on `k`, `c` a child of `k`, `b` on a descendant of `c`, both on one branch. -/
lemma above_top (hA : Admissible S τ Big D lev) {k c h : CPath} (hk : IsPathParent D k c)
    (hch : PathAnc D c h) {p a b t : List Chr} (hp : c.1 = some p) (ha : InPath k a)
    (hb : InPath h b) (hat : a <+: t) (hbt : b <+: t) : a <+: p := by
  obtain ⟨b', hb', hbb⟩ := anc_up hch hb
  have hne : c ≠ k := by
    rintro rfl
    exact lt_irrefl _ (parent_lev hA hk)
  obtain ⟨hkD, hcD, p', hp', hkp⟩ := hk
  rw [hp] at hp'; cases hp'
  have h1 := (inpath_iff.1 hb').1 p hp
  have hpt : p <+: t := h1.1.trans (hbb.trans hbt)
  rcases pre_tot hat hpt with h2 | h2
  · exact h2
  by_cases hpa : p = a
  · rw [hpa]
  exfalso
  rcases pre_tot hat (hbb.trans hbt) with h3 | h3
  · refine hne (uniq_loc hA hcD hkD (a := a) ?_ ha)
    rw [inpath_iff]
    refine ⟨fun q hq => ?_, h3.trans (in_le hb')⟩
    rw [hp] at hq; cases hq
    exact ⟨h2, hpa⟩
  · exact hne (uniq_loc hA hcD hkD hb' (convex hkp h1.1 (h3.trans (in_le ha))))

/-- decompose a proper ancestor -/
lemma anc_child {k h : CPath} (hkh : PathAnc D k h) (hne : k ≠ h) :
    ∃ c p, IsPathParent D k c ∧ PathAnc D c h ∧ c.1 = some p ∧ InPath k p := by
  rcases Relation.ReflTransGen.cases_head hkh with rfl | ⟨c, hc, hch⟩
  · exact absurd rfl hne
  · obtain ⟨h1, h2, p, hp, hkp⟩ := hc
    exact ⟨c, p, ⟨h1, h2, p, hp, hkp⟩, hch, hp, hkp⟩

/-! path of a node -/

lemma path_ge (hA : Admissible S τ Big D lev) {x a : List Chr} {g h : CPath} (hx : IsNode S x)
    (hg : g ∈ D) (ha : InPath g a) (hax : a <+: x) (hh : IsPathOf Big D x h) :
    ∃ w, InPath h w ∧ a <+: w ∧ w <+: x := by
  obtain ⟨hhD, w, ⟨hwB, hwx, hwm⟩, hhw⟩ := hh
  obtain ⟨z, hz, haz, hm⟩ := first_node (big_node hA (tail_big hA hg)) (in_le ha)
  have hzB : z ∈ Big := big_up hA (tail_big hA hg) hz (hm _ (big_node hA (tail_big hA hg)) (in_le ha))
  have hzx := hm x hx hax
  refine ⟨w, hhw, haz.trans (List.prefix_of_prefix_length_le hzx hwx (hwm z hzB hzx)), hwx⟩

lemma path_anc (hA : Admissible S τ Big D lev) {x a : List Chr} {g h : CPath} (hx : IsNode S x)
    (hg : g ∈ D) (ha : InPath g a) (hax : a <+: x) (hh : IsPathOf Big D x h) :
    PathAnc D g h := by
  obtain ⟨w, hw, haw, _⟩ := path_ge hA hx hg ha hax hh
  exact anc_le hA hg hh.1 ha hw haw

lemma path_uniq (hA : Admissible S τ Big D lev) {x : List Chr} {g h : CPath}
    (hg : IsPathOf Big D x g) (hh : IsPathOf Big D x h) : g = h := by
  obtain ⟨hgD, w, ⟨hwB, hwx, hwm⟩, hgw⟩ := hg
  obtain ⟨hhD, w', ⟨hwB', hwx', hwm'⟩, hhw⟩ := hh
  have : w = w' := pre_eq (List.prefix_of_prefix_length_le hwx hwx' (hwm' _ hwB hwx))
    (hwm _ hwB' hwx')
  subst this
  exact uniq_loc hA hgD hhD hgw hhw

lemma path_exists (hA : Admissible S τ Big D lev) {y x : List Chr} (hB : y ∈ Big) :
    ∃ h, IsPathOf Big D x h := by
  classical
  have h0 : ([] : List Chr) ∈ Big :=
    big_up hA hB (root_node (big_node hA hB).1) List.nil_prefix
  have hex : ∃ k, ∃ w, w ∈ Big ∧ w <+: x ∧ x.length - w.length = k := ⟨_, [], h0, List.nil_prefix, rfl⟩
  obtain ⟨w, hwB, hwx, hk⟩ := Nat.find_spec hex
  obtain ⟨h, ⟨hh, hhw⟩, -⟩ := hA.2.2.2.2.1 w hwB
  refine ⟨h, hh, w, ⟨hwB, hwx, fun w' hw' hwx' => ?_⟩, hhw⟩
  have := Nat.find_min' hex ⟨w', hw', hwx', rfl⟩
  have := hwx.length_le
  have := hwx'.length_le
  omega

lemma root_anc (hA : Admissible S τ Big D lev) {y : List Chr} (hB : y ∈ Big) :
    ∃ r ∈ D, ∀ g ∈ D, PathAnc D r g := by
  obtain ⟨r, hr, hr0⟩ := cover hA hB (List.nil_prefix (l := y))
  exact ⟨r, hr, fun g hg => anc_le hA hr hg hr0 (tail_in hA hg) List.nil_prefix⟩

lemma head_exists (hA : Admissible S τ Big D lev) {h : CPath} (hh : h ∈ D) :
    ∃ v, IsHead S h v := by
  classical
  have hex : ∃ k, ∃ v, IsNode S v ∧ InPath h v ∧ v.length = k :=
    ⟨_, h.2, big_node hA (tail_big hA hh), tail_in hA hh, rfl⟩
  obtain ⟨v, hv, hvh, hk⟩ := Nat.find_spec hex
  refine ⟨v, hv, hvh, fun w hw hwh => ?_⟩
  have := Nat.find_min' hex ⟨w, hw, hwh, rfl⟩
  exact List.prefix_of_prefix_length_le (in_le hvh) (in_le hwh) (by omega)

/-- in the big subtree, a location outside `g` below one of `g` gives a child of `g` -/
lemma child_of_below (hA : Admissible S τ Big D lev) {g h : CPath} (hg : g ∈ D) (hh : h ∈ D)
    {a b : List Chr} (ha : InPath g a) (hb : InPath h b) (hab : a <+: b) (hnb : ¬ InPath g b) :
    ∃ c, IsPathParent D g c := by
  have hne : g ≠ h := by rintro rfl; exact hnb hb
  obtain ⟨c, p, hc, -⟩ := anc_child (anc_le hA hg hh ha hb hab) hne
  exact ⟨c, hc⟩

lemma branch_lca {g₂ h x : CPath} (hx : PathAnc D x h) :
    PathAnc D x g₂ → ¬ PathAnc D g₂ h → ¬ PathAnc D h g₂ →
    ∃ p c c', IsPathParent D p c ∧ IsPathParent D p c' ∧ c ≠ c' ∧ PathAnc D c g₂ ∧
      PathAnc D c' h := by
  classical
  induction hx using Relation.ReflTransGen.head_induction_on with
  | refl => intro h1 _ h3; exact absurd h1 h3
  | head h1 h2 ih =>
    rename_i x y
    intro h3 h4 h5
    by_cases h6 : PathAnc D y g₂
    · exact ih h6 h4 h5
    · rcases Relation.ReflTransGen.cases_head h3 with rfl | ⟨c, hc, hcg⟩
      · exact absurd (Relation.ReflTransGen.head h1 h2) h4
      · refine ⟨x, c, y, hc, h1, ?_, hcg, h2⟩
        rintro rfl
        exact h6 hcg

lemma tail_inj (hA : Admissible S τ Big D lev) {g h : CPath} (hg : g ∈ D) (hh : h ∈ D)
    (h1 : g.2 = h.2) : g = h :=
  uniq_loc hA hg hh (tail_in hA hg) (h1 ▸ tail_in hA hh)

lemma before_dich (hA : Admissible S τ Big D lev) {g₂ h : CPath} (hg : g₂ ∈ D) (hh : h ∈ D)
    (hn : ¬ PathAnc D h g₂) :
    (∀ d, PathAnc D h d → PathBefore D g₂ d) ∨ (∀ d, PathAnc D h d → PathBefore D d g₂) := by
  by_cases h1 : PathAnc D g₂ h
  · left
    intro d hd
    left
    refine ⟨h1.trans hd, ?_⟩
    rintro rfl
    exact hn hd
  · obtain ⟨r, hr, hr'⟩ := root_anc hA (tail_big hA hh)
    obtain ⟨p, c, c', hc, hc', hne, hcg, hch⟩ := branch_lca (hr' h hh) (hr' g₂ hg) h1 hn
    have h2 : c.2 ≠ c'.2 := fun h3 => hne (tail_inj hA hc.2.1 hc'.2.1 h3)
    rcases lt_or_gt_of_ne h2 with h3 | h3
    · left
      intro d hd
      exact Or.inr ⟨p, c, c', hc, hc', h3, hcg, hch.trans hd⟩
    · right
      intro d hd
      exact Or.inr ⟨p, c', c, hc', hc, h3, hch.trans hd, hcg⟩

end Paths
end Ec6
namespace Ec6
section L4
variable {S : Finset (List Chr)} {τ : ℝ} {Big : Set (List Chr)} {D : Finset CPath}
  {lev : CPath → ℕ}

/-- `g` descends from a child of `k` hanging at or below `ω`. -/
def Good (D : Finset CPath) (k : CPath) (ω : List Chr) (g : CPath) : Prop :=
  ∃ c p, IsPathParent D k c ∧ c.1 = some p ∧ ω <+: p ∧ PathAnc D c g

lemma child_ne (hA : Admissible S τ Big D lev) {k c : CPath} (h : IsPathParent D k c) : c ≠ k := by
  rintro rfl
  exact lt_irrefl _ (parent_lev hA h)

lemma good_anc {k g : CPath} {ω : List Chr} (h : Good D k ω g) : PathAnc D k g := by
  obtain ⟨c, p, h1, _, _, h2⟩ := h
  exact Relation.ReflTransGen.head h1 h2

lemma good_ne (hA : Admissible S τ Big D lev) {k g : CPath} {ω : List Chr} (h : Good D k ω g) :
    k ≠ g := by
  obtain ⟨c, p, h1, _, _, h2⟩ := h
  rintro rfl
  have := parent_lev hA h1
  rcases anc_lev hA h2 with rfl | h3
  · exact lt_irrefl _ this
  · omega

lemma good_le {k g : CPath} {ω z : List Chr} (h : Good D k ω g) (hz : IsPathOf Big D z g) :
    ω <+: z := by
  obtain ⟨c, p, h1, hp, hω, h2⟩ := h
  obtain ⟨_, w, ⟨_, hwz, _⟩, hw⟩ := hz
  obtain ⟨b, hb, hbw⟩ := anc_up h2 hw
  exact hω.trans ((parent_lt hp hb).1.trans (hbw.trans hwz))

lemma conv (hA : Admissible S τ Big D lev) {pos : List Chr → ℕ} (hpos : IsLeafList S Big D pos)
    {k : CPath} (hk : k ∈ D) {ω : List Chr} (hω : InPath k ω) {a b z : List Chr}
    (ha : a ∈ S) (hb : b ∈ S) (hz : z ∈ S) {ga gb gz : CPath} (hga : IsPathOf Big D a ga)
    (hgb : IsPathOf Big D b gb) (hgz : IsPathOf Big D z gz) (Ga : Good D k ω ga)
    (Gb : Good D k ω gb) (h1 : pos a ≤ pos z) (h2 : pos z ≤ pos b) : Good D k ω gz := by
  by_cases hkz : PathAnc D k gz
  · by_cases he : k = gz
    · subst he
      have := hpos.2 z hz a ha _ _ hgz hga (Or.inl ⟨good_anc Ga, good_ne hA Ga⟩)
      omega
    · obtain ⟨c, p, hc, hcz, hcp, hkp⟩ := anc_child hkz he
      have hcD := hc.2.1
      by_cases hωp : ω <+: p
      · exact ⟨c, p, hc, hcp, hωp, hcz⟩
      have hpω : p <+: ω := (pre_tot (in_le hkp) (in_le hω)).resolve_right hωp
      have hne : p ≠ ω := by rintro rfl; exact hωp (List.prefix_refl _)
      have n1 : ¬ ω <+: c.2 := by
        intro h
        refine child_ne hA hc (uniq_loc hA hcD hk (a := ω) ?_ hω)
        rw [inpath_iff]
        refine ⟨fun q hq => ?_, h⟩
        rw [hcp] at hq; cases hq
        exact ⟨hpω, hne⟩
      have n2 : ¬ c.2 <+: ω := by
        intro h
        refine child_ne hA hc (uniq_loc hA hcD hk (tail_in hA hcD) ?_)
        exact convex hkp (parent_lt hcp (tail_in hA hcD)).1 (h.trans (in_le hω))
      rcases lex_side ω c.2 n1 n2 with h | h
      · obtain ⟨ca, pa, hca, hcap, hωa, hcaa⟩ := Ga
        have h3 := h ca.2 (hωa.trans (parent_lt hcap (tail_in hA hca.2.1)).1)
        have := hpos.2 z hz a ha _ _ hgz hga (Or.inr ⟨k, c, ca, hc, hca, h3, hcz, hcaa⟩)
        omega
      · obtain ⟨ca, pa, hca, hcap, hωa, hcaa⟩ := Gb
        have h3 := h ca.2 (hωa.trans (parent_lt hcap (tail_in hA hca.2.1)).1)
        have := hpos.2 b hb z hz _ _ hgb hgz (Or.inr ⟨k, ca, c, hca, hc, h3, hcaa, hcz⟩)
        omega
  · rcases before_dich hA hgz.1 hk hkz with h | h
    · have := hpos.2 z hz a ha _ _ hgz hga (h _ (good_anc Ga))
      omega
    · have := hpos.2 b hb z hz _ _ hgb hgz (h _ (good_anc Gb))
      omega

lemma pred_ex (pos : List Chr → ℕ) (LH : Finset (List Chr)) {q y : List Chr} (hy : y ∈ LH)
    (h : pos y ≤ pos q) : ∃ x, IsPredIn pos LH q x := by
  classical
  obtain ⟨x, hx, hm⟩ := Finset.exists_max_image (LH.filter (fun z => pos z ≤ pos q)) pos
    ⟨y, by simp [hy, h]⟩
  simp only [Finset.mem_filter] at hx hm
  exact ⟨x, hx.1, hx.2, fun z hz hz' => hm z ⟨hz, hz'⟩⟩

lemma succ_ex (pos : List Chr → ℕ) (LH : Finset (List Chr)) {q y : List Chr} (hy : y ∈ LH)
    (h : pos q ≤ pos y) : ∃ x, IsSuccIn pos LH q x := by
  classical
  obtain ⟨x, hx, hm⟩ := Finset.exists_min_image (LH.filter (fun z => pos q ≤ pos z)) pos
    ⟨y, by simp [hy, h]⟩
  simp only [Finset.mem_filter] at hx hm
  exact ⟨x, hx.1, hx.2, fun z hz hz' => hm z ⟨hz, hz'⟩⟩

lemma lemma4_core (hA : Admissible S τ Big D lev)
    {pos : List Chr → ℕ} (hpos : IsLeafList S Big D pos)
    {R : Finset (List Chr)} (hRS : R ⊆ S) (hRne : R.Nonempty)
    {l : List Chr} (hl : l ∈ S) {gR : CPath}
    {LH : Finset (List Chr)} (hLH : IsRepList Big D R gR LH)
    {h : CPath} (hh : IsPathOf Big D l h) {h₁ : CPath} {l₁ : List Chr}
    (hchoice : (IsLeafPath D h ∧ h₁ = h ∧ l₁ = l) ∨
      (¬ IsLeafPath D h ∧ IsPathParent D h h₁ ∧
        (∀ c, IsPathParent D h c → topDepth c ≤ topDepth h₁) ∧
        l₁ ∈ S ∧ ∀ hd, IsHead S h₁ hd → hd <+: l₁)) :
    ∃ x ∈ R,
      (∀ y ∈ R, lcpLen y l ≤ lcpLen x l) ∧
      ∃ g, IsPathOf Big D x g ∧
        (g = h ∨ g = gR ∨
          (∃ lp hp, IsPredIn pos LH l₁ lp ∧ IsPathOf Big D lp hp ∧ (g = hp ∨ IsPathLCA D h hp g)) ∨
          (∃ ls hs, IsSuccIn pos LH l₁ ls ∧ IsPathOf Big D ls hs ∧ (g = hs ∨ IsPathLCA D h hs g))) := by
  classical
  obtain ⟨x, hxR, hxm⟩ := Finset.exists_max_image R (fun y => lcpLen y l) hRne
  have hxS := hRS hxR
  have hB := tail_big hA hh.1
  obtain ⟨gx, hgx⟩ := path_exists hA (x := x) hB
  obtain ⟨ω, hω⟩ : ∃ a, a = lcpStr x l := ⟨_, rfl⟩
  have hωx : ω <+: x := hω ▸ lcp_left _ _
  have hωl : ω <+: l := hω ▸ lcp_right _ _
  have hωm : ∀ z, z <+: x → z <+: l → z <+: ω := fun z h1 h2 => hω ▸ le_lcp _ _ _ h1 h2
  have hωN : IsNode S ω := hω ▸ node_lcp (leaf_node hxS) (leaf_node hl)
  have hωlen : lcpLen x l = ω.length := by rw [hω]; rfl
  by_cases hωB : ω ∈ Big
  swap
  · refine ⟨x, hxR, hxm, gx, hgx, Or.inl ?_⟩
    obtain ⟨hgD, w, ⟨hwB, hwx, hwm⟩, hgw⟩ := hgx
    have key : ∀ b ∈ Big, ∀ t, ω <+: t → b <+: t → b <+: ω := by
      intro b hb t h1 h2
      rcases pre_tot h1 h2 with h3 | h3
      · exact absurd (big_up hA hb hωN h3) hωB
      · exact h3
    refine path_uniq hA ⟨hgD, w, ⟨hwB, (key w hwB x hωx hwx).trans hωl, fun w' hw' h' => ?_⟩, hgw⟩ hh
    exact hwm w' hw' ((key w' hw' l hωl h').trans hωx)
  obtain ⟨k, hkD, hkω⟩ := cover hA hωB (List.prefix_refl _)
  have hopt : ∀ y ∈ R, ω <+: y → ∀ z ∈ R, lcpLen z l ≤ lcpLen y l := by
    intro y _ h1 z hz
    refine (hxm z hz).trans ?_
    change lcpLen x l ≤ lcpLen y l
    rw [hωlen]
    exact (le_lcp _ _ _ h1 hωl).length_le
  have hkh : PathAnc D k h := path_anc hA (leaf_node hl) hkD hkω hωl hh
  have hkx : PathAnc D k gx := path_anc hA (leaf_node hxS) hkD hkω hωx hgx
  -- the leaf l₁
  have hl1S : l₁ ∈ S := by
    rcases hchoice with ⟨_, _, rfl⟩ | ⟨_, _, _, h, _⟩
    · exact hl
    · exact h
  obtain ⟨g1, hg1⟩ := path_exists hA (x := l₁) hB
  have h1g : PathAnc D h₁ g1 := by
    rcases hchoice with ⟨_, rfl, rfl⟩ | ⟨_, hp, _, _, h3⟩
    · rw [path_uniq hA hg1 hh]; exact Relation.ReflTransGen.refl
    · obtain ⟨v, hv⟩ := head_exists hA hp.2.1
      exact path_anc hA (leaf_node hl1S) hp.2.1 hv.2.1 (h3 v hv) hg1
  have hhg : PathAnc D h g1 := by
    rcases hchoice with ⟨_, h2, _⟩ | ⟨_, hp, _, _, h3⟩
    · rw [← h2]; exact h1g
    · exact Relation.ReflTransGen.head hp h1g
  obtain ⟨hhD, wl, ⟨hwlB, hwll, _⟩, hwl⟩ := id hh
  by_cases hE : ∃ x' ∈ R, ω <+: x' ∧ IsPathOf Big D x' k
  · obtain ⟨x', hx'R, hωx', hx'k⟩ := hE
    refine ⟨x', hx'R, hopt x' hx'R hωx', k, hx'k, ?_⟩
    by_cases he1 : k = h
    · exact Or.inl he1
    by_cases he2 : k = gR
    · exact Or.inr (Or.inl he2)
    obtain ⟨y, ⟨hyL, hyk⟩, -⟩ := hLH.2.2 x' hx'R k hx'k he2
    have hyS := hRS (hLH.1 hyL)
    have hkg1 : k ≠ g1 := by
      rintro rfl
      exact he1 (anc_antisymm hA hkh hhg)
    have hlt := hpos.2 y hyS l₁ hl1S _ _ hyk hg1 (Or.inl ⟨hkh.trans hhg, hkg1⟩)
    obtain ⟨lp, hlp⟩ := pred_ex pos LH hyL hlt.le
    have hlpS := hRS (hLH.1 hlp.1)
    obtain ⟨hp, hhp⟩ := path_exists hA (x := lp) hB
    have hylp := hlp.2.2 y hyL hlt.le
    have hkp : PathAnc D k hp := by
      by_contra hn
      rcases before_dich hA hhp.1 hkD hn with h2 | h2
      · have := hpos.2 lp hlpS y hyS _ _ hhp hyk (h2 _ Relation.ReflTransGen.refl)
        omega
      · have := hpos.2 l₁ hl1S lp hlpS _ _ hg1 hhp (h2 _ (hkh.trans hhg))
        have := hlp.2.1
        omega
    refine Or.inr (Or.inr (Or.inl ⟨lp, hp, hlp, hhp, Or.inr ⟨hkh, hkp, ?_⟩⟩))
    intro g' h1 h2
    rcases anc_chain hA h1 hkh with h3 | h3
    · exact h3
    by_cases he : k = g'
    · rw [he]; exact Relation.ReflTransGen.refl
    exfalso
    obtain ⟨c, p, hc, hcg, hcp, hkp'⟩ := anc_child h3 he
    have hωp : ω <+: p := above_top hA hc (hcg.trans h1) hcp hkω hwl hωl hwll
    obtain ⟨_, w2, ⟨_, hw2, _⟩, hpw2⟩ := hhp
    obtain ⟨b, hb, hbw⟩ := anc_up (hcg.trans h1) hwl
    obtain ⟨b', hb', hbw'⟩ := anc_up (hcg.trans h2) hpw2
    have : ∃ e, InPath c e ∧ e <+: l ∧ e <+: lp := by
      rcases pre_tot (in_le hb) (in_le hb') with h4 | h4
      · exact ⟨b, hb, hbw.trans hwll, h4.trans (hbw'.trans hw2)⟩
      · exact ⟨b', hb', h4.trans (hbw.trans hwll), hbw'.trans hw2⟩
    obtain ⟨e, he, hel, help⟩ := this
    have h5 := (le_lcp _ _ _ help hel).length_le
    have h6 : lcpLen lp l ≤ lcpLen x l := hxm lp (hLH.1 hlp.1)
    rw [hωlen] at h6
    have h7 := parent_lt hcp he
    have h8 := pre_lt h7.1 h7.2
    have h9 := hωp.length_le
    unfold lcpLen at h6
    omega
  · have hxk : k ≠ gx := by
      rintro rfl
      exact hE ⟨x, hxR, hωx, hgx⟩
    by_cases he2 : gx = gR
    · exact ⟨x, hxR, hxm, gx, hgx, Or.inr (Or.inl he2)⟩
    obtain ⟨y, ⟨hyL, hyx⟩, -⟩ := hLH.2.2 x hxR gx hgx he2
    have hyS := hRS (hLH.1 hyL)
    obtain ⟨c, p, hc, hcx, hcp, hkp⟩ := anc_child hkx hxk
    obtain ⟨_, wx, ⟨_, hwx, _⟩, hgwx⟩ := id hgx
    have hωp : ω <+: p := above_top hA hc hcx hcp hkω hgwx hωx hwx
    have Gx : Good D k ω gx := ⟨c, p, hc, hcp, hωp, hcx⟩
    have G1 : Good D k ω g1 := by
      by_cases hkh' : k = h
      · subst hkh'
        rcases hchoice with ⟨h2, _, _⟩ | ⟨_, h2, h3, _, _⟩
        · exact absurd hc (h2.2 c)
        · obtain ⟨_, _, p1, hp1, hkp1⟩ := id h2
          refine ⟨h₁, p1, h2, hp1, ?_, h1g⟩
          have h4 := h3 c hc
          simp only [topDepth, hcp, hp1, Option.map_some, Option.getD_some] at h4
          exact List.prefix_of_prefix_length_le (in_le hkω) (in_le hkp1) (hωp.length_le.trans h4)
      · obtain ⟨c2, p2, hc2, hc2h, hcp2, _⟩ := anc_child hkh hkh'
        exact ⟨c2, p2, hc2, hcp2, above_top hA hc2 hc2h hcp2 hkω hwl hωl hwll, hc2h.trans hhg⟩
    rcases le_total (pos y) (pos l₁) with h2 | h2
    · obtain ⟨lp, hlp⟩ := pred_ex pos LH hyL h2
      have hlpR := hLH.1 hlp.1
      obtain ⟨hp, hhp⟩ := path_exists hA (x := lp) hB
      have G := conv hA hpos hkD hkω hyS hl1S (hRS hlpR) hyx hg1 hhp Gx G1
        (hlp.2.2 y hyL h2) hlp.2.1
      exact ⟨lp, hlpR, hopt lp hlpR (good_le G hhp), hp, hhp,
        Or.inr (Or.inr (Or.inl ⟨lp, hp, hlp, hhp, Or.inl rfl⟩))⟩
    · obtain ⟨lp, hlp⟩ := succ_ex pos LH hyL h2
      have hlpR := hLH.1 hlp.1
      obtain ⟨hp, hhp⟩ := path_exists hA (x := lp) hB
      have G := conv hA hpos hkD hkω hl1S hyS (hRS hlpR) hg1 hyx hhp G1 Gx
        hlp.2.1 (hlp.2.2 y hyL h2)
      exact ⟨lp, hlpR, hopt lp hlpR (good_le G hhp), hp, hhp,
        Or.inr (Or.inr (Or.inr ⟨lp, hp, hlp, hhp, Or.inl rfl⟩))⟩
end L4
end Ec6

theorem solution (Y : List ℕ) (τ : ℝ) (Big : Set (List Chr)) (D : Finset CPath)
    (lev : CPath → ℕ) (hadm : Admissible (sufSet Y) τ Big D lev)
    (pos : List Chr → ℕ) (hpos : IsLeafList (sufSet Y) Big D pos)
    (a : ℕ) (v : List Chr) (hroot : IsSmallRoot (sufSet Y) Big ((a : Chr) :: v))
    (l : List Chr) (hl : l ∈ sufSet Y) (hlv : v <+: l)
    (gR : CPath) (hgR : IsPathOf Big D v gR)
    (LH : Finset (List Chr)) (hLH : IsRepList Big D (Rset (sufSet Y) a v) gR LH)
    (h : CPath) (hh : IsPathOf Big D l h)
    (h₁ : CPath) (l₁ : List Chr)
    (hchoice : (IsLeafPath D h ∧ h₁ = h ∧ l₁ = l) ∨
      (¬ IsLeafPath D h ∧ IsPathParent D h h₁ ∧
        (∀ c, IsPathParent D h c → topDepth c ≤ topDepth h₁) ∧
        l₁ ∈ sufSet Y ∧ ∀ hd, IsHead (sufSet Y) h₁ hd → hd <+: l₁)) :
    ∃ x ∈ Rset (sufSet Y) a v,
      (∀ y ∈ Rset (sufSet Y) a v, lcpLen y l ≤ lcpLen x l) ∧
      ∃ g, IsPathOf Big D x g ∧
        (g = h ∨ g = gR ∨
          (∃ lp hp, IsPredIn pos LH l₁ lp ∧ IsPathOf Big D lp hp ∧ (g = hp ∨ IsPathLCA D h hp g)) ∨
          (∃ ls hs, IsSuccIn pos LH l₁ ls ∧ IsPathOf Big D ls hs ∧ (g = hs ∨ IsPathLCA D h hs g))) := by
  classical
  refine Ec6.lemma4_core hadm hpos (R := Rset (sufSet Y) a v) ?_ ?_ hl hLH hh hchoice
  · intro x hx
    unfold Rset at hx
    rw [Finset.mem_filter] at hx
    exact hx.1
  · obtain ⟨⟨⟨y, hy, t, rfl⟩, _⟩, _, _⟩ := hroot
    refine ⟨v ++ t, ?_⟩
    unfold Rset
    rw [Finset.mem_filter]
    refine ⟨Ec6.suf_suf (s := [(a : Chr)]) hy ?_, List.prefix_append _ _, hy⟩
    intro h0
    have h1 := Ec6.top_last hy (List.prefix_refl _)
    obtain ⟨i, _, hi⟩ := Ec6.mem_suf.1 hy
    rw [List.cons_append, h0, Ec6.term_eq] at hi
    have h2 : (⊤ : Chr) ∈ [(a : Chr)] := by rw [← hi]; simp
    exact absurd (List.mem_singleton.1 h2).symm WithTop.coe_ne_top
