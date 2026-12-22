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
section L6
open Classical

lemma sig_card {T : List ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) {v : List Chr} (hv : IsLoc (sufSet T) v)
    (A : Finset ℕ) (hA : ∀ a ∈ A, IsSignificantAt (sufSet T) ρ v a) : (A.card : ℝ) ≤ ρ := by
  have hw : (0 : ℝ) < weight (sufSet T) v := by exact_mod_cast weight_pos hv
  have h1 : ∑ a ∈ A, markCount (sufSet T) v a ≤ weight (sufSet T) v := by
    unfold markCount
    rw [← Finset.card_biUnion]
    · unfold weight
      apply Finset.card_le_card
      intro y hy
      simp only [Finset.mem_biUnion, Finset.mem_filter] at hy ⊢
      obtain ⟨a, _, h1, h2, _⟩ := hy
      exact ⟨h1, h2⟩
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro y hy hy'
      simp only [Finset.mem_filter] at hy hy'
      have := suf_len hy.2.2 hy'.2.2 (by simp)
      apply hab
      exact WithTop.coe_injective (List.cons.inj this).1
  have h2 : (A.card : ℝ) * weight (sufSet T) v ≤ ρ * weight (sufSet T) v := by
    calc (A.card : ℝ) * weight (sufSet T) v = ∑ a ∈ A, (weight (sufSet T) v : ℝ) := by simp
      _ ≤ ∑ a ∈ A, ρ * (markCount (sufSet T) v a : ℝ) := Finset.sum_le_sum hA
      _ = ρ * ((∑ a ∈ A, markCount (sufSet T) v a : ℕ) : ℝ) := by push_cast; rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast h1) hρ
  exact le_of_mul_le_mul_right h2 hw

variable {S : Finset (List Chr)} {τ : ℝ} {Big : Set (List Chr)} {D : Finset CPath}
  {lev : CPath → ℕ}

/-- leaves whose path descends from `h` -/
noncomputable def Und (S : Finset (List Chr)) (Big : Set (List Chr)) (D : Finset CPath)
    (h : CPath) : Finset (List Chr) :=
  S.filter (fun l => ∃ g, IsPathOf Big D l g ∧ PathAnc D h g)

lemma mem_und {h : CPath} {l : List Chr} :
    l ∈ Und S Big D h ↔ l ∈ S ∧ ∃ g, IsPathOf Big D l g ∧ PathAnc D h g := by
  simp [Und]

lemma und_card (hA : Admissible S τ Big D lev) {h : CPath} (hh : h ∈ D) :
    weight S h.2 ≤ (Und S Big D h).card := by
  unfold weight
  apply Finset.card_le_card
  intro y hy
  simp only [Finset.mem_filter] at hy
  obtain ⟨g, hg⟩ := path_exists hA (x := y) (tail_big hA hh)
  exact mem_und.2 ⟨hy.1, g, hg, path_anc hA (leaf_node hy.1) hh (tail_in hA hh) hy.2 hg⟩

lemma und_conv (hA : Admissible S τ Big D lev) {pos : List Chr → ℕ}
    (hpos : IsLeafList S Big D pos) {h : CPath} (hh : h ∈ D) {a b z : List Chr}
    (ha : a ∈ Und S Big D h) (hb : b ∈ Und S Big D h) (hz : z ∈ S) (h1 : pos a ≤ pos z)
    (h2 : pos z ≤ pos b) : z ∈ Und S Big D h := by
  obtain ⟨gz, hgz⟩ := path_exists hA (x := z) (tail_big hA hh)
  obtain ⟨haS, ga, hga, h3⟩ := mem_und.1 ha
  obtain ⟨hbS, gb, hgb, h4⟩ := mem_und.1 hb
  refine mem_und.2 ⟨hz, gz, hgz, ?_⟩
  by_contra hn
  rcases before_dich hA hgz.1 hh hn with h | h
  · have := hpos.2 z hz a haS _ _ hgz hga (h _ h3)
    omega
  · have := hpos.2 b hbS z hz _ _ hgb hgz (h _ h4)
    omega

lemma und_uniq (hA : Admissible S τ Big D lev) {h h' : CPath} {l : List Chr}
    (h1 : l ∈ Und S Big D h) (h2 : l ∈ Und S Big D h') (he : lev h = lev h') : h = h' := by
  obtain ⟨_, g, hg, h3⟩ := mem_und.1 h1
  obtain ⟨_, g', hg', h4⟩ := mem_und.1 h2
  rw [path_uniq hA hg' hg] at h4
  rcases anc_chain hA h3 h4 with h5 | h5
  · rcases anc_lev hA h5 with h6 | h6
    · exact h6
    · omega
  · rcases anc_lev hA h5 with h6 | h6
    · exact h6.symm
    · omega

lemma level_card (hA : Admissible S τ Big D lev) (hτ : 0 < τ) {pos : List Chr → ℕ}
    (hpos : IsLeafList S Big D pos) {K : ℝ} (lo hi : ℕ)
    (hB : ((block S pos lo hi).card : ℝ) ≤ K * τ) (i : ℕ) :
    ((D.filter (fun h => lev h = i ∧ ∃ l ∈ block S pos lo hi, l ∈ Und S Big D h)).card : ℝ)
      ≤ K + 2 := by
  have hK : 0 ≤ K := by
    have : (0 : ℝ) ≤ K * τ := le_trans (Nat.cast_nonneg _) hB
    exact nonneg_of_mul_nonneg_left this hτ
  have hBm : ∀ l, l ∈ block S pos lo hi ↔ l ∈ S ∧ lo ≤ pos l ∧ pos l ≤ hi := by
    intro l; simp [block]
  obtain ⟨B, hBe⟩ : ∃ B, B = block S pos lo hi := ⟨_, rfl⟩
  rw [← hBe] at hB hBm ⊢
  rcases B.eq_empty_or_nonempty with h0 | h0
  · subst h0; simp; linarith
  obtain ⟨m1, hm1, hm1'⟩ := Finset.exists_min_image B pos h0
  obtain ⟨m2, hm2, hm2'⟩ := Finset.exists_max_image B pos h0
  obtain ⟨H, hH⟩ : ∃ H, H = D.filter (fun h => lev h = i ∧ ∃ l ∈ B, l ∈ Und S Big D h) := ⟨_, rfl⟩
  rw [← hH]
  have hHm : ∀ h, h ∈ H ↔ h ∈ D ∧ lev h = i ∧ ∃ l ∈ B, l ∈ Und S Big D h := by
    intro h; rw [hH, Finset.mem_filter]
  have hsub : H ⊆ (H.filter (fun h => Und S Big D h ⊆ B)) ∪
      ((H.filter (fun h => m1 ∈ Und S Big D h)) ∪ (H.filter (fun h => m2 ∈ Und S Big D h))) := by
    intro h hh
    by_cases h1 : Und S Big D h ⊆ B
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hh, h1⟩)
    apply Finset.mem_union_right
    obtain ⟨z, hz, hzB⟩ := Finset.not_subset.1 h1
    obtain ⟨hhD, _, l, hlB, hl⟩ := (hHm h).1 hh
    have hzS := (mem_und.1 hz).1
    rw [hBm] at hzB
    have hl1 := (hBm l).1 hlB
    have hm1S := (hBm m1).1 hm1
    have hm2S := (hBm m2).1 hm2
    by_cases h2 : pos z < lo
    · apply Finset.mem_union_left
      refine Finset.mem_filter.2 ⟨hh, ?_⟩
      exact und_conv hA hpos hhD hz hl hm1S.1 (by omega) (hm1' l hlB)
    · apply Finset.mem_union_right
      refine Finset.mem_filter.2 ⟨hh, ?_⟩
      have : hi < pos z := by
        by_contra h3
        exact hzB ⟨hzS, by omega, by omega⟩
      exact und_conv hA hpos hhD hl hz hm2S.1 (hm2' l hlB) (by omega)
  have hone : ∀ m, (H.filter (fun h => m ∈ Und S Big D h)).card ≤ 1 := by
    intro m
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    exact und_uniq hA ha.2 hb.2 (((hHm a).1 ha.1).2.1.trans ((hHm b).1 hb.1).2.1.symm)
  have hin : ((H.filter (fun h => Und S Big D h ⊆ B)).card : ℝ) ≤ K := by
    obtain ⟨J, hJ⟩ : ∃ J, J = H.filter (fun h => Und S Big D h ⊆ B) := ⟨_, rfl⟩
    rw [← hJ]
    have hJm : ∀ h ∈ J, h ∈ H ∧ Und S Big D h ⊆ B := by
      intro h hh; rw [hJ] at hh; exact Finset.mem_filter.1 hh
    have h1 : ∑ h ∈ J, (Und S Big D h).card ≤ B.card := by
      rw [← Finset.card_biUnion]
      · apply Finset.card_le_card
        intro y hy
        obtain ⟨h, hh, hy⟩ := Finset.mem_biUnion.1 hy
        exact (hJm h hh).2 hy
      · intro a ha b hb hab
        rw [Function.onFun, Finset.disjoint_left]
        intro y hy hy'
        exact hab (und_uniq hA hy hy' (((hHm a).1 (hJm a ha).1).2.1.trans
          ((hHm b).1 (hJm b hb).1).2.1.symm))
    have h2 : (J.card : ℝ) * τ ≤ K * τ := by
      calc (J.card : ℝ) * τ = ∑ h ∈ J, τ := by simp
        _ ≤ ∑ h ∈ J, ((Und S Big D h).card : ℝ) := by
            apply Finset.sum_le_sum
            intro h hh
            have hhD := ((hHm h).1 (hJm h hh).1).1
            have h3 := hA.2.2.2.2.2.1 h hhD
            have h4 : (1 : ℝ) ≤ (2 : ℝ) ^ lev h := one_le_pow₀ (by norm_num)
            have h5 : (weight S h.2 : ℝ) ≤ (Und S Big D h).card := by
              exact_mod_cast und_card hA hhD
            nlinarith
        _ = ((∑ h ∈ J, (Und S Big D h).card : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ B.card := by exact_mod_cast h1
        _ ≤ _ := hB
    exact le_of_mul_le_mul_right h2 hτ
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_union_le (H.filter (fun h => m1 ∈ Und S Big D h))
    (H.filter (fun h => m2 ∈ Und S Big D h))
  have h3 := hone m1
  have h4 := hone m2
  have h5 : (H.card : ℝ) ≤ (H.filter (fun h => Und S Big D h ⊆ B)).card + 2 := by
    exact_mod_cast (by omega : H.card ≤ (H.filter (fun h => Und S Big D h ⊆ B)).card + 2)
  linarith

lemma lemma6_core {T : List ℕ} (hA : Admissible (sufSet T) τ Big D lev) (hτ : 0 < τ)
    {pos : List Chr → ℕ} (hpos : IsLeafList (sufSet T) Big D pos) {K ρ : ℝ} (hρ : 0 ≤ ρ)
    (lo hi M : ℕ) (hM : ∀ h ∈ D, lev h < M)
    (hB : ((block (sufSet T) pos lo hi).card : ℝ) ≤ K * τ) :
    ((sigSymbols T Big D ρ (block (sufSet T) pos lo hi)).card : ℝ) ≤ M * ((K + 2) * ρ) := by
  let H : ℕ → Finset CPath := fun i =>
    D.filter (fun h => lev h = i ∧ ∃ l ∈ block (sufSet T) pos lo hi, l ∈ Und (sufSet T) Big D h)
  let G : CPath → Finset ℕ := fun h =>
    T.toFinset.filter (fun a => ∃ v, IsHead (sufSet T) h v ∧ IsSignificantAt (sufSet T) ρ v a)
  have hG : ∀ h, ((G h).card : ℝ) ≤ ρ := by
    intro h
    by_cases h0 : ∃ v, IsHead (sufSet T) h v
    · obtain ⟨v, hv⟩ := h0
      apply sig_card hρ hv.1.1
      intro a ha
      obtain ⟨_, w, hw, hs⟩ := Finset.mem_filter.1 ha
      rw [pre_antisymm (hv.2.2 w hw.1 hw.2.1) (hw.2.2 v hv.1 hv.2.1)]
      exact hs
    · have : G h = ∅ := by
        apply Finset.filter_eq_empty_iff.2
        rintro a _ ⟨v, hv, _⟩
        exact h0 ⟨v, hv⟩
      rw [this]; simpa using hρ
  have hsub : sigSymbols T Big D ρ (block (sufSet T) pos lo hi) ⊆
      (Finset.range M).biUnion (fun i => (H i).biUnion G) := by
    intro a ha
    unfold sigSymbols at ha
    obtain ⟨haT, l, hlB, _, g, h, v, hg, hhg, hv, hs⟩ := Finset.mem_filter.1 ha
    have hhD := anc_mem hhg hg.1
    have hlS : l ∈ sufSet T := by
      unfold block at hlB
      exact (Finset.mem_filter.1 hlB).1
    refine Finset.mem_biUnion.2 ⟨lev h, Finset.mem_range.2 (hM h hhD),
      Finset.mem_biUnion.2 ⟨h, Finset.mem_filter.2 ⟨hhD, rfl, l, hlB, mem_und.2 ⟨hlS, g, hg, hhg⟩⟩,
        Finset.mem_filter.2 ⟨haT, v, hv, hs⟩⟩⟩
  have hcd : ∀ i, (((H i).biUnion G).card : ℝ) ≤ (K + 2) * ρ := by
    intro i
    calc (((H i).biUnion G).card : ℝ) ≤ ((∑ h ∈ H i, (G h).card : ℕ) : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ = ∑ h ∈ H i, ((G h).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ h ∈ H i, ρ := Finset.sum_le_sum (fun h _ => hG h)
      _ = (H i).card * ρ := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (level_card hA hτ hpos lo hi hB i) hρ
  calc ((sigSymbols T Big D ρ (block (sufSet T) pos lo hi)).card : ℝ)
      ≤ (((Finset.range M).biUnion (fun i => (H i).biUnion G)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ((∑ i ∈ Finset.range M, ((H i).biUnion G).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ = ∑ i ∈ Finset.range M, (((H i).biUnion G).card : ℝ) := by push_cast; rfl
    _ ≤ ∑ i ∈ Finset.range M, (K + 2) * ρ := Finset.sum_le_sum (fun i _ => hcd i)
    _ = _ := by simp

lemma no_adm {T : List ℕ} (hA : Admissible (sufSet T) 0 Big D lev) : False := by
  have hT : term T ∈ sufSet T := mem_suf.2 ⟨0, by simp, by simp⟩
  have h0 : IsNode (sufSet T) [] := root_node ⟨_, hT, List.prefix_refl _⟩
  have h1 := hA.1.2.1 [] h0 (by simp)
  obtain ⟨h, ⟨hh, hh0⟩, -⟩ := hA.2.2.2.2.1 [] h1
  have h2 := hA.2.2.2.2.2.2.1 h hh [] ⟨h0, hh0, fun _ _ _ => List.nil_prefix⟩
  have h3 : (0 : ℝ) < weight (sufSet T) [] := by exact_mod_cast weight_pos h0.1
  simp only [mul_zero] at h2
  linarith

lemma suf_card (T : List ℕ) : (sufSet T).card ≤ T.length + 1 := by
  unfold sufSet
  exact Finset.card_image_le.trans (by simp)

end L6
end Ec6

theorem solution (K : ℝ) :
    ∃ C : ℝ, ∀ (n : ℕ) (T : List ℕ), T.length ≤ n →
      ∀ (Big : Set (List Chr)) (D : Finset CPath) (lev : CPath → ℕ),
        Admissible (sufSet T) (tauPar n) Big D lev →
        ∀ pos : List Chr → ℕ, IsLeafList (sufSet T) Big D pos →
        ∀ lo hi : ℕ, ((block (sufSet T) pos lo hi).card : ℝ) ≤ K * tauPar n →
          ((sigSymbols T Big D (rhoPar n) (block (sufSet T) pos lo hi)).card : ℝ) ≤
            C * Real.logb 2 n ^ 3 := by
  refine ⟨3 * (K + 2), fun n T hT Big D lev hA pos hpos lo hi hB => ?_⟩
  by_cases hn : n < 2
  · exfalso
    have h0 : tauPar n = 0 := by
      unfold tauPar
      interval_cases n <;> simp
    rw [h0] at hA
    exact Ec6.no_adm hA
  push Not at hn
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 1 ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
    simpa using hnR
  have hτ1 : 1 ≤ tauPar n := one_le_pow₀ hL
  have hρ : 0 ≤ rhoPar n := by unfold rhoPar; positivity
  have hK : 0 ≤ K := by
    have : (0 : ℝ) ≤ K * tauPar n := le_trans (Nat.cast_nonneg _) hB
    exact nonneg_of_mul_nonneg_left this (by linarith)
  have hM : ∀ h ∈ D, lev h < Nat.log 2 (n + 1) + 1 := by
    intro h hh
    have h1 := hA.2.2.2.2.2.1 h hh
    have h2 : weight (sufSet T) h.2 ≤ n + 1 := by
      have h3 : weight (sufSet T) h.2 ≤ (sufSet T).card := by
        unfold weight; exact Finset.card_filter_le _ _
      have := Ec6.suf_card T
      omega
    have h3 : ((2 ^ lev h : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      have h4 : (weight (sufSet T) h.2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast h2
      have h5 : (0 : ℝ) < (2 : ℝ) ^ lev h := by positivity
      push_cast at h4 ⊢
      nlinarith
    have h4 : 2 ^ lev h ≤ n + 1 := by exact_mod_cast h3
    exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) h4)
  have hmain := Ec6.lemma6_core hA (by linarith) hpos hρ lo hi _ hM hB
  refine hmain.trans ?_
  have h1 : ((Nat.log 2 (n + 1) + 1 : ℕ) : ℝ) ≤ 3 * Real.logb 2 n := by
    have h2 : ((Nat.log 2 (n + 1) : ℕ) : ℝ) ≤ 2 * Real.logb 2 n := by
      have h3 : 2 * Real.logb 2 n = Real.logb 2 ((n : ℝ) ^ 2) := by
        rw [Real.logb_pow]; norm_num
      rw [h3, Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
      have h4 : 2 ^ Nat.log 2 (n + 1) ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
      have h5 : ((2 ^ Nat.log 2 (n + 1) : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast h4
      push_cast at h5
      nlinarith
    push_cast
    linarith
  calc ((Nat.log 2 (n + 1) + 1 : ℕ) : ℝ) * ((K + 2) * rhoPar n)
      ≤ (3 * Real.logb 2 n) * ((K + 2) * rhoPar n) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by unfold rhoPar; ring
