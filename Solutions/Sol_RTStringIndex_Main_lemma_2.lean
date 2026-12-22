import Mathlib
import Definitions.Def_RTStringIndex_Main_PST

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

end Paths
end Ec6
namespace Ec6

lemma sk_eq (A : List ℕ) (k : ℕ) :
    sk A k = (A.drop (A.length - k)).map (WithTop.some : ℕ → Chr) := by
  unfold sk
  generalize A.drop (A.length - k) = x
  induction x with
  | nil => rfl
  | cons a x ih => simpa using ih

lemma term_Sk (A X : List ℕ) (k : ℕ) : term (Sk A X k) = sk A k ++ term X := by
  rw [term_eq, term_eq, sk_eq, Sk, List.map_append, List.append_assoc]

lemma X_mem (A X : List ℕ) (k : ℕ) : term X ∈ sufSet (Sk A X k) := by
  refine mem_suf.2 ⟨(A.drop (A.length - k)).length, by simp [Sk], ?_⟩
  simp only [Sk, List.drop_left]

lemma lemma2_core {Y : List ℕ} {τ : ℝ} {Big : Set (List Chr)} {D : Finset CPath}
    {lev : CPath → ℕ} (hA : Admissible (sufSet Y) τ Big D lev) {x s : List Chr}
    (hx : x ∈ sufSet Y) {h₀ : CPath} (hh₀ : IsPathOf Big D x h₀)
    {hi : CPath} (hhi : PathAnc D hi h₀)
    (hlow : ∀ g, PathAnc D g h₀ → PathAnc D hi g → g ≠ hi → wlinkNull (sufSet Y) D g s)
    {hi' : CPath} (hlink : IsWLinkTarget (sufSet Y) D hi s hi')
    {νl : List Chr} (hνl : IsLowestBigMatch D (s ++ x) νl) :
    (νl <+: hi'.2 ∧ νl = lcpStr hi'.2 (s ++ x)) ∨
      (IsNode (sufSet Y) (lcpStr hi'.2 (s ++ x)) ∧
        ∃ hp ∈ D, InPath hp νl ∧ hp.1 = some (lcpStr hi'.2 (s ++ x)) ∧ IsLeafPath D hp) := by
  classical
  obtain ⟨⟨hiD, hiD', u, huN, hu, huL, hsu⟩, hdeep⟩ := hlink
  obtain ⟨hlp, hlB, hlm⟩ := hνl
  obtain ⟨νa, hνa⟩ : ∃ a, a = lcpStr hi'.2 (s ++ x) := ⟨_, rfl⟩
  rw [← hνa]
  have ha1 : νa <+: hi'.2 := hνa ▸ lcp_left _ _
  have ha2 : νa <+: s ++ x := hνa ▸ lcp_right _ _
  have hamax : ∀ z, z <+: hi'.2 → z <+: s ++ x → z <+: νa := fun z h1 h2 => hνa ▸ le_lcp _ _ _ h1 h2
  have htB' := tail_big hA hiD'
  have hal : νa <+: νl :=
    List.prefix_of_prefix_length_le ha2 hlp (hlm _ ha2 (cover hA htB' ha1))
  by_cases hc : νl <+: hi'.2
  · exact Or.inl ⟨hc, pre_antisymm (hamax _ hc hlp) hal⟩
  right
  have hne : νa ≠ νl := by rintro rfl; exact hc ha1
  obtain ⟨c, hcl⟩ := next_loc hal hne
  have hcx : νa ++ [c] <+: s ++ x := hcl.trans hlp
  have hcn : ¬ νa ++ [c] <+: hi'.2 := by
    intro h
    have := (hamax _ h hcx).length_le
    simp at this
  obtain ⟨hp, hpD, hpl⟩ := hlB
  -- νa is a node
  have hcL : IsLoc (sufSet Y) (νa ++ [c]) :=
    loc_of_pre (hcl.trans (in_le hpl)) (big_node hA (tail_big hA hpD)).1
  have haN : IsNode (sufSet Y) νa := by
    by_cases he : νa = hi'.2
    · rw [he]; exact big_node hA htB'
    · obtain ⟨d, hd⟩ := next_loc ha1 he
      refine ⟨loc_of_pre (List.prefix_append _ _) hcL, Or.inr (Or.inr ⟨c, d, ?_, hcL,
        loc_of_pre hd (big_node hA htB').1⟩)⟩
      rintro rfl
      exact hcn hd
  refine ⟨haN, ?_⟩
  -- the path containing νa ++ [c]
  obtain ⟨g, hg, hgc⟩ := cover hA (tail_big hA hpD) (hcl.trans (in_le hpl))
  have hgne : g ≠ hi' := by rintro rfl; exact hcn (in_le hgc)
  -- if g is not a leaf we get a contradiction
  have key : ∀ k, IsPathParent D g k → False := by
    intro k hk
    have hsa : s <+: νa := by
      apply hamax
      · exact (List.prefix_append s u).trans (in_le hsu)
      · exact List.prefix_append _ _
    obtain ⟨w, hw⟩ := hsa
    have hwcx : w ++ [c] <+: x := by
      rw [← hw, List.append_assoc] at hcx
      exact (List.prefix_append_right_inj s).1 hcx
    obtain ⟨t, ht⟩ := in_le hgc
    have ht' : s ++ ((w ++ [c]) ++ t) = g.2 := by rw [← ht, ← hw]; simp [List.append_assoc]
    obtain ⟨y, hy⟩ : ∃ y, y = (w ++ [c]) ++ t := ⟨_, rfl⟩
    rw [← hy] at ht'
    have hyne : y ≠ [] := by rw [hy]; simp
    have hyN : IsNode (sufSet Y) y := by
      apply suf_node (s := s) _ hyne
      rw [ht']; exact big_node hA (tail_big hA hg)
    have hyB : y ∈ Big := by
      apply hA.1.2.1 y hyN
      have h1 : (weight (sufSet Y) g.2 : ℝ) ≤ weight (sufSet Y) y := by
        rw [← ht']; exact_mod_cast suf_weight hyne
      have h2 := hA.2.2.2.2.2.1 g hg
      have h3 := parent_lev hA hk
      rcases le_or_gt τ 0 with h4 | h4
      · have : (0 : ℝ) ≤ weight (sufSet Y) y := Nat.cast_nonneg _
        linarith
      · have h5 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ lev g := pow_le_pow_right₀ (by norm_num) (by omega)
        nlinarith
    have hwcy : w ++ [c] <+: y := by rw [hy]; exact List.prefix_append _ _
    obtain ⟨z, hzN, hwz, hzm⟩ := first_node hyN hwcy
    obtain ⟨k', hk'D, hk'w⟩ := cover hA hyB hwcy
    have hk'z : InPath k' z := first_in hA hk'D hk'w hwz hzm
    have hzy : z <+: y := hzm y hyN hwcy
    have hszg : s ++ z <+: g.2 := by rw [← ht']; exact (List.prefix_append_right_inj s).2 hzy
    have hgz : InPath g (s ++ z) := by
      refine convex hgc ?_ hszg
      rw [← hw, List.append_assoc]
      exact (List.prefix_append_right_inj s).2 hwz
    have hcand : IsWCand (sufSet Y) D k' s g :=
      ⟨hk'D, hg, z, hzN, hk'z, loc_of_pre hszg (big_node hA (tail_big hA hg)).1, hgz⟩
    have hk'0 : PathAnc D k' h₀ := path_anc hA (leaf_node hx) hk'D hk'w hwcx hh₀
    have hcomp : PathAnc D k' hi := by
      rcases anc_chain hA hk'0 hhi with h | h
      · exact h
      · by_cases he : k' = hi
        · rw [he]; exact Relation.ReflTransGen.refl
        · exact absurd hcand (hlow k' hk'0 h he g)
    by_cases he : k' = hi
    · subst he
      have huw : u <+: w := by
        rcases pre_tot (in_le hu) (in_le hk'w) with h | h
        · by_cases h2 : u = w ++ [c]
          · exfalso; apply hcn
            rw [← hw, List.append_assoc, ← h2]; exact in_le hsu
          · obtain ⟨e, he⟩ := next_loc h h2
            have h3 : u ++ [e] <+: w ++ [c] := he
            refine List.prefix_of_prefix_length_le h (List.prefix_append w [c]) ?_
            have := h3.length_le
            simp at this; omega
        · exfalso; apply hcn
          rw [← hw, List.append_assoc]
          exact ((List.prefix_append_right_inj s).2 h).trans (in_le hsu)
      have hai : InPath hi' νa := by
        refine convex hsu ?_ ha1
        rw [← hw]; exact (List.prefix_append_right_inj s).2 huw
      rcases up hgc (List.prefix_append νa [c]) with h | ⟨p, hp1, hp2⟩
      · exact hgne (uniq_loc hA hg hiD' h hai)
      · have h1 := parent_lt hp1 hgc
        have h2 : p = νa := by
          refine (pre_eq hp2 ?_).symm
          have := pre_lt h1.1 h1.2
          simp at this; omega
        subst h2
        have hpar : IsPathParent D hi' g := ⟨hiD', hg, p, hp1, hai⟩
        have hlt : pathDepth D hi' < pathDepth D g := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨hi', ?_, by simp⟩
            simp only [Finset.mem_filter]
            exact ⟨hiD', Relation.ReflTransGen.single hpar, fun h => hgne h.symm⟩
          · intro q hq
            simp only [Finset.mem_filter] at hq ⊢
            refine ⟨hq.1, hq.2.1.tail hpar, ?_⟩
            rintro rfl
            exact hgne (anc_antisymm hA hq.2.1 (Relation.ReflTransGen.single hpar))
        have := hdeep g hcand
        omega
    · obtain ⟨j, p, hj, hjh, hjp, hkp⟩ := anc_child hcomp he
      obtain ⟨w0, ⟨hw0B, hw0x, _⟩, hw0⟩ := hh₀.2
      obtain ⟨b, hb, hbw⟩ := anc_up hhi hw0
      have h1 := above_top hA hj hjh hjp hk'w hb hwcx (hbw.trans hw0x)
      obtain ⟨b2, hb2, hbu⟩ := anc_up hjh hu
      have h2 := (parent_lt hjp hb2).1
      apply hcn
      rw [← hw, List.append_assoc]
      exact ((List.prefix_append_right_inj s).2 (h1.trans (h2.trans hbu))).trans (in_le hsu)
  have hleaf : IsLeafPath D g := ⟨hg, fun k hk => key k hk⟩
  have hgl : InPath g νl := by
    by_contra hn
    obtain ⟨k, hk⟩ := child_of_below hA hg hpD hgc hpl hcl hn
    exact key k hk
  refine ⟨g, hg, hgl, ?_, hleaf⟩
  rcases up hgc (List.prefix_append νa [c]) with h | ⟨p, hp1, hp2⟩
  · exfalso
    have hn : ¬ InPath g hi'.2 := fun h2 => hgne (uniq_loc hA hg hiD' h2 (tail_in hA hiD'))
    obtain ⟨k, hk⟩ := child_of_below hA hg hiD' h (tail_in hA hiD') ha1 hn
    exact key k hk
  · have h1 := parent_lt hp1 hgc
    have h2 : p = νa := by
      refine (pre_eq hp2 ?_).symm
      have := pre_lt h1.1 h1.2
      simp at this; omega
    rw [hp1, h2]
end Ec6

theorem solution (A X : List ℕ) (i : ℕ) (hi1 : 1 ≤ i) (hid : i ≤ A.length) (τ : ℝ)
    (Big : Set (List Chr)) (D : Finset CPath) (lev : CPath → ℕ)
    (hadm : Admissible (sufSet (Sk A X (i - 1))) τ Big D lev)
    (h₀ : CPath) (hh₀ : IsPathOf Big D (term X) h₀)
    (hi : CPath) (hhi : PathAnc D hi h₀)
    (hlow : ∀ g, PathAnc D g h₀ → PathAnc D hi g → g ≠ hi →
      wlinkNull (sufSet (Sk A X (i - 1))) D g (sk A i))
    (hi' : CPath) (hlink : IsWLinkTarget (sufSet (Sk A X (i - 1))) D hi (sk A i) hi')
    (νa νl : List Chr) (hνa : νa = lcpStr hi'.2 (term (Sk A X i)))
    (hνl : IsLowestBigMatch D (term (Sk A X i)) νl) :
    (νl <+: hi'.2 ∧ νl = νa) ∨
      (IsNode (sufSet (Sk A X (i - 1))) νa ∧
        ∃ hp ∈ D, InPath hp νl ∧ hp.1 = some νa ∧ IsLeafPath D hp) := by
  rw [Ec6.term_Sk] at hνa hνl
  subst hνa
  exact Ec6.lemma2_core hadm (Ec6.X_mem A X (i - 1)) hh₀ hhi hlow hlink hνl
