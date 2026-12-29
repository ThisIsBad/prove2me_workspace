import Mathlib
import Definitions.Def_CriticalEdges_AlternatingPaths

open CriticalEdges

namespace CriticalEdgesL31

variable {V : Type*}

/-- Injectivity of `Sum.elim x y` from pairwise distinctness. -/
lemma inj_of_ne {n : ℕ} {x y : Fin n → V} (hxx : ∀ i j, i ≠ j → x i ≠ x j)
    (hyy : ∀ i j, i ≠ j → y i ≠ y j) (hxy : ∀ i j, x i ≠ y j) :
    Function.Injective (Sum.elim x y) := by
  rintro (a | a) (b | b) h
  · simp only [Sum.elim_inl] at h
    by_contra hab
    exact hxx a b (fun e => hab (by rw [e])) h
  · exact absurd h (hxy a b)
  · exact absurd h.symm (hxy b a)
  · simp only [Sum.elim_inr] at h
    by_contra hab
    exact hyy a b (fun e => hab (by rw [e])) h

lemma ne_of_inj {n : ℕ} {x y : Fin n → V} (h : Function.Injective (Sum.elim x y)) :
    (∀ i j, i ≠ j → x i ≠ x j) ∧ (∀ i j, i ≠ j → y i ≠ y j) ∧ (∀ i j, x i ≠ y j) := by
  refine ⟨fun i j hij e => hij ?_, fun i j hij e => hij ?_, fun i j e => ?_⟩
  · have := @h (Sum.inl i) (Sum.inl j) (by simpa using e)
    simp at this; exact this
  · have := @h (Sum.inr i) (Sum.inr j) (by simpa using e)
    simp at this; exact this
  · have := @h (Sum.inl i) (Sum.inr j) (by simpa using e)
    simp at this

lemma cyc2 {red blue : SimpleGraph V} (hcycle : ¬ HasAltCycle red blue)
    (a b c d : V) (hab : red.Adj a b) (hcd : red.Adj c d) (hbc : blue.Adj b c)
    (hda : blue.Adj d a) (h1 : a ≠ c) (h2 : a ≠ d) (h3 : b ≠ c) (h4 : b ≠ d) : False := by
  have h5 := hab.ne
  have h6 := hcd.ne
  apply hcycle
  refine ⟨0, ![a, c], ![b, d], ?_, ?_, ?_⟩
  · apply inj_of_ne
    · intro i j hij; fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | (simp <;> first | assumption | exact Ne.symm (by assumption))
    · intro i j hij; fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | (simp <;> first | assumption | exact Ne.symm (by assumption))
    · intro i j; fin_cases i <;> fin_cases j <;>
        (simp <;> first | assumption | exact Ne.symm (by assumption))
  · intro i; fin_cases i <;> simp [hab, hcd]
  · intro i; fin_cases i <;> simp [hbc, hda]

end CriticalEdgesL31

open CriticalEdgesL31

/-- An alternating path with two blue edges whose two end vertices have blue degree at least four
extends to one with four blue edges. -/
lemma part1 {V : Type*} [Finite V] (red blue : SimpleGraph V)
    (hred : ∀ v, ∃! w, red.Adj v w) (hdisj : Disjoint red blue)
    (hcycle : ¬ HasAltCycle red blue) (hpath : ¬ HasAltPath red blue 4)
    (x y : Fin 3 → V) (hinj : Function.Injective (Sum.elim x y))
    (hr : ∀ i, red.Adj (x i) (y i)) (hb : ∀ i : Fin 2, blue.Adj (y i.castSucc) (x i.succ))
    (hdx : 3 < blueDegree blue (x 0)) (hdy : 3 < blueDegree blue (y 2)) : False := by
  obtain ⟨hxx, hyy, hxy⟩ := ne_of_inj hinj
  have hdisj' : ∀ a b, red.Adj a b → ¬ blue.Adj a b := fun a b h1 h2 => by
    have := hdisj.le_bot ⟨h1, h2⟩
    simp at this
  have hb0 : blue.Adj (y 0) (x 1) := hb 0
  have hb1 : blue.Adj (y 1) (x 2) := hb 1
  have r0 := hr 0
  have r1 := hr 1
  have r2 := hr 2
  have uniq : ∀ a b c, red.Adj a b → red.Adj a c → b = c := fun a b c h1 h2 =>
    (hred a).unique h1 h2
  let P : V → Prop := fun w => w = x 0 ∨ w = y 0 ∨ w = x 1 ∨ w = y 1 ∨ w = x 2 ∨ w = y 2
  have closed : ∀ w w', red.Adj w w' → ¬ P w → ¬ P w' := by
    intro w w' hww' hw hw'
    apply hw
    rcases hw' with h | h | h | h | h | h <;> subst h
    · exact Or.inr (Or.inl (uniq _ _ _ hww'.symm r0))
    · exact Or.inl (uniq _ _ _ hww'.symm r0.symm)
    · exact Or.inr (Or.inr (Or.inr (Or.inl (uniq _ _ _ hww'.symm r1))))
    · exact Or.inr (Or.inr (Or.inl (uniq _ _ _ hww'.symm r1.symm)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (uniq _ _ _ hww'.symm r2)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (uniq _ _ _ hww'.symm r2.symm)))))
  have inj3 : Function.Injective (Sum.elim ![x 0, x 1, x 2] ![y 0, y 1, y 2]) := by
    apply inj_of_ne
    · intro i j hij; fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | (simp <;> (first | assumption | exact Ne.symm (by assumption) | exact hxx _ _ (by decide) | exact hyy _ _ (by decide) | exact hxy _ _ | exact Ne.symm (hxy _ _)))
    · intro i j hij; fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | (simp <;> (first | assumption | exact Ne.symm (by assumption) | exact hxx _ _ (by decide) | exact hyy _ _ (by decide) | exact hxy _ _ | exact Ne.symm (hxy _ _)))
    · intro i j; fin_cases i <;> fin_cases j <;> (simp <;> (first | assumption | exact Ne.symm (by assumption) | exact hxx _ _ (by decide) | exact hyy _ _ (by decide) | exact hxy _ _ | exact Ne.symm (hxy _ _)))
  have cyc3 : blue.Adj (y 2) (x 0) → False := by
    intro hfa
    apply hcycle
    refine ⟨1, ![x 0, x 1, x 2], ![y 0, y 1, y 2], inj3, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [r0, r1, r2]
    · intro i; fin_cases i <;> simp [hb0, hb1, hfa]
  have hx0nb : ∀ w, blue.Adj (x 0) w → w = x 1 ∨ w = x 2 ∨ ¬ P w := by
    intro w hw
    by_cases hP : P w
    · rcases hP with h | h | h | h | h | h <;> subst h
      · exact absurd hw blue.irrefl
      · exact absurd hw (hdisj' _ _ r0)
      · exact Or.inl rfl
      · exfalso
        exact cyc2 hcycle (x 0) (y 0) (x 1) (y 1) r0 r1 hb0 hw.symm (hxx 0 1 (by decide))
          (hxy 0 1) (hxy 1 0).symm (hyy 0 1 (by decide))
      · exact Or.inr (Or.inl rfl)
      · exact (cyc3 hw.symm).elim
    · exact Or.inr (Or.inr hP)
  have hy2nb : ∀ w, blue.Adj (y 2) w → w = y 0 ∨ w = y 1 ∨ ¬ P w := by
    intro w hw
    by_cases hP : P w
    · rcases hP with h | h | h | h | h | h <;> subst h
      · exact (cyc3 hw).elim
      · exact Or.inl rfl
      · exfalso
        exact cyc2 hcycle (x 1) (y 1) (x 2) (y 2) r1 r2 hb1 hw (hxx 1 2 (by decide))
          (hxy 1 2) (hxy 2 1).symm (hyy 1 2 (by decide))
      · exact Or.inr (Or.inl rfl)
      · exact absurd hw (hdisj' _ _ r2.symm)
      · exact absurd hw blue.irrefl
    · exact Or.inr (Or.inr hP)
  have count : ∀ (c a b : V), 3 < blueDegree blue c →
      (∀ w, blue.Adj c w → w = a ∨ w = b ∨ ¬ P w) →
      1 < {w | blue.Adj c w ∧ ¬ P w}.ncard := by
    intro c a b hc hnb
    have hsub : blue.neighborSet c ⊆ insert a (insert b {w | blue.Adj c w ∧ ¬ P w}) := by
      intro w hw
      rcases hnb w hw with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨hw, h⟩)
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    have h2 := Set.ncard_insert_le a (insert b {w | blue.Adj c w ∧ ¬ P w})
    have h3 := Set.ncard_insert_le b {w | blue.Adj c w ∧ ¬ P w}
    unfold blueDegree at hc
    omega
  have cx := count (x 0) (x 1) (x 2) hdx hx0nb
  have cy := count (y 2) (y 0) (y 1) hdy hy2nb
  obtain ⟨w, ⟨hw, hwP⟩, -⟩ := Set.exists_ne_of_one_lt_ncard cx (x 0)
  obtain ⟨z, ⟨hz, hzP⟩, hzw⟩ := Set.exists_ne_of_one_lt_ncard cy w
  obtain ⟨w', hw', -⟩ := hred w
  obtain ⟨z', hz', -⟩ := hred z
  have hw'P := closed w w' hw' hwP
  have hz'P := closed z z' hz' hzP
  simp only [P, not_or] at hwP hzP hw'P hz'P
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hwP
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hzP
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hw'P
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := hz'P
  have a1 := hw'.ne
  have a2 := hz'.ne
  have hwz' : w' ≠ z := by
    intro e
    subst e
    apply hcycle
    refine ⟨2, ![x 0, x 1, x 2, w'], ![y 0, y 1, y 2, w], ?_, ?_, ?_⟩
    · apply inj_of_ne
      · intro i j hij; fin_cases i <;> fin_cases j <;>
          first | exact absurd rfl hij | (simp <;> (first | assumption | exact Ne.symm (by assumption) | exact hxx _ _ (by decide) | exact hyy _ _ (by decide) | exact hxy _ _ | exact Ne.symm (hxy _ _)))
      · intro i j hij; fin_cases i <;> fin_cases j <;>
          first | exact absurd rfl hij | (simp <;> (first | assumption | exact Ne.symm (by assumption) | exact hxx _ _ (by decide) | exact hyy _ _ (by decide) | exact hxy _ _ | exact Ne.symm (hxy _ _)))
      · intro i j; fin_cases i <;> fin_cases j <;> (simp <;> (first | assumption | exact Ne.symm (by assumption) | exact hxx _ _ (by decide) | exact hyy _ _ (by decide) | exact hxy _ _ | exact Ne.symm (hxy _ _)))
    · intro i; fin_cases i <;> simp [r0, r1, r2, hw'.symm]
    · intro i; fin_cases i <;> simp [hb0, hb1, hz, hw.symm]
  have hzw' : z' ≠ w := by
    intro e; subst e
    exact hwz' (uniq _ _ _ hw' hz'.symm)
  have hzw'' : z' ≠ w' := by
    intro e; subst e
    exact hzw (uniq _ _ _ hz'.symm hw'.symm)
  apply hpath
  refine ⟨![w', x 0, x 1, x 2, z], ![w, y 0, y 1, y 2, z'], ?_, ?_, ?_⟩
  · apply inj_of_ne
    · intro i j hij; fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | (simp <;> (first | assumption | exact Ne.symm (by assumption) | exact hxx _ _ (by decide) | exact hyy _ _ (by decide) | exact hxy _ _ | exact Ne.symm (hxy _ _)))
    · intro i j hij; fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | (simp <;> (first | assumption | exact Ne.symm (by assumption) | exact hxx _ _ (by decide) | exact hyy _ _ (by decide) | exact hxy _ _ | exact Ne.symm (hxy _ _)))
    · intro i j; fin_cases i <;> fin_cases j <;> (simp <;> (first | assumption | exact Ne.symm (by assumption) | exact hxx _ _ (by decide) | exact hyy _ _ (by decide) | exact hxy _ _ | exact Ne.symm (hxy _ _)))
  · intro i; fin_cases i <;> simp [r0, r1, r2, hw'.symm, hz']
  · intro i; fin_cases i <;> simp [hb0, hb1, hz, hw.symm]

lemma part2 {V : Type*} [Finite V] (red blue : SimpleGraph V)
    (hred : ∀ v, ∃! w, red.Adj v w) (hdisj : Disjoint red blue)
    (hcycle : ¬ HasAltCycle red blue) (hpath : ¬ HasAltPath red blue 4)
    (u v a c a' c' : V) (huv : red.Adj u v) (hua : blue.Adj u a) (hvc : blue.Adj v c)
    (hac : a ≠ c) (haa : red.Adj a a') (hcc : red.Adj c c')
    (hda : 3 < blueDegree blue a') (hdc : 3 < blueDegree blue c') : False := by
  have hdisj' : ∀ a b, red.Adj a b → ¬ blue.Adj a b := fun a b h1 h2 => by
    have := hdisj.le_bot ⟨h1, h2⟩
    simp at this
  have uniq : ∀ a b c, red.Adj a b → red.Adj a c → b = c := fun a b c h1 h2 =>
    (hred a).unique h1 h2
  have d1 : a ≠ u := hua.ne.symm
  have d2 : a ≠ v := fun e => by subst e; exact hdisj' _ _ huv hua
  have d3 : a' ≠ u := fun e => by subst e; exact d2 (uniq _ _ _ haa.symm huv)
  have d4 : a' ≠ v := fun e => by subst e; exact d1 (uniq _ _ _ haa.symm huv.symm)
  have d5 : a ≠ a' := haa.ne
  have d6 : c ≠ v := hvc.ne.symm
  have d7 : c ≠ u := fun e => by subst e; exact hdisj' _ _ huv hvc.symm
  have d8 : c' ≠ v := fun e => by subst e; exact d7 (uniq _ _ _ hcc.symm huv.symm)
  have d9 : c' ≠ u := fun e => by subst e; exact d6 (uniq _ _ _ hcc.symm huv)
  have d10 : c ≠ c' := hcc.ne
  have d11 : a ≠ c' := fun e => by
    subst e
    exact cyc2 hcycle u v c a huv hcc hvc hua.symm d7.symm d1.symm d6.symm d2.symm
  have d12 : a' ≠ c := fun e => by
    subst e
    exact d11 (uniq _ _ _ haa.symm hcc)
  have d13 : a' ≠ c' := fun e => by
    subst e
    exact hac (uniq _ _ _ haa.symm hcc.symm)
  have d14 : u ≠ v := huv.ne
  refine part1 red blue hred hdisj hcycle hpath ![a', u, c] ![a, v, c'] ?_ ?_ ?_ hda hdc
  · apply inj_of_ne
    · intro i j hij; fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | (simp <;> first | assumption | exact Ne.symm (by assumption))
    · intro i j hij; fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | (simp <;> first | assumption | exact Ne.symm (by assumption))
    · intro i j; fin_cases i <;> fin_cases j <;>
        (simp <;> first | assumption | exact Ne.symm (by assumption))
  · intro i; fin_cases i <;> simp [haa.symm, huv, hcc]
  · intro i; fin_cases i <;> simp [hua.symm, hvc]

theorem solution {V : Type*} [Finite V] (red blue : SimpleGraph V)
    (hred : ∀ v, ∃! w, red.Adj v w) (hdisj : Disjoint red blue)
    (hcycle : ¬ HasAltCycle red blue) (hpath : ¬ HasAltPath red blue 4) :
    ¬ HasAltPath (red.induce (survivors red blue)) (blue.induce (survivors red blue)) 2 ∧
    ∀ u v : survivors red blue, (red.induce (survivors red blue)).Adj u v →
      blueDegree (blue.induce (survivors red blue)) u ≤ 1 ∨
      blueDegree (blue.induce (survivors red blue)) v ≤ 1 := by
  set S := survivors red blue with hS
  -- partners of survivors survive
  have partner_mem : ∀ (a : V) (a' : V), a ∈ S → red.Adj a a' → 3 < blueDegree blue a' := by
    intro a a' ha haa
    exact ha.2 a' haa
  refine ⟨?_, ?_⟩
  · rintro ⟨x, y, hinj, hr, hb⟩
    have hinj' : Function.Injective (Sum.elim (fun i => (x i : V)) (fun i => (y i : V))) := by
      have : Sum.elim (fun i => (x i : V)) (fun i => (y i : V)) =
          Subtype.val ∘ Sum.elim x y := by
        funext t; cases t <;> rfl
      rw [this]
      exact Subtype.val_injective.comp hinj
    exact part1 red blue hred hdisj hcycle hpath (fun i => (x i : V)) (fun i => (y i : V))
      hinj' (fun i => hr i) (fun i => hb i) (x 0).2.1 (y 2).2.1
  · intro u v huv
    by_contra hcon
    push Not at hcon
    obtain ⟨hu, hv⟩ := hcon
    unfold blueDegree at hu hv
    obtain ⟨a, ha, -⟩ := Set.exists_ne_of_one_lt_ncard hu u
    obtain ⟨c, hc, hca⟩ := Set.exists_ne_of_one_lt_ncard hv a
    obtain ⟨a', haa', -⟩ := hred (a : V)
    obtain ⟨c', hcc', -⟩ := hred (c : V)
    exact part2 red blue hred hdisj hcycle hpath u v a c a' c' huv ha hc
      (fun e => hca (Subtype.ext e).symm) haa' hcc' (partner_mem a a' a.2 haa')
      (partner_mem c c' c.2 hcc')
