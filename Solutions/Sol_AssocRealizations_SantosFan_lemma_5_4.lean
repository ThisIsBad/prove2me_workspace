import Mathlib
import Definitions.Def_AssocRealizations_SantosFan_Setting

open ChvatalArtGallery.FanPartition AssocRealizations.SantosFan

namespace Gc8

section Comb
variable {N : ℕ}

lemma cdist_eq (a b : Fin N) :
    cdist a b = if a.val ≤ b.val then b.val - a.val else b.val + N - a.val := by
  unfold cdist
  have ha := a.isLt; have hb := b.isLt
  split_ifs with h
  · rw [show b.val + N - a.val = (b.val - a.val) + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

lemma crosses_symm {e f : Sym2 (Fin N)} (h : Crosses e f) : Crosses f e := by
  obtain ⟨a, b, c, d, rfl, rfl, h1, h2, h3⟩ := h
  refine ⟨c, d, b, a, rfl, Sym2.eq_swap, ?_, ?_, ?_⟩
  all_goals
    simp only [cdist_eq] at *
    have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
    split_ifs at * <;> omega

lemma not_crosses_self (e : Sym2 (Fin N)) : ¬ Crosses e e := by
  rintro ⟨a, b, c, d, rfl, h, h1, h2, h3⟩
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [cdist] at h1
  · exact absurd h2 (lt_irrefl _)

lemma extend_tri (h3 : 3 ≤ N) (D : Finset (Sym2 (Fin N))) (hDd : ∀ e ∈ D, IsDiagonal e)
    (hDn : ∀ e ∈ D, ∀ f ∈ D, ¬ Crosses e f) : ∃ T, IsTriangulation N T ∧ D ⊆ T := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset (Finset (Sym2 (Fin N))), S = Finset.univ.filter
      (fun M => D ⊆ M ∧ (∀ e ∈ M, IsDiagonal e) ∧ ∀ e ∈ M, ∀ f ∈ M, ¬ Crosses e f) :=
    ⟨_, rfl⟩
  have hne : S.Nonempty := ⟨D, by
    rw [hS]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨subset_refl _, hDd, hDn⟩⟩
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image S Finset.card hne
  rw [hS] at hM
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM
  obtain ⟨hDM, hMd, hMn⟩ := hM
  refine ⟨M, ⟨h3, hMd, hMn, ?_⟩, hDM⟩
  intro e he hcr
  by_contra heM
  have hins : insert e M ∈ S := by
    rw [hS]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hDM.trans (Finset.subset_insert _ _), ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact he
      · exact hMd x hx
    · intro x hx y hy
      rcases Finset.mem_insert.mp hx with hxe | hxM <;>
        rcases Finset.mem_insert.mp hy with hye | hyM
      · rw [hxe, hye]; exact not_crosses_self _
      · rw [hxe]; exact hcr y hyM
      · rw [hye]; exact fun h => hcr x hxM (crosses_symm h)
      · exact hMn x hxM y hyM
  have := hmax _ hins
  rw [Finset.card_insert_of_notMem heM] at this
  omega

end Comb


section General
variable {α V : Type*} [AddCommGroup V] [Module ℝ V]

lemma mem_hull_iff (v : α → V) (s : Finset α) (x : V) :
    x ∈ PointedCone.hull ℝ (v '' (↑s : Set α)) ↔
      ∃ c : α → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i ∈ s, c i • v i = x := by
  unfold PointedCone.hull
  rw [Submodule.mem_span_image_finset_iff_exists_fun']
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨fun i => (c i : ℝ), fun i => (c i).2, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨fun i => ⟨c i, hc i⟩, rfl⟩

lemma li_coeff {v : α → V} {T : Finset α}
    (hli : LinearIndependent ℝ (fun e : {e // e ∈ T} => v e.1)) {a b : α → ℝ}
    (h : ∑ e ∈ T, a e • v e = ∑ e ∈ T, b e • v e) : ∀ e ∈ T, a e = b e := by
  intro e he
  have h2 : ∑ i : {e // e ∈ T}, (a i.1 - b i.1) • v i.1 = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [Finset.sum_coe_sort T (fun i => a i • v i), Finset.sum_coe_sort T (fun i => b i • v i),
      h, sub_self]
  have := Fintype.linearIndependent_iff.mp hli (fun i => a i.1 - b i.1) h2 ⟨e, he⟩
  simp only at this
  linarith

lemma li_coeff' {v : α → V} {T U : Finset α}
    (hli : LinearIndependent ℝ (fun e : {e // e ∈ T} => v e.1)) (hTU : T ⊆ U) {a b : α → ℝ}
    (ha : ∀ e ∈ U, e ∉ T → a e = 0) (hb : ∀ e ∈ U, e ∉ T → b e = 0)
    (h : ∑ e ∈ U, a e • v e = ∑ e ∈ U, b e • v e) : ∀ e ∈ T, a e = b e := by
  apply li_coeff hli
  rw [Finset.sum_subset hTU (fun e he hne => by rw [ha e he hne, zero_smul]),
    Finset.sum_subset hTU (fun e he hne => by rw [hb e he hne, zero_smul])]
  exact h

end General

section Fan
variable {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]

lemma tri_sub {T T' : Finset (Sym2 (Fin N))} (hT : IsTriangulation N T)
    (hT' : IsTriangulation N T') (h : T ⊆ T') : T' ⊆ T := by
  intro e he
  exact hT.2.2.2 e (hT'.2.1 e he) (fun f hf => hT'.2.2.1 e he f (h hf))

lemma tri_span {v : Sym2 (Fin N) → V} (hF : IsCompleteSimplicialFan v)
    {T : Finset (Sym2 (Fin N))} (hT : IsTriangulation N T) (u : V) :
    u ∈ Submodule.span ℝ (v '' (↑T : Set (Sym2 (Fin N)))) := by
  classical
  obtain ⟨hsimp, hcomp, hfan⟩ := hF
  by_contra hu
  obtain ⟨p, hp⟩ : ∃ p : V, p = ∑ e ∈ T, v e := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, ∀ k, t k = 1 / ((k : ℝ) + 1) := ⟨_, fun _ => rfl⟩
  have hcomp' := fun k : ℕ => hcomp (p + t k • u)
  choose Tk hTk hxk using hcomp'
  obtain ⟨T', hinf⟩ := Finite.exists_infinite_fiber Tk
  have hS : (Tk ⁻¹' {T'}).Infinite := Set.infinite_coe_iff.mp hinf
  obtain ⟨k₁, hk₁, k₂, hk₂, hne⟩ := hS.nontrivial
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hk₁ hk₂
  have hT' : IsTriangulation N T' := hk₁ ▸ hTk k₁
  have hli' := hsimp T' hT'
  have hrep : ∀ k, Tk k = T' → ∃ c : Sym2 (Fin N) → ℝ, (∀ i, 0 ≤ c i) ∧
      ∑ i ∈ T', c i • v i = p + t k • u := by
    intro k hk
    have := hxk k
    rw [hk] at this
    exact (mem_hull_iff v T' _).mp this
  obtain ⟨c₁, -, hs₁⟩ := hrep k₁ hk₁
  obtain ⟨c₂, -, hs₂⟩ := hrep k₂ hk₂
  have htne : t k₁ - t k₂ ≠ 0 := by
    intro h
    apply hne
    have h' : 1 / ((k₁ : ℝ) + 1) = 1 / ((k₂ : ℝ) + 1) := by rw [← ht, ← ht]; linarith
    rw [div_eq_div_iff (by positivity) (by positivity)] at h'
    exact_mod_cast (by linarith : (k₁ : ℝ) = k₂)
  obtain ⟨β, hβ⟩ : ∃ β : Sym2 (Fin N) → ℝ, ∀ e, β e = (c₁ e - c₂ e) / (t k₁ - t k₂) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨α', hα⟩ : ∃ α' : Sym2 (Fin N) → ℝ, ∀ e, α' e = c₁ e - t k₁ * β e :=
    ⟨_, fun _ => rfl⟩
  have hu_eq : ∑ i ∈ T', β i • v i = u := by
    have : ∑ i ∈ T', β i • v i =
        (t k₁ - t k₂)⁻¹ • (∑ i ∈ T', c₁ i • v i - ∑ i ∈ T', c₂ i • v i) := by
      rw [smul_sub, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [smul_smul, smul_smul, ← sub_smul, hβ]
      congr 1
      ring
    rw [this, hs₁, hs₂]
    rw [show p + t k₁ • u - (p + t k₂ • u) = (t k₁ - t k₂) • u by rw [sub_smul]; abel,
      smul_smul, inv_mul_cancel₀ htne, one_smul]
  have hp_eq : ∑ i ∈ T', α' i • v i = p := by
    have : ∑ i ∈ T', α' i • v i = ∑ i ∈ T', c₁ i • v i - t k₁ • ∑ i ∈ T', β i • v i := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [smul_smul, ← sub_smul, hα]
    rw [this, hs₁, hu_eq]
    abel
  have hαnn : ∀ e ∈ T', 0 ≤ α' e := by
    intro e he
    by_contra hneg
    rw [not_le] at hneg
    obtain ⟨k, hk, hkbig⟩ := hS.exists_gt (⌈|β e| / (-α' e)⌉₊)
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hk
    obtain ⟨c, hc, hs⟩ := hrep k hk
    have hsum : ∑ i ∈ T', c i • v i = ∑ i ∈ T', (α' i + t k * β i) • v i := by
      rw [hs, ← hp_eq, ← hu_eq, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [add_smul, smul_smul]
    have hce := li_coeff hli' hsum e he
    have hc0 := hc e
    rw [hce, ht] at hc0
    have hkpos : (0:ℝ) < (k:ℝ) + 1 := by positivity
    have hk0 : (k:ℝ) + 1 ≠ 0 := hkpos.ne'
    have hbig : |β e| / (-α' e) < (k:ℝ) + 1 := by
      have h1 := Nat.le_ceil (|β e| / (-α' e))
      have h2 : (⌈|β e| / (-α' e)⌉₊ : ℝ) < k := by exact_mod_cast hkbig
      linarith
    have hb2 : |β e| < ((k:ℝ) + 1) * (-α' e) := by
      rw [div_lt_iff₀ (by linarith)] at hbig; linarith
    have h4 : (α' e + 1 / ((k:ℝ) + 1) * β e) * ((k:ℝ) + 1) = α' e * ((k:ℝ) + 1) + β e := by
      field_simp
    have h5 := mul_nonneg hc0 hkpos.le
    rw [h4] at h5
    have h6 := le_abs_self (β e)
    nlinarith
  have hpT' : p ∈ PointedCone.hull ℝ (v '' (↑T' : Set _)) := by
    rw [mem_hull_iff]
    refine ⟨fun e => max (α' e) 0, fun e => le_max_right _ _, ?_⟩
    rw [← hp_eq]
    refine Finset.sum_congr rfl (fun e he => ?_)
    show max (α' e) 0 • v e = α' e • v e
    rw [max_eq_left (hαnn e he)]
  have hpT : p ∈ PointedCone.hull ℝ (v '' (↑T : Set _)) := by
    rw [mem_hull_iff]
    refine ⟨fun _ => 1, fun _ => zero_le_one, ?_⟩
    simp only [one_smul]
    exact hp.symm
  have hpI : p ∈ (PointedCone.hull ℝ (v '' (↑(T ∩ T') : Set (Sym2 (Fin N)))) : Set V) := by
    rw [← hfan T T' hT hT']
    exact ⟨hpT, hpT'⟩
  rw [SetLike.mem_coe, mem_hull_iff] at hpI
  obtain ⟨γ, -, hγs⟩ := hpI
  obtain ⟨γ', hγ'⟩ : ∃ γ' : Sym2 (Fin N) → ℝ, ∀ e, γ' e = if e ∈ T' then γ e else 0 :=
    ⟨_, fun _ => rfl⟩
  have hsub : T ⊆ T' := by
    intro e he
    have key : ∑ i ∈ T, (1:ℝ) • v i = ∑ i ∈ T, γ' i • v i := by
      calc ∑ i ∈ T, (1:ℝ) • v i = p := by simp only [one_smul]; exact hp.symm
        _ = ∑ i ∈ T ∩ T', γ i • v i := hγs.symm
        _ = ∑ i ∈ T ∩ T', γ' i • v i :=
            Finset.sum_congr rfl (fun i hi => by rw [hγ', if_pos (Finset.mem_inter.mp hi).2])
        _ = ∑ i ∈ T, γ' i • v i := by
            apply Finset.sum_subset Finset.inter_subset_left
            intro i hi hni
            have : i ∉ T' := fun h => hni (Finset.mem_inter.mpr ⟨hi, h⟩)
            rw [hγ', if_neg this, zero_smul]
    have := li_coeff (a := fun _ => (1:ℝ)) (hsimp T hT) key e he
    by_contra hne'
    rw [hγ', if_neg hne'] at this
    exact one_ne_zero this
  have hTT : T' = T := Finset.Subset.antisymm (tri_sub hT hT' hsub) hsub
  apply hu
  rw [Submodule.mem_span_image_finset_iff_exists_fun']
  exact ⟨β, by rw [← hTT]; exact hu_eq⟩

lemma flip_dep {v : Sym2 (Fin N) → V} (hF : IsCompleteSimplicialFan v)
    {T₁ T₂ : Finset (Sym2 (Fin N))} {v₁ v₂ : Sym2 (Fin N)}
    (h₁ : IsTriangulation N T₁) (h₂ : IsTriangulation N T₂)
    (h₁₂ : T₁ \ T₂ = {v₁}) (h₂₁ : T₂ \ T₁ = {v₂}) :
    ∃ c : Sym2 (Fin N) → ℝ, ∑ e ∈ T₁ ∪ T₂, c e • v e = 0 ∧ 0 < c v₁ ∧ 0 < c v₂ := by
  classical
  have hv₁ : v₁ ∈ T₁ \ T₂ := by rw [h₁₂]; exact Finset.mem_singleton_self _
  have hv₂ : v₂ ∈ T₂ \ T₁ := by rw [h₂₁]; exact Finset.mem_singleton_self _
  rw [Finset.mem_sdiff] at hv₁ hv₂
  have hv12 : v₁ ≠ v₂ := fun h => hv₂.2 (h ▸ hv₁.1)
  have hout₂ : ∀ e ∈ T₁ ∪ T₂, e ∉ T₂ → e = v₁ := by
    intro e he hne
    have : e ∈ T₁ \ T₂ :=
      Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp he).resolve_right hne, hne⟩
    rw [h₁₂] at this; exact Finset.mem_singleton.mp this
  have hT₁U : T₁ ⊆ T₁ ∪ T₂ := Finset.subset_union_left
  have hT₂U : T₂ ⊆ T₁ ∪ T₂ := Finset.subset_union_right
  obtain ⟨a, ha⟩ :=
    (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).mp (tri_span hF h₁ (v v₂))
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : Sym2 (Fin N) → ℝ, ∀ e, a₁ e = if e ∈ T₁ then a e else 0 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨δ, hδdef⟩ : ∃ δ : Sym2 (Fin N) → ℝ, ∀ e, δ e = if e = v₂ then 1 else 0 :=
    ⟨_, fun _ => rfl⟩
  have hsa₁ : ∑ e ∈ T₁ ∪ T₂, a₁ e • v e = v v₂ := by
    rw [← ha]; symm
    calc ∑ e ∈ T₁, a e • v e = ∑ e ∈ T₁, a₁ e • v e :=
          Finset.sum_congr rfl (fun e he => by rw [ha₁, if_pos he])
      _ = ∑ e ∈ T₁ ∪ T₂, a₁ e • v e :=
          Finset.sum_subset hT₁U (fun e _ hne => by rw [ha₁, if_neg hne, zero_smul])
  have hδ : ∑ e ∈ T₁ ∪ T₂, δ e • v e = v v₂ := by
    simp only [hδdef, ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_eq', if_pos (hT₂U hv₂.1)]
  have hli₁ := hF.1 T₁ h₁
  have hli₂ := hF.1 T₂ h₂
  have hne0 : a v₁ ≠ 0 := by
    intro h0
    have := li_coeff' hli₂ hT₂U (a := δ) (b := a₁)
      (fun e _ hne => by
        rw [hδdef, if_neg]; rintro rfl; exact hne hv₂.1)
      (fun e he hne => by rw [hout₂ e he hne, ha₁, if_pos hv₁.1, h0])
      (by rw [hδ, hsa₁]) v₂ hv₂.1
    rw [hδdef, if_pos rfl, ha₁, if_neg hv₂.2] at this
    exact one_ne_zero this
  have hnpos : ¬ 0 < a v₁ := by
    intro hpos
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ∑ e ∈ T₁, |a e| := ⟨_, rfl⟩
    have hta : ∀ e ∈ T₁, |a e| ≤ t := by
      intro e he; rw [ht]
      exact Finset.single_le_sum (f := fun e => |a e|) (fun i _ => abs_nonneg _) he
    have ht0 : 0 ≤ t := by rw [ht]; exact Finset.sum_nonneg (fun i _ => abs_nonneg _)
    obtain ⟨τ, hτ⟩ : ∃ τ : Sym2 (Fin N) → ℝ, ∀ e, τ e = if e ∈ T₁ ∧ e ∈ T₂ then t else 0 :=
      ⟨_, fun _ => rfl⟩
    obtain ⟨hc, hhc⟩ : ∃ hc : Sym2 (Fin N) → ℝ, ∀ e, hc e = δ e + τ e := ⟨_, fun _ => rfl⟩
    obtain ⟨kc, hkc⟩ : ∃ kc : Sym2 (Fin N) → ℝ, ∀ e, kc e = a₁ e + τ e := ⟨_, fun _ => rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : V, y = ∑ e ∈ T₁ ∪ T₂, hc e • v e := ⟨_, rfl⟩
    have hy₁ : y = ∑ e ∈ T₁ ∪ T₂, kc e • v e := by
      rw [hy]
      simp only [hhc, hkc, add_smul, Finset.sum_add_distrib]
      rw [hδ, hsa₁]
    have hyT₂ : y ∈ PointedCone.hull ℝ (v '' (↑T₂ : Set _)) := by
      rw [mem_hull_iff]
      refine ⟨hc, fun e => ?_, ?_⟩
      · rw [hhc, hδdef, hτ]; split_ifs <;> linarith
      · rw [hy]
        apply Finset.sum_subset hT₂U
        intro e _ hne
        have hev : e ≠ v₂ := by rintro rfl; exact hne hv₂.1
        rw [hhc, hδdef, if_neg hev, hτ, if_neg (fun h => hne h.2)]
        simp
    obtain ⟨kc', hkc'⟩ : ∃ kc' : Sym2 (Fin N) → ℝ, ∀ e, kc' e = if e ∈ T₁ then kc e else 0 :=
      ⟨_, fun _ => rfl⟩
    have hyT₁ : y ∈ PointedCone.hull ℝ (v '' (↑T₁ : Set _)) := by
      rw [mem_hull_iff]
      refine ⟨kc', fun e => ?_, ?_⟩
      · rw [hkc']
        split_ifs with he
        · rw [hkc, ha₁, if_pos he, hτ]
          split_ifs with he2
          · have := neg_abs_le (a e); have := hta e he; linarith
          · have : e = v₁ := by
              have : e ∈ T₁ \ T₂ := Finset.mem_sdiff.mpr ⟨he, fun h => he2 ⟨he, h⟩⟩
              rw [h₁₂] at this; exact Finset.mem_singleton.mp this
            subst this; linarith
        · exact le_refl 0
      · rw [hy₁]
        calc ∑ e ∈ T₁, kc' e • v e = ∑ e ∈ T₁, kc e • v e :=
              Finset.sum_congr rfl (fun e he => by rw [hkc', if_pos he])
          _ = ∑ e ∈ T₁ ∪ T₂, kc e • v e :=
              Finset.sum_subset hT₁U (fun e _ hne => by
                rw [hkc, ha₁, if_neg hne, hτ, if_neg (fun h => hne h.1)]; simp)
    have hyI : y ∈ (PointedCone.hull ℝ (v '' (↑(T₁ ∩ T₂) : Set (Sym2 (Fin N)))) : Set V) := by
      rw [← hF.2.2 T₁ T₂ h₁ h₂]
      exact ⟨hyT₁, hyT₂⟩
    rw [SetLike.mem_coe, mem_hull_iff] at hyI
    obtain ⟨γ, -, hγs⟩ := hyI
    obtain ⟨γ', hγ'⟩ : ∃ γ' : Sym2 (Fin N) → ℝ, ∀ e, γ' e = if e ∈ T₁ ∧ e ∈ T₂ then γ e else 0 :=
      ⟨_, fun _ => rfl⟩
    have hγU : ∑ e ∈ T₁ ∪ T₂, γ' e • v e = y := by
      rw [← hγs]; symm
      calc ∑ e ∈ T₁ ∩ T₂, γ e • v e = ∑ e ∈ T₁ ∩ T₂, γ' e • v e :=
            Finset.sum_congr rfl (fun e he => by rw [hγ', if_pos (Finset.mem_inter.mp he)])
        _ = ∑ e ∈ T₁ ∪ T₂, γ' e • v e :=
            Finset.sum_subset (Finset.inter_subset_left.trans hT₁U) (fun e _ hne => by
              rw [hγ', if_neg (fun h => hne (Finset.mem_inter.mpr h)), zero_smul])
    have := li_coeff' hli₁ hT₁U (a := kc) (b := γ')
      (fun e _ hne => by rw [hkc, ha₁, if_neg hne, hτ, if_neg (fun h => hne h.1), add_zero])
      (fun e _ hne => by rw [hγ', if_neg (fun h => hne h.1)])
      (by rw [← hy₁, hγU]) v₁ hv₁.1
    rw [hkc, ha₁, if_pos hv₁.1, hτ, if_neg (fun h => hv₁.2 h.2), add_zero, hγ',
      if_neg (fun h => hv₁.2 h.2)] at this
    exact hpos.ne' this
  have hneg : a v₁ < 0 := lt_of_le_of_ne (not_lt.mp hnpos) hne0
  obtain ⟨c, hcdef⟩ : ∃ c : Sym2 (Fin N) → ℝ, ∀ e, c e = δ e - a₁ e := ⟨_, fun _ => rfl⟩
  refine ⟨c, ?_, ?_, ?_⟩
  · simp only [hcdef, sub_smul, Finset.sum_sub_distrib]
    rw [hδ, hsa₁, sub_self]
  · rw [hcdef, hδdef, if_neg hv12, ha₁, if_pos hv₁.1]; linarith
  · rw [hcdef, hδdef, if_pos rfl, ha₁, if_neg hv₂.2]; linarith


lemma lim_cone {v : Sym2 (Fin N) → V} (hF : IsCompleteSimplicialFan v) (p u : V) :
    ∃ T', IsTriangulation N T' ∧ p ∈ PointedCone.hull ℝ (v '' (↑T' : Set (Sym2 (Fin N)))) ∧
      ∃ s : ℝ, 0 < s ∧ p + s • u ∈ PointedCone.hull ℝ (v '' (↑T' : Set (Sym2 (Fin N)))) := by
  classical
  obtain ⟨hsimp, hcomp, hfan⟩ := hF
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, ∀ k, t k = 1 / ((k : ℝ) + 1) := ⟨_, fun _ => rfl⟩
  have hcomp' := fun k : ℕ => hcomp (p + t k • u)
  choose Tk hTk hxk using hcomp'
  obtain ⟨T', hinf⟩ := Finite.exists_infinite_fiber Tk
  have hS : (Tk ⁻¹' {T'}).Infinite := Set.infinite_coe_iff.mp hinf
  obtain ⟨k₁, hk₁, k₂, hk₂, hne⟩ := hS.nontrivial
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hk₁ hk₂
  have hT' : IsTriangulation N T' := hk₁ ▸ hTk k₁
  have hli' := hsimp T' hT'
  have hrep : ∀ k, Tk k = T' → ∃ c : Sym2 (Fin N) → ℝ, (∀ i, 0 ≤ c i) ∧
      ∑ i ∈ T', c i • v i = p + t k • u := by
    intro k hk
    have := hxk k
    rw [hk] at this
    exact (mem_hull_iff v T' _).mp this
  obtain ⟨c₁, -, hs₁⟩ := hrep k₁ hk₁
  obtain ⟨c₂, -, hs₂⟩ := hrep k₂ hk₂
  have htne : t k₁ - t k₂ ≠ 0 := by
    intro h
    apply hne
    have h' : 1 / ((k₁ : ℝ) + 1) = 1 / ((k₂ : ℝ) + 1) := by rw [← ht, ← ht]; linarith
    rw [div_eq_div_iff (by positivity) (by positivity)] at h'
    exact_mod_cast (by linarith : (k₁ : ℝ) = k₂)
  obtain ⟨β, hβ⟩ : ∃ β : Sym2 (Fin N) → ℝ, ∀ e, β e = (c₁ e - c₂ e) / (t k₁ - t k₂) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨α', hα⟩ : ∃ α' : Sym2 (Fin N) → ℝ, ∀ e, α' e = c₁ e - t k₁ * β e :=
    ⟨_, fun _ => rfl⟩
  have hu_eq : ∑ i ∈ T', β i • v i = u := by
    have : ∑ i ∈ T', β i • v i =
        (t k₁ - t k₂)⁻¹ • (∑ i ∈ T', c₁ i • v i - ∑ i ∈ T', c₂ i • v i) := by
      rw [smul_sub, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [smul_smul, smul_smul, ← sub_smul, hβ]
      congr 1
      ring
    rw [this, hs₁, hs₂]
    rw [show p + t k₁ • u - (p + t k₂ • u) = (t k₁ - t k₂) • u by rw [sub_smul]; abel,
      smul_smul, inv_mul_cancel₀ htne, one_smul]
  have hp_eq : ∑ i ∈ T', α' i • v i = p := by
    have : ∑ i ∈ T', α' i • v i = ∑ i ∈ T', c₁ i • v i - t k₁ • ∑ i ∈ T', β i • v i := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [smul_smul, ← sub_smul, hα]
    rw [this, hs₁, hu_eq]
    abel
  have hαnn : ∀ e ∈ T', 0 ≤ α' e := by
    intro e he
    by_contra hneg
    rw [not_le] at hneg
    obtain ⟨k, hk, hkbig⟩ := hS.exists_gt (⌈|β e| / (-α' e)⌉₊)
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hk
    obtain ⟨c, hc, hs⟩ := hrep k hk
    have hsum : ∑ i ∈ T', c i • v i = ∑ i ∈ T', (α' i + t k * β i) • v i := by
      rw [hs, ← hp_eq, ← hu_eq, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [add_smul, smul_smul]
    have hce := li_coeff hli' hsum e he
    have hc0 := hc e
    rw [hce, ht] at hc0
    have hkpos : (0:ℝ) < (k:ℝ) + 1 := by positivity
    have hk0 : (k:ℝ) + 1 ≠ 0 := hkpos.ne'
    have hbig : |β e| / (-α' e) < (k:ℝ) + 1 := by
      have h1 := Nat.le_ceil (|β e| / (-α' e))
      have h2 : (⌈|β e| / (-α' e)⌉₊ : ℝ) < k := by exact_mod_cast hkbig
      linarith
    have hb2 : |β e| < ((k:ℝ) + 1) * (-α' e) := by
      rw [div_lt_iff₀ (by linarith)] at hbig; linarith
    have h4 : (α' e + 1 / ((k:ℝ) + 1) * β e) * ((k:ℝ) + 1) = α' e * ((k:ℝ) + 1) + β e := by
      field_simp
    have h5 := mul_nonneg hc0 hkpos.le
    rw [h4] at h5
    have h6 := le_abs_self (β e)
    nlinarith
  have hpT' : p ∈ PointedCone.hull ℝ (v '' (↑T' : Set _)) := by
    rw [mem_hull_iff]
    refine ⟨fun e => max (α' e) 0, fun e => le_max_right _ _, ?_⟩
    rw [← hp_eq]
    refine Finset.sum_congr rfl (fun e he => ?_)
    show max (α' e) 0 • v e = α' e • v e
    rw [max_eq_left (hαnn e he)]
  refine ⟨T', hT', hpT', t k₁, by rw [ht]; positivity, ?_⟩
  have := hxk k₁
  rw [hk₁] at this
  exact this

lemma tri_card {v : Sym2 (Fin N) → V} (hF : IsCompleteSimplicialFan v)
    {T : Finset (Sym2 (Fin N))} (hT : IsTriangulation N T) : T.card = Module.finrank ℝ V := by
  have hli := hF.1 T hT
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range (fun e : {e // e ∈ T} => v e.1)) := by
    intro u _
    have := tri_span hF hT u
    convert this using 2
    ext x; simp
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp)]
  simp

lemma flip_exists {v : Sym2 (Fin N) → V} (hF : IsCompleteSimplicialFan v)
    {T : Finset (Sym2 (Fin N))} (hT : IsTriangulation N T) {f : Sym2 (Fin N)} (hf : f ∈ T) :
    ∃ T'' f', IsTriangulation N T'' ∧ T \ T'' = {f} ∧ T'' \ T = {f'} := by
  classical
  obtain ⟨T'', hT'', hp, s, hs, hps⟩ := lim_cone hF (∑ e ∈ T.erase f, v e) (-(v f))
  have hli := hF.1 T hT
  obtain ⟨θ, hθ⟩ : ∃ θ : Sym2 (Fin N) → ℝ, ∀ e, θ e = if e = f then 0 else 1 :=
    ⟨_, fun _ => rfl⟩
  have hθsum : ∑ e ∈ T, θ e • v e = ∑ e ∈ T.erase f, v e := by
    rw [← Finset.add_sum_erase T _ hf, hθ, if_pos rfl, zero_smul, zero_add]
    refine Finset.sum_congr rfl (fun e he => ?_)
    rw [hθ, if_neg (Finset.ne_of_mem_erase he), one_smul]
  have hpT : (∑ e ∈ T.erase f, v e) ∈ PointedCone.hull ℝ (v '' (↑T : Set (Sym2 (Fin N)))) := by
    rw [mem_hull_iff]
    refine ⟨θ, fun e => by rw [hθ]; split_ifs <;> norm_num, hθsum⟩
  have hpI : (∑ e ∈ T.erase f, v e) ∈
      (PointedCone.hull ℝ (v '' (↑(T ∩ T'') : Set (Sym2 (Fin N)))) : Set V) := by
    rw [← hF.2.2 T T'' hT hT'']
    exact ⟨hpT, hp⟩
  rw [SetLike.mem_coe, mem_hull_iff] at hpI
  obtain ⟨γ, -, hγs⟩ := hpI
  obtain ⟨γ', hγ'⟩ : ∃ γ' : Sym2 (Fin N) → ℝ, ∀ e, γ' e = if e ∈ T'' then γ e else 0 :=
    ⟨_, fun _ => rfl⟩
  have hγT : ∑ e ∈ T, γ' e • v e = ∑ e ∈ T.erase f, v e := by
    rw [← hγs]; symm
    calc ∑ i ∈ T ∩ T'', γ i • v i = ∑ i ∈ T ∩ T'', γ' i • v i :=
          Finset.sum_congr rfl (fun i hi => by rw [hγ', if_pos (Finset.mem_inter.mp hi).2])
      _ = ∑ i ∈ T, γ' i • v i := by
          apply Finset.sum_subset Finset.inter_subset_left
          intro i hi hni
          have : i ∉ T'' := fun h => hni (Finset.mem_inter.mpr ⟨hi, h⟩)
          rw [hγ', if_neg this, zero_smul]
  have hsub : T.erase f ⊆ T'' := by
    intro e he
    have := li_coeff hli (hθsum.trans hγT.symm) e (Finset.mem_of_mem_erase he)
    rw [hθ, if_neg (Finset.ne_of_mem_erase he), hγ'] at this
    by_contra hn
    rw [if_neg hn] at this
    exact one_ne_zero this
  have hfT'' : f ∉ T'' := by
    intro hfT
    have hTT : T ⊆ T'' := by
      intro e he
      by_cases hef : e = f
      · rw [hef]; exact hfT
      · exact hsub (Finset.mem_erase.mpr ⟨hef, he⟩)
    have heq : T'' = T := Finset.Subset.antisymm (tri_sub hT hT'' hTT) hTT
    rw [heq, mem_hull_iff] at hps
    obtain ⟨lam, hlam, hlams⟩ := hps
    obtain ⟨η, hη⟩ : ∃ η : Sym2 (Fin N) → ℝ, ∀ e, η e = θ e - (if e = f then s else 0) :=
      ⟨_, fun _ => rfl⟩
    have hηs : ∑ e ∈ T, η e • v e = ∑ e ∈ T.erase f, v e + s • -v f := by
      simp only [hη, sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul]
      rw [hθsum, Finset.sum_ite_eq', if_pos hf, smul_neg, sub_eq_add_neg]
    have := li_coeff hli (hlams.trans hηs.symm) f hf
    rw [hη, hθ, if_pos rfl, if_pos rfl] at this
    have := hlam f
    linarith
  have hcard := (tri_card hF hT).trans (tri_card hF hT'').symm
  have hinter : T'' ∩ T = T.erase f := by
    ext e
    simp only [Finset.mem_inter, Finset.mem_erase]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨fun h => hfT'' (h ▸ h1), h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨hsub (Finset.mem_erase.mpr ⟨h1, h2⟩), h2⟩
  have h1 := Finset.card_sdiff_add_card_inter T'' T
  rw [hinter, Finset.card_erase_of_mem hf] at h1
  have hTpos : 0 < T.card := Finset.card_pos.mpr ⟨f, hf⟩
  have hc1 : (T'' \ T).card = 1 := by omega
  obtain ⟨f', hf'⟩ := Finset.card_eq_one.mp hc1
  refine ⟨T'', f', hT'', ?_, hf'⟩
  ext e
  simp only [Finset.mem_sdiff, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hef
    exact h2 (hsub (Finset.mem_erase.mpr ⟨hef, h1⟩))
  · rintro rfl; exact ⟨hf, hfT''⟩

lemma inter_cones {v : Sym2 (Fin N) → V} (hF : IsCompleteSimplicialFan v) {κ : Type*}
    (B : Finset κ) (τ : κ → Finset (Sym2 (Fin N))) (hτ : ∀ a ∈ B, IsTriangulation N (τ a))
    {a₀ : κ} (ha₀ : a₀ ∈ B) (c : V)
    (hc : ∀ a ∈ B, c ∈ PointedCone.hull ℝ (v '' (↑(τ a) : Set (Sym2 (Fin N))))) :
    c ∈ PointedCone.hull ℝ
      (v '' (↑((τ a₀).filter (fun e => ∀ a ∈ B, e ∈ τ a)) : Set (Sym2 (Fin N)))) := by
  classical
  have hli := hF.1 _ (hτ a₀ ha₀)
  have hc0 := hc a₀ ha₀
  rw [mem_hull_iff] at hc0
  obtain ⟨lam, hlam, hlams⟩ := hc0
  have hzero : ∀ e ∈ τ a₀, (¬ ∀ a ∈ B, e ∈ τ a) → lam e = 0 := by
    intro e he hne
    simp only [not_forall] at hne
    obtain ⟨a, ha, hea⟩ := hne
    have hI : c ∈ (PointedCone.hull ℝ (v '' (↑(τ a₀ ∩ τ a) : Set (Sym2 (Fin N)))) : Set V) := by
      rw [← hF.2.2 _ _ (hτ a₀ ha₀) (hτ a ha)]
      exact ⟨hc a₀ ha₀, hc a ha⟩
    rw [SetLike.mem_coe, mem_hull_iff] at hI
    obtain ⟨γ, -, hγs⟩ := hI
    obtain ⟨γ', hγ'⟩ : ∃ γ' : Sym2 (Fin N) → ℝ, ∀ e, γ' e = if e ∈ τ a then γ e else 0 :=
      ⟨_, fun _ => rfl⟩
    have hγT : ∑ e ∈ τ a₀, γ' e • v e = c := by
      rw [← hγs]; symm
      calc ∑ i ∈ τ a₀ ∩ τ a, γ i • v i = ∑ i ∈ τ a₀ ∩ τ a, γ' i • v i :=
            Finset.sum_congr rfl (fun i hi => by rw [hγ', if_pos (Finset.mem_inter.mp hi).2])
        _ = ∑ i ∈ τ a₀, γ' i • v i := by
            apply Finset.sum_subset Finset.inter_subset_left
            intro i hi hni
            have : i ∉ τ a := fun h => hni (Finset.mem_inter.mpr ⟨hi, h⟩)
            rw [hγ', if_neg this, zero_smul]
    have := li_coeff hli (hlams.trans hγT.symm) e he
    rw [this, hγ', if_neg hea]
  rw [mem_hull_iff]
  refine ⟨lam, hlam, ?_⟩
  rw [← hlams]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro e he hne
  rw [hzero e he (fun h => hne (Finset.mem_filter.mpr ⟨he, h⟩)), zero_smul]

end Fan

section Dot
variable {ι : Type*} [Fintype ι]

lemma sum_dot {α : Type*} (s : Finset α) (c : α → ℝ) (v : α → ι → ℝ) (y : ι → ℝ) :
    (∑ e ∈ s, c e • v e) ⬝ᵥ y = ∑ e ∈ s, c e * (v e ⬝ᵥ y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_dotProduct, smul_dotProduct, ih,
      smul_eq_mul]

lemma dot_sum {α : Type*} (s : Finset α) (μ : α → ℝ) (w : α → ι → ℝ) (c : ι → ℝ) :
    c ⬝ᵥ (∑ a ∈ s, μ a • w a) = ∑ a ∈ s, μ a * (c ⬝ᵥ w a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, dotProduct_add, dotProduct_smul, ih,
      smul_eq_mul]

lemma mem_normalCone {P : Set (ι → ℝ)} {x c : ι → ℝ} :
    c ∈ normalCone P x ↔ ∀ y ∈ P, c ⬝ᵥ y ≤ c ⬝ᵥ x := Iff.rfl

end Dot

section Dir1
variable {N : ℕ} {ι : Type*} [Fintype ι]

lemma dir1 {v : Sym2 (Fin N) → (ι → ℝ)} (hF : IsCompleteSimplicialFan v)
    (P : Set (ι → ℝ)) (hP : IsNormalFanOf (AssocRealizations.TypesMeet.rayFan v) P) :
    ∃ ω : Sym2 (Fin N) → ℝ, WeightCondition v ω := by
  classical
  obtain ⟨-, hFP⟩ := hP
  have hC : ∀ D : Finset (Sym2 (Fin N)), (∀ e ∈ D, IsDiagonal e) →
      (∀ e ∈ D, ∀ f ∈ D, ¬ Crosses e f) →
      ∃ x ∈ P, (PointedCone.hull ℝ (v '' (↑D : Set (Sym2 (Fin N)))) : Set (ι → ℝ)) =
        normalCone P x := by
    intro D hD1 hD2
    have : (PointedCone.hull ℝ (v '' (↑D : Set (Sym2 (Fin N)))) : Set (ι → ℝ)) ∈
        AssocRealizations.TypesMeet.rayFan v := ⟨D, hD1, hD2, rfl⟩
    rw [hFP] at this
    exact this
  have hCT : ∀ T, IsTriangulation N T → ∃ x ∈ P,
      (PointedCone.hull ℝ (v '' (↑T : Set (Sym2 (Fin N)))) : Set (ι → ℝ)) = normalCone P x :=
    fun T hT => hC T hT.2.1 hT.2.2.1
  obtain ⟨z, hzP, hz⟩ := hC ∅ (by simp) (by simp)
  have hz0 : ∀ c, c ∈ normalCone P z → c = 0 := by
    intro c hc
    rw [← hz] at hc
    simpa [PointedCone.hull] using hc
  have hmemN : ∀ T x, (PointedCone.hull ℝ (v '' (↑T : Set (Sym2 (Fin N)))) : Set (ι → ℝ)) =
      normalCone P x → ∀ e ∈ T, v e ∈ normalCone P x := by
    intro T x hTx e he
    rw [← hTx]
    exact PointedCone.subset_hull ⟨e, he, rfl⟩
  obtain ⟨h, hhdef⟩ : ∃ h : (ι → ℝ) → ℝ, ∀ w, h w = sSup ((fun y => w ⬝ᵥ y) '' P) :=
    ⟨_, fun _ => rfl⟩
  have hh : ∀ w x, x ∈ P → w ∈ normalCone P x → h w = w ⬝ᵥ x := by
    intro w x hx hw
    rw [hhdef]
    apply IsGreatest.csSup_eq
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact mem_normalCone.mp hw y hy
  obtain ⟨ω, hωdef⟩ : ∃ ω : Sym2 (Fin N) → ℝ, ∀ e, ω e =
      if (∃ T, IsTriangulation N T ∧ e ∈ T) then h (v e) - v e ⬝ᵥ z else 1 :=
    ⟨_, fun _ => rfl⟩
  refine ⟨ω, ?_, ?_⟩
  · intro e he
    rw [hωdef]
    split_ifs with hex
    · obtain ⟨T, hT, heT⟩ := hex
      obtain ⟨x, hxP, hxN⟩ := hCT T hT
      have hvN := hmemN T x hxN e heT
      rw [hh _ _ hxP hvN]
      have hne : v e ≠ 0 := (hF.1 T hT).ne_zero ⟨e, heT⟩
      have hnz : v e ∉ normalCone P z := fun hm => hne (hz0 _ hm)
      rw [mem_normalCone] at hnz
      push Not at hnz
      obtain ⟨y, hyP, hy⟩ := hnz
      have := mem_normalCone.mp hvN y hyP
      linarith
    · norm_num
  · intro T₁ T₂ v₁ v₂ h₁ h₂ h₁₂ h₂₁ c hc hc₁ hc₂
    have hv₁ : v₁ ∈ T₁ \ T₂ := by rw [h₁₂]; exact Finset.mem_singleton_self _
    have hv₂ : v₂ ∈ T₂ \ T₁ := by rw [h₂₁]; exact Finset.mem_singleton_self _
    rw [Finset.mem_sdiff] at hv₁ hv₂
    obtain ⟨x₁, hx₁P, hx₁⟩ := hCT T₁ h₁
    obtain ⟨x₂, hx₂P, hx₂⟩ := hCT T₂ h₂
    have hnot : v v₂ ∉ normalCone P x₁ := by
      rw [← hx₁]
      intro hm
      have hI : v v₂ ∈ (PointedCone.hull ℝ (v '' (↑(T₁ ∩ T₂) : Set (Sym2 (Fin N)))) :
          Set (ι → ℝ)) := by
        rw [← hF.2.2 T₁ T₂ h₁ h₂]
        exact ⟨hm, PointedCone.subset_hull ⟨v₂, hv₂.1, rfl⟩⟩
      rw [SetLike.mem_coe, mem_hull_iff] at hI
      obtain ⟨γ, -, hγs⟩ := hI
      obtain ⟨γ', hγ'⟩ : ∃ γ' : Sym2 (Fin N) → ℝ, ∀ e, γ' e = if e ∈ T₁ then γ e else 0 :=
        ⟨_, fun _ => rfl⟩
      obtain ⟨δ, hδ⟩ : ∃ δ : Sym2 (Fin N) → ℝ, ∀ e, δ e = if e = v₂ then 1 else 0 :=
        ⟨_, fun _ => rfl⟩
      have hδs : ∑ e ∈ T₂, δ e • v e = v v₂ := by
        simp only [hδ, ite_smul, one_smul, zero_smul]
        rw [Finset.sum_ite_eq', if_pos hv₂.1]
      have hγT : ∑ e ∈ T₂, γ' e • v e = v v₂ := by
        rw [← hγs]; symm
        calc ∑ i ∈ T₁ ∩ T₂, γ i • v i = ∑ i ∈ T₁ ∩ T₂, γ' i • v i :=
              Finset.sum_congr rfl (fun i hi => by rw [hγ', if_pos (Finset.mem_inter.mp hi).1])
          _ = ∑ i ∈ T₂, γ' i • v i := by
              apply Finset.sum_subset Finset.inter_subset_right
              intro i hi hni
              have : i ∉ T₁ := fun h => hni (Finset.mem_inter.mpr ⟨h, hi⟩)
              rw [hγ', if_neg this, zero_smul]
      have := li_coeff (hF.1 T₂ h₂) (hδs.trans hγT.symm) v₂ hv₂.1
      rw [hδ, if_pos rfl, hγ', if_neg hv₂.2] at this
      exact one_ne_zero this
    have hΔ : v v₂ ⬝ᵥ x₁ < v v₂ ⬝ᵥ x₂ := by
      rw [mem_normalCone] at hnot
      push Not at hnot
      obtain ⟨y, hyP, hy⟩ := hnot
      have := mem_normalCone.mp (hmemN T₂ x₂ hx₂ v₂ hv₂.1) y hyP
      linarith
    have hω : ∀ e ∈ T₁ ∪ T₂, ω e =
        v e ⬝ᵥ (x₁ - z) + (if e = v₂ then v v₂ ⬝ᵥ x₂ - v v₂ ⬝ᵥ x₁ else 0) := by
      intro e he
      by_cases he1 : e ∈ T₁
      · rw [hωdef, if_pos ⟨T₁, h₁, he1⟩, hh _ _ hx₁P (hmemN T₁ x₁ hx₁ e he1), dotProduct_sub,
          if_neg (fun (h : e = v₂) => hv₂.2 (h ▸ he1)), add_zero]
      · have he2 : e ∈ T₂ := (Finset.mem_union.mp he).resolve_left he1
        have : e = v₂ := by
          have : e ∈ T₂ \ T₁ := Finset.mem_sdiff.mpr ⟨he2, he1⟩
          rw [h₂₁] at this; exact Finset.mem_singleton.mp this
        subst this
        rw [hωdef, if_pos ⟨T₂, h₂, he2⟩, hh _ _ hx₂P (hmemN T₂ x₂ hx₂ _ he2), dotProduct_sub,
          if_pos rfl]
        ring
    have hsum : ∑ e ∈ T₁ ∪ T₂, c e * ω e = ∑ e ∈ T₁ ∪ T₂,
        (c e * (v e ⬝ᵥ (x₁ - z)) + (if e = v₂ then c e * (v v₂ ⬝ᵥ x₂ - v v₂ ⬝ᵥ x₁) else 0)) := by
      refine Finset.sum_congr rfl (fun e he => ?_)
      rw [hω e he, mul_add, mul_ite, mul_zero]
    rw [hsum, Finset.sum_add_distrib, ← sum_dot, hc, zero_dotProduct, zero_add,
      Finset.sum_ite_eq', if_pos (Finset.mem_union_right _ hv₂.1)]
    exact mul_pos hc₂ (by linarith)

end Dir1

section Dir2
variable {N : ℕ} {ι : Type*} [Fintype ι]

lemma exists_xT {v : Sym2 (Fin N) → (ι → ℝ)} (hF : IsCompleteSimplicialFan v)
    {T : Finset (Sym2 (Fin N))} (hT : IsTriangulation N T) (ω : Sym2 (Fin N) → ℝ) :
    ∃ x : ι → ℝ, ∀ e ∈ T, v e ⬝ᵥ x = ω e := by
  classical
  obtain ⟨A, hA⟩ : ∃ A : Matrix {e // e ∈ T} ι ℝ, ∀ e i, A e i = v e.1 i :=
    ⟨fun e i => v e.1 i, fun _ _ => rfl⟩
  have hAx : ∀ x : ι → ℝ, ∀ e : {e // e ∈ T}, A.mulVecLin x e = v e.1 ⬝ᵥ x := by
    intro x e
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hA]
  have hinj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h0 : ∀ e ∈ T, v e ⬝ᵥ x = 0 := by
      intro e he
      have := congrFun hx ⟨e, he⟩
      rw [hAx] at this
      simpa using this
    obtain ⟨a, ha⟩ :=
      (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).mp (tri_span hF hT x)
    have hxx : x ⬝ᵥ x = 0 := by
      calc x ⬝ᵥ x = (∑ e ∈ T, a e • v e) ⬝ᵥ x := by rw [ha]
        _ = ∑ e ∈ T, a e * (v e ⬝ᵥ x) := sum_dot _ _ _ _
        _ = 0 := Finset.sum_eq_zero (fun e he => by rw [h0 e he, mul_zero])
    exact dotProduct_self_eq_zero.mp hxx
  have H : Module.finrank ℝ (ι → ℝ) = Module.finrank ℝ ({e // e ∈ T} → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card ℝ (η := {e // e ∈ T}), Fintype.card_coe,
      tri_card hF hT]
  obtain ⟨x, hx⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank H).mp hinj (fun e => ω e.1)
  refine ⟨x, fun e he => ?_⟩
  have := congrFun hx ⟨e, he⟩
  rw [hAx] at this
  exact this

lemma step {v : Sym2 (Fin N) → (ι → ℝ)} (hF : IsCompleteSimplicialFan v) {ω : Sym2 (Fin N) → ℝ}
    (hW : WeightCondition v ω) (xT : Finset (Sym2 (Fin N)) → ι → ℝ)
    (hxT : ∀ T, IsTriangulation N T → ∀ e ∈ T, v e ⬝ᵥ xT T = ω e)
    {T : Finset (Sym2 (Fin N))} (hT : IsTriangulation N T) (c : ι → ℝ)
    (hc : c ∉ PointedCone.hull ℝ (v '' (↑T : Set (Sym2 (Fin N))))) :
    ∃ T'', IsTriangulation N T'' ∧ c ⬝ᵥ xT T < c ⬝ᵥ xT T'' := by
  classical
  obtain ⟨lam, hlam⟩ :=
    (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).mp (tri_span hF hT c)
  have hneg : ∃ f ∈ T, lam f < 0 := by
    by_contra hcon
    push Not at hcon
    apply hc
    rw [mem_hull_iff]
    refine ⟨fun e => max (lam e) 0, fun e => le_max_right _ _, ?_⟩
    rw [← hlam]
    refine Finset.sum_congr rfl (fun e he => ?_)
    show max (lam e) 0 • v e = lam e • v e
    rw [max_eq_left (hcon e he)]
  obtain ⟨f, hf, hlf⟩ := hneg
  obtain ⟨T'', f', hT'', h12, h21⟩ := flip_exists hF hT hf
  obtain ⟨κ, hκ0, hκf, hκf'⟩ := flip_dep hF hT hT'' h12 h21
  have hS := hW.2 T T'' f f' hT hT'' h12 h21 κ hκ0 hκf hκf'
  have hTsub : ∀ e ∈ T, e ≠ f → e ∈ T'' := by
    intro e he hef
    by_contra hn
    have : e ∈ T \ T'' := Finset.mem_sdiff.mpr ⟨he, hn⟩
    rw [h12] at this; exact hef (Finset.mem_singleton.mp this)
  have hUsub : ∀ e ∈ T ∪ T'', e ≠ f → e ∈ T'' := by
    intro e he hef
    rcases Finset.mem_union.mp he with h | h
    · exact hTsub e h hef
    · exact h
  have hA : κ f * (v f ⬝ᵥ xT T'' - ω f) = - ∑ e ∈ T ∪ T'', κ e * ω e := by
    have h0 : ∑ e ∈ T ∪ T'', κ e * (v e ⬝ᵥ xT T'') = 0 := by
      rw [← sum_dot, hκ0, zero_dotProduct]
    have h1 : ∑ e ∈ T ∪ T'', κ e * (v e ⬝ᵥ xT T'') =
        ∑ e ∈ T ∪ T'', (κ e * ω e + (if e = f then κ f * (v f ⬝ᵥ xT T'' - ω f) else 0)) := by
      refine Finset.sum_congr rfl (fun e he => ?_)
      by_cases hef : e = f
      · rw [if_pos hef, hef]; ring
      · rw [if_neg hef, add_zero, hxT T'' hT'' e (hUsub e he hef)]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_union_left _ hf)] at h1
    linarith
  have hB : c ⬝ᵥ xT T'' - c ⬝ᵥ xT T = lam f * (v f ⬝ᵥ xT T'' - ω f) := by
    rw [← hlam, sum_dot, sum_dot, ← Finset.sum_sub_distrib]
    have : ∀ e ∈ T, lam e * (v e ⬝ᵥ xT T'') - lam e * (v e ⬝ᵥ xT T) =
        if e = f then lam f * (v f ⬝ᵥ xT T'' - ω f) else 0 := by
      intro e he
      by_cases hef : e = f
      · rw [if_pos hef, hef, hxT T hT f hf]; ring
      · rw [if_neg hef, hxT T hT e he, hxT T'' hT'' e (hTsub e he hef)]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq', if_pos hf]
  have hneg2 : v f ⬝ᵥ xT T'' - ω f < 0 := by
    by_contra hn
    push Not at hn
    have := mul_nonneg hκf.le hn
    linarith
  refine ⟨T'', hT'', ?_⟩
  have := mul_pos_of_neg_of_neg hlf hneg2
  linarith

lemma gc {v : Sym2 (Fin N) → (ι → ℝ)} (hF : IsCompleteSimplicialFan v) {ω : Sym2 (Fin N) → ℝ}
    (hW : WeightCondition v ω) (xT : Finset (Sym2 (Fin N)) → ι → ℝ)
    (hxT : ∀ T, IsTriangulation N T → ∀ e ∈ T, v e ⬝ᵥ xT T = ω e)
    {T : Finset (Sym2 (Fin N))} (hT : IsTriangulation N T) (c : ι → ℝ)
    (hc : c ∈ PointedCone.hull ℝ (v '' (↑T : Set (Sym2 (Fin N))))) :
    ∀ T', IsTriangulation N T' → c ⬝ᵥ xT T' ≤ c ⬝ᵥ xT T := by
  classical
  obtain ⟨Tm, hTm, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (IsTriangulation N))
    (fun T => c ⬝ᵥ xT T) ⟨T, by simp [hT]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hTm hmax
  have hcm : c ∈ PointedCone.hull ℝ (v '' (↑Tm : Set (Sym2 (Fin N)))) := by
    by_contra hn
    obtain ⟨T'', hT'', hlt⟩ := step hF hW xT hxT hTm c hn
    have := hmax T'' hT''
    linarith
  have hI : c ∈ (PointedCone.hull ℝ (v '' (↑(T ∩ Tm) : Set (Sym2 (Fin N)))) :
      Set (ι → ℝ)) := by
    rw [← hF.2.2 T Tm hT hTm]; exact ⟨hc, hcm⟩
  rw [SetLike.mem_coe, mem_hull_iff] at hI
  obtain ⟨μ, -, hμ⟩ := hI
  have heq : c ⬝ᵥ xT T = c ⬝ᵥ xT Tm := by
    rw [← hμ, sum_dot, sum_dot]
    refine Finset.sum_congr rfl (fun e he => ?_)
    rw [Finset.mem_inter] at he
    rw [hxT T hT e he.1, hxT Tm hTm e he.2]
  intro T' hT'
  rw [heq]; exact hmax T' hT'

lemma ncone_avg {v : Sym2 (Fin N) → (ι → ℝ)} (hF : IsCompleteSimplicialFan v)
    {ω : Sym2 (Fin N) → ℝ}
    (hW : WeightCondition v ω) (xT : Finset (Sym2 (Fin N)) → ι → ℝ)
    (hxT : ∀ T, IsTriangulation N T → ∀ e ∈ T, v e ⬝ᵥ xT T = ω e)
    (P : Set (ι → ℝ)) (hPS : ∀ T, IsTriangulation N T → xT T ∈ P)
    (hPb : ∀ y ∈ P, ∀ c : ι → ℝ, ∃ T, IsTriangulation N T ∧ c ⬝ᵥ y ≤ c ⬝ᵥ xT T)
    {κ : Type*} (A : Finset κ) (τ : κ → Finset (Sym2 (Fin N)))
    (hτ : ∀ a ∈ A, IsTriangulation N (τ a))
    (μ : κ → ℝ) (hμ0 : ∀ a ∈ A, 0 ≤ μ a) (hμ1 : ∑ a ∈ A, μ a = 1) (y : ι → ℝ)
    (hy : y = ∑ a ∈ A, μ a • xT (τ a)) (c : ι → ℝ) :
    c ∈ normalCone P y ↔ ∀ a ∈ A, 0 < μ a →
      c ∈ PointedCone.hull ℝ (v '' (↑(τ a) : Set (Sym2 (Fin N)))) := by
  classical
  have hne : (Finset.univ.filter (IsTriangulation N)).Nonempty := by
    obtain ⟨T, hT, -⟩ := hF.2.1 0
    exact ⟨T, by simp [hT]⟩
  obtain ⟨Tm, hTm, hmax⟩ := Finset.exists_max_image _ (fun T => c ⬝ᵥ xT T) hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hTm hmax
  have hcy : c ⬝ᵥ y = ∑ a ∈ A, μ a * (c ⬝ᵥ xT (τ a)) := by rw [hy, dot_sum]
  constructor
  · intro hN a ha hμa
    by_contra hn
    obtain ⟨T'', hT'', hlt⟩ := step hF hW xT hxT (hτ a ha) c hn
    have h1 := mem_normalCone.mp hN (xT Tm) (hPS Tm hTm)
    have h2 : ∑ b ∈ A, μ b * (c ⬝ᵥ xT (τ b)) < ∑ b ∈ A, μ b * (c ⬝ᵥ xT Tm) := by
      apply Finset.sum_lt_sum
      · intro b hb
        exact mul_le_mul_of_nonneg_left (hmax _ (hτ b hb)) (hμ0 b hb)
      · exact ⟨a, ha, mul_lt_mul_of_pos_left (lt_of_lt_of_le hlt (hmax T'' hT'')) hμa⟩
    rw [← Finset.sum_mul, hμ1, one_mul] at h2
    linarith
  · intro hall
    have hval : ∀ a ∈ A, μ a * (c ⬝ᵥ xT (τ a)) = μ a * (c ⬝ᵥ xT Tm) := by
      intro a ha
      rcases (hμ0 a ha).lt_or_eq with hpos | hzero
      · have h1 := gc hF hW xT hxT (hτ a ha) c (hall a ha hpos) Tm hTm
        have h2 := hmax _ (hτ a ha)
        rw [le_antisymm h2 h1]
      · rw [← hzero, zero_mul, zero_mul]
    have hcy' : c ⬝ᵥ y = c ⬝ᵥ xT Tm := by
      rw [hcy, Finset.sum_congr rfl hval, ← Finset.sum_mul, hμ1, one_mul]
    rw [mem_normalCone]
    intro z hz
    obtain ⟨T, hT, hle⟩ := hPb z hz c
    have := hmax T hT
    linarith

lemma dir2 {v : Sym2 (Fin N) → (ι → ℝ)} (hF : IsCompleteSimplicialFan v) (ω : Sym2 (Fin N) → ℝ)
    (hW : WeightCondition v ω) :
    ∃ P : Set (ι → ℝ), IsNormalFanOf (AssocRealizations.TypesMeet.rayFan v) P := by
  classical
  have hex : ∀ T : Finset (Sym2 (Fin N)), ∃ x : ι → ℝ,
      IsTriangulation N T → ∀ e ∈ T, v e ⬝ᵥ x = ω e := by
    intro T
    by_cases h : IsTriangulation N T
    · obtain ⟨x, hx⟩ := exists_xT hF h ω
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose xT hxT using hex
  obtain ⟨𝒯, h𝒯⟩ : ∃ 𝒯 : Finset (Finset (Sym2 (Fin N))),
      𝒯 = Finset.univ.filter (IsTriangulation N) := ⟨_, rfl⟩
  have hmem𝒯 : ∀ T, T ∈ 𝒯 ↔ IsTriangulation N T := by intro T; rw [h𝒯]; simp
  obtain ⟨S, hS⟩ : ∃ S : Finset (ι → ℝ), S = 𝒯.image xT := ⟨_, rfl⟩
  have h3 : 3 ≤ N := by obtain ⟨T, hT, -⟩ := hF.2.1 0; exact hT.1
  obtain ⟨P, hP⟩ : ∃ P : Set (ι → ℝ), P = convexHull ℝ (↑S : Set (ι → ℝ)) := ⟨_, rfl⟩
  have hPS : ∀ T, IsTriangulation N T → xT T ∈ P := by
    intro T hT
    rw [hP]
    apply subset_convexHull
    rw [hS, Finset.coe_image]
    exact ⟨T, (hmem𝒯 T).mpr hT, rfl⟩
  have hrep : ∀ y ∈ P, ∃ w : (ι → ℝ) → ℝ, (∀ s ∈ S, 0 ≤ w s) ∧ ∑ s ∈ S, w s = 1 ∧
      ∑ s ∈ S, w s • s = y := by
    intro y hy
    rw [hP] at hy
    exact Finset.mem_convexHull'.mp hy
  have hSτ : ∀ s ∈ S, ∃ T, IsTriangulation N T ∧ xT T = s := by
    intro s hs
    rw [hS, Finset.mem_image] at hs
    obtain ⟨T, hT, rfl⟩ := hs
    exact ⟨T, (hmem𝒯 T).mp hT, rfl⟩
  have hPb : ∀ y ∈ P, ∀ c : ι → ℝ, ∃ T, IsTriangulation N T ∧ c ⬝ᵥ y ≤ c ⬝ᵥ xT T := by
    intro y hy c
    obtain ⟨w, hw0, hw1, hws⟩ := hrep y hy
    have hne : 𝒯.Nonempty := by
      obtain ⟨T, hT, -⟩ := hF.2.1 0; exact ⟨T, (hmem𝒯 T).mpr hT⟩
    obtain ⟨Tm, hTm, hmax⟩ := Finset.exists_max_image 𝒯 (fun T => c ⬝ᵥ xT T) hne
    refine ⟨Tm, (hmem𝒯 Tm).mp hTm, ?_⟩
    rw [← hws, dot_sum]
    calc ∑ s ∈ S, w s * (c ⬝ᵥ s) ≤ ∑ s ∈ S, w s * (c ⬝ᵥ xT Tm) := by
          apply Finset.sum_le_sum
          intro s hs
          apply mul_le_mul_of_nonneg_left _ (hw0 s hs)
          obtain ⟨T, hT, rfl⟩ := hSτ s hs
          exact hmax T ((hmem𝒯 T).mpr hT)
      _ = c ⬝ᵥ xT Tm := by rw [← Finset.sum_mul, hw1, one_mul]
  refine ⟨P, ⟨S, hP⟩, ?_⟩
  ext C
  simp only [AssocRealizations.TypesMeet.rayFan, Set.mem_setOf_eq]
  constructor
  · rintro ⟨D, hDd, hDn, rfl⟩
    obtain ⟨𝒯D, h𝒯D⟩ : ∃ 𝒯D : Finset (Finset (Sym2 (Fin N))),
        𝒯D = 𝒯.filter (fun T => D ⊆ T) := ⟨_, rfl⟩
    have hmem𝒯D : ∀ T, T ∈ 𝒯D ↔ IsTriangulation N T ∧ D ⊆ T := by
      intro T; rw [h𝒯D, Finset.mem_filter, hmem𝒯]
    obtain ⟨T₀, hT₀, hDT₀⟩ := extend_tri h3 D hDd hDn
    have hT₀D : T₀ ∈ 𝒯D := (hmem𝒯D T₀).mpr ⟨hT₀, hDT₀⟩
    have hcardpos : (0:ℝ) < 𝒯D.card := by exact_mod_cast Finset.card_pos.mpr ⟨T₀, hT₀D⟩
    obtain ⟨μ, hμ⟩ : ∃ μ : Finset (Sym2 (Fin N)) → ℝ, ∀ T, μ T = 1 / (𝒯D.card : ℝ) :=
      ⟨_, fun _ => rfl⟩
    have hμ0 : ∀ T ∈ 𝒯D, 0 ≤ μ T := fun T _ => by rw [hμ]; positivity
    have hμpos : ∀ T ∈ 𝒯D, 0 < μ T := fun T _ => by rw [hμ]; positivity
    have hμ1 : ∑ T ∈ 𝒯D, μ T = 1 := by
      simp only [hμ, Finset.sum_const, nsmul_eq_mul]
      exact mul_one_div_cancel hcardpos.ne'
    obtain ⟨y, hy⟩ : ∃ y : ι → ℝ, y = ∑ T ∈ 𝒯D, μ T • xT (id T) := ⟨_, rfl⟩
    have hyP : y ∈ P := by
      rw [hy, hP]
      exact (convex_convexHull ℝ _).sum_mem hμ0 hμ1
        (fun T hT => by rw [← hP]; exact hPS T ((hmem𝒯D T).mp hT).1)
    refine ⟨y, hyP, ?_⟩
    ext c
    rw [ncone_avg hF hW xT hxT P hPS hPb 𝒯D id (fun T hT => ((hmem𝒯D T).mp hT).1) μ hμ0 hμ1
      y hy c]
    constructor
    · intro hc T hT _
      exact Submodule.span_mono (Set.image_mono (f := v) (Finset.coe_subset.mpr
        ((hmem𝒯D T).mp hT).2)) hc
    · intro hall
      have hc := inter_cones hF 𝒯D id (fun T hT => ((hmem𝒯D T).mp hT).1) hT₀D c
        (fun T hT => hall T hT (hμpos T hT))
      rw [SetLike.mem_coe]
      convert hc using 4
      ext e
      simp only [Finset.mem_coe, Finset.mem_filter, id]
      symm
      constructor
      · rintro ⟨heT₀, hall'⟩
        by_contra heD
        have hed : IsDiagonal e := hT₀.2.1 e heT₀
        have hnc : ∀ d ∈ D, ¬ Crosses e d := fun d hd => hT₀.2.2.1 e heT₀ d (hDT₀ hd)
        have hnc' : ∀ d ∈ D, ¬ Crosses d e := fun d hd h => hnc d hd (crosses_symm h)
        obtain ⟨T, hT, hDeT⟩ := extend_tri h3 (insert e D)
          (by
            intro x hx
            rcases Finset.mem_insert.mp hx with hxe | hxD
            · rw [hxe]; exact hed
            · exact hDd x hxD)
          (by
            intro x hx y hy
            rcases Finset.mem_insert.mp hx with hxe | hxD <;>
              rcases Finset.mem_insert.mp hy with hye | hyD
            · rw [hxe, hye]; exact not_crosses_self e
            · rw [hxe]; exact hnc y hyD
            · rw [hye]; exact hnc' x hxD
            · exact hDn x hxD y hyD)
        obtain ⟨T'', f', hT'', h12, -⟩ := flip_exists hF hT (hDeT (Finset.mem_insert_self e D))
        have heT'' : e ∉ T'' := by
          have : e ∈ T \ T'' := by rw [h12]; exact Finset.mem_singleton_self _
          exact (Finset.mem_sdiff.mp this).2
        have hDT'' : D ⊆ T'' := by
          intro d hd
          by_contra hn
          have : d ∈ T \ T'' := Finset.mem_sdiff.mpr ⟨hDeT (Finset.mem_insert_of_mem hd), hn⟩
          rw [h12, Finset.mem_singleton] at this
          exact heD (this ▸ hd)
        exact heT'' (hall' T'' ((hmem𝒯D T'').mpr ⟨hT'', hDT''⟩))
      · intro heD
        exact ⟨hDT₀ heD, fun T hT => ((hmem𝒯D T).mp hT).2 heD⟩
  · rintro ⟨y, hyP, rfl⟩
    obtain ⟨w, hw0, hw1, hws⟩ := hrep y hyP
    choose! τ hτ hτx using hSτ
    have hy : y = ∑ s ∈ S, w s • xT (τ s) := by
      rw [← hws]; exact Finset.sum_congr rfl (fun s hs => by rw [hτx s hs])
    have hex0 : ∃ s₀ ∈ S, 0 < w s₀ := by
      by_contra hcon
      push Not at hcon
      have := Finset.sum_nonpos hcon
      linarith
    obtain ⟨s₀, hs₀, hws₀⟩ := hex0
    obtain ⟨B, hB⟩ : ∃ B : Finset (ι → ℝ), B = S.filter (fun s => 0 < w s) := ⟨_, rfl⟩
    have hmemB : ∀ s, s ∈ B ↔ s ∈ S ∧ 0 < w s := by
      intro s; rw [hB, Finset.mem_filter]
    have hs₀B : s₀ ∈ B := (hmemB s₀).mpr ⟨hs₀, hws₀⟩
    refine ⟨(τ s₀).filter (fun e => ∀ a ∈ B, e ∈ τ a), ?_, ?_, ?_⟩
    · intro e he
      exact (hτ s₀ hs₀).2.1 e (Finset.mem_filter.mp he).1
    · intro e he f hf
      exact (hτ s₀ hs₀).2.2.1 e (Finset.mem_filter.mp he).1 f (Finset.mem_filter.mp hf).1
    · ext c
      rw [ncone_avg hF hW xT hxT P hPS hPb S τ hτ w hw0 hw1 y hy c]
      constructor
      · intro hall
        exact inter_cones hF B τ (fun a ha => hτ a ((hmemB a).mp ha).1) hs₀B c
          (fun a ha => hall a ((hmemB a).mp ha).1 ((hmemB a).mp ha).2)
      · intro hc a ha hwa
        have hsub : (τ s₀).filter (fun e => ∀ a ∈ B, e ∈ τ a) ⊆ τ a := by
          intro e he
          exact (Finset.mem_filter.mp he).2 a ((hmemB a).mpr ⟨ha, hwa⟩)
        exact Submodule.span_mono (Set.image_mono (f := v) (Finset.coe_subset.mpr hsub)) hc

end Dir2

end Gc8

theorem solution {N : ℕ} {ι : Type*} [Fintype ι] (v : Sym2 (Fin N) → (ι → ℝ))
    (hF : IsCompleteSimplicialFan v) :
    (∃ P : Set (ι → ℝ), IsNormalFanOf (AssocRealizations.TypesMeet.rayFan v) P) ↔
      ∃ ω : Sym2 (Fin N) → ℝ, WeightCondition v ω :=
  ⟨fun ⟨P, hP⟩ => Gc8.dir1 hF P hP, fun ⟨ω, hW⟩ => Gc8.dir2 hF ω hW⟩
