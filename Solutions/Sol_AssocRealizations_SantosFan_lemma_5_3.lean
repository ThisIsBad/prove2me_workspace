import Mathlib
import Definitions.Def_AssocRealizations_SantosFan_Setting
import Theorems.Thm_AssocRealizations_SantosFan_theorem_5_2

open ChvatalArtGallery.FanPartition AssocRealizations.SantosFan

namespace Gc8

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

end Fan

end Gc8

theorem solution (n : ℕ) (T₀ T₁ T₂ : Finset (Sym2 (Fin (n + 3)))) (v₁ v₂ : Sym2 (Fin (n + 3)))
    (h₀ : IsTriangulation (n + 3) T₀) (h₁ : IsTriangulation (n + 3) T₁)
    (h₂ : IsTriangulation (n + 3) T₂) (h₁₂ : T₁ \ T₂ = {v₁}) (h₂₁ : T₂ \ T₁ = {v₂}) :
    ∃ c : Sym2 (Fin (n + 3)) → ℝ,
      ∑ e ∈ T₁ ∪ T₂, c e • AssocRealizations.TypesMeet.santosVec T₀ e = 0 ∧ 0 < c v₁ ∧ 0 < c v₂ :=
  Gc8.flip_dep (AssocRealizations.SantosFan.theorem_5_2 n T₀ h₀).1 h₁ h₂ h₁₂ h₂₁
