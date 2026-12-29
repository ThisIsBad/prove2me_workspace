import Mathlib
import Definitions.Def_AssocRealizations_SantosFan_Setting

open ChvatalArtGallery.FanPartition AssocRealizations.SantosFan AssocRealizations.TypesMeet

namespace Gc8S

lemma mem_hull_iff {α V : Type*} [AddCommGroup V] [Module ℝ V] (v : α → V) (s : Finset α)
    (x : V) :
    x ∈ PointedCone.hull ℝ (v '' (↑s : Set α)) ↔
      ∃ c : α → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i ∈ s, c i • v i = x := by
  unfold PointedCone.hull
  rw [Submodule.mem_span_image_finset_iff_exists_fun']
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨fun i => (c i : ℝ), fun i => (c i).2, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨fun i => ⟨c i, hc i⟩, rfl⟩

variable {N : ℕ}

lemma sv_seed {T₀ : Finset (Sym2 (Fin N))} {e : Sym2 (Fin N)} (he : e ∈ T₀)
    (d : {d // d ∈ T₀}) : santosVec T₀ e d = if e = d.1 then -1 else 0 := by
  simp [santosVec, he]

lemma sum_seed (T₀ : Finset (Sym2 (Fin N))) (c : Sym2 (Fin N) → ℝ) (d : {d // d ∈ T₀}) :
    (∑ e ∈ T₀, c e • santosVec T₀ e) d = - c d.1 := by
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single d.1]
  · rw [sv_seed d.2, if_pos rfl]; ring
  · intro b hb hne; rw [sv_seed hb, if_neg hne, mul_zero]
  · intro h; exact absurd d.2 h

end Gc8S

theorem solution (n : ℕ) (T₀ : Finset (Sym2 (Fin (n + 3))))
    (h₀ : IsTriangulation (n + 3) T₀) :
    LinearIndependent ℝ (fun e : {e // e ∈ T₀} => AssocRealizations.TypesMeet.santosVec T₀ e.1) ∧
    maxCone T₀ T₀ = {x | ∀ d, x d ≤ 0} ∧
    ∀ C ∈ AssocRealizations.TypesMeet.santosFan T₀, (∃ x ∈ C, ∀ d, x d < 0) → C = maxCone T₀ T₀ := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrFun hg i
    rw [Finset.sum_apply] at h
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    rw [Finset.sum_eq_single i] at h
    · rw [Gc8S.sv_seed i.2, if_pos rfl] at h; linarith
    · intro j _ hji
      rw [Gc8S.sv_seed j.2, if_neg (fun h => hji (Subtype.ext h)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  · ext x
    simp only [maxCone, Set.mem_setOf_eq, SetLike.mem_coe]
    rw [Gc8S.mem_hull_iff]
    constructor
    · rintro ⟨c, hc, rfl⟩ d
      rw [Gc8S.sum_seed]; linarith [hc d.1]
    · intro hx
      refine ⟨fun e => if h : e ∈ T₀ then -x ⟨e, h⟩ else 0, fun e => ?_, ?_⟩
      · show 0 ≤ (if h : e ∈ T₀ then -x ⟨e, h⟩ else 0)
        split_ifs with h
        · linarith [hx ⟨e, h⟩]
        · exact le_refl 0
      · funext d
        rw [Gc8S.sum_seed]
        show -(if h : d.1 ∈ T₀ then -x ⟨d.1, h⟩ else 0) = x d
        rw [dif_pos d.2]; simp
  · intro C hC hx'
    simp only [santosFan, rayFan, Set.mem_setOf_eq] at hC
    obtain ⟨D, hDdiag, hDnc, rfl⟩ := hC
    obtain ⟨x, hx, hneg⟩ := hx'
    rw [SetLike.mem_coe, Gc8S.mem_hull_iff] at hx
    obtain ⟨c, hc, hxs⟩ := hx
    have hT₀D : T₀ ⊆ D := by
      intro e he
      by_contra heD
      have h1 := hneg ⟨e, he⟩
      rw [← hxs, Finset.sum_apply] at h1
      have : 0 ≤ ∑ f ∈ D, (c f • santosVec T₀ f) ⟨e, he⟩ := by
        apply Finset.sum_nonneg
        intro f hf
        simp only [Pi.smul_apply, smul_eq_mul]
        apply mul_nonneg (hc f)
        have hfe : f ≠ e := fun h => heD (h ▸ hf)
        simp only [santosVec]
        split_ifs <;> first | exact le_refl 0 | norm_num | (exfalso; exact hfe ‹_›)
      linarith
    have hDT₀ : D ⊆ T₀ := by
      intro e he
      exact h₀.2.2.2 e (hDdiag e he) (fun f hf => hDnc e he f (hT₀D hf))
    have hDT : D = T₀ := Finset.Subset.antisymm hDT₀ hT₀D
    rw [hDT]
    rfl
