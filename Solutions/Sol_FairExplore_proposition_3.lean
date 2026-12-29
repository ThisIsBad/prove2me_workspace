import Mathlib
import Definitions.Def_FairExplore_Program

open FairExplore

universe u₁ u₂

namespace P3CE

abbrev G := ULift.{u₁} (Fin 3)
abbrev Ar := ULift.{u₂} (Fin 6)

/-- groups 0,1,2; arms a=0, b=1, c=2 (shared), o1=3, o2=4, o3=5 (private optimal arms). -/
def AA : G.{u₁} → Finset Ar.{u₂} := fun g =>
  ![({⟨0⟩, ⟨2⟩, ⟨3⟩} : Finset Ar.{u₂}), {⟨0⟩, ⟨1⟩, ⟨4⟩}, {⟨1⟩, ⟨2⟩, ⟨5⟩}] g.down


theorem sumG (f : G.{u₁} → ℝ) : ∑ g, f g = f ⟨0⟩ + f ⟨1⟩ + f ⟨2⟩ := by
  rw [← (Equiv.ulift.{u₁}).symm.sum_comp]
  simp [Fin.sum_univ_three, Equiv.ulift]

theorem sumGE (f : G.{u₁} → EReal) : ∑ g, f g = f ⟨0⟩ + f ⟨1⟩ + f ⟨2⟩ := by
  rw [← (Equiv.ulift.{u₁}).symm.sum_comp]
  simp [Fin.sum_univ_three, Equiv.ulift]

theorem sumA (f : Ar.{u₂} → ℝ) :
    ∑ x, f x = f ⟨0⟩ + f ⟨1⟩ + f ⟨2⟩ + f ⟨3⟩ + f ⟨4⟩ + f ⟨5⟩ := by
  rw [← (Equiv.ulift.{u₂}).symm.sum_comp]
  simp [Fin.sum_univ_succ, Equiv.ulift]
  ring

structure Ordd (θ : Ar.{u₂} → ℝ) : Prop where
  h1 : θ ⟨0⟩ < θ ⟨3⟩
  h2 : θ ⟨2⟩ < θ ⟨3⟩
  h3 : θ ⟨0⟩ < θ ⟨4⟩
  h4 : θ ⟨1⟩ < θ ⟨4⟩
  h5 : θ ⟨1⟩ < θ ⟨5⟩
  h6 : θ ⟨2⟩ < θ ⟨5⟩

theorem gof0 : groupsOf AA.{u₁, u₂} (⟨0⟩ : Ar.{u₂}) = {⟨0⟩, ⟨1⟩} := by
  ext g
  simp only [groupsOf, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases g with ⟨g⟩; fin_cases g <;> simp [AA]
theorem gof1 : groupsOf AA.{u₁, u₂} (⟨1⟩ : Ar.{u₂}) = {⟨1⟩, ⟨2⟩} := by
  ext g
  simp only [groupsOf, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases g with ⟨g⟩; fin_cases g <;> simp [AA]
theorem gof2 : groupsOf AA.{u₁, u₂} (⟨2⟩ : Ar.{u₂}) = {⟨0⟩, ⟨2⟩} := by
  ext g
  simp only [groupsOf, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases g with ⟨g⟩; fin_cases g <;> simp [AA]
theorem gof3 : groupsOf AA.{u₁, u₂} (⟨3⟩ : Ar.{u₂}) = {⟨0⟩} := by
  ext g
  simp only [groupsOf, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases g with ⟨g⟩; fin_cases g <;> simp [AA]
theorem gof4 : groupsOf AA.{u₁, u₂} (⟨4⟩ : Ar.{u₂}) = {⟨1⟩} := by
  ext g
  simp only [groupsOf, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases g with ⟨g⟩; fin_cases g <;> simp [AA]
theorem gof5 : groupsOf AA.{u₁, u₂} (⟨5⟩ : Ar.{u₂}) = {⟨2⟩} := by
  ext g
  simp only [groupsOf, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases g with ⟨g⟩; fin_cases g <;> simp [AA]

section gen
variable {θ : Ar.{u₂} → ℝ}

theorem opt0 (h : Ordd θ) : opt AA.{u₁, u₂} θ ⟨0⟩ = θ ⟨3⟩ := by
  unfold opt
  rw [dif_pos (by simp [AA])]
  simp [AA, Finset.sup'_insert]
  rw [max_eq_right h.h2.le, max_eq_right h.h1.le]

theorem opt1 (h : Ordd θ) : opt AA.{u₁, u₂} θ ⟨1⟩ = θ ⟨4⟩ := by
  unfold opt
  rw [dif_pos (by simp [AA])]
  simp [AA, Finset.sup'_insert]
  rw [max_eq_right h.h4.le, max_eq_right h.h3.le]

theorem opt2 (h : Ordd θ) : opt AA.{u₁, u₂} θ ⟨2⟩ = θ ⟨5⟩ := by
  unfold opt
  rw [dif_pos (by simp [AA])]
  simp [AA, Finset.sup'_insert]
  rw [max_eq_right h.h6.le, max_eq_right h.h5.le]

theorem ss0 (h : Ordd θ) (f : Ar.{u₂} → ℝ) :
    ∑ x ∈ subG AA.{u₁, u₂} θ ⟨0⟩, f x = f ⟨0⟩ + f ⟨2⟩ := by
  unfold subG
  rw [Finset.sum_filter, opt0 h]
  simp [AA, h.h1, h.h2]

theorem ss1 (h : Ordd θ) (f : Ar.{u₂} → ℝ) :
    ∑ x ∈ subG AA.{u₁, u₂} θ ⟨1⟩, f x = f ⟨0⟩ + f ⟨1⟩ := by
  unfold subG
  rw [Finset.sum_filter, opt1 h]
  simp [AA, h.h3, h.h4]

theorem ss2 (h : Ordd θ) (f : Ar.{u₂} → ℝ) :
    ∑ x ∈ subG AA.{u₁, u₂} θ ⟨2⟩, f x = f ⟨1⟩ + f ⟨2⟩ := by
  unfold subG
  rw [Finset.sum_filter, opt2 h]
  simp [AA, h.h5, h.h6]

theorem Jmax0 : Jmax AA.{u₁, u₂} θ ⟨0⟩ = max (Jg AA.{u₁, u₂} θ ⟨0⟩ ⟨0⟩) (Jg AA.{u₁, u₂} θ ⟨1⟩ ⟨0⟩) := by
  unfold Jmax
  have hne : (groupsOf AA.{u₁, u₂} (⟨0⟩ : Ar.{u₂})).Nonempty := by rw [gof0]; simp
  rw [dif_pos hne]
  apply le_antisymm
  · apply Finset.sup'_le
    intro g hg
    rw [gof0] at hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  · have m1 : (⟨0⟩ : G.{u₁}) ∈ groupsOf AA.{u₁, u₂} (⟨0⟩ : Ar.{u₂}) := by rw [gof0]; simp
    have m2 : (⟨1⟩ : G.{u₁}) ∈ groupsOf AA.{u₁, u₂} (⟨0⟩ : Ar.{u₂}) := by rw [gof0]; simp
    apply max_le
    · exact Finset.le_sup' (fun g => Jg AA.{u₁, u₂} θ g ⟨0⟩) m1
    · exact Finset.le_sup' (fun g => Jg AA.{u₁, u₂} θ g ⟨0⟩) m2

theorem Jmax1 : Jmax AA.{u₁, u₂} θ ⟨1⟩ = max (Jg AA.{u₁, u₂} θ ⟨1⟩ ⟨1⟩) (Jg AA.{u₁, u₂} θ ⟨2⟩ ⟨1⟩) := by
  unfold Jmax
  have hne : (groupsOf AA.{u₁, u₂} (⟨1⟩ : Ar.{u₂})).Nonempty := by rw [gof1]; simp
  rw [dif_pos hne]
  apply le_antisymm
  · apply Finset.sup'_le
    intro g hg
    rw [gof1] at hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  · have m1 : (⟨1⟩ : G.{u₁}) ∈ groupsOf AA.{u₁, u₂} (⟨1⟩ : Ar.{u₂}) := by rw [gof1]; simp
    have m2 : (⟨2⟩ : G.{u₁}) ∈ groupsOf AA.{u₁, u₂} (⟨1⟩ : Ar.{u₂}) := by rw [gof1]; simp
    apply max_le
    · exact Finset.le_sup' (fun g => Jg AA.{u₁, u₂} θ g ⟨1⟩) m1
    · exact Finset.le_sup' (fun g => Jg AA.{u₁, u₂} θ g ⟨1⟩) m2

theorem Jmax2 : Jmax AA.{u₁, u₂} θ ⟨2⟩ = max (Jg AA.{u₁, u₂} θ ⟨0⟩ ⟨2⟩) (Jg AA.{u₁, u₂} θ ⟨2⟩ ⟨2⟩) := by
  unfold Jmax
  have hne : (groupsOf AA.{u₁, u₂} (⟨2⟩ : Ar.{u₂})).Nonempty := by rw [gof2]; simp
  rw [dif_pos hne]
  apply le_antisymm
  · apply Finset.sup'_le
    intro g hg
    rw [gof2] at hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  · have m1 : (⟨0⟩ : G.{u₁}) ∈ groupsOf AA.{u₁, u₂} (⟨2⟩ : Ar.{u₂}) := by rw [gof2]; simp
    have m2 : (⟨2⟩ : G.{u₁}) ∈ groupsOf AA.{u₁, u₂} (⟨2⟩ : Ar.{u₂}) := by rw [gof2]; simp
    apply max_le
    · exact Finset.le_sup' (fun g => Jg AA.{u₁, u₂} θ g ⟨2⟩) m1
    · exact Finset.le_sup' (fun g => Jg AA.{u₁, u₂} θ g ⟨2⟩) m2

theorem sa0 (h : Ordd θ) : (⟨0⟩ : Ar.{u₂}) ∈ subAll AA.{u₁, u₂} θ := by
  simp only [subAll, Finset.mem_filter, Finset.mem_univ, true_and]
  intro g hg
  rw [gof0] at hg
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl
  · unfold subG; rw [Finset.mem_filter, opt0 h]; exact ⟨by simp [AA], h.h1⟩
  · unfold subG; rw [Finset.mem_filter, opt1 h]; exact ⟨by simp [AA], h.h3⟩

theorem sa1 (h : Ordd θ) : (⟨1⟩ : Ar.{u₂}) ∈ subAll AA.{u₁, u₂} θ := by
  simp only [subAll, Finset.mem_filter, Finset.mem_univ, true_and]
  intro g hg
  rw [gof1] at hg
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl
  · unfold subG; rw [Finset.mem_filter, opt1 h]; exact ⟨by simp [AA], h.h4⟩
  · unfold subG; rw [Finset.mem_filter, opt2 h]; exact ⟨by simp [AA], h.h5⟩

theorem sa2 (h : Ordd θ) : (⟨2⟩ : Ar.{u₂}) ∈ subAll AA.{u₁, u₂} θ := by
  simp only [subAll, Finset.mem_filter, Finset.mem_univ, true_and]
  intro g hg
  rw [gof2] at hg
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl
  · unfold subG; rw [Finset.mem_filter, opt0 h]; exact ⟨by simp [AA], h.h2⟩
  · unfold subG; rw [Finset.mem_filter, opt2 h]; exact ⟨by simp [AA], h.h6⟩

theorem ns3 (h : Ordd θ) : (⟨3⟩ : Ar.{u₂}) ∉ subAll AA.{u₁, u₂} θ := by
  intro hm
  simp only [subAll, Finset.mem_filter, Finset.mem_univ, true_and] at hm
  have := hm ⟨0⟩ (by rw [gof3]; simp)
  unfold subG at this; rw [Finset.mem_filter, opt0 h] at this
  exact lt_irrefl _ this.2

theorem ns4 (h : Ordd θ) : (⟨4⟩ : Ar.{u₂}) ∉ subAll AA.{u₁, u₂} θ := by
  intro hm
  simp only [subAll, Finset.mem_filter, Finset.mem_univ, true_and] at hm
  have := hm ⟨1⟩ (by rw [gof4]; simp)
  unfold subG at this; rw [Finset.mem_filter, opt1 h] at this
  exact lt_irrefl _ this.2

theorem ns5 (h : Ordd θ) : (⟨5⟩ : Ar.{u₂}) ∉ subAll AA.{u₁, u₂} θ := by
  intro hm
  simp only [subAll, Finset.mem_filter, Finset.mem_univ, true_and] at hm
  have := hm ⟨2⟩ (by rw [gof5]; simp)
  unfold subG at this; rw [Finset.mem_filter, opt2 h] at this
  exact lt_irrefl _ this.2

theorem feas_facts (h : Ordd θ) {q : G.{u₁} → Ar.{u₂} → ℝ} (hq : Feasible AA.{u₁, u₂} θ q) :
    q ⟨0⟩ ⟨0⟩ + q ⟨1⟩ ⟨0⟩ = 1 ∧ q ⟨1⟩ ⟨1⟩ + q ⟨2⟩ ⟨1⟩ = 1 ∧ q ⟨0⟩ ⟨2⟩ + q ⟨2⟩ ⟨2⟩ = 1 := by
  obtain ⟨_, h1, h2⟩ := hq
  have e0 := h1 _ (sa0 h)
  have e1 := h1 _ (sa1 h)
  have e2 := h1 _ (sa2 h)
  rw [sumG] at e0 e1 e2
  have z20 : q ⟨2⟩ ⟨0⟩ = 0 := h2 _ _ (by simp [AA])
  have z01 : q ⟨0⟩ ⟨1⟩ = 0 := h2 _ _ (by simp [AA])
  have z12 : q ⟨1⟩ ⟨2⟩ = 0 := h2 _ _ (by simp [AA])
  exact ⟨by linarith, by linarith, by linarith⟩

theorem norm_feas (h : Ordd θ) {q : G.{u₁} → Ar.{u₂} → ℝ} (hq : Feasible AA.{u₁, u₂} θ q) :
    ∑ g, ∑ x, q g x ^ 2 = q ⟨0⟩ ⟨0⟩ ^ 2 + q ⟨1⟩ ⟨0⟩ ^ 2 + q ⟨1⟩ ⟨1⟩ ^ 2 + q ⟨2⟩ ⟨1⟩ ^ 2
      + q ⟨0⟩ ⟨2⟩ ^ 2 + q ⟨2⟩ ⟨2⟩ ^ 2 := by
  have z := hq.2.2
  rw [sumG]
  simp only [sumA]
  rw [z ⟨0⟩ ⟨1⟩ (by simp [AA]), z ⟨0⟩ ⟨3⟩ (by simp [ns3 h]), z ⟨0⟩ ⟨4⟩ (by simp [AA]),
    z ⟨0⟩ ⟨5⟩ (by simp [AA]), z ⟨1⟩ ⟨2⟩ (by simp [AA]), z ⟨1⟩ ⟨3⟩ (by simp [AA]),
    z ⟨1⟩ ⟨4⟩ (by simp [ns4 h]), z ⟨1⟩ ⟨5⟩ (by simp [AA]), z ⟨2⟩ ⟨0⟩ (by simp [AA]),
    z ⟨2⟩ ⟨3⟩ (by simp [AA]), z ⟨2⟩ ⟨4⟩ (by simp [AA]), z ⟨2⟩ ⟨5⟩ (by simp [ns5 h])]
  ring

end gen

noncomputable def mkq (x y z : ℝ) : G.{u₁} → Ar.{u₂} → ℝ := fun g a =>
  (![![x, 0, 1 - z, 0, 0, 0], ![1 - x, y, 0, 0, 0, 0], ![0, 1 - y, z, 0, 0, 0]] :
    Fin 3 → Fin 6 → ℝ) g.down a.down

theorem mkq00 (x y z : ℝ) : mkq.{u₁, u₂} x y z ⟨0⟩ ⟨0⟩ = x := by simp [mkq]
theorem mkq10 (x y z : ℝ) : mkq.{u₁, u₂} x y z ⟨1⟩ ⟨0⟩ = 1 - x := by simp [mkq]
theorem mkq11 (x y z : ℝ) : mkq.{u₁, u₂} x y z ⟨1⟩ ⟨1⟩ = y := by simp [mkq]
theorem mkq21 (x y z : ℝ) : mkq.{u₁, u₂} x y z ⟨2⟩ ⟨1⟩ = 1 - y := by simp [mkq]
theorem mkq22 (x y z : ℝ) : mkq.{u₁, u₂} x y z ⟨2⟩ ⟨2⟩ = z := by simp [mkq]
theorem mkq02 (x y z : ℝ) : mkq.{u₁, u₂} x y z ⟨0⟩ ⟨2⟩ = 1 - z := by simp [mkq]

theorem mkq_feas {θ : Ar.{u₂} → ℝ} (h : Ordd θ) {x y z : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Feasible AA.{u₁, u₂} θ (mkq x y z) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g a
    rcases g with ⟨g⟩; rcases a with ⟨a⟩
    fin_cases g <;> fin_cases a <;> simp [mkq] <;> linarith
  · intro a ha
    rcases a with ⟨a⟩
    fin_cases a
    · rw [sumG]; simp [mkq]
    · rw [sumG]; simp [mkq]
    · rw [sumG]; simp [mkq]
    · exact absurd ha (ns3 h)
    · exact absurd ha (ns4 h)
    · exact absurd ha (ns5 h)
  · intro g a hga
    rcases g with ⟨g⟩; rcases a with ⟨a⟩
    fin_cases g <;> fin_cases a <;> simp [mkq, AA, sa0 h, sa1 h, sa2 h] at hga ⊢

theorem elog_pos {x : ℝ} (hx : 0 < x) : elog x = ((Real.log x : ℝ) : EReal) := by
  simp [elog, hx]

theorem elog_nonpos {x : ℝ} (hx : ¬ 0 < x) : elog x = ⊥ := by
  simp [elog, hx]

theorem obj_pos {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    elog x + elog y + elog z = ((Real.log x + Real.log y + Real.log z : ℝ) : EReal) := by
  rw [elog_pos hx, elog_pos hy, elog_pos hz]
  norm_cast

theorem obj_bot {x y z : ℝ} (h : ¬ (0 < x ∧ 0 < y ∧ 0 < z)) : elog x + elog y + elog z = ⊥ := by
  by_cases hx : 0 < x
  · by_cases hy : 0 < y
    · have hz : ¬ 0 < z := fun hz => h ⟨hx, hy, hz⟩
      rw [elog_nonpos hz]
      exact EReal.add_bot _
    · rw [elog_nonpos hy, EReal.add_bot, EReal.bot_add]
  · rw [elog_nonpos hx, EReal.bot_add, EReal.bot_add]

noncomputable def XX (θ : Ar.{u₂} → ℝ) (q : G.{u₁} → Ar.{u₂} → ℝ) (g : G.{u₁}) : ℝ :=
  ∑ a ∈ subG AA.{u₁, u₂} θ g, gap AA.{u₁, u₂} θ g a * (Jg AA.{u₁, u₂} θ g a - q g a * Jmax AA.{u₁, u₂} θ a)

theorem obj_eq (θ : Ar.{u₂} → ℝ) (q : G.{u₁} → Ar.{u₂} → ℝ) :
    objective AA.{u₁, u₂} θ q = elog (XX θ q ⟨0⟩) + elog (XX θ q ⟨1⟩) + elog (XX θ q ⟨2⟩) := by
  unfold objective XX
  rw [sumGE]

section gen2
variable {θ : Ar.{u₂} → ℝ}

theorem XX0 (h : Ordd θ) (q : G.{u₁} → Ar.{u₂} → ℝ) : XX θ q ⟨0⟩ =
    gap AA.{u₁, u₂} θ ⟨0⟩ ⟨0⟩ * (Jg AA.{u₁, u₂} θ ⟨0⟩ ⟨0⟩ - q ⟨0⟩ ⟨0⟩ * Jmax AA.{u₁, u₂} θ ⟨0⟩) +
    gap AA.{u₁, u₂} θ ⟨0⟩ ⟨2⟩ * (Jg AA.{u₁, u₂} θ ⟨0⟩ ⟨2⟩ - q ⟨0⟩ ⟨2⟩ * Jmax AA.{u₁, u₂} θ ⟨2⟩) := by
  unfold XX; rw [ss0 h]

theorem XX1 (h : Ordd θ) (q : G.{u₁} → Ar.{u₂} → ℝ) : XX θ q ⟨1⟩ =
    gap AA.{u₁, u₂} θ ⟨1⟩ ⟨0⟩ * (Jg AA.{u₁, u₂} θ ⟨1⟩ ⟨0⟩ - q ⟨1⟩ ⟨0⟩ * Jmax AA.{u₁, u₂} θ ⟨0⟩) +
    gap AA.{u₁, u₂} θ ⟨1⟩ ⟨1⟩ * (Jg AA.{u₁, u₂} θ ⟨1⟩ ⟨1⟩ - q ⟨1⟩ ⟨1⟩ * Jmax AA.{u₁, u₂} θ ⟨1⟩) := by
  unfold XX; rw [ss1 h]

theorem XX2 (h : Ordd θ) (q : G.{u₁} → Ar.{u₂} → ℝ) : XX θ q ⟨2⟩ =
    gap AA.{u₁, u₂} θ ⟨2⟩ ⟨1⟩ * (Jg AA.{u₁, u₂} θ ⟨2⟩ ⟨1⟩ - q ⟨2⟩ ⟨1⟩ * Jmax AA.{u₁, u₂} θ ⟨1⟩) +
    gap AA.{u₁, u₂} θ ⟨2⟩ ⟨2⟩ * (Jg AA.{u₁, u₂} θ ⟨2⟩ ⟨2⟩ - q ⟨2⟩ ⟨2⟩ * Jmax AA.{u₁, u₂} θ ⟨2⟩) := by
  unfold XX; rw [ss2 h]

theorem Jg_pos_of (g : G.{u₁}) (x : Ar.{u₂}) (hx : θ x < opt AA.{u₁, u₂} θ g) : 0 < Jg AA.{u₁, u₂} θ g x := by
  unfold Jg klGauss
  have hd : 0 < opt AA.{u₁, u₂} θ g - θ x := by linarith
  have h1 : 0 < (θ x - opt AA.{u₁, u₂} θ g) ^ 2 := by nlinarith
  exact div_pos one_pos (div_pos h1 two_pos)

theorem JA_pos (h : Ordd θ) : 0 < Jmax AA.{u₁, u₂} θ ⟨0⟩ := by
  rw [Jmax0]; exact lt_max_of_lt_left (Jg_pos_of _ _ (by rw [opt0 h]; exact h.h1))
theorem JB_pos (h : Ordd θ) : 0 < Jmax AA.{u₁, u₂} θ ⟨1⟩ := by
  rw [Jmax1]; exact lt_max_of_lt_left (Jg_pos_of _ _ (by rw [opt1 h]; exact h.h4))
theorem JC_pos (h : Ordd θ) : 0 < Jmax AA.{u₁, u₂} θ ⟨2⟩ := by
  rw [Jmax2]; exact lt_max_of_lt_left (Jg_pos_of _ _ (by rw [opt0 h]; exact h.h2))

theorem gp00 (h : Ordd θ) : 0 < gap AA.{u₁, u₂} θ ⟨0⟩ ⟨0⟩ := by
  unfold gap; rw [opt0 h]; linarith [h.h1]
theorem gp02 (h : Ordd θ) : 0 < gap AA.{u₁, u₂} θ ⟨0⟩ ⟨2⟩ := by
  unfold gap; rw [opt0 h]; linarith [h.h2]
theorem gp10 (h : Ordd θ) : 0 < gap AA.{u₁, u₂} θ ⟨1⟩ ⟨0⟩ := by
  unfold gap; rw [opt1 h]; linarith [h.h3]
theorem gp11 (h : Ordd θ) : 0 < gap AA.{u₁, u₂} θ ⟨1⟩ ⟨1⟩ := by
  unfold gap; rw [opt1 h]; linarith [h.h4]
theorem gp21 (h : Ordd θ) : 0 < gap AA.{u₁, u₂} θ ⟨2⟩ ⟨1⟩ := by
  unfold gap; rw [opt2 h]; linarith [h.h5]
theorem gp22 (h : Ordd θ) : 0 < gap AA.{u₁, u₂} θ ⟨2⟩ ⟨2⟩ := by
  unfold gap; rw [opt2 h]; linarith [h.h6]

end gen2

theorem core (a0 c0 a1 b1 b2 c2 Ja Jb Jc u v w : ℝ)
    (ha0 : 0 < a0) (hc0 : 0 < c0) (ha1 : 0 < a1) (hb1 : 0 < b1) (hb2 : 0 < b2) (hc2 : 0 < c2)
    (hJa : 0 < Ja) (hJb : 0 < Jb) (hJc : 0 < Jc) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hs : a1 * b2 * c0 < a0 * b1 * c2) :
    ∃ s k2 k3 : ℝ, 0 < s ∧ 0 < k2 ∧ 0 < k3 ∧ s ≤ u ∧ s * k2 ≤ v ∧ s * k3 ≤ w ∧
      b1 * Jb * k2 = a1 * Ja ∧ c2 * Jc * k3 = b2 * Jb * k2 ∧ 0 < a0 * Ja - c0 * Jc * k3 := by
  obtain ⟨k2, hk2d⟩ : ∃ k : ℝ, k = a1 * Ja / (b1 * Jb) := ⟨_, rfl⟩
  obtain ⟨k3, hk3d⟩ : ∃ k : ℝ, k = b2 * Jb * k2 / (c2 * Jc) := ⟨_, rfl⟩
  have hk2 : 0 < k2 := by rw [hk2d]; exact div_pos (mul_pos ha1 hJa) (mul_pos hb1 hJb)
  have hk3 : 0 < k3 := by
    rw [hk3d]; exact div_pos (mul_pos (mul_pos hb2 hJb) hk2) (mul_pos hc2 hJc)
  have hb1' := hb1.ne'
  have hJb' := hJb.ne'
  have hc2' := hc2.ne'
  have hJc' := hJc.ne'
  refine ⟨min u (min (v / k2) (w / k3)), k2, k3,
    lt_min hu (lt_min (div_pos hv hk2) (div_pos hw hk3)), hk2, hk3, min_le_left _ _,
    ?_, ?_, ?_, ?_, ?_⟩
  · have : min u (min (v / k2) (w / k3)) ≤ v / k2 := (min_le_right _ _).trans (min_le_left _ _)
    exact (le_div_iff₀ hk2).mp this
  · have : min u (min (v / k2) (w / k3)) ≤ w / k3 := (min_le_right _ _).trans (min_le_right _ _)
    exact (le_div_iff₀ hk3).mp this
  · rw [hk2d]; field_simp
  · rw [hk3d]; field_simp
  · have hk3' : c0 * Jc * k3 = Ja * (a1 * b2 * c0) / (b1 * c2) := by
      rw [hk3d, hk2d]
      field_simp
    rw [hk3', sub_pos, div_lt_iff₀ (mul_pos hb1 hc2)]
    have := mul_lt_mul_of_pos_left hs hJa
    nlinarith

theorem block {θ : Ar.{u₂} → ℝ} (h : Ordd θ)
    (hs : gap AA.{u₁, u₂} θ ⟨1⟩ ⟨0⟩ * gap AA.{u₁, u₂} θ ⟨2⟩ ⟨1⟩ * gap AA.{u₁, u₂} θ ⟨0⟩ ⟨2⟩ <
          gap AA.{u₁, u₂} θ ⟨0⟩ ⟨0⟩ * gap AA.{u₁, u₂} θ ⟨1⟩ ⟨1⟩ * gap AA.{u₁, u₂} θ ⟨2⟩ ⟨2⟩)
    (p : G.{u₁} → Ar.{u₂} → ℝ) (hpf : Feasible AA.{u₁, u₂} θ p)
    (hpX : 0 < XX θ p ⟨0⟩ ∧ 0 < XX θ p ⟨1⟩ ∧ 0 < XX θ p ⟨2⟩)
    (q : G.{u₁} → Ar.{u₂} → ℝ) (hq : IsOpt AA.{u₁, u₂} θ q) :
    q ⟨0⟩ ⟨0⟩ = 0 ∨ q ⟨1⟩ ⟨1⟩ = 0 ∨ q ⟨2⟩ ⟨2⟩ = 0 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hu0, hv0, hw0⟩ := hcon
  obtain ⟨hqf, hqopt⟩ := hq
  obtain ⟨f1, f2, f3⟩ := feas_facts h hqf
  have hu : 0 < q ⟨0⟩ ⟨0⟩ := lt_of_le_of_ne (hqf.1 _ _) (Ne.symm hu0)
  have hv : 0 < q ⟨1⟩ ⟨1⟩ := lt_of_le_of_ne (hqf.1 _ _) (Ne.symm hv0)
  have hw : 0 < q ⟨2⟩ ⟨2⟩ := lt_of_le_of_ne (hqf.1 _ _) (Ne.symm hw0)
  have n10 := hqf.1 ⟨1⟩ ⟨0⟩
  have n21 := hqf.1 ⟨2⟩ ⟨1⟩
  have n02 := hqf.1 ⟨0⟩ ⟨2⟩
  have hle := hqopt p hpf
  rw [obj_eq, obj_eq, obj_pos hpX.1 hpX.2.1 hpX.2.2] at hle
  have hX : 0 < XX θ q ⟨0⟩ ∧ 0 < XX θ q ⟨1⟩ ∧ 0 < XX θ q ⟨2⟩ := by
    by_contra hc
    rw [obj_bot hc] at hle
    simp at hle
  obtain ⟨s, k2, k3, hs0, hk2, hk3, hsu, hsv, hsw, e2, e3, hkey⟩ :=
    core _ _ _ _ _ _ _ _ _ _ _ _ (gp00 h) (gp02 h) (gp10 h) (gp11 h) (gp21 h) (gp22 h)
      (JA_pos h) (JB_pos h) (JC_pos h) hu hv hw hs
  have hsk2 := mul_pos hs0 hk2
  have hsk3 := mul_pos hs0 hk3
  have hq'f : Feasible AA.{u₁, u₂} θ (mkq (q ⟨0⟩ ⟨0⟩ - s) (q ⟨1⟩ ⟨1⟩ - s * k2) (q ⟨2⟩ ⟨2⟩ - s * k3)) :=
    mkq_feas h (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
  have d0 : XX θ (mkq (q ⟨0⟩ ⟨0⟩ - s) (q ⟨1⟩ ⟨1⟩ - s * k2) (q ⟨2⟩ ⟨2⟩ - s * k3)) ⟨0⟩
      - XX θ q ⟨0⟩
      = s * (gap AA.{u₁, u₂} θ ⟨0⟩ ⟨0⟩ * Jmax AA.{u₁, u₂} θ ⟨0⟩ - gap AA.{u₁, u₂} θ ⟨0⟩ ⟨2⟩ * Jmax AA.{u₁, u₂} θ ⟨2⟩ * k3) := by
    rw [XX0 h, XX0 h, mkq00, mkq02, show q ⟨0⟩ ⟨2⟩ = 1 - q ⟨2⟩ ⟨2⟩ by linarith]
    ring
  have d1 : XX θ (mkq (q ⟨0⟩ ⟨0⟩ - s) (q ⟨1⟩ ⟨1⟩ - s * k2) (q ⟨2⟩ ⟨2⟩ - s * k3)) ⟨1⟩
      = XX θ q ⟨1⟩ := by
    rw [XX1 h, XX1 h, mkq10, mkq11, show q ⟨1⟩ ⟨0⟩ = 1 - q ⟨0⟩ ⟨0⟩ by linarith]
    linear_combination s * e2
  have d2 : XX θ (mkq (q ⟨0⟩ ⟨0⟩ - s) (q ⟨1⟩ ⟨1⟩ - s * k2) (q ⟨2⟩ ⟨2⟩ - s * k3)) ⟨2⟩
      = XX θ q ⟨2⟩ := by
    rw [XX2 h, XX2 h, mkq21, mkq22, show q ⟨2⟩ ⟨1⟩ = 1 - q ⟨1⟩ ⟨1⟩ by linarith]
    linear_combination s * e3
  have hlt : XX θ q ⟨0⟩ <
      XX θ (mkq (q ⟨0⟩ ⟨0⟩ - s) (q ⟨1⟩ ⟨1⟩ - s * k2) (q ⟨2⟩ ⟨2⟩ - s * k3)) ⟨0⟩ := by
    have := mul_pos hs0 hkey
    linarith
  have hle2 := hqopt _ hq'f
  rw [obj_eq, obj_eq, d1, d2, obj_pos (hX.1.trans hlt) hX.2.1 hX.2.2,
    obj_pos hX.1 hX.2.1 hX.2.2] at hle2
  have h3 := EReal.coe_le_coe_iff.mp hle2
  have h4 := Real.log_lt_log hX.1 hlt
  linarith

theorem kkt_le {x y z x0 y0 z0 : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hx0 : 0 < x0)
    (hy0 : 0 < y0) (hz0 : 0 < z0) (h : x / x0 + y / y0 + z / z0 = 3) :
    Real.log x + Real.log y + Real.log z ≤ Real.log x0 + Real.log y0 + Real.log z0 := by
  have e1 := Real.log_le_sub_one_of_pos (div_pos hx hx0)
  have e2 := Real.log_le_sub_one_of_pos (div_pos hy hy0)
  have e3 := Real.log_le_sub_one_of_pos (div_pos hz hz0)
  rw [Real.log_div hx.ne' hx0.ne'] at e1
  rw [Real.log_div hy.ne' hy0.ne'] at e2
  rw [Real.log_div hz.ne' hz0.ne'] at e3
  linarith

theorem kkt_eq {x y z x0 y0 z0 : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hx0 : 0 < x0)
    (hy0 : 0 < y0) (hz0 : 0 < z0) (h : x / x0 + y / y0 + z / z0 = 3)
    (hge : Real.log x0 + Real.log y0 + Real.log z0 ≤ Real.log x + Real.log y + Real.log z) :
    x = x0 ∧ y = y0 ∧ z = z0 := by
  have e1 := Real.log_le_sub_one_of_pos (div_pos hx hx0)
  have e2 := Real.log_le_sub_one_of_pos (div_pos hy hy0)
  have e3 := Real.log_le_sub_one_of_pos (div_pos hz hz0)
  rw [Real.log_div hx.ne' hx0.ne'] at e1
  rw [Real.log_div hy.ne' hy0.ne'] at e2
  rw [Real.log_div hz.ne' hz0.ne'] at e3
  refine ⟨?_, ?_, ?_⟩
  · by_contra hne
    have s1 := Real.log_lt_sub_one_of_pos (div_pos hx hx0)
      (fun h' => hne ((div_eq_one_iff_eq hx0.ne').mp h'))
    rw [Real.log_div hx.ne' hx0.ne'] at s1
    linarith
  · by_contra hne
    have s1 := Real.log_lt_sub_one_of_pos (div_pos hy hy0)
      (fun h' => hne ((div_eq_one_iff_eq hy0.ne').mp h'))
    rw [Real.log_div hy.ne' hy0.ne'] at s1
    linarith
  · by_contra hne
    have s1 := Real.log_lt_sub_one_of_pos (div_pos hz hz0)
      (fun h' => hne ((div_eq_one_iff_eq hz0.ne').mp h'))
    rw [Real.log_div hz.ne' hz0.ne'] at s1
    linarith

/-! ### The concrete parameters -/

noncomputable def θt (t : ℝ) : Ar.{u₂} → ℝ := fun x =>
  (![1/4, 2/5, 1/40 + t, 17/20, 19/20, 9/10] : Fin 6 → ℝ) x.down

theorem θv0 (t : ℝ) : θt.{u₂} t ⟨0⟩ = 1/4 := by simp [θt]
theorem θv1 (t : ℝ) : θt.{u₂} t ⟨1⟩ = 2/5 := by simp [θt]
theorem θv2 (t : ℝ) : θt.{u₂} t ⟨2⟩ = 1/40 + t := by simp [θt]
theorem θv3 (t : ℝ) : θt.{u₂} t ⟨3⟩ = 17/20 := by simp [θt]
theorem θv4 (t : ℝ) : θt.{u₂} t ⟨4⟩ = 19/20 := by simp [θt]
theorem θv5 (t : ℝ) : θt.{u₂} t ⟨5⟩ = 9/10 := by simp [θt]

theorem ordt {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1/80) : Ordd (θt.{u₂} t) :=
  ⟨by rw [θv0, θv3]; linarith, by rw [θv2, θv3]; linarith,
   by rw [θv0, θv4]; linarith, by rw [θv1, θv4]; linarith,
   by rw [θv1, θv5]; linarith, by rw [θv2, θv5]; linarith⟩

theorem ord0 : Ordd (θt.{u₂} 0) := ordt le_rfl (by norm_num)

section num
variable {t : ℝ}

theorem g00t (h : Ordd (θt.{u₂} t)) : gap AA.{u₁, u₂} (θt t) ⟨0⟩ ⟨0⟩ = 3/5 := by
  unfold gap; rw [opt0 h, θv3, θv0]; ring
theorem g10t (h : Ordd (θt.{u₂} t)) : gap AA.{u₁, u₂} (θt t) ⟨1⟩ ⟨0⟩ = 7/10 := by
  unfold gap; rw [opt1 h, θv4, θv0]; ring
theorem g11t (h : Ordd (θt.{u₂} t)) : gap AA.{u₁, u₂} (θt t) ⟨1⟩ ⟨1⟩ = 11/20 := by
  unfold gap; rw [opt1 h, θv4, θv1]; ring
theorem g21t (h : Ordd (θt.{u₂} t)) : gap AA.{u₁, u₂} (θt t) ⟨2⟩ ⟨1⟩ = 1/2 := by
  unfold gap; rw [opt2 h, θv5, θv1]; ring
theorem g02t (h : Ordd (θt.{u₂} t)) : gap AA.{u₁, u₂} (θt t) ⟨0⟩ ⟨2⟩ = 33/40 - t := by
  unfold gap; rw [opt0 h, θv3, θv2]; ring
theorem g22t (h : Ordd (θt.{u₂} t)) : gap AA.{u₁, u₂} (θt t) ⟨2⟩ ⟨2⟩ = 7/8 - t := by
  unfold gap; rw [opt2 h, θv5, θv2]; ring

theorem J00t (h : Ordd (θt.{u₂} t)) : Jg AA.{u₁, u₂} (θt t) ⟨0⟩ ⟨0⟩ = 50/9 := by
  unfold Jg klGauss; rw [opt0 h, θv3, θv0]; norm_num
theorem J10t (h : Ordd (θt.{u₂} t)) : Jg AA.{u₁, u₂} (θt t) ⟨1⟩ ⟨0⟩ = 200/49 := by
  unfold Jg klGauss; rw [opt1 h, θv4, θv0]; norm_num
theorem J11t (h : Ordd (θt.{u₂} t)) : Jg AA.{u₁, u₂} (θt t) ⟨1⟩ ⟨1⟩ = 800/121 := by
  unfold Jg klGauss; rw [opt1 h, θv4, θv1]; norm_num
theorem J21t (h : Ordd (θt.{u₂} t)) : Jg AA.{u₁, u₂} (θt t) ⟨2⟩ ⟨1⟩ = 8 := by
  unfold Jg klGauss; rw [opt2 h, θv5, θv1]; norm_num

theorem JAt (h : Ordd (θt.{u₂} t)) : Jmax AA.{u₁, u₂} (θt t) ⟨0⟩ = 50/9 := by
  rw [Jmax0, J00t h, J10t h]; exact max_eq_left (by norm_num)
theorem JBt (h : Ordd (θt.{u₂} t)) : Jmax AA.{u₁, u₂} (θt t) ⟨1⟩ = 8 := by
  rw [Jmax1, J11t h, J21t h]; exact max_eq_right (by norm_num)

theorem JCt (h : Ordd (θt.{u₂} t)) (ht1 : t ≤ 1/80) :
    Jmax AA.{u₁, u₂} (θt t) ⟨2⟩ = Jg AA.{u₁, u₂} (θt t) ⟨0⟩ ⟨2⟩ := by
  rw [Jmax2]
  apply max_eq_left
  unfold Jg klGauss
  rw [opt0 h, opt2 h, θv2, θv3, θv5]
  have hneg : 0 < 33/40 - t := by linarith
  apply one_div_le_one_div_of_le
  · apply div_pos ?_ two_pos
    nlinarith [mul_pos hneg hneg]
  · nlinarith

end num

theorem g02_0 : gap AA.{u₁, u₂} (θt 0) ⟨0⟩ ⟨2⟩ = 33/40 := by rw [g02t ord0]; norm_num
theorem g22_0 : gap AA.{u₁, u₂} (θt 0) ⟨2⟩ ⟨2⟩ = 7/8 := by rw [g22t ord0]; norm_num
theorem J02_0 : Jg AA.{u₁, u₂} (θt 0) ⟨0⟩ ⟨2⟩ = 3200/1089 := by
  unfold Jg klGauss; rw [opt0 ord0, θv3, θv2]; norm_num
theorem J22_0 : Jg AA.{u₁, u₂} (θt 0) ⟨2⟩ ⟨2⟩ = 128/49 := by
  unfold Jg klGauss; rw [opt2 ord0, θv5, θv2]; norm_num
theorem JC_0 : Jmax AA.{u₁, u₂} (θt 0) ⟨2⟩ = 3200/1089 := by
  rw [JCt ord0 (by norm_num), J02_0]

theorem XX0_0 (q : G.{u₁} → Ar.{u₂} → ℝ) : XX (θt 0) q ⟨0⟩ =
    3/5 * (50/9 - q ⟨0⟩ ⟨0⟩ * (50/9)) + 33/40 * (3200/1089 - q ⟨0⟩ ⟨2⟩ * (3200/1089)) := by
  rw [XX0 ord0, g00t ord0, J00t ord0, JAt ord0, g02_0, J02_0, JC_0]

theorem XX1_0 (q : G.{u₁} → Ar.{u₂} → ℝ) : XX (θt 0) q ⟨1⟩ =
    7/10 * (200/49 - q ⟨1⟩ ⟨0⟩ * (50/9)) + 11/20 * (800/121 - q ⟨1⟩ ⟨1⟩ * 8) := by
  rw [XX1 ord0, g10t ord0, J10t ord0, JAt ord0, g11t ord0, J11t ord0, JBt ord0]

theorem XX2_0 (q : G.{u₁} → Ar.{u₂} → ℝ) : XX (θt 0) q ⟨2⟩ =
    1/2 * (8 - q ⟨2⟩ ⟨1⟩ * 8) + 7/8 * (128/49 - q ⟨2⟩ ⟨2⟩ * (3200/1089)) := by
  rw [XX2 ord0, g21t ord0, J21t ord0, JBt ord0, g22_0, J22_0, JC_0]

noncomputable def q0 : G.{u₁} → Ar.{u₂} → ℝ :=
  mkq (18090147491/31035417875) (6847592/16122295) (2754266589/5642803250)

theorem q0_feas : Feasible AA.{u₁, u₂} (θt 0) q0 :=
  mkq_feas ord0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

theorem q0_X : XX (θt 0) q0.{u₁, u₂} ⟨0⟩ = 6936/2695 ∧ XX (θt 0) q0.{u₁, u₂} ⟨1⟩ = 1156/385 ∧
    XX (θt 0) q0.{u₁, u₂} ⟨2⟩ = 2312/847 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [XX0_0]; simp only [q0, mkq00, mkq02]; norm_num
  · rw [XX1_0]; simp only [q0, mkq10, mkq11]; norm_num
  · rw [XX2_0]; simp only [q0, mkq21, mkq22]; norm_num

theorem kkt_id {q : G.{u₁} → Ar.{u₂} → ℝ} (hq : Feasible AA.{u₁, u₂} (θt 0) q) :
    XX (θt 0) q ⟨0⟩ / (6936/2695) + XX (θt 0) q ⟨1⟩ / (1156/385)
      + XX (θt 0) q ⟨2⟩ / (2312/847) = 3 := by
  obtain ⟨f1, f2, f3⟩ := feas_facts ord0 hq
  rw [XX0_0, XX1_0, XX2_0, show q ⟨1⟩ ⟨0⟩ = 1 - q ⟨0⟩ ⟨0⟩ by linarith,
    show q ⟨2⟩ ⟨1⟩ = 1 - q ⟨1⟩ ⟨1⟩ by linarith, show q ⟨0⟩ ⟨2⟩ = 1 - q ⟨2⟩ ⟨2⟩ by linarith]
  ring

theorem q0_opt : IsOpt AA.{u₁, u₂} (θt 0) q0 := by
  refine ⟨q0_feas, fun q hq => ?_⟩
  obtain ⟨x0, x1, x2⟩ := q0_X.{u₁, u₂}
  rw [obj_eq, obj_eq, x0, x1, x2, obj_pos (x := (6936/2695 : ℝ)) (y := 1156/385) (z := 2312/847)
    (by norm_num) (by norm_num) (by norm_num)]
  by_cases hp : 0 < XX (θt 0) q ⟨0⟩ ∧ 0 < XX (θt 0) q ⟨1⟩ ∧ 0 < XX (θt 0) q ⟨2⟩
  · rw [obj_pos hp.1 hp.2.1 hp.2.2]
    exact EReal.coe_le_coe_iff.mpr (kkt_le hp.1 hp.2.1 hp.2.2 (by norm_num) (by norm_num)
      (by norm_num) (kkt_id hq))
  · rw [obj_bot hp]; exact bot_le

theorem q0_line {q : G.{u₁} → Ar.{u₂} → ℝ} (hq : IsOpt AA.{u₁, u₂} (θt 0) q) :
    XX (θt 0) q ⟨0⟩ = 6936/2695 ∧ XX (θt 0) q ⟨1⟩ = 1156/385 ∧ XX (θt 0) q ⟨2⟩ = 2312/847 := by
  have hle := hq.2 q0 q0_feas
  obtain ⟨x0, x1, x2⟩ := q0_X.{u₁, u₂}
  rw [obj_eq, obj_eq, x0, x1, x2, obj_pos (x := (6936/2695 : ℝ)) (y := 1156/385) (z := 2312/847)
    (by norm_num) (by norm_num) (by norm_num)] at hle
  have hp : 0 < XX (θt 0) q ⟨0⟩ ∧ 0 < XX (θt 0) q ⟨1⟩ ∧ 0 < XX (θt 0) q ⟨2⟩ := by
    by_contra hc
    rw [obj_bot hc] at hle
    simp at hle
  rw [obj_pos hp.1 hp.2.1 hp.2.2] at hle
  exact kkt_eq hp.1 hp.2.1 hp.2.2 (by norm_num) (by norm_num) (by norm_num) (kkt_id hq.1)
    (EReal.coe_le_coe_iff.mp hle)

theorem q0_minnorm : IsMinNormOpt AA.{u₁, u₂} (θt 0) q0 := by
  refine ⟨q0_opt, fun q hq => ?_⟩
  rw [norm_feas ord0 q0_feas, norm_feas ord0 hq.1]
  obtain ⟨l0, l1, -⟩ := q0_line hq
  obtain ⟨f1, f2, f3⟩ := feas_facts ord0 hq.1
  rw [XX0_0] at l0
  rw [XX1_0] at l1
  simp only [q0, mkq00, mkq10, mkq11, mkq21, mkq02, mkq22]
  have e1 : q ⟨1⟩ ⟨0⟩ = 1 - q ⟨0⟩ ⟨0⟩ := by linarith
  have e2 : q ⟨2⟩ ⟨1⟩ = 1 - q ⟨1⟩ ⟨1⟩ := by linarith
  have e3 : q ⟨0⟩ ⟨2⟩ = 1 - q ⟨2⟩ ⟨2⟩ := by linarith
  have hv : q ⟨1⟩ ⟨1⟩ = 6847592/16122295 + 175/198 * (q ⟨0⟩ ⟨0⟩ - 18090147491/31035417875) := by
    rw [e1] at l1; linarith
  have hw : q ⟨2⟩ ⟨2⟩ = 2754266589/5642803250 + 11/8 * (q ⟨0⟩ ⟨0⟩ - 18090147491/31035417875) := by
    rw [e3] at l0; linarith
  rw [e1, e2, e3, hv, hw]
  nlinarith [sq_nonneg (q ⟨0⟩ ⟨0⟩ - 18090147491/31035417875)]

theorem qhat0 : qhat AA.{u₁, u₂} (θt 0) ⟨0⟩ ⟨0⟩ = 18090147491/31035417875 ∧
    qhat AA.{u₁, u₂} (θt 0) ⟨1⟩ ⟨1⟩ = 6847592/16122295 ∧
    qhat AA.{u₁, u₂} (θt 0) ⟨2⟩ ⟨2⟩ = 2754266589/5642803250 := by
  have hex : ∃ q, IsMinNormOpt AA.{u₁, u₂} (θt 0) q := ⟨q0, q0_minnorm⟩
  have hspec : IsMinNormOpt AA.{u₁, u₂} (θt 0) (qhat AA.{u₁, u₂} (θt 0)) := by
    unfold qhat; rw [dif_pos hex]; exact Classical.choose_spec hex
  generalize qhat AA.{u₁, u₂} (θt 0) = q at hspec ⊢
  have hle := hspec.2 q0 q0_opt
  rw [norm_feas ord0 hspec.1.1, norm_feas ord0 q0_feas] at hle
  obtain ⟨l0, l1, -⟩ := q0_line hspec.1
  obtain ⟨f1, f2, f3⟩ := feas_facts ord0 hspec.1.1
  rw [XX0_0] at l0
  rw [XX1_0] at l1
  simp only [q0, mkq00, mkq10, mkq11, mkq21, mkq02, mkq22] at hle
  have e1 : q ⟨1⟩ ⟨0⟩ = 1 - q ⟨0⟩ ⟨0⟩ := by linarith
  have e2 : q ⟨2⟩ ⟨1⟩ = 1 - q ⟨1⟩ ⟨1⟩ := by linarith
  have e3 : q ⟨0⟩ ⟨2⟩ = 1 - q ⟨2⟩ ⟨2⟩ := by linarith
  have hv : q ⟨1⟩ ⟨1⟩ = 6847592/16122295 + 175/198 * (q ⟨0⟩ ⟨0⟩ - 18090147491/31035417875) := by
    rw [e1] at l1; linarith
  have hw : q ⟨2⟩ ⟨2⟩ = 2754266589/5642803250 + 11/8 * (q ⟨0⟩ ⟨0⟩ - 18090147491/31035417875) := by
    rw [e3] at l0; linarith
  rw [e1, e2, e3, hv, hw] at hle
  have hsq : (q ⟨0⟩ ⟨0⟩ - 18090147491/31035417875) ^ 2 ≤ 0 := by nlinarith
  have hsq0 : (q ⟨0⟩ ⟨0⟩ - 18090147491/31035417875) ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
  have hu0 : q ⟨0⟩ ⟨0⟩ - 18090147491/31035417875 = 0 := pow_eq_zero_iff two_ne_zero |>.mp hsq0
  have hu : q ⟨0⟩ ⟨0⟩ = 18090147491/31035417875 := by linarith
  refine ⟨hu, ?_, ?_⟩
  · rw [hv, hu]; ring
  · rw [hw, hu]; ring

theorem qt_feas {t : ℝ} (h : Ordd (θt.{u₂} t)) :
    Feasible AA.{u₁, u₂} (θt t) (mkq (1/2) (1/2) 0) :=
  mkq_feas h (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)

theorem qt_pos {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1/80) :
    0 < XX (θt t) (mkq.{u₁, u₂} (1/2) (1/2) 0) ⟨0⟩ ∧
    0 < XX (θt t) (mkq.{u₁, u₂} (1/2) (1/2) 0) ⟨1⟩ ∧
    0 < XX (θt t) (mkq.{u₁, u₂} (1/2) (1/2) 0) ⟨2⟩ := by
  have h := ordt.{u₂} ht0 ht1
  refine ⟨?_, ?_, ?_⟩
  · rw [XX0 h, mkq00, mkq02, JCt h ht1, g00t h, J00t h, JAt h]
    nlinarith
  · rw [XX1 h, mkq10, mkq11, g10t h, J10t h, JAt h, g11t h, J11t h, JBt h]
    norm_num
  · rw [XX2 h, mkq21, mkq22, g21t h, J21t h, JBt h]
    have h22 : 0 < gap AA.{u₁, u₂} (θt t) ⟨2⟩ ⟨2⟩ * Jg AA.{u₁, u₂} (θt t) ⟨2⟩ ⟨2⟩ :=
      mul_pos (gp22 h) (Jg_pos_of _ _ (by rw [opt2 h]; exact h.h6))
    nlinarith

theorem hs_t {t : ℝ} (ht0 : 0 < t) (h : Ordd (θt.{u₂} t)) :
    gap AA.{u₁, u₂} (θt t) ⟨1⟩ ⟨0⟩ * gap AA.{u₁, u₂} (θt t) ⟨2⟩ ⟨1⟩ * gap AA.{u₁, u₂} (θt t) ⟨0⟩ ⟨2⟩ <
      gap AA.{u₁, u₂} (θt t) ⟨0⟩ ⟨0⟩ * gap AA.{u₁, u₂} (θt t) ⟨1⟩ ⟨1⟩ * gap AA.{u₁, u₂} (θt t) ⟨2⟩ ⟨2⟩ := by
  rw [g10t h, g21t h, g02t h, g00t h, g11t h, g22t h]
  nlinarith

theorem AA_ne : ∀ g, (AA.{u₁, u₂} g).Nonempty := by
  intro g; rcases g with ⟨g⟩; fin_cases g <;> simp [AA]

theorem AA_cov : ∀ x, ∃ g, x ∈ AA.{u₁, u₂} g := by
  intro x; rcases x with ⟨x⟩; fin_cases x
  · exact ⟨⟨0⟩, by simp [AA]⟩
  · exact ⟨⟨1⟩, by simp [AA]⟩
  · exact ⟨⟨0⟩, by simp [AA]⟩
  · exact ⟨⟨0⟩, by simp [AA]⟩
  · exact ⟨⟨1⟩, by simp [AA]⟩
  · exact ⟨⟨2⟩, by simp [AA]⟩

theorem θ0_K : InKClass (θt.{u₂} 0) := by
  refine ⟨fun x => ?_, fun x y hxy => ?_⟩
  · rcases x with ⟨x⟩; fin_cases x <;> norm_num [θt]
  · rcases x with ⟨x⟩; rcases y with ⟨y⟩
    fin_cases x <;> fin_cases y <;> first | rfl | (norm_num [θt] at hxy)

theorem final (δ : ℝ) (hδ : 0 < δ)
    (H2 : ∀ θ' : Ar.{u₂} → ℝ, (∀ a, θ' a ∈ Set.Icc (θt 0 a - δ) (θt 0 a + δ)) →
      ∀ g a, qhat AA.{u₁, u₂} θ' g a ∈ Set.Icc (qhat AA.{u₁, u₂} (θt 0) g a - 1/4) (qhat AA.{u₁, u₂} (θt 0) g a + 1/4)) :
    False := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min δ (1/80) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; exact lt_min hδ (by norm_num)
  have ht1 : t ≤ 1/80 := by rw [ht]; exact min_le_right _ _
  have htδ : t ≤ δ := by rw [ht]; exact min_le_left _ _
  have hclose : ∀ x, θt t x ∈ Set.Icc (θt 0 x - δ) (θt 0 x + δ) := by
    intro x
    rw [Set.mem_Icc]
    rcases x with ⟨x⟩
    refine ⟨?_, ?_⟩ <;> fin_cases x <;> simp [θt] <;> linarith
  have H3 := H2 (θt t) hclose
  have e00 : qhat AA.{u₁, u₂} (θt 0) ⟨0⟩ ⟨0⟩ = 18090147491/31035417875 := qhat0.1
  have e11 : qhat AA.{u₁, u₂} (θt 0) ⟨1⟩ ⟨1⟩ = 6847592/16122295 := qhat0.2.1
  have e22 : qhat AA.{u₁, u₂} (θt 0) ⟨2⟩ ⟨2⟩ = 2754266589/5642803250 := qhat0.2.2
  by_cases hex : ∃ q, IsMinNormOpt AA.{u₁, u₂} (θt t) q
  · have hspec : IsMinNormOpt AA.{u₁, u₂} (θt t) (qhat AA.{u₁, u₂} (θt t)) := by
      unfold qhat; rw [dif_pos hex]; exact Classical.choose_spec hex
    have hord := ordt.{u₂} ht0.le ht1
    rcases block hord (hs_t ht0 hord) _ (qt_feas hord) (qt_pos ht0.le ht1) _ hspec.1 with
      h0 | h0 | h0
    · have := H3 ⟨0⟩ ⟨0⟩
      rw [h0, e00] at this
      norm_num at this
    · have := H3 ⟨1⟩ ⟨1⟩
      rw [h0, e11] at this
      norm_num at this
    · have := H3 ⟨2⟩ ⟨2⟩
      rw [h0, e22] at this
      norm_num at this
  · have hz : qhat AA.{u₁, u₂} (θt t) = 0 := by unfold qhat; rw [dif_neg hex]
    have := H3 ⟨0⟩ ⟨0⟩
    rw [hz, e00] at this
    norm_num at this

end P3CE

open P3CE in
theorem solution : ¬ (∀ {γ α : Type} [Fintype γ] [Fintype α] [DecidableEq α]
    (A : γ → Finset α) (hA : ∀ g, (A g).Nonempty) (hG : ∀ a, ∃ g, a ∈ A g)
    (θ : α → ℝ) (hθ : InKClass θ),
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ θ' : α → ℝ,
      (∀ a, θ' a ∈ Set.Icc (θ a - δ) (θ a + δ)) →
        ∀ g a, qhat A θ' g a ∈ Set.Icc (qhat A θ g a - ε) (qhat A θ g a + ε)) := by
  intro H
  obtain ⟨δ, hδ, H2⟩ := H AA AA_ne AA_cov (θt 0) θ0_K (1/4) (by norm_num)
  exact final δ hδ H2
