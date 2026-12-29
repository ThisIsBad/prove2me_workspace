import Mathlib
import Definitions.Def_PendantContraction_SubtreeOrder
import Definitions.Def_PendantContraction_Construction
import Theorems.Thm_PendantContraction_closed_forms
import Theorems.Thm_PendantContraction_equation_1
import Theorems.Thm_PendantContraction_construction_properties

set_option autoImplicit false

open PendantContraction
open GenTuranHard.Supplement (contractEdge)

namespace MHelp

open SimpleGraph

lemma iso_counts {α β : Type*} [Finite α] [Finite β] {A : SimpleGraph α} {B : SimpleGraph β}
    (f : A ≃g B) : numSubtrees B = numSubtrees A ∧ totalOrder B = totalOrder A := by
  let e : A ↪g B := f.toEmbedding
  let F : A.Subgraph → B.Subgraph := fun S => S.map e.toHom
  have htree : ∀ S : A.Subgraph, IsSubtree (F S) ↔ IsSubtree S := fun S =>
    (Iso.isTree_iff (Copy.isoSubgraphMap e.toCopy S)).symm
  have key : ∀ S : A.Subgraph, (F S).comap e.toHom = S := by
    intro S
    refine Subgraph.ext ?_ ?_
    · ext x
      constructor
      · rintro ⟨y, hy, hxy⟩
        rw [← e.injective hxy]; exact hy
      · intro hx; exact ⟨x, hx, rfl⟩
    · funext a b
      apply propext
      constructor
      · rintro ⟨_, a', b', h, ha, hb⟩
        rw [← e.injective ha, ← e.injective hb]; exact h
      · intro h; exact ⟨S.adj_sub h, a, b, h, rfl, rfl⟩
  have hinj : Function.Injective F := by
    intro S S' h
    rw [← key S, ← key S', h]
  have hfam : {T : B.Subgraph | IsSubtree T} = F '' {S | IsSubtree S} := by
    ext T
    constructor
    · intro hT
      have hT_eq : T = F (T.comap e.toHom) := by
        refine Subgraph.ext ?_ ?_
        · ext y
          constructor
          · intro hy
            obtain ⟨x, rfl⟩ := f.surjective y
            exact ⟨x, hy, rfl⟩
          · rintro ⟨x, hx, rfl⟩
            exact hx
        · funext a b
          apply propext
          constructor
          · intro h
            obtain ⟨x, rfl⟩ := f.surjective a
            obtain ⟨y, rfl⟩ := f.surjective b
            exact ⟨x, y, ⟨f.map_rel_iff.mp (T.adj_sub h), h⟩, rfl, rfl⟩
          · rintro ⟨x, y, ⟨_, h⟩, rfl, rfl⟩
            exact h
      refine ⟨T.comap e.toHom, ?_, hT_eq.symm⟩
      show IsSubtree _
      rw [← htree, ← hT_eq]; exact hT
    · rintro ⟨S, hS, rfl⟩
      exact (htree S).mpr hS
  constructor
  · unfold numSubtrees
    rw [hfam, Set.ncard_image_of_injective _ hinj]
  · unfold totalOrder
    rw [hfam, finsum_mem_image hinj.injOn]
    apply finsum_mem_congr rfl
    intro S _
    show (S.map e.toHom).verts.ncard = _
    rw [Subgraph.map_verts]
    exact Set.ncard_image_of_injective _ (show Function.Injective e.toHom from e.injective)

theorem facts (t : ℕ+) :
    (numSubtrees (H t) : ℚ) = 20 * (t : ℚ) ^ 4 + 68 * (t : ℚ) ^ 3 + 73 * (t : ℚ) ^ 2 + (t : ℚ) ∧
    (totalOrder (H t) : ℚ) = (428 * (t : ℚ) ^ 5 + 1288 * (t : ℚ) ^ 4 + 1085 * (t : ℚ) ^ 3 +
      119 * (t : ℚ) ^ 2 + 2 * (t : ℚ)) / 3 ∧
    (numSubtreesContaining (H t) {vH t} : ℚ) =
      19 * (t : ℚ) ^ 4 + 54 * (t : ℚ) ^ 3 + 40 * (t : ℚ) ^ 2 + 4 * (t : ℚ) ∧
    (totalOrderContaining (H t) {vH t} : ℚ) = (404 * (t : ℚ) ^ 5 + 1096 * (t : ℚ) ^ 4 +
      807 * (t : ℚ) ^ 3 + 116 * (t : ℚ) ^ 2 + 4 * (t : ℚ)) / 3 ∧
    (numSubtrees (G t) : ℚ) =
      39 * (t : ℚ) ^ 4 + 122 * (t : ℚ) ^ 3 + 113 * (t : ℚ) ^ 2 + 5 * (t : ℚ) + 1 ∧
    (totalOrder (G t) : ℚ) = (832 * (t : ℚ) ^ 5 + 2441 * (t : ℚ) ^ 4 + 2054 * (t : ℚ) ^ 3 +
      355 * (t : ℚ) ^ 2 + 18 * (t : ℚ) + 3) / 3 := by
  obtain ⟨-, c2, c3, c4, c5⟩ := closed_forms t
  have hvw : (G t).Adj (vG t) (wG t) := rfl
  obtain ⟨-, e2, e3⟩ := equation_1 t hvw
  have q2 : (numSubtrees (H t) : ℚ) =
      20 * (t : ℚ) ^ 4 + 68 * (t : ℚ) ^ 3 + 73 * (t : ℚ) ^ 2 + (t : ℚ) := by exact_mod_cast c2
  have q3 : 3 * (totalOrder (H t) : ℚ) = 428 * (t : ℚ) ^ 5 + 1288 * (t : ℚ) ^ 4 +
      1085 * (t : ℚ) ^ 3 + 119 * (t : ℚ) ^ 2 + 2 * (t : ℚ) := by exact_mod_cast c3
  have q4 : (numSubtreesContaining (H t) {vH t} : ℚ) =
      19 * (t : ℚ) ^ 4 + 54 * (t : ℚ) ^ 3 + 40 * (t : ℚ) ^ 2 + 4 * (t : ℚ) := by exact_mod_cast c4
  have q5 : 3 * (totalOrderContaining (H t) {vH t} : ℚ) = 404 * (t : ℚ) ^ 5 +
      1096 * (t : ℚ) ^ 4 + 807 * (t : ℚ) ^ 3 + 116 * (t : ℚ) ^ 2 + 4 * (t : ℚ) := by
    exact_mod_cast c5
  have g2 : (numSubtrees (G t) : ℚ) = (numSubtrees (H t) : ℚ) +
      (numSubtreesContaining (H t) {vH t} : ℚ) + 1 := by exact_mod_cast e2
  have g3 : (totalOrder (G t) : ℚ) = (totalOrder (H t) : ℚ) +
      (totalOrderContaining (H t) {vH t} : ℚ) + (numSubtreesContaining (H t) {vH t} : ℚ) + 1 := by
    exact_mod_cast e3
  refine ⟨q2, by linarith, q4, by linarith, by rw [g2, q2, q4]; ring, ?_⟩
  rw [g3, q4]
  linarith

theorem contr_mean (t : ℕ+) :
    meanOrder (contractEdge (G t) (vG t) (wG t)) = meanOrder (H t) := by
  classical
  obtain ⟨-, -, -, -, -, -, φ, -⟩ := construction_properties t
  obtain ⟨h1, h2⟩ := iso_counts φ
  unfold meanOrder
  rw [← h1, ← h2]

lemma card_G (t : ℕ+) : Nat.card (GVertex t) = 10 * (t : ℕ) + 1 := by
  classical
  exact (construction_properties t).2.2.2.2.1

lemma bound (num den C : ℚ) (hden : 0 < den) (h1 : num ≤ C * den) (h2 : -(C * den) ≤ num) :
    |num / den| ≤ C := by
  rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
  exact abs_le.mpr ⟨h2, h1⟩

lemma one_le (t : ℕ+) : (1 : ℚ) ≤ (t : ℚ) := by
  have h0 : 0 < (t : ℕ) := t.pos
  exact_mod_cast h0

theorem muH_bound (t : ℕ+) : |meanOrder (H t) - 107 / 15 * (t : ℚ)| ≤ 13 := by
  obtain ⟨hN, hR, -, -, -, -⟩ := facts t
  have hx := one_le t
  have p2 : (0 : ℚ) < (t : ℚ) ^ 2 := by positivity
  have p3 : (0 : ℚ) < (t : ℚ) ^ 3 := by positivity
  have p4 : (0 : ℚ) < (t : ℚ) ^ 4 := by positivity
  have hpos : 0 < 20 * (t : ℚ) ^ 4 + 68 * (t : ℚ) ^ 3 + 73 * (t : ℚ) ^ 2 + (t : ℚ) := by
    linarith
  have e : meanOrder (H t) - 107 / 15 * (t : ℚ) =
      (-836 * (t : ℚ) ^ 4 - 2386 * (t : ℚ) ^ 3 + 488 * (t : ℚ) ^ 2 + 10 * (t : ℚ)) /
        (15 * (20 * (t : ℚ) ^ 4 + 68 * (t : ℚ) ^ 3 + 73 * (t : ℚ) ^ 2 + (t : ℚ))) := by
    unfold meanOrder
    rw [hN, hR]
    field_simp
    ring
  rw [e]
  apply bound _ _ _ (by linarith)
  · nlinarith
  · nlinarith

theorem muG_bound (t : ℕ+) : |meanOrder (G t) - 64 / 9 * (t : ℚ)| ≤ 7 := by
  obtain ⟨-, -, -, -, hN, hR⟩ := facts t
  have hx := one_le t
  have p2 : (0 : ℚ) < (t : ℚ) ^ 2 := by positivity
  have p3 : (0 : ℚ) < (t : ℚ) ^ 3 := by positivity
  have p4 : (0 : ℚ) < (t : ℚ) ^ 4 := by positivity
  have hpos : 0 < 39 * (t : ℚ) ^ 4 + 122 * (t : ℚ) ^ 3 + 113 * (t : ℚ) ^ 2 + 5 * (t : ℚ) + 1 := by
    linarith
  have e : meanOrder (G t) - 64 / 9 * (t : ℚ) =
      (-485 * (t : ℚ) ^ 4 - 1070 * (t : ℚ) ^ 3 + 745 * (t : ℚ) ^ 2 - 10 * (t : ℚ) + 9) /
        (9 * (39 * (t : ℚ) ^ 4 + 122 * (t : ℚ) ^ 3 + 113 * (t : ℚ) ^ 2 + 5 * (t : ℚ) + 1)) := by
    unfold meanOrder
    rw [hN, hR]
    field_simp
    ring
  rw [e]
  apply bound _ _ _ (by linarith)
  · nlinarith
  · nlinarith

theorem muA_bound (t : ℕ+) : |localMean (H t) (vH t) - 404 / 57 * (t : ℚ)| ≤ 3 := by
  obtain ⟨-, -, hN, hR, -, -⟩ := facts t
  have hx := one_le t
  have p2 : (0 : ℚ) < (t : ℚ) ^ 2 := by positivity
  have p3 : (0 : ℚ) < (t : ℚ) ^ 3 := by positivity
  have p4 : (0 : ℚ) < (t : ℚ) ^ 4 := by positivity
  have hpos : 0 < 19 * (t : ℚ) ^ 4 + 54 * (t : ℚ) ^ 3 + 40 * (t : ℚ) ^ 2 + 4 * (t : ℚ) := by
    linarith
  have e : localMean (H t) (vH t) - 404 / 57 * (t : ℚ) =
      (-992 * (t : ℚ) ^ 4 - 827 * (t : ℚ) ^ 3 + 588 * (t : ℚ) ^ 2 + 76 * (t : ℚ)) /
        (57 * (19 * (t : ℚ) ^ 4 + 54 * (t : ℚ) ^ 3 + 40 * (t : ℚ) ^ 2 + 4 * (t : ℚ))) := by
    unfold localMean
    rw [hN, hR]
    field_simp
    ring
  rw [e]
  apply bound _ _ _ (by linarith)
  · nlinarith
  · nlinarith

theorem diff_bound (t : ℕ+) :
    |meanOrder (G t) - meanOrder (H t) - (-((t : ℚ) / 45))| ≤ 20 := by
  have h1 := abs_le.mp (muH_bound t)
  have h2 := abs_le.mp (muG_bound t)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem diff_bound' (t : ℕ+) :
    |meanOrder (G t) - meanOrder (H t) - (-((Nat.card (GVertex t) : ℚ) / 450))| ≤ 21 := by
  have h1 := abs_le.mp (diff_bound t)
  have hc : (Nat.card (GVertex t) : ℚ) = 10 * (t : ℚ) + 1 := by
    rw [card_G]; push_cast; ring
  rw [hc, abs_le]
  constructor <;> linarith [h1.1, h1.2]

theorem diff_formula (t : ℕ+) :
    meanOrder (G t) - meanOrder (H t) =
      (832 * (t : ℚ) ^ 5 + 2441 * (t : ℚ) ^ 4 + 2054 * (t : ℚ) ^ 3 + 355 * (t : ℚ) ^ 2 +
        18 * (t : ℚ) + 3) / 3 /
        (39 * (t : ℚ) ^ 4 + 122 * (t : ℚ) ^ 3 + 113 * (t : ℚ) ^ 2 + 5 * (t : ℚ) + 1) -
      (428 * (t : ℚ) ^ 5 + 1288 * (t : ℚ) ^ 4 + 1085 * (t : ℚ) ^ 3 + 119 * (t : ℚ) ^ 2 +
        2 * (t : ℚ)) / 3 /
        (20 * (t : ℚ) ^ 4 + 68 * (t : ℚ) ^ 3 + 73 * (t : ℚ) ^ 2 + (t : ℚ)) := by
  obtain ⟨hN, hR, -, -, hNG, hRG⟩ := facts t
  unfold meanOrder
  rw [hN, hR, hNG, hRG]

end MHelp

theorem solution :
    (∀ t : ℕ+, localMean (H t) (vH t) - meanOrder (H t) =
      (totalOrderContaining (H t) {vH t} : ℚ) / (numSubtreesContaining (H t) {vH t} : ℚ) -
        (totalOrder (H t) : ℚ) / (numSubtrees (H t) : ℚ)) ∧
    (∃ C : ℚ, ∀ t : ℕ+,
      |localMean (H t) (vH t) - meanOrder (H t) - (-(13 * (t : ℚ) / 285))| ≤ C) ∧
    (∃ c : ℚ, 0 < c ∧ ∃ T : ℕ+, ∀ t : ℕ+, T ≤ t →
      localMean (H t) (vH t) ≤ meanOrder (H t) - c * (t : ℚ)) := by
  have key : ∀ t : ℕ+,
      |localMean (H t) (vH t) - meanOrder (H t) - (-(13 * (t : ℚ) / 285))| ≤ 16 := by
    intro t
    have h1 := abs_le.mp (MHelp.muH_bound t)
    have h2 := abs_le.mp (MHelp.muA_bound t)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  refine ⟨fun t => rfl, ⟨16, key⟩, 13 / 570, by norm_num, 702, ?_⟩
  intro t ht
  have h := (abs_le.mp (key t)).2
  have ht' : (702 : ℚ) ≤ (t : ℚ) := by
    have : (702 : ℕ) ≤ (t : ℕ) := ht
    exact_mod_cast this
  linarith
