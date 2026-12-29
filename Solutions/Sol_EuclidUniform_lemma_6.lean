import Mathlib
import Definitions.Def_EuclidUniform_Derivation
import Definitions.Def_EuclidUniform_PartialStructure
import Definitions.Def_EuclidUniform_EuclideanStructures
import Definitions.Def_EuclidUniform_Facts

open EuclidUniform

namespace L6Aux

theorem mem_univ_of_rem {F : Set Fact} {a b x y z : ℕ} (h : Fact.rem x y z ∈ F) :
    x ∈ factUniverse F a b ∧ y ∈ factUniverse F a b ∧ z ∈ factUniverse F a b := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · right; exact Set.mem_biUnion h (by simp [Fact.numbers])

theorem mem_univ_of_test {F : Set Fact} {a b c x : ℕ} {v : Bool} (h : Fact.test c x v ∈ F) :
    x ∈ factUniverse F a b := by
  right; exact Set.mem_biUnion h (by simp [Fact.numbers])

/-- The partial substructure attached to a set of true facts. -/
def mkU (C : Set ℕ) (F : Set Fact) (a b : ℕ) (hT : ∀ e ∈ F, e.IsTrue) :
    PartialSubstructure (remStructure C) where
  carrier := factUniverse F a b
  str :=
    { graph
        | .rem => fun (x : Fin 2 → factUniverse F a b) w =>
            ∃ z : factUniverse F a b, w = Sum.inl z ∧ Fact.rem (x 0).1 (x 1).1 z.1 ∈ F
        | .eq c => fun (x : Fin 1 → factUniverse F a b) w =>
            ∃ v : Bool, w = Sum.inr v ∧ Fact.test c.1 (x 0).1 v ∈ F
      graph_unique := by
        rintro (_ | c) x v w hv hw
        · obtain ⟨z1, rfl, h1⟩ := hv
          obtain ⟨z2, rfl, h2⟩ := hw
          have e1 := hT _ h1
          have e2 := hT _ h2
          simp only [Fact.IsTrue] at e1 e2
          exact congrArg Sum.inl (Subtype.ext (e1.2.symm.trans e2.2))
        · obtain ⟨v1, rfl, h1⟩ := hv
          obtain ⟨v2, rfl, h2⟩ := hw
          have e1 := hT _ h1
          have e2 := hT _ h2
          simp only [Fact.IsTrue] at e1 e2
          rw [e1, e2] }
  incl := by
    rintro (_ | c) x w hw
    · obtain ⟨z, rfl, h1⟩ := hw
      have e1 := hT _ h1
      simp only [Fact.IsTrue] at e1
      exact ⟨e1.1, congrArg Sum.inl e1.2.symm⟩
    · obtain ⟨v, rfl, h1⟩ := hw
      have e1 := hT _ h1
      simp only [Fact.IsTrue] at e1
      exact congrArg Sum.inr e1

theorem deriv_mem {a b : ℕ} {l : List ℕ} (h : IsDerivation a b l) : a ∈ l ∧ b ∈ l := by
  induction h with
  | inputs => simp
  | instruction _ _ _ _ ih => exact ⟨List.mem_append_left _ ih.1, List.mem_append_left _ ih.2⟩

/-- The output of a remainder fact. -/
def out : Fact → ℕ
  | .rem _ _ z => z
  | .test _ _ _ => 0

theorem deriv_sat (F : Finset Fact) (a b : ℕ) (hT : ∀ e ∈ F, e.IsTrue) :
    ∃ l : List ℕ, IsDerivation a b l ∧ (∀ u, FactGenerated (F : Set Fact) a b u → u ∈ l) ∧
      l.length ≤ (F.filter (fun e => e.isRem = true)).card + 2 := by
  classical
  set Zs := (F.filter (fun e => e.isRem = true)).image out with hZs
  have hZcard : Zs.card ≤ (F.filter (fun e => e.isRem = true)).card := Finset.card_image_le
  let Inv : List ℕ → Prop := fun l =>
    IsDerivation a b l ∧ (l.drop 2).Nodup ∧ ∀ u ∈ l.drop 2, u ∈ Zs
  have hlen : ∀ l, Inv l → (l.drop 2).length ≤ Zs.card := by
    intro l hl
    rw [← List.toFinset_card_of_nodup hl.2.1]
    apply Finset.card_le_card
    intro u hu
    exact hl.2.2 u (List.mem_toFinset.mp hu)
  have find : ∀ l : List ℕ, a ∈ l → b ∈ l → ∀ u, FactGenerated (F : Set Fact) a b u → u ∉ l →
      ∃ x y z, Fact.rem x y z ∈ F ∧ x ∈ l ∧ y ∈ l ∧ z ∉ l := by
    intro l ha hb u hu
    induction hu with
    | left => intro h; exact absurd ha h
    | right => intro h; exact absurd hb h
    | @step x y z hF hx hy ihx ihy =>
      intro hz
      by_cases h1 : x ∈ l
      · by_cases h2 : y ∈ l
        · exact ⟨x, y, z, hF, h1, h2, hz⟩
        · exact ihy h2
      · exact ihx h1
  have main : ∀ n, ∀ l, Inv l → Zs.card - (l.drop 2).length = n →
      ∃ l' : List ℕ, IsDerivation a b l' ∧ (∀ u, FactGenerated (F : Set Fact) a b u → u ∈ l') ∧
        l'.length ≤ (F.filter (fun e => e.isRem = true)).card + 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro l hl hn
      have h2 := hl.1.two_le_length
      have hl1 : l.length = (l.drop 2).length + 2 := by rw [List.length_drop]; omega
      by_cases hall : ∀ u, FactGenerated (F : Set Fact) a b u → u ∈ l
      · refine ⟨l, hl.1, hall, ?_⟩
        have := hlen l hl
        omega
      · push_neg at hall
        obtain ⟨u, hu, hul⟩ := hall
        obtain ⟨hal, hbl⟩ := deriv_mem hl.1
        obtain ⟨x, y, z, hF, hx, hy, hz⟩ := find l hal hbl u hu hul
        have hTz := hT _ hF
        simp only [Fact.IsTrue] at hTz
        have hder : IsDerivation a b (l ++ [z]) := by
          have := hl.1.instruction hx hy (Nat.pos_of_ne_zero hTz.1)
          rwa [hTz.2] at this
        have hdrop : (l ++ [z]).drop 2 = l.drop 2 ++ [z] := List.drop_append_of_le_length h2
        have hInv : Inv (l ++ [z]) := by
          refine ⟨hder, ?_, ?_⟩
          · rw [hdrop, List.nodup_append]
            refine ⟨hl.2.1, List.nodup_singleton z, ?_⟩
            intro u hu v hv
            simp only [List.mem_singleton] at hv
            subst hv
            intro he; subst he
            exact hz (List.mem_of_mem_drop hu)
          · rw [hdrop]
            intro u hu
            rcases List.mem_append.mp hu with hu | hu
            · exact hl.2.2 u hu
            · simp only [List.mem_singleton] at hu
              subst hu
              rw [hZs, Finset.mem_image]
              exact ⟨Fact.rem x y u, Finset.mem_filter.mpr ⟨hF, rfl⟩, rfl⟩
        have hb2 := hlen _ hInv
        rw [hdrop, List.length_append, List.length_singleton] at hb2
        refine ih (Zs.card - ((l ++ [z]).drop 2).length) ?_ (l ++ [z]) hInv rfl
        rw [hdrop, List.length_append, List.length_singleton]
        omega
  refine main _ [a, b] ⟨IsDerivation.inputs, ?_, ?_⟩ rfl
  · simp
  · simp

theorem rem_fact_of_graph {C : Set ℕ} (U : PartialSubstructure (remStructure C))
    (args : Fin 2 → U.carrier) (u : U.carrier)
    (hu : U.str.graph RemSymbol.rem args (Sum.inl u)) :
    Fact.rem (args 0).1 (args 1).1 u.1 ∈ diagram U := by
  refine ⟨(args 0).2, (args 1).2, u.2, ?_⟩
  have e : (![⟨(args 0).1, (args 0).2⟩, ⟨(args 1).1, (args 1).2⟩] : Fin 2 → U.carrier) = args := by
    funext i; fin_cases i <;> rfl
  rw [e]
  exact hu

theorem not_graph_eq {C : Set ℕ} (U : PartialSubstructure (remStructure C)) (c : C)
    (args : Fin 1 → U.carrier) (u : U.carrier)
    (hu : U.str.graph (RemSymbol.eq c) args (Sum.inl u)) : False := by
  have := U.incl (RemSymbol.eq c) args (Sum.inl u) hu
  cases this

theorem part1 (C : Set ℕ) (a b : ℕ) (F : Finset Fact) (hT : ∀ e ∈ F, e.IsTrue)
    (hL : ∀ e ∈ F, e.InLanguage C)
    (hG : ∀ e ∈ F, ∀ u ∈ e.numbers, FactGenerated (F : Set Fact) a b u) :
      ∃ U : PartialSubstructure (remStructure C),
        U.carrier = factUniverse (F : Set Fact) a b ∧ U.carrier.Finite ∧
        (∃ x' : Fin 2 → U.carrier, Subtype.val ∘ x' = ![a, b] ∧
          ∀ u, Generated U.str x' u) ∧
        diagram U = (F : Set Fact) ∧
        (∀ π : ℕ → ℕ, (∀ e ∈ F, (e.map π).IsTrue) ↔
          IsHom U.str (remStructure C) (fun u : U.carrier => π u)) ∧
        (∀ ρ : U.carrier → ℕ, IsHom U.str (remStructure C) ρ →
          ∃ π : ℕ → ℕ, (∀ u : U.carrier, π u = ρ u) ∧ ∀ e ∈ F, (e.map π).IsTrue) ∧
        (∀ u ∈ U.carrier, ∃ l : List ℕ, IsDerivation a b l ∧ u ∈ l ∧
          l.length ≤ (F.filter (fun e => e.isRem = true)).card + 2) := by
  classical
  have hT' : ∀ e ∈ (F : Set Fact), e.IsTrue := fun e he => hT e (Finset.mem_coe.mp he)
  set U := mkU C (F : Set Fact) a b hT' with hU
  have ha : a ∈ factUniverse (F : Set Fact) a b := Or.inl (Or.inl rfl)
  have hb : b ∈ factUniverse (F : Set Fact) a b := Or.inl (Or.inr rfl)
  have hgenAll : ∀ u ∈ factUniverse (F : Set Fact) a b, FactGenerated (F : Set Fact) a b u := by
    intro u hu
    rcases hu with hu | hu
    · rcases hu with rfl | hu
      · exact FactGenerated.left
      · rw [Set.mem_singleton_iff] at hu; subst hu; exact FactGenerated.right
    · rw [Set.mem_iUnion₂] at hu
      obtain ⟨e, he, hue⟩ := hu
      exact hG e (Finset.mem_coe.mp he) u hue
  have hiff : ∀ π : ℕ → ℕ, (∀ e ∈ F, (e.map π).IsTrue) ↔
      IsHom U.str (remStructure C) (fun u : U.carrier => π u) := by
    intro π
    constructor
    · intro hF
      rintro (_ | c) x w hw
      · obtain ⟨z, rfl, h1⟩ := hw
        have e1 := hF _ h1
        simp only [Fact.map, Fact.IsTrue] at e1
        exact ⟨e1.1, congrArg Sum.inl e1.2.symm⟩
      · obtain ⟨v, rfl, h1⟩ := hw
        have e1 := hF _ h1
        simp only [Fact.map, Fact.IsTrue] at e1
        exact congrArg Sum.inr e1
    · intro hhom e he
      rcases e with ⟨x, y, z⟩ | ⟨c, x, v⟩
      · obtain ⟨hx, hy, hz⟩ := mem_univ_of_rem (a := a) (b := b) (Finset.mem_coe.mpr he)
        have := hhom RemSymbol.rem (![⟨x, hx⟩, ⟨y, hy⟩] : Fin 2 → U.carrier)
          (Sum.inl ⟨z, hz⟩) ⟨⟨z, hz⟩, rfl, he⟩
        obtain ⟨h1, h2⟩ := this
        simp only [Fact.map, Fact.IsTrue]
        exact ⟨h1, (Sum.inl.inj h2).symm⟩
      · have hc : c ∈ C := hL _ he
        have hx := mem_univ_of_test (a := a) (b := b) (Finset.mem_coe.mpr he)
        have := hhom (RemSymbol.eq ⟨c, hc⟩) (![⟨x, hx⟩] : Fin 1 → U.carrier)
          (Sum.inr v) ⟨v, rfl, he⟩
        simp only [Fact.map, Fact.IsTrue]
        exact Sum.inr.inj this
  refine ⟨U, rfl, ?_, ?_, ?_, hiff, ?_, ?_⟩
  · -- finite
    show (factUniverse (F : Set Fact) a b).Finite
    refine (Set.toFinite {a, b}).union (F.finite_toSet.biUnion fun e _ => ?_)
    rcases e with ⟨x, y, z⟩ | ⟨c, x, v⟩
    · simp only [Fact.numbers]; exact Set.toFinite _
    · simp only [Fact.numbers]; exact Set.toFinite _
  · -- generated
    let x' : Fin 2 → U.carrier := ![⟨a, ha⟩, ⟨b, hb⟩]
    have gen_of : ∀ u, FactGenerated (F : Set Fact) a b u →
        ∀ hu : u ∈ factUniverse (F : Set Fact) a b, Generated U.str x' ⟨u, hu⟩ := by
      intro u hgen
      induction hgen with
      | left => intro _; exact Generated.input 0
      | right => intro _; exact Generated.input 1
      | @step x y z hF hx hy ihx ihy =>
        intro hu
        obtain ⟨hxm, hym, _⟩ := mem_univ_of_rem (a := a) (b := b) hF
        exact Generated.step (𝓐 := U.str) (x := x') RemSymbol.rem
          (![⟨x, hxm⟩, ⟨y, hym⟩] : Fin 2 → U.carrier) ⟨z, hu⟩
          (Fin.forall_fin_two.mpr ⟨ihx hxm, ihy hym⟩) ⟨⟨z, hu⟩, rfl, hF⟩
    refine ⟨x', ?_, ?_⟩
    · funext i; fin_cases i <;> rfl
    · intro u
      exact gen_of u.1 (hgenAll u.1 u.2) u.2
  · -- diagram
    ext e
    rcases e with ⟨x, y, z⟩ | ⟨c, x, v⟩
    · constructor
      · rintro ⟨hx, hy, hz, z', hz', hF⟩
        cases hz'
        exact hF
      · intro hF
        obtain ⟨hx, hy, hz⟩ := mem_univ_of_rem (a := a) (b := b) hF
        exact ⟨hx, hy, hz, ⟨z, hz⟩, rfl, hF⟩
    · constructor
      · rintro ⟨hc, hx, v', hv', hF⟩
        cases hv'
        exact hF
      · intro hF
        have hc : c ∈ C := hL _ (Finset.mem_coe.mp hF)
        have hx := mem_univ_of_test (a := a) (b := b) hF
        exact ⟨hc, hx, v, rfl, hF⟩
  · -- extension
    intro ρ hρ
    refine ⟨fun n => if h : n ∈ factUniverse (F : Set Fact) a b then ρ ⟨n, h⟩ else 0, ?_, ?_⟩
    · intro u
      exact dif_pos u.2
    · apply (hiff _).mpr
      convert hρ using 1
      funext u
      exact dif_pos u.2
  · -- derivations
    intro u hu
    obtain ⟨l, hl, hall, hlen⟩ := deriv_sat F a b hT
    exact ⟨l, hl, hall u (hgenAll u hu), hlen⟩

theorem part2 (C : Set ℕ) (hC : C = {0} ∨ C = {0, 1}) (a b : ℕ) :
    ∀ U : PartialSubstructure (remStructure C), U.carrier.Finite →
      (∃ x' : Fin 2 → U.carrier, Subtype.val ∘ x' = ![a, b] ∧ ∀ u, Generated U.str x' u) →
      ∃ F : Finset Fact, diagram U = (F : Set Fact) ∧
        U.carrier = factUniverse (F : Set Fact) a b ∧
        (∀ e ∈ F, e.IsTrue) ∧ (∀ e ∈ F, e.InLanguage C) ∧
        ∀ e ∈ F, ∀ u ∈ e.numbers, FactGenerated (F : Set Fact) a b u := by
  intro U hfin ⟨x', hx', hgen⟩
  have hCfin : C.Finite := by
    rcases hC with rfl | rfl
    · exact Set.toFinite _
    · exact Set.toFinite _
  have hdfin : (diagram U).Finite := by
    apply Set.Finite.subset ((Set.Finite.image (fun p : ℕ × ℕ × ℕ => Fact.rem p.1 p.2.1 p.2.2)
      (hfin.prod (hfin.prod hfin))).union (Set.Finite.image
        (fun p : ℕ × ℕ × Bool => Fact.test p.1 p.2.1 p.2.2)
        (hCfin.prod (hfin.prod (Set.toFinite (Set.univ : Set Bool))))))
    intro e he
    rcases e with ⟨x, y, z⟩ | ⟨c, x, v⟩
    · obtain ⟨hx, hy, hz, _⟩ := he
      exact Or.inl ⟨(x, y, z), ⟨hx, hy, hz⟩, rfl⟩
    · obtain ⟨hc, hx, _⟩ := he
      exact Or.inr ⟨(c, x, v), ⟨hc, hx, trivial⟩, rfl⟩
  have ha : a ∈ U.carrier := by
    have := congrFun hx' 0
    simp only [Function.comp_apply, Matrix.cons_val_zero] at this
    rw [← this]; exact (x' 0).2
  have hb : b ∈ U.carrier := by
    have := congrFun hx' 1
    simp at this
    rw [← this]; exact (x' 1).2
  have hnum : ∀ e ∈ diagram U, ∀ u ∈ e.numbers, u ∈ U.carrier := by
    intro e he u hu
    rcases e with ⟨x, y, z⟩ | ⟨c, x, v⟩
    · obtain ⟨hx, hy, hz, _⟩ := he
      simp only [Fact.numbers, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl <;> assumption
    · obtain ⟨hc, hx, _⟩ := he
      simp only [Fact.numbers, Set.mem_singleton_iff] at hu
      subst hu; exact hx
  have hFG : ∀ v : U.carrier, Generated U.str x' v → FactGenerated (diagram U) a b v.1 := by
    intro v hv
    induction hv with
    | input i =>
      have := congrFun hx' i
      simp only [Function.comp_apply] at this
      rw [this]
      fin_cases i
      · exact FactGenerated.left
      · exact FactGenerated.right
    | step φ args u hargs hu ih =>
      rcases φ with _ | c
      · exact FactGenerated.step (rem_fact_of_graph U args u hu) (ih (0 : Fin 2)) (ih (1 : Fin 2))
      · exact (not_graph_eq U c args u hu).elim
  refine ⟨hdfin.toFinset, (Set.Finite.coe_toFinset hdfin).symm, ?_, ?_, ?_, ?_⟩
  · rw [Set.Finite.coe_toFinset]
    apply Set.Subset.antisymm
    · intro u hu
      have hfg : FactGenerated (diagram U) a b u := hFG ⟨u, hu⟩ (hgen ⟨u, hu⟩)
      clear hu
      induction hfg with
      | left => exact Or.inl (Or.inl rfl)
      | right => exact Or.inl (Or.inr rfl)
      | @step x y z hF _ _ _ _ =>
        right; exact Set.mem_biUnion hF (by simp [Fact.numbers])
    · intro u hu
      rcases hu with hu | hu
      · rcases hu with rfl | hu
        · exact ha
        · rw [Set.mem_singleton_iff] at hu; subst hu; exact hb
      · rw [Set.mem_iUnion₂] at hu
        obtain ⟨e, he, hue⟩ := hu
        exact hnum e he u hue
  · intro e he
    rw [Set.Finite.mem_toFinset] at he
    rcases e with ⟨x, y, z⟩ | ⟨c, x, v⟩
    · obtain ⟨hx, hy, hz, hg⟩ := he
      have := U.incl RemSymbol.rem _ _ hg
      obtain ⟨h1, h2⟩ := this
      exact ⟨h1, (Sum.inl.inj h2).symm⟩
    · obtain ⟨hc, hx, hg⟩ := he
      have := U.incl (RemSymbol.eq ⟨c, hc⟩) _ _ hg
      exact Sum.inr.inj this
  · intro e he
    rw [Set.Finite.mem_toFinset] at he
    rcases e with ⟨x, y, z⟩ | ⟨c, x, v⟩
    · trivial
    · obtain ⟨hc, _, _⟩ := he
      exact hc
  · intro e he u hu
    rw [Set.Finite.mem_toFinset] at he
    rw [Set.Finite.coe_toFinset]
    have hu' := hnum e he u hu
    exact hFG ⟨u, hu'⟩ (hgen ⟨u, hu'⟩)

end L6Aux

open L6Aux in
theorem solution (C : Set ℕ) (hC : C = {0} ∨ C = {0, 1}) (a b : ℕ) :
    (∀ F : Finset Fact, (∀ e ∈ F, e.IsTrue) → (∀ e ∈ F, e.InLanguage C) →
      (∀ e ∈ F, ∀ u ∈ e.numbers, FactGenerated (F : Set Fact) a b u) →
      ∃ U : PartialSubstructure (remStructure C),
        U.carrier = factUniverse (F : Set Fact) a b ∧ U.carrier.Finite ∧
        (∃ x' : Fin 2 → U.carrier, Subtype.val ∘ x' = ![a, b] ∧
          ∀ u, Generated U.str x' u) ∧
        diagram U = (F : Set Fact) ∧
        (∀ π : ℕ → ℕ, (∀ e ∈ F, (e.map π).IsTrue) ↔
          IsHom U.str (remStructure C) (fun u : U.carrier => π u)) ∧
        (∀ ρ : U.carrier → ℕ, IsHom U.str (remStructure C) ρ →
          ∃ π : ℕ → ℕ, (∀ u : U.carrier, π u = ρ u) ∧ ∀ e ∈ F, (e.map π).IsTrue) ∧
        (∀ u ∈ U.carrier, ∃ l : List ℕ, IsDerivation a b l ∧ u ∈ l ∧
          l.length ≤ (F.filter (fun e => e.isRem = true)).card + 2)) ∧
    (∀ U : PartialSubstructure (remStructure C), U.carrier.Finite →
      (∃ x' : Fin 2 → U.carrier, Subtype.val ∘ x' = ![a, b] ∧ ∀ u, Generated U.str x' u) →
      ∃ F : Finset Fact, diagram U = (F : Set Fact) ∧
        U.carrier = factUniverse (F : Set Fact) a b ∧
        (∀ e ∈ F, e.IsTrue) ∧ (∀ e ∈ F, e.InLanguage C) ∧
        ∀ e ∈ F, ∀ u ∈ e.numbers, FactGenerated (F : Set Fact) a b u) :=
  ⟨fun F hT hL hG => part1 C a b F hT hL hG, part2 C hC a b⟩
