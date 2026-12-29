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

namespace L7Aux

open L6Aux

theorem rs_rem {C : Set ℕ} (x : Fin 2 → ℕ) (w : ℕ ⊕ Bool) :
    (remStructure C).graph RemSymbol.rem x w ↔ x 1 ≠ 0 ∧ w = Sum.inl (x 0 % x 1) := Iff.rfl

theorem rs_eq {C : Set ℕ} (c : C) (x : Fin 1 → ℕ) (w : ℕ ⊕ Bool) :
    (remStructure C).graph (RemSymbol.eq c) x w ↔ w = Sum.inr (decide (x 0 = (c : ℕ))) :=
  Iff.rfl

def toFin2 {C : Set ℕ} {K : Type}
    (x : Fin ((remVocabulary C).arity (RemSymbol.rem : RemSymbol C)) → K) : Fin 2 → K := x

def outv {K : Set ℕ} : K ⊕ Bool → ℕ
  | Sum.inl z => z.1
  | Sum.inr _ => 0

theorem calls_eq {C : Set ℕ} (U : PartialSubstructure (remStructure C)) :
    U.calls (RemSymbol.rem : RemSymbol C) = (diagram U ∩ {e | e.isRem = true}).encard := by
  unfold PartialSubstructure.calls
  let g : (Fin ((remVocabulary C).arity (RemSymbol.rem : RemSymbol C)) → U.carrier) ×
      (U.carrier ⊕ Bool) → Fact :=
    fun e => Fact.rem (toFin2 e.1 0).1 (toFin2 e.1 1).1 (outv e.2)
  have hw : ∀ e ∈ {e : (Fin ((remVocabulary C).arity (RemSymbol.rem : RemSymbol C)) →
      U.carrier) × (U.carrier ⊕ Bool) | U.str.graph RemSymbol.rem e.1 e.2},
      ∃ z, e.2 = Sum.inl z := by
    rintro ⟨x, w⟩ he
    have hi := U.incl _ _ _ he
    obtain ⟨_, h2⟩ := hi
    rcases w with z | v
    · exact ⟨z, rfl⟩
    · simp at h2
  have hinj : Set.InjOn g {e : (Fin ((remVocabulary C).arity (RemSymbol.rem : RemSymbol C)) →
      U.carrier) × (U.carrier ⊕ Bool) | U.str.graph RemSymbol.rem e.1 e.2} := by
    rintro ⟨x1, w1⟩ he1 ⟨x2, w2⟩ he2 heq
    obtain ⟨z1, hz1⟩ := hw _ he1
    obtain ⟨z2, hz2⟩ := hw _ he2
    simp only at hz1 hz2
    subst hz1 hz2
    simp only [g, outv, Fact.rem.injEq] at heq
    obtain ⟨h0, h1, h2⟩ := heq
    have hx : toFin2 x1 = toFin2 x2 :=
      funext (Fin.forall_fin_two.mpr ⟨Subtype.ext h0, Subtype.ext h1⟩)
    have hz : z1 = z2 := Subtype.ext h2
    subst hz
    exact Prod.ext hx rfl
  have himg : g '' {e : (Fin ((remVocabulary C).arity (RemSymbol.rem : RemSymbol C)) →
      U.carrier) × (U.carrier ⊕ Bool) | U.str.graph RemSymbol.rem e.1 e.2} =
      diagram U ∩ {e | e.isRem = true} := by
    ext e
    constructor
    · rintro ⟨⟨x, w⟩, he, rfl⟩
      obtain ⟨z, hz⟩ := hw _ he
      simp only at hz
      subst hz
      exact ⟨rem_fact_of_graph U (toFin2 x) z he, rfl⟩
    · rintro ⟨he, hrem⟩
      rcases e with ⟨x, y, z⟩ | ⟨c, x, v⟩
      · obtain ⟨hx, hy, hz, hg⟩ := he
        exact ⟨((![⟨x, hx⟩, ⟨y, hy⟩] : Fin 2 → U.carrier), Sum.inl ⟨z, hz⟩), hg, rfl⟩
      · simp [Fact.isRem] at hrem
  rw [← himg, hinj.encard_image]

theorem encard_filter (F : Finset Fact) :
    ((F : Set Fact) ∩ {e | e.isRem = true}).encard =
      ((F.filter (fun e => e.isRem = true)).card : ℕ∞) := by
  rw [← Set.encard_coe_eq_coe_finsetCard]
  congr 1
  ext e
  simp

theorem fg_mono {F F' : Set Fact} {a b u : ℕ} (h : F ⊆ F') (hu : FactGenerated F a b u) :
    FactGenerated F' a b u := by
  induction hu with
  | left => exact FactGenerated.left
  | right => exact FactGenerated.right
  | step hF _ _ ihx ihy => exact FactGenerated.step (h hF) ihx ihy

theorem gcd_dvd_of_pres {F : Set Fact} {a b u : ℕ} (π : ℕ → ℕ)
    (hp : ∀ e ∈ F, (e.map π).IsTrue) (hu : FactGenerated F a b u) :
    Nat.gcd (π a) (π b) ∣ π u := by
  induction hu with
  | left => exact Nat.gcd_dvd_left _ _
  | right => exact Nat.gcd_dvd_right _ _
  | @step x y z hF _ _ ihx ihy =>
    have h := hp _ hF
    simp only [Fact.map, Fact.IsTrue] at h
    rw [← h.2]
    exact (Nat.dvd_mod_iff ihy).mpr ihx

theorem G_le {a b : ℕ} {l : List ℕ} (hl : IsDerivation a b l) (hg : Nat.gcd a b ∈ l) :
    G a b + 2 ≤ l.length := by
  classical
  have h2 := hl.two_le_length
  have : G a b ≤ l.length - 2 := by
    unfold G
    exact Nat.find_min' _ ⟨l, hl, by omega, hg⟩
  omega

theorem G_spec (a b : ℕ) :
    ∃ l, IsDerivation a b l ∧ l.length = G a b + 2 ∧ Nat.gcd a b ∈ l := by
  classical
  unfold G
  exact Nat.find_spec (exists_derivation_gcd a b)

theorem deriv_facts {a b : ℕ} {l : List ℕ} (hl : IsDerivation a b l) :
    ∃ F : Finset Fact, (∀ e ∈ F, e.IsTrue ∧ e.isRem = true) ∧ F.card + 2 ≤ l.length ∧
      (∀ u ∈ l, FactGenerated (F : Set Fact) a b u) ∧ (∀ e ∈ F, ∀ u ∈ e.numbers, u ∈ l) := by
  classical
  induction hl with
  | inputs =>
    refine ⟨∅, by simp, by simp, ?_, by simp⟩
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact FactGenerated.left
    · exact FactGenerated.right
  | @instruction l x y hl hx hy hpos ih =>
    obtain ⟨F, hF1, hF2, hF3, hF4⟩ := ih
    have hsub : (F : Set Fact) ⊆ ↑(insert (Fact.rem x y (x % y)) F) := by
      intro e he
      exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp he))
    refine ⟨insert (Fact.rem x y (x % y)) F, ?_, ?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact ⟨⟨hpos.ne', rfl⟩, rfl⟩
      · exact hF1 e he
    · have := Finset.card_insert_le (Fact.rem x y (x % y)) F
      simp only [List.length_append, List.length_singleton]
      omega
    · intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact fg_mono hsub (hF3 u hu)
      · simp only [List.mem_singleton] at hu
        subst hu
        exact FactGenerated.step (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
          (fg_mono hsub (hF3 x hx)) (fg_mono hsub (hF3 y hy))
    · intro e he u hu
      rcases Finset.mem_insert.mp he with rfl | he
      · simp only [Fact.numbers, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
        rcases hu with rfl | rfl | rfl
        · exact List.mem_append_left _ hx
        · exact List.mem_append_left _ hy
        · simp
      · exact List.mem_append_left _ (hF4 e he u hu)

theorem cert_of_facts (C : Set ℕ) (a b : ℕ) (F : Finset Fact) (hT : ∀ e ∈ F, e.IsTrue)
    (hL : ∀ e ∈ F, e.InLanguage C)
    (hG : ∀ e ∈ F, ∀ u ∈ e.numbers, FactGenerated (F : Set Fact) a b u)
    (f : (Fin 2 → ℕ) → ℕ ⊕ Bool) (w0 : ℕ ⊕ Bool) (hw0 : f ![a, b] = w0)
    (hw0mem : ∀ z, w0 = Sum.inl z → z ∈ factUniverse (F : Set Fact) a b)
    (hpres : ∀ π : ℕ → ℕ, (∀ e ∈ F, (e.map π).IsTrue) → f ![π a, π b] = Sum.map π id w0) :
    intrinsicCalls (remStructure C) (RemSymbol.rem : RemSymbol C) f ![a, b] ≤
      ((F.filter (fun e => e.isRem = true)).card : ℕ∞) := by
  obtain ⟨U, hcar, hfin, ⟨x', hx', hgen⟩, hdiag, _, hext, _⟩ := part1 C a b F hT hL hG
  have hx0 : (x' 0).1 = a := by have := congrFun hx' 0; simpa using this
  have hx1 : (x' 1).1 = b := by have := congrFun hx' 1; simpa using this
  have hcomp : ∀ (π : U.carrier → ℕ) (π' : ℕ → ℕ), (∀ u : U.carrier, π' u = π u) →
      π ∘ x' = ![π' a, π' b] := by
    intro π π' hπ'
    funext i
    fin_cases i
    · simp only [Function.comp_apply, Fin.zero_eta, Matrix.cons_val_zero]
      rw [← hπ', hx0]
    · simp only [Function.comp_apply, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [← hπ', hx1]
  have hcert : IsCertificate U f ![a, b] := by
    rcases w0 with z | v
    · have hz : z ∈ U.carrier := by rw [hcar]; exact hw0mem z rfl
      refine ⟨hfin, x', Sum.inl ⟨z, hz⟩, hx', hgen, by rw [hw0]; rfl, ?_⟩
      intro π hπ
      obtain ⟨π', hπ'1, hπ'2⟩ := hext π hπ
      rw [hcomp π π' hπ'1, hpres π' hπ'2]
      simp only [Sum.map_inl]
      rw [← hπ'1]
    · refine ⟨hfin, x', Sum.inr v, hx', hgen, by rw [hw0]; rfl, ?_⟩
      intro π hπ
      obtain ⟨π', hπ'1, hπ'2⟩ := hext π hπ
      rw [hcomp π π' hπ'1, hpres π' hπ'2]
      rfl
  calc intrinsicCalls (remStructure C) (RemSymbol.rem : RemSymbol C) f ![a, b]
      ≤ U.calls (RemSymbol.rem : RemSymbol C) := iInf₂_le U hcert
    _ = ((F.filter (fun e => e.isRem = true)).card : ℕ∞) := by
      rw [calls_eq, hdiag, encard_filter]

theorem lower (C : Set ℕ) (hC : C = {0} ∨ C = {0, 1}) (a b : ℕ) (f : (Fin 2 → ℕ) → ℕ ⊕ Bool)
    (hmem : ∀ U : PartialSubstructure (remStructure C), IsCertificate U f ![a, b] →
      Nat.gcd a b ∈ U.carrier) :
    (G a b : ℕ∞) ≤ intrinsicCalls (remStructure C) (RemSymbol.rem : RemSymbol C) f ![a, b] := by
  apply le_iInf₂
  intro U hU
  have hg := hmem U hU
  obtain ⟨hfin, x', w, hx', hgen, _, _⟩ := hU
  obtain ⟨F, hdiag, hcar, hT, hL, hG⟩ := part2 C hC a b U hfin ⟨x', hx', hgen⟩
  obtain ⟨l, hl, hall, hlen⟩ := deriv_sat F a b hT
  have hgl : Nat.gcd a b ∈ l := by
    apply hall
    rw [hcar] at hg
    rcases hg with hg | hg
    · rcases hg with h | h
      · rw [h]; exact FactGenerated.left
      · rw [Set.mem_singleton_iff] at h; rw [h]; exact FactGenerated.right
    · rw [Set.mem_iUnion₂] at hg
      obtain ⟨e, he, hue⟩ := hg
      exact hG e (Finset.mem_coe.mp he) _ hue
  have h1 := G_le hl hgl
  rw [calls_eq, hdiag, encard_filter]
  exact_mod_cast (by omega : G a b ≤ (F.filter (fun e => e.isRem = true)).card)

theorem gcd_mem {C : Set ℕ} (a b : ℕ) (U : PartialSubstructure (remStructure C))
    (hU : IsCertificate U gcdFn ![a, b]) : Nat.gcd a b ∈ U.carrier := by
  obtain ⟨_, x', w, _, _, hw, _⟩ := hU
  rcases w with u | bb
  · simp [gcdFn] at hw
    rw [← hw]; exact u.2
  · simp [gcdFn] at hw

theorem incl_rem {C : Set ℕ} (U : PartialSubstructure (remStructure C))
    (args : Fin 2 → U.carrier) (w : U.carrier ⊕ Bool) (h : U.str.graph RemSymbol.rem args w) :
    ∃ z : U.carrier, w = Sum.inl z ∧ (args 1).1 ≠ 0 ∧ z.1 = (args 0).1 % (args 1).1 := by
  have hi := U.incl _ _ _ h
  obtain ⟨h1, h2⟩ := hi
  rcases w with z | v
  · refine ⟨z, rfl, h1, ?_⟩
    have h2' : Sum.map Subtype.val id (Sum.inl z) = Sum.inl ((args 0).1 % (args 1).1) := h2
    exact Sum.inl.inj h2'
  · simp at h2

theorem incl_eq {C : Set ℕ} (U : PartialSubstructure (remStructure C)) (c : C)
    (args : Fin 1 → U.carrier) (w : U.carrier ⊕ Bool)
    (h : U.str.graph (RemSymbol.eq c) args w) :
    ∃ v : Bool, w = Sum.inr v ∧ v = decide ((args 0).1 = c.1) := by
  have hi := U.incl _ _ _ h
  rcases w with z | v
  · have hi' : Sum.map Subtype.val id (Sum.inl z) =
        Sum.inr (decide ((args 0).1 = c.1)) := hi
    simp at hi'
  · have hi' : Sum.map Subtype.val id (Sum.inr v) =
        Sum.inr (decide ((args 0).1 = c.1)) := hi
    exact ⟨v, rfl, Sum.inr.inj hi'⟩

theorem hom_of {C : Set ℕ} (U : PartialSubstructure (remStructure C)) (π : U.carrier → ℕ)
    (hrem : ∀ (args : Fin 2 → U.carrier) (z : U.carrier), (args 1).1 ≠ 0 →
      z.1 = (args 0).1 % (args 1).1 → π (args 1) ≠ 0 ∧ π z = π (args 0) % π (args 1))
    (heq : ∀ (c : C) (x : U.carrier), π x = c.1 ↔ x.1 = c.1) :
    IsHom U.str (remStructure C) π := by
  intro φ args w hw
  rcases φ with _ | c
  · obtain ⟨z, rfl, h1, h2⟩ := incl_rem U args w hw
    obtain ⟨k1, k2⟩ := hrem args z h1 h2
    exact ⟨k1, congrArg Sum.inl k2⟩
  · obtain ⟨v, rfl, hv⟩ := incl_eq U c args w hw
    exact congrArg Sum.inr (hv.trans (decide_eq_decide.mpr (heq c _).symm))

theorem one_mem (a b : ℕ) (U : PartialSubstructure (remStructure ({0, 1} : Set ℕ)))
    (hU : IsCertificate U coprimeRel ![a, b]) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : Nat.gcd a b = 1) : 1 ∈ U.carrier := by
  by_contra h1
  have hne : ∀ u : U.carrier, u.1 ≠ 1 := fun u hu => h1 (by have := u.2; rwa [hu] at this)
  obtain ⟨_, x', w, hx', _, hw, hhom⟩ := hU
  have hπ : IsHom U.str (remStructure ({0, 1} : Set ℕ)) (fun u => 2 * u.1) := by
    apply hom_of
    · intro args z h1 h2
      refine ⟨?_, ?_⟩
      · show 2 * (args 1).1 ≠ 0
        omega
      · show 2 * z.1 = 2 * (args 0).1 % (2 * (args 1).1)
        rw [h2, Nat.mul_mod_mul_left]
    · intro c x
      show 2 * x.1 = c.1 ↔ x.1 = c.1
      have hc := c.2
      have hx := hne x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
      rcases hc with hc | hc
      · rw [hc]; constructor <;> intro h <;> omega
      · rw [hc]; constructor <;> intro h <;> omega
  have h2 := hhom _ hπ
  have hx0 : (x' 0).1 = a := by have := congrFun hx' 0; simpa using this
  have hx1 : (x' 1).1 = b := by have := congrFun hx' 1; simpa using this
  rcases w with u | bb
  · simp [coprimeRel] at hw
  · have hbb : bb = true := by
      simp [coprimeRel] at hw
      rw [hw]; simp [hab]; omega
    subst hbb
    simp only [coprimeRel, Function.comp_apply, Sum.map_inr, id, Sum.inr.injEq,
      decide_eq_true_eq] at h2
    rw [hx0, hx1, Nat.gcd_mul_left, hab] at h2
    omega

theorem upper_gcd (C : Set ℕ) (h0 : (0:ℕ) ∈ C) (a b : ℕ) (hab : (a, b) ≠ (0, 0)) :
    intrinsicCalls (remStructure C) (RemSymbol.rem : RemSymbol C) gcdFn ![a, b] ≤
      (G a b : ℕ∞) + 2 := by
  classical
  obtain ⟨l, hl, hlen, hgl⟩ := G_spec a b
  obtain ⟨Fl, hF1, hF2, hF3, hF4⟩ := deriv_facts hl
  obtain ⟨hal, hbl⟩ := deriv_mem hl
  have hg0 : Nat.gcd a b ≠ 0 := by
    intro h
    rw [Nat.gcd_eq_zero_iff] at h
    exact hab (by rw [h.1, h.2])
  let F := insert (Fact.rem a (Nat.gcd a b) 0) (insert (Fact.rem b (Nat.gcd a b) 0)
    (insert (Fact.test 0 0 true) Fl))
  have hmF : ∀ e, e ∈ F ↔ e = Fact.rem a (Nat.gcd a b) 0 ∨ e = Fact.rem b (Nat.gcd a b) 0 ∨
      e = Fact.test 0 0 true ∨ e ∈ Fl := by
    intro e; simp only [F, Finset.mem_insert]
  have hsub : (Fl : Set Fact) ⊆ (F : Set Fact) := by
    intro e he
    exact Finset.mem_coe.mpr ((hmF e).mpr (Or.inr (Or.inr (Or.inr (Finset.mem_coe.mp he)))))
  have hgen_l : ∀ u ∈ l, FactGenerated (F : Set Fact) a b u :=
    fun u hu => fg_mono hsub (hF3 u hu)
  have hm1 : Fact.rem a (Nat.gcd a b) 0 ∈ F := (hmF _).mpr (Or.inl rfl)
  have hm2 : Fact.rem b (Nat.gcd a b) 0 ∈ F := (hmF _).mpr (Or.inr (Or.inl rfl))
  have hm3 : Fact.test 0 0 true ∈ F := (hmF _).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hgen0 : FactGenerated (F : Set Fact) a b 0 :=
    FactGenerated.step (Finset.mem_coe.mpr hm1) (hgen_l a hal) (hgen_l _ hgl)
  have hT : ∀ e ∈ F, e.IsTrue := by
    intro e he
    rcases (hmF e).mp he with rfl | rfl | rfl | he
    · exact ⟨hg0, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left a b)⟩
    · exact ⟨hg0, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right a b)⟩
    · simp [Fact.IsTrue]
    · exact (hF1 e he).1
  have hL : ∀ e ∈ F, e.InLanguage C := by
    intro e he
    rcases (hmF e).mp he with rfl | rfl | rfl | he
    · trivial
    · trivial
    · exact h0
    · have := (hF1 e he).2
      rcases e with ⟨x, y, z⟩ | ⟨c, x, v⟩
      · trivial
      · simp [Fact.isRem] at this
  have hG : ∀ e ∈ F, ∀ u ∈ e.numbers, FactGenerated (F : Set Fact) a b u := by
    intro e he u hu
    rcases (hmF e).mp he with rfl | rfl | rfl | he
    · simp only [Fact.numbers, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · exact hgen_l _ hal
      · exact hgen_l _ hgl
      · exact hgen0
    · simp only [Fact.numbers, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · exact hgen_l _ hbl
      · exact hgen_l _ hgl
      · exact hgen0
    · simp only [Fact.numbers, Set.mem_singleton_iff] at hu
      rw [hu]; exact hgen0
    · exact hgen_l u (hF4 e he u hu)
  have key := cert_of_facts C a b F hT hL hG gcdFn (Sum.inl (Nat.gcd a b)) rfl ?mem ?pres
  · refine key.trans ?_
    have hcard : (F.filter (fun e => e.isRem = true)).card ≤ Fl.card + 2 := by
      have hs : F.filter (fun e => e.isRem = true) ⊆
          insert (Fact.rem a (Nat.gcd a b) 0) (insert (Fact.rem b (Nat.gcd a b) 0) Fl) := by
        intro e he
        rw [Finset.mem_filter] at he
        rcases (hmF e).mp he.1 with rfl | rfl | rfl | h
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · simp [Fact.isRem] at he
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
      calc _ ≤ _ := Finset.card_le_card hs
        _ ≤ (insert (Fact.rem b (Nat.gcd a b) 0) Fl).card + 1 := Finset.card_insert_le _ _
        _ ≤ Fl.card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
    have : (F.filter (fun e => e.isRem = true)).card ≤ G a b + 2 := by omega
    exact_mod_cast this
  case mem =>
    intro z hz
    simp only [Sum.inl.injEq] at hz
    subst hz
    exact (mem_univ_of_rem (a := a) (b := b) (Finset.mem_coe.mpr hm1)).2.1
  case pres =>
    intro π hπ
    have hp : ∀ e ∈ (F : Set Fact), (e.map π).IsTrue := fun e he => hπ e (Finset.mem_coe.mp he)
    have h1 := gcd_dvd_of_pres π hp (hgen_l _ hgl)
    have ha' := hπ _ hm1
    have hb' := hπ _ hm2
    have h0' := hπ _ hm3
    simp only [Fact.map, Fact.IsTrue] at ha' hb' h0'
    have hπ0 : π 0 = 0 := by simpa using h0'.symm
    have hda : π (Nat.gcd a b) ∣ π a := Nat.dvd_of_mod_eq_zero (by rw [ha'.2, hπ0])
    have hdb : π (Nat.gcd a b) ∣ π b := Nat.dvd_of_mod_eq_zero (by rw [hb'.2, hπ0])
    have : Nat.gcd (π a) (π b) = π (Nat.gcd a b) := Nat.dvd_antisymm h1 (Nat.dvd_gcd hda hdb)
    simp [gcdFn, this]

theorem upper_cop (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : Nat.gcd a b = 1) :
    intrinsicCalls (remStructure ({0, 1} : Set ℕ)) (RemSymbol.rem : RemSymbol ({0, 1} : Set ℕ))
      coprimeRel ![a, b] ≤ (G a b : ℕ∞) := by
  classical
  obtain ⟨l, hl, hlen, hgl⟩ := G_spec a b
  rw [hab] at hgl
  obtain ⟨Fl, hF1, hF2, hF3, hF4⟩ := deriv_facts hl
  obtain ⟨hal, hbl⟩ := deriv_mem hl
  let F := insert (Fact.test 1 1 true) (insert (Fact.test 0 a false)
    (insert (Fact.test 0 b false) Fl))
  have hmF : ∀ e, e ∈ F ↔ e = Fact.test 1 1 true ∨ e = Fact.test 0 a false ∨
      e = Fact.test 0 b false ∨ e ∈ Fl := by
    intro e; simp only [F, Finset.mem_insert]
  have hsub : (Fl : Set Fact) ⊆ (F : Set Fact) := by
    intro e he
    exact Finset.mem_coe.mpr ((hmF e).mpr (Or.inr (Or.inr (Or.inr (Finset.mem_coe.mp he)))))
  have hgen_l : ∀ u ∈ l, FactGenerated (F : Set Fact) a b u :=
    fun u hu => fg_mono hsub (hF3 u hu)
  have hm1 : Fact.test 1 1 true ∈ F := (hmF _).mpr (Or.inl rfl)
  have hm2 : Fact.test 0 a false ∈ F := (hmF _).mpr (Or.inr (Or.inl rfl))
  have hm3 : Fact.test 0 b false ∈ F := (hmF _).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hT : ∀ e ∈ F, e.IsTrue := by
    intro e he
    rcases (hmF e).mp he with rfl | rfl | rfl | he
    · simp [Fact.IsTrue]
    · simp [Fact.IsTrue]; omega
    · simp [Fact.IsTrue]; omega
    · exact (hF1 e he).1
  have hL : ∀ e ∈ F, e.InLanguage ({0, 1} : Set ℕ) := by
    intro e he
    rcases (hmF e).mp he with rfl | rfl | rfl | he
    · simp [Fact.InLanguage]
    · simp [Fact.InLanguage]
    · simp [Fact.InLanguage]
    · have := (hF1 e he).2
      rcases e with ⟨x, y, z⟩ | ⟨c, x, v⟩
      · trivial
      · simp [Fact.isRem] at this
  have hG : ∀ e ∈ F, ∀ u ∈ e.numbers, FactGenerated (F : Set Fact) a b u := by
    intro e he u hu
    rcases (hmF e).mp he with rfl | rfl | rfl | he
    · simp only [Fact.numbers, Set.mem_singleton_iff] at hu
      rw [hu]; exact hgen_l _ hgl
    · simp only [Fact.numbers, Set.mem_singleton_iff] at hu
      rw [hu]; exact hgen_l _ hal
    · simp only [Fact.numbers, Set.mem_singleton_iff] at hu
      rw [hu]; exact hgen_l _ hbl
    · exact hgen_l u (hF4 e he u hu)
  have hw0 : coprimeRel ![a, b] = Sum.inr true := by
    simp [coprimeRel, hab]; omega
  have key := cert_of_facts ({0, 1} : Set ℕ) a b F hT hL hG coprimeRel (Sum.inr true) hw0
    (by intro z hz; simp at hz) ?pres
  · refine key.trans ?_
    have hcard : (F.filter (fun e => e.isRem = true)).card ≤ Fl.card := by
      apply Finset.card_le_card
      intro e he
      rw [Finset.mem_filter] at he
      rcases (hmF e).mp he.1 with rfl | rfl | rfl | h
      · simp [Fact.isRem] at he
      · simp [Fact.isRem] at he
      · simp [Fact.isRem] at he
      · exact h
    have : (F.filter (fun e => e.isRem = true)).card ≤ G a b := by omega
    exact_mod_cast this
  case pres =>
    intro π hπ
    have hp : ∀ e ∈ (F : Set Fact), (e.map π).IsTrue := fun e he => hπ e (Finset.mem_coe.mp he)
    have h1 := gcd_dvd_of_pres π hp (hgen_l _ hgl)
    have e1 := hπ _ hm1
    have e2 := hπ _ hm2
    have e3 := hπ _ hm3
    simp only [Fact.map, Fact.IsTrue] at e1 e2 e3
    have hπ1 : π 1 = 1 := by simpa using e1.symm
    have hπa : π a ≠ 0 := by simpa using e2.symm
    have hπb : π b ≠ 0 := by simpa using e3.symm
    rw [hπ1, Nat.dvd_one] at h1
    simp [coprimeRel, h1]
    omega

end L7Aux

open L7Aux in
theorem solution :
    (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b →
      callsRem Neps coprimeRel a b = (G a b : ℕ∞)) ∧
    (∀ a b : ℕ, (a, b) ≠ (0, 0) →
      ((G a b : ℕ∞) ≤ callsRem N0 gcdFn a b ∧ callsRem N0 gcdFn a b ≤ (G a b : ℕ∞) + 2) ∧
      ((G a b : ℕ∞) ≤ callsRem Neps gcdFn a b ∧
        callsRem Neps gcdFn a b ≤ (G a b : ℕ∞) + 2)) := by
  refine ⟨fun a b ha hb hab => ?_, fun a b hab => ?_⟩
  · have hg : Nat.gcd a b = 1 := hab
    apply le_antisymm
    · exact upper_cop a b ha hb hg
    · exact lower ({0, 1} : Set ℕ) (Or.inr rfl) a b coprimeRel
        (fun U hU => by rw [hg]; exact one_mem a b U hU ha hb hg)
  · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact lower ({0} : Set ℕ) (Or.inl rfl) a b gcdFn (fun U hU => gcd_mem a b U hU)
    · exact upper_gcd ({0} : Set ℕ) (by simp) a b hab
    · exact lower ({0, 1} : Set ℕ) (Or.inr rfl) a b gcdFn (fun U hU => gcd_mem a b U hU)
    · exact upper_gcd ({0, 1} : Set ℕ) (by simp) a b hab
