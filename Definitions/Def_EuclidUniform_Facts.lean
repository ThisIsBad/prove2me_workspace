import Mathlib
import Definitions.Def_EuclidUniform_PartialStructure
import Definitions.Def_EuclidUniform_EuclideanStructures

namespace EuclidUniform

/-!
# Facts and diagrams

Davies, *The Euclidean algorithm is not optimal among uniform processes*, hexagon:2610.00604v1,
Section 5, p. 7: remainder facts `rem(x, y) = z`, test facts `eq_c(x) = tt / ff`, and the diagram
of a partial substructure.

**Formalization Note.** The numbers occurring in `rem(x, y) = z` are `x, y, z`; the number
occurring in `eq_c(x) = v` is `x` only, since `c` belongs to the symbol. A remainder fact is true
only if its divisor is nonzero (partial remainder, p. 7).
-/

/-- Remainder facts `rem(x, y) = z` and test facts `eq_c(x) = v`. -/
inductive Fact : Type
  | rem (x y z : ℕ) : Fact
  | test (c x : ℕ) (v : Bool) : Fact
  deriving DecidableEq

/-- The fact is true in the natural numbers, with the partial remainder. -/
def Fact.IsTrue : Fact → Prop
  | .rem x y z => y ≠ 0 ∧ x % y = z
  | .test c x v => v = decide (x = c)

/-- The fact is about `(ℕ, rem, (eq_c)_{c ∈ C})`: a test fact uses some `eq_c` with `c ∈ C`. -/
def Fact.InLanguage (C : Set ℕ) : Fact → Prop
  | .rem _ _ _ => True
  | .test c _ _ => c ∈ C

/-- The numbers occurring in a fact. -/
def Fact.numbers : Fact → Set ℕ
  | .rem x y z => {x, y, z}
  | .test _ x _ => {x}

/-- The image of a fact under a map of the numbers; truth values and the symbol are fixed. -/
def Fact.map (π : ℕ → ℕ) : Fact → Fact
  | .rem x y z => .rem (π x) (π y) (π z)
  | .test c x v => .test c (π x) v

/-- Being a remainder fact. -/
def Fact.isRem : Fact → Bool
  | .rem _ _ _ => true
  | .test _ _ _ => false

/-- The numbers generated from `a, b` by the remainder facts in `F`. -/
inductive FactGenerated (F : Set Fact) (a b : ℕ) : ℕ → Prop
  | left : FactGenerated F a b a
  | right : FactGenerated F a b b
  | step {x y z : ℕ} (hF : Fact.rem x y z ∈ F) (hx : FactGenerated F a b x)
      (hy : FactGenerated F a b y) : FactGenerated F a b z

/-- The universe attached to `F` in the proof of Lemma 6: `a`, `b` and the numbers occurring
in `F`. -/
def factUniverse (F : Set Fact) (a b : ℕ) : Set ℕ := {a, b} ∪ ⋃ e ∈ F, e.numbers

/-- The diagram of a partial substructure of `(ℕ, rem, (eq_c)_{c ∈ C})`: its recorded remainder
equations and test values, as facts. -/
def diagram {C : Set ℕ} (U : PartialSubstructure (remStructure C)) : Set Fact :=
  {e | match e with
    | .rem x y z => ∃ (hx : x ∈ U.carrier) (hy : y ∈ U.carrier) (hz : z ∈ U.carrier),
        U.str.graph (RemSymbol.rem : RemSymbol C)
          (![⟨x, hx⟩, ⟨y, hy⟩] : Fin 2 → U.carrier) (Sum.inl ⟨z, hz⟩)
    | .test c x v => ∃ (hc : c ∈ C) (hx : x ∈ U.carrier),
        U.str.graph (RemSymbol.eq ⟨c, hc⟩ : RemSymbol C)
          (![⟨x, hx⟩] : Fin 1 → U.carrier) (Sum.inr v)}

end EuclidUniform
