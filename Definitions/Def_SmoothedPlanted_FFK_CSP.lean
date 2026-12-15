import Mathlib

open scoped BigOperators
open MeasureTheory ProbabilityTheory

noncomputable section

namespace SmoothedPlanted.FFK

/-- One representative of each unordered pair. -/
abbrev Pair (V : Type) [LinearOrder V] := {p : V × V // p.1 < p.2}
/-- A symmetric Boolean constraint relation on the alphabet. -/
abbrev Relation (q : ℕ) := {r : Fin q → Fin q → Bool // ∀ a b, r a b = r b a}
instance (q : ℕ) : Fintype (Relation q) := Fintype.ofFinite _
instance (q : ℕ) : MeasurableSpace (Relation q) := ⊤
instance (q : ℕ) : MeasurableSingletonClass (Relation q) := ⟨fun _ => trivial⟩
/-- General pairwise CSP, before introducing a planted model. -/
abbrev CSP (V : Type) [LinearOrder V] (q : ℕ) := Pair V → Relation q
/-- Relation lookup in either orientation; the unused diagonal is unrestricted. -/
def allows {V : Type} [LinearOrder V] {q : ℕ} (Y : CSP V q)
    (i j : V) (a b : Fin q) : Bool :=
  if h : i < j then (Y ⟨(i,j), h⟩).val a b
  else if h : j < i then (Y ⟨(j,i), h⟩).val b a else true
/-- Restrict the instance to a finite set of variables. -/
def restrictCSP {V : Type} [LinearOrder V] {q : ℕ} (Y : CSP V q) (T : Finset V) :
    CSP T q := fun e => Y ⟨(e.val.1.val, e.val.2.val), e.property⟩

end SmoothedPlanted.FFK
