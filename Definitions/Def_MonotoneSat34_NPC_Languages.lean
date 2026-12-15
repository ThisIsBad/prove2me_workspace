import Definitions.Def_CookLevin_Satisfiability

set_option autoImplicit false

namespace MonotoneSat34.NPC

/-- `true` for a positive literal `x`, `false` for a negative literal `x̄`. -/
def isPositive : CookLevin.Literal → Bool
  | .Pos _ => true
  | .Neg _ => false

/-- A `k`-clause: exactly `k` literals, on `k` pairwise distinct variables. -/
def IsKClause (k : Nat) (c : CookLevin.Clause) : Prop :=
  c.length = k ∧ (c.map CookLevin.Literal.var).Nodup

/-- A monotone clause: all its literals are positive, or all are negative. -/
def IsMonotoneClause (c : CookLevin.Clause) : Prop :=
  (∀ l ∈ c, isPositive l = true) ∨ (∀ l ∈ c, isPositive l = false)

/-- The number of appearances of variable `v` in `φ`: literal occurrences of `v` (positive or
negative), summed over the clause list `φ`, so a repeated clause is counted each time. -/
def occurrences (φ : CookLevin.Formula) (v : Nat) : Nat :=
  (φ.map fun c => c.countP fun l => decide (l.var = v)).sum

/-- Shape of a Monotone 3-Sat-4 instance: every clause is a monotone 3-clause and every
variable appears at most four times. -/
def IsMonotone3Sat4 (φ : CookLevin.Formula) : Prop :=
  (∀ c ∈ φ, IsKClause 3 c ∧ IsMonotoneClause c) ∧ ∀ v : Nat, occurrences φ v ≤ 4

/-- Shape of a Monotone (2,3)-Sat-4 instance: every clause is a monotone 2-clause or a monotone
3-clause and every variable appears at most four times. -/
def IsMonotone23Sat4 (φ : CookLevin.Formula) : Prop :=
  (∀ c ∈ φ, (IsKClause 2 c ∨ IsKClause 3 c) ∧ IsMonotoneClause c) ∧
    ∀ v : Nat, occurrences φ v ≤ 4

/-- The language Monotone 3-Sat-4: encodings of satisfiable formulas of that shape. Strings that
encode no formula, and formulas of another shape, are not in the language. -/
def Monotone3Sat4 : CookLevin.Language := fun x =>
  ∃ φ : CookLevin.Formula,
    x = CookLevin.encodeFormula φ ∧ IsMonotone3Sat4 φ ∧ CookLevin.Satisfiable φ

/-- The language Monotone (2,3)-Sat-4: encodings of satisfiable formulas of that shape. Strings
that encode no formula, and formulas of another shape, are not in the language. -/
def Monotone23Sat4 : CookLevin.Language := fun x =>
  ∃ φ : CookLevin.Formula,
    x = CookLevin.encodeFormula φ ∧ IsMonotone23Sat4 φ ∧ CookLevin.Satisfiable φ

end MonotoneSat34.NPC
