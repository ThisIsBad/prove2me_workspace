import Mathlib

open FirstOrder

namespace ApproxCountRwPHP.Unprovability

/-- A universal axiom with its actual quantifier-free matrix, not an arbitrary
consequence of the theory. Source: Theorem 2.1, printed 14 / PDF 16. -/
structure UniversalAxiom {K : Language} (T : K.Theory) where
  variableCount : ℕ
  matrix : K.BoundedFormula Empty variableCount
  quantifierFree : matrix.IsQF
  membership : matrix.alls ∈ T

/-- Ground substitution into all the displayed variableCount; equality and every
relation of the arbitrary original language are preserved. -/
def groundSubstitution {K : Language} {n : ℕ}
    (φ : K.BoundedFormula Empty n) (ts : Fin n → K.Term Empty) : K.Sentence :=
  φ.toFormula.subst (Sum.elim Empty.elim ts)

def axiomGroundInstance {K : Language} {T : K.Theory} {p : ℕ}
    (A : UniversalAxiom T) (ts : Fin A.variableCount → K[[Fin p]].Term Empty) : K[[Fin p]].Sentence :=
  groundSubstitution ((K.lhomWithConstants (Fin p)).onBoundedFormula A.matrix) ts

def conjunction {K : Language} (xs : List K.Sentence) : K.Sentence := xs.foldr (· ⊓ ·) ⊤

def disjunction {K : Language} (xs : List K.Sentence) : K.Sentence := xs.foldr (· ⊔ ·) ⊥

end ApproxCountRwPHP.Unprovability
