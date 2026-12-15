import Definitions.Def_ApproxCountRwPHP_Unprovability_HerbrandSyntax

open FirstOrder

namespace ApproxCountRwPHP.Unprovability

/-- Theorem 2.1, finite-instance Herbrand theorem, printed 14 / PDF 16.
The fresh parameter tuple may be empty; the required constant is in K itself.
Both provability assertions use semantic consequence, by completeness. -/
theorem theorem_2_1 (K : Language) (T : K.Theory) [T.IsUniversal]
    [Nonempty K.Constants] (p k : ℕ) (χ : K[[Fin p]].BoundedFormula Empty k)
    (hχ : χ.IsQF)
    (hproof : (K.lhomWithConstants (Fin p)).onTheory T ⊨ᵇ χ.exs) :
    ∃ (m r : ℕ) (axioms : Fin m → UniversalAxiom T)
      (ss : (j : Fin m) → Fin (axioms j).variableCount → K[[Fin p]].Term Empty)
      (ts : Fin r → Fin k → K[[Fin p]].Term Empty),
      (∅ : K[[Fin p]].Theory) ⊨ᵇ
        ((conjunction (List.ofFn (fun j => axiomGroundInstance (axioms j) (ss j)))).imp
          (disjunction (List.ofFn (fun i => groundSubstitution χ (ts i))))) := by sorry

end ApproxCountRwPHP.Unprovability

