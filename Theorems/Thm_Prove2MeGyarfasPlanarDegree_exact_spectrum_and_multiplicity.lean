import Definitions.Def_Prove2MeGyarfasPlanarDegree

open Prove2MeGyarfasPlanarDegree

open scoped BigOperators

theorem Prove2MeGyarfasPlanarDegree.exact_spectrum_and_multiplicity (n : ℕ) (_hn : 16 ≤ n) :
    let k := n/2
    let e := n%2
    ∃ S : Finset (ℚ×ℚ), S.card=n ∧ Noncollinear S ∧
      (∀ d : ℕ, multiplicity S d ≤ 2) ∧ (∃ d : ℕ, multiplicity S d=2) ∧
      {d : ℕ | ∃ p ∈ S, degree S p=d} = Set.Icc (k+1-k/2) (2*k+e-3) := by sorry

