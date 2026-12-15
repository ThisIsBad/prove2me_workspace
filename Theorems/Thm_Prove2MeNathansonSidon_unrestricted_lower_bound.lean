import Definitions.Def_Prove2MeNathansonSidon

open Prove2MeNathansonSidon

open scoped BigOperators

theorem Prove2MeNathansonSidon.unrestricted_lower_bound (h : ℕ) (_hh : 2 ≤ h) (c : Fin h → ℤ) (_hnz : ∀ i, c i ≠ 0) :
    Filter.liminf (fun N : ℕ => (maxSize c N : ℝ) / (N : ℝ) ^ (1/(h : ℝ))) Filter.atTop ≥
      ((sSup (Set.range fun i => ((c i).natAbs : ℝ))) /
        (sInf (Set.range fun i => ((c i).natAbs : ℝ)))) ^ (1/(h : ℝ)) := by sorry

