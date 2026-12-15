import Mathlib
import Definitions.Def_DuanEP_Pure_jointCoeff
import Definitions.Def_DuanEP_Pure_outcomeState

open Nat

namespace DuanEP.Pure

/-- Eqs. (2)–(3) and the value of `f_j^{(m)}` (Duan, Giedke, Cirac, Zoller, *Entanglement purification of Gaussian continuous variable quantum states*, arXiv:quant-ph/9912017v2, pp. 1–2): for `m ≥ 1` pairs,
1. `|Ψ⟩_{(AᵢBᵢ)} = (1 − λ²)^{m/2} ∑_j λ^j √(f_j^{(m)}) |j⟩_{(AᵢBᵢ)}` coefficientwise, with `λ = tanh r`;
2. each `|j⟩_{(AᵢBᵢ)}` is normalized;
3. `f_j^{(m)}` is the number of `m`-tuples of occupations with sum `j` and equals
   `(j + m − 1)! / (j! (m − 1)!)`.

**Formalization Note** `(1 − λ²)^{m/2}` is written `(√(1 − λ²))^m`, equal since `1 − λ² > 0`.
The hypothesis `1 ≤ m` is the paper's setting of `m` pairs; the factorial formula is undefined at
`m = 0`. Every real `r`. -/
theorem joint_state_decomposition (m : ℕ) (hm : 1 ≤ m) (r : ℝ) :
    (∀ p : (Fin m → ℕ) × (Fin m → ℕ),
      HasSum (fun j : ℕ => (((Real.sqrt (1 - Real.tanh r ^ 2)) ^ m * Real.tanh r ^ j *
          Real.sqrt (fCount m j) : ℝ) : ℂ) * outcomeState m j p) (jointCoeff m r p)) ∧
    (∀ j : ℕ, HasSum (fun p : (Fin m → ℕ) × (Fin m → ℕ) => ‖outcomeState m j p‖ ^ 2) 1) ∧
    (∀ j : ℕ, (Finset.Nat.antidiagonalTuple m j).card = fCount m j ∧
      (fCount m j : ℝ) = ((j + m - 1)! : ℝ) / ((j ! : ℝ) * ((m - 1)! : ℝ))) := by sorry

end DuanEP.Pure

