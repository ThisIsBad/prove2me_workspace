import Definitions.Def_BipartiteQS_Classical_HCoeff

set_option autoImplicit false

namespace BipartiteQS.Classical

/-- Theorem 2.24, arXiv:quant-ph/0604183v1, p. 60, all three clauses, for the alphabet
`A = {1, …, d}`:
1. if a pair of random variables `X₁X₂` on `A × A` has rational joint distribution `p`, with
   sorted distributions `(µ, ν, λ)` of `X₁`, `X₂`, `X₁X₂`, then there is a natural number
   `m ≥ 1` such that `mµ, mν, mλ` are integer vectors and `h^{mλ}_{mµ,mν} ≠ 0`;
2. conversely, if `h^λ_{µν} ≠ 0` for partitions `µ, ν` (at most `d` rows) and `λ` (at most `d²`
   rows) of `k ≥ 1`, there is a pair `X₁X₂` with sorted distributions
   `(µ̄, ν̄, λ̄) = (µ/k, ν/k, λ/k)`;
3. (extension to irrational distributions by limits) the set of sorted distribution triples of
   pairs `X₁X₂` is the closure of the set of normalized triples `(µ/k, ν/k, λ/k)` with
   `h^λ_{µν} ≠ 0`. -/
theorem theorem_2_24 (d : ℕ) :
    (∀ p : Fin d × Fin d → ℝ, IsJointPMF p → (∀ a, ∃ q : ℚ, p a = q) →
      ∀ (μ ν : Fin d → ℝ) (lam : Fin (d * d) → ℝ), IsDistributionTriple p μ ν lam →
        ∃ m : ℕ, 0 < m ∧ ∃ (μ' ν' : Fin d → ℕ) (lam' : Fin (d * d) → ℕ),
          (∀ i, (μ' i : ℝ) = m * μ i) ∧ (∀ j, (ν' j : ℝ) = m * ν j) ∧
          (∀ l, (lam' l : ℝ) = m * lam l) ∧ hCoeff lam' μ' ν' ≠ 0) ∧
    (∀ (μ ν : Fin d → ℕ) (lam : Fin (d * d) → ℕ), Antitone μ → Antitone ν → Antitone lam →
      hCoeff lam μ ν ≠ 0 → 0 < ∑ l, lam l →
        ∃ p : Fin d × Fin d → ℝ, IsJointPMF p ∧
          IsDistributionTriple p (fun i => (μ i : ℝ) / ∑ l, (lam l : ℝ))
            (fun j => (ν j : ℝ) / ∑ l, (lam l : ℝ)) (fun l' => (lam l' : ℝ) / ∑ l, (lam l : ℝ))) ∧
    {t : (Fin d → ℝ) × (Fin d → ℝ) × (Fin (d * d) → ℝ) |
        ∃ p : Fin d × Fin d → ℝ, IsJointPMF p ∧ IsDistributionTriple p t.1 t.2.1 t.2.2} =
      closure {t : (Fin d → ℝ) × (Fin d → ℝ) × (Fin (d * d) → ℝ) |
        ∃ (μ ν : Fin d → ℕ) (lam : Fin (d * d) → ℕ), Antitone μ ∧ Antitone ν ∧ Antitone lam ∧
          hCoeff lam μ ν ≠ 0 ∧ 0 < ∑ l, lam l ∧
          t = ((fun i => (μ i : ℝ) / ∑ l, (lam l : ℝ)), (fun j => (ν j : ℝ) / ∑ l, (lam l : ℝ)),
            (fun l' => (lam l' : ℝ) / ∑ l, (lam l : ℝ)))} := by sorry

end BipartiteQS.Classical

