import Definitions.Def_BipartiteQS_Classical_HCoeff

set_option autoImplicit false

namespace BipartiteQS.Classical

/-- Theorem 2.23 (Semigroup Property), arXiv:quant-ph/0604183v1, p. 60, corrected: let
`(μ, ν, λ)` and `(μ', ν', λ')` be triples of partitions (`μ, ν, μ', ν'` with at most `d` rows,
`λ, λ'` with at most `d²` rows) realized by frequencies `f`, `f'` over the pair alphabet `A × A`
(marginals `μ, ν` resp. `μ', ν'`) that are put in nonincreasing order by one common arrangement
`σ` (`f = λ ∘ σ`, `f' = λ' ∘ σ`), so `h^λ_{μν} ≠ 0` and `h^{λ'}_{μ'ν'} ≠ 0`. Then
`h^{λ+λ'}_{μ+μ',ν+ν'} ≠ 0`. Without the common arrangement the printed claim fails (see the
item's description). -/
theorem theorem_2_23 {d : ℕ} (μ ν μ' ν' : Fin d → ℕ) (lam lam' : Fin (d * d) → ℕ)
    (hμ : Antitone μ) (hν : Antitone ν) (hμ' : Antitone μ') (hν' : Antitone ν')
    (hlam : Antitone lam) (hlam' : Antitone lam')
    (f f' : Fin d × Fin d → ℕ)
    (hf : rowMarginal f = μ ∧ colMarginal f = ν)
    (hf' : rowMarginal f' = μ' ∧ colMarginal f' = ν')
    (σ : Fin d × Fin d ≃ Fin (d * d)) (hσ : ∀ a, f a = lam (σ a) ∧ f' a = lam' (σ a)) :
    hCoeff (lam + lam') (μ + μ') (ν + ν') ≠ 0 := by sorry

end BipartiteQS.Classical

