import Definitions.Def_TrotterError_ProductFormula

open scoped Matrix.Norms.L2Operator

namespace TrotterError

open ProductFormula

/-- **Theorem 11** (Trotter error with commutator scaling), arXiv:1912.08854v3, p. 22. For every
order `p` and number of stages `Υ ≥ 1` there is a constant `C ≥ 0` (depending only on `p` and `Υ`)
such that for every dimension, every `Γ`, all operators `H_1, …, H_Γ`, all coefficients
`|a_(υ,γ)| ≤ 1` and permutations `π_υ` for which `S(t) = ∏_υ ∏_γ e^{t a_(υ,γ) H_{π_υ(γ)}}` is a
`p`th-order product formula, and every `t ≥ 0`: with the additive error `A(t) = S(t) − e^{tH}`, the
multiplicative error `M(t) = e^{−tH} S(t) − I` (so `S(t) = e^{tH}(I + M(t))`),
`α̃_comm = Σ_{γ_1,…,γ_{p+1}=1}^{Γ} ‖[H_{γ_{p+1}}, ⋯ [H_{γ_2}, H_{γ_1}]]‖` and `N = Σ_γ ‖H_γ‖`,
* `‖A(t)‖ ≤ C α̃_comm t^{p+1} e^{2tΥN}` and `‖M(t)‖ ≤ C α̃_comm t^{p+1} e^{2tΥN}` (54);
* if the `H_γ` are anti-Hermitian, `‖A(t)‖ ≤ C α̃_comm t^{p+1}` and
  `‖M(t)‖ ≤ C α̃_comm t^{p+1}` (55). -/
theorem theorem_11 (p Υ : ℕ) (hΥ : 1 ≤ Υ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : ℕ) (H : Fin Γ → Op ι)
        (F : ProductFormula Υ Γ), F.CoeffBounded → F.IsOrder p H → ∀ t : ℝ, 0 ≤ t →
          (‖F.S H t - eT t (Hsum H)‖ ≤
              C * alphaTilde p H * t ^ (p + 1) * Real.exp (2 * t * Υ * ∑ γ, ‖H γ‖) ∧
            ‖eT (-t) (Hsum H) * F.S H t - 1‖ ≤
              C * alphaTilde p H * t ^ (p + 1) * Real.exp (2 * t * Υ * ∑ γ, ‖H γ‖)) ∧
          ((∀ γ, IsAntiHermitian (H γ)) →
            ‖F.S H t - eT t (Hsum H)‖ ≤ C * alphaTilde p H * t ^ (p + 1) ∧
              ‖eT (-t) (Hsum H) * F.S H t - 1‖ ≤ C * alphaTilde p H * t ^ (p + 1)) := by sorry

end TrotterError

