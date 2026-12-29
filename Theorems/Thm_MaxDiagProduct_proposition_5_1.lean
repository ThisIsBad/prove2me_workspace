import Mathlib
import Definitions.Def_MaxDiagProduct_diagProd
import Definitions.Def_MaxDiagProduct_Balanced
import Definitions.Def_MaxDiagProduct_Filling
import Definitions.Def_MaxDiagProduct_LogConstants
import Definitions.Def_MaxDiagProduct_PeakRows
import Definitions.Def_GlobalSinkhorn_colNormalize
import Definitions.Def_WainwrightHDS_NucNorm_singVal
import Definitions.Def_WainwrightHDS_NucNorm_nucNorm

namespace MaxDiagProduct

/-- **Proposition 5.1** (deficit identity). Lavi, *The Maximum Diagonal Product of a Stochastic Matrix of Bounded Rank*, hexagon:2611.00296v1, Proposition 5.1, (5.2), p. 7 (PDF p. 7).

Let `1 ≤ k ≤ n`, `q = ⌊n/k⌋`, and let `A` be row stochastic with `d(A) > 0` and `rank A ≤ k`. For
any choice `p` of maximizing rows, let `B` have rows `A (p j)`, `m_j = A (p j) j`,
`γ_j = ∑ᵢ bᵢⱼ`, `C = B diag(γ_j⁻¹)`, `x_j = c_jj`, `ℓ = rank C`, and let `s_1, …, s_ℓ` be the
nonzero singular values of `C`. Then
`log (D_{n,k} / d(A)) = ∑ⱼ log (m_j / a_jj) - ∑ⱼ log γ_j + ∑ⱼ G_q(x_j)
  + λ_q [∑_α (s_α - 1)² + 2 (‖C‖_* - tr C) + (k - ℓ) + ∑ⱼ (x_j - ψ(x_j) - ∑ᵢ c_ij²)]`,
the four groups on the right are nonnegative, and so is each term inside the brackets.

**Formalization Note.** `C` is the published `GlobalSinkhorn.colNormalize B`. The singular values
are the published 0-based `WainwrightHDS.NucNorm.singVal`: `s_α` is `singVal (α - 1) C`, and the
nonzero ones are exactly those with index `< rank C`. `‖C‖_*` is `WainwrightHDS.NucNorm.nucNorm C`.
`k - ℓ` is a difference of reals. The last bracket term is stated nonnegative for each `j`, which
gives the nonnegativity of the printed sum, stated too. -/
theorem proposition_5_1 {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A ∈ Matrix.rowStochastic ℝ (Fin n))
    (hd : 0 < diagProd A 1) (hrank : A.rank ≤ k)
    (p : Fin n → Fin n) (hp : IsPeakChoice A p)
    (B C : Matrix (Fin n) (Fin n) ℝ) (hB : B = peakMatrix A p)
    (hC : C = GlobalSinkhorn.colNormalize B) :
    -- the identity (5.2)
    Real.log (balancedD n k / diagProd A 1) =
        ∑ j, Real.log (A (p j) j / A j j) - ∑ j, Real.log (∑ i, B i j)
          + ∑ j, gap (n / k) (C j j)
          + lam (n / k) *
            (∑ α ∈ Finset.range C.rank, (WainwrightHDS.NucNorm.singVal α C - 1) ^ 2
              + 2 * (WainwrightHDS.NucNorm.nucNorm C - C.trace)
              + ((k : ℝ) - (C.rank : ℝ))
              + ∑ j, (C j j - fillPsi (C j j) - ∑ i, C i j ^ 2)) ∧
    -- the four groups are nonnegative
    0 ≤ ∑ j, Real.log (A (p j) j / A j j) ∧
    0 ≤ -∑ j, Real.log (∑ i, B i j) ∧
    0 ≤ ∑ j, gap (n / k) (C j j) ∧
    0 ≤ lam (n / k) *
        (∑ α ∈ Finset.range C.rank, (WainwrightHDS.NucNorm.singVal α C - 1) ^ 2
          + 2 * (WainwrightHDS.NucNorm.nucNorm C - C.trace)
          + ((k : ℝ) - (C.rank : ℝ))
          + ∑ j, (C j j - fillPsi (C j j) - ∑ i, C i j ^ 2)) ∧
    -- each term inside the brackets is nonnegative
    0 ≤ ∑ α ∈ Finset.range C.rank, (WainwrightHDS.NucNorm.singVal α C - 1) ^ 2 ∧
    0 ≤ 2 * (WainwrightHDS.NucNorm.nucNorm C - C.trace) ∧
    0 ≤ (k : ℝ) - (C.rank : ℝ) ∧
    0 ≤ ∑ j, (C j j - fillPsi (C j j) - ∑ i, C i j ^ 2) ∧
    (∀ j, 0 ≤ C j j - fillPsi (C j j) - ∑ i, C i j ^ 2) := by sorry

end MaxDiagProduct

