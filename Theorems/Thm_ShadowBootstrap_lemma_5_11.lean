import Mathlib
import Definitions.Def_ShadowBootstrap_recon

open ClassicalShadow.Linear

namespace ShadowBootstrap

/-- Cho, Kim, *Shadow bootstrapping: Nearly minimal-setting pure-state tomography with shallow
Clifford measurements*, arXiv:2611.06073 (version of November 2, 2026, sha256 34fab758…),
Lemma 5.11, p.20 (error propagation at a node): for every node `x`, normalized child estimates
`|ψ̂_{x0}⟩, |ψ̂_{x1}⟩` and Hermitian estimate `B̂_x`, the reconstruction `|ψ̂_x⟩ = |q_α̂⟩` of Eq. (22)
satisfies
`p_x(1 − |⟨ψ_x|ψ̂_x⟩|²) ≤ p_{x0}(1 − |⟨ψ_{x0}|ψ̂_{x0}⟩|²) + p_{x1}(1 − |⟨ψ_{x1}|ψ̂_{x1}⟩|²) + 2‖B̂_x − B_x‖_op`.

**Formalization Note** The node's unnormalized conditional vector `φ_x = (⟨x| ⊗ I)|ψ⟩` is any
vector `φ` on `{0,1}^{D+1}` (`D + 1 = n − ℓ` suffix qubits); `p_x = ‖φ‖₂²` and
`p_x(1 − |⟨ψ_x|v⟩|²) = ‖φ‖₂² − |⟨φ|v⟩|²`, which is also meaningful at `p_x = 0`. The children's
conditional vectors are `φ_{xc}(y) = φ(c, y)`. `B_x` is Definition 5.5 (`Bmat`), `u c` the child
estimates, and `α̂` **any** normalized eigenvector of `B̂_x` for its largest eigenvalue
(`IsTopEigvec`: a unit vector maximizing `v†B̂_xv`). -/
theorem lemma_5_11 (D : ℕ) (φ : Bits (D + 1) → ℂ) (u : Fin 2 → Bits D → ℂ)
    (hu : ∀ c, IsUnitVec (u c)) (Bh : Matrix (Fin 2) (Fin 2) ℂ) (hBh : Bh.IsHermitian)
    (α : Fin 2 → ℂ) (hα : IsTopEigvec Bh α) :
    vnormSq φ - ‖braket φ (combine u α)‖ ^ 2 ≤
      ∑ c : Fin 2, (vnormSq (fun y : Bits D => φ (Fin.cons c y)) -
          ‖braket (fun y : Bits D => φ (Fin.cons c y)) (u c)‖ ^ 2)
        + 2 * opNorm (Bh - Bmat φ u) := by sorry

end ShadowBootstrap

