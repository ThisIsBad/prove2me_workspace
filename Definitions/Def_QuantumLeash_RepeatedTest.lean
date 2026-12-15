import Definitions.Def_QuantumLeash_Basic

set_option autoImplicit false

namespace QuantumLeash

/-!
# The repeated projector test of Theorem 3

Kalai–Khurana–Raizes, arXiv:2610.31775 (version of 2026-11-03, sha256 fee8507d…), §3.2,
Theorem 3 and its proof, pp. 28–30 (PDF pp. 31–33).

"Consider the test that given a state `|ψ⟩`, independently repeats the following `r` times:
sample `j ← [M]`, apply the X/Z projection `{I − Π_{C,j}, Π_{C,j}}`, and abort on the second
outcome. Let `p_acc` be the probability that all tests accept and let `ρ_acc` be the residual
state conditioned on acceptance, averaged over the sampled indices." With `P_j = I − Π_j` and
`K_j = P_{j_r} ⋯ P_{j_1}` for `j ∈ [M]^r` (proof, p. 29):
`p_acc = E_j ‖K_j ψ‖²` and `ρ_acc = p_acc⁻¹ E_j K_j |ψ⟩⟨ψ| K_j†`.

**Formalization Note.** The projectors are an arbitrary finite family `Π_0, …, Π_{M−1}` on a
finite-dimensional space; the Feynman–Kitaev projectors `Π_{C,j}` of Theorem 2 are one instance.
`K_j` uses `QAlgorithms.orderedProd` (index `0` acts first).
-/

open QAlgorithms TightPQRepetition.Main

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `K_j = P_{j_r} ⋯ P_{j_1}`, `P_j = I − Π_j`. -/
noncomputable def rtK {M r : ℕ} (Pj : Fin M → Mat ι) (j : Fin r → Fin M) : Mat ι :=
  orderedProd fun i => 1 - Pj (j i)

/-- `p_acc = E_{j ∈ [M]^r} ‖K_j ψ‖²`. -/
noncomputable def pAcc {M : ℕ} (Pj : Fin M → Mat ι) (r : ℕ) (ψ : EuclideanSpace ℂ ι) : ℝ :=
  ((M : ℝ) ^ r)⁻¹ * ∑ j : Fin r → Fin M, ‖act (rtK Pj j) ψ‖ ^ 2

/-- `ρ_acc = p_acc⁻¹ E_j K_j |ψ⟩⟨ψ| K_j†`. -/
noncomputable def rhoAcc {M : ℕ} (Pj : Fin M → Mat ι) (r : ℕ) (ψ : EuclideanSpace ℂ ι) : Mat ι :=
  ((pAcc Pj r ψ : ℂ))⁻¹ • ((M : ℂ) ^ r)⁻¹ • ∑ j : Fin r → Fin M, proj (act (rtK Pj j) ψ)

/-- `G` is the orthogonal projector onto `ker H`. -/
def IsKerProj (H G : Mat ι) : Prop :=
  G.IsHermitian ∧ G * G = G ∧ ∀ v : ι → ℂ, H.mulVec v = 0 ↔ G.mulVec v = v

end QuantumLeash
