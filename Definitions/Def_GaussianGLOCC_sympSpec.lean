import Mathlib
import Definitions.Def_GaussianGLOCC_PhaseSpace
open QAlgorithms.Papers.Independent.Claimed50.P19 (Cov)

namespace GaussianGLOCC

/-- Giedke–Eisert–Cirac–Plenio, arXiv:quant-ph/0301038v1, p.3: "The symplectic spectrum of γ
can be directly calculated as the modulus of the eigenvalues of σγ", and p.4, Lemma 2: "the
vectors consisting of the (ascendingly ordered) symplectic eigenvalues".

`sympSpec M k` is the `k`-th smallest symplectic eigenvalue of the real `2n × 2n` matrix `M`
(`k = 0, …, n − 1`), each symplectic eigenvalue listed once.

**Formalization Note.** The `2n` eigenvalues of `σM` (roots of its complex characteristic
polynomial, with algebraic multiplicity) are taken in modulus and sorted ascendingly; for a
real symmetric positive semidefinite `M` they come in pairs `±i d_k`, so the sorted list of
moduli is `d₁, d₁, d₂, d₂, …`, and `sympSpec M k` is its entry at position `2k`. The
definition is total; it is the paper's symplectic spectrum on positive semidefinite `M`,
including singular ones (Lemma 2 allows `M ≥ 0`). Indices are 0-based (`Fin n`), the paper's
are `1, …, n`. `σ` is the paper's `σ` (`GaussianGLOCC.sigma`); the moduli do not depend on
its sign. -/
noncomputable def sympSpec {n : ℕ} (M : Cov n) : Fin n → ℝ := fun k =>
  ((((sigma n * M).map (fun x : ℝ => (x : ℂ))).charpoly.roots.map (fun z => ‖z‖)).sort
    (· ≤ ·)).getD (2 * k.val) 0

end GaussianGLOCC
