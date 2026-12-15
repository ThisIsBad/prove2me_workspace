import Mathlib

namespace SelfCorrect3D.Memory

/-- **The geometric-series sum `Σ = Σ_{k≥0} (δh)^k δ`** of the homological perturbation lemma,
Balasubramanian, Davydova, Lin, *A passive self-correcting quantum memory in three dimensions*, arXiv:2605.10943, Appendix A, eq. (246), p. 95, truncated at `k = N`.

**Formalization Note.** Under the smallness condition `(hδ)^N = 0` (eq. (33), p. 15: "if there
exists a finite N for which (h d_pert)^N = 0") one has `(δh)^{N+1} = δ(hδ)^N h = 0`, so every term
with `k > N` vanishes and this finite sum is the whole series. Linear endomorphisms of an
`𝔽₂`-module; composition `∘ₗ`. -/
def hplSigma {C : Type} [AddCommGroup C] [Module (ZMod 2) C] (δ h : C →ₗ[ZMod 2] C) (N : ℕ) :
    C →ₗ[ZMod 2] C :=
  ∑ k ∈ Finset.range (N + 1), ((δ ∘ₗ h) ^ k) ∘ₗ δ

end SelfCorrect3D.Memory
