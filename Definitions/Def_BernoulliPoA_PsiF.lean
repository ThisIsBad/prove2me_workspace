import Mathlib
import Definitions.Def_BernoulliPoA_beta

namespace BernoulliPoA

/-- **The piece-wise affine function** `Ψ_F`. Cominetti et al., *Ordinary and Prophet Planning under Uncertainty in Bernoulli Congestion Games*, arXiv:1903.03309v8, proof of Theorem 3, Case 2, display (EC.7), p.ec4:
`Ψ_F(ω) = max_{(c,k,m) ∈ F} β_{c,k,m}(ω)` for a finite nonempty set `F` of triples. -/
noncomputable def PsiF (q : ℝ) (F : Finset ((ℕ → ℝ) × ℕ × ℕ)) (hF : F.Nonempty) (ω : ℝ) : ℝ :=
  F.sup' hF (fun t => beta q t ω)

end BernoulliPoA
