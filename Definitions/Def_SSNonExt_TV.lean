import Mathlib
import Definitions.Def_IsingLTL_BeliefProp_TVDist

namespace SSNonExt

/-- **Total variation distance** between two probability mass functions on a finite set (§2, p.5):
`TV(P, P′) = ½ ∑ₓ |P(x) − P′(x)|`.
D. Aggarwal, *Secret Sharing Despite Non-Extractable Randomness*, arXiv:2610.20173 (version of
2026-11-03, sha256 438a7f71…), §2, p.5 (PDF p.5).

**Formalization Note.** This is the published `IsingLTL.BeliefProp.tvDist` (`(∑ x, |p x − q x|) / 2`)
applied to the real values of the two mass functions. The values of a `PMF` lie in `ℝ≥0∞` and are at
most `1`, so `ENNReal.toReal` loses nothing. "TV(Ext(K), U_ℓ), K ∼ P" is `TV (P.map Ext) U`. -/
noncomputable def TV {X : Type*} [Fintype X] (P Q : PMF X) : ℝ :=
  IsingLTL.BeliefProp.tvDist (fun x => (P x).toReal) (fun x => (Q x).toReal)

/-- **Min-entropy** `H∞(P) = −log₂ maxₓ P(x)` of a distribution on a finite nonempty set (§2, p.5,
"All logarithms are base two").
arXiv:2610.20173 (version of 2026-11-03, sha256 438a7f71…), §2, p.5.

**Formalization Note.** The maximum is `Finset.sup'` over the (nonempty) finite type, so it is a true
maximum; the logarithm is `Real.logb 2`. -/
noncomputable def minEntropy {X : Type*} [Fintype X] [Nonempty X] (P : PMF X) : ℝ :=
  -Real.logb 2 (Finset.univ.sup' Finset.univ_nonempty fun x => (P x).toReal)

/-- A **flat** distribution is uniform on a nonempty subset of its domain (§2, p.5).
arXiv:2610.20173 (version of 2026-11-03, sha256 438a7f71…), §2, p.5. -/
def IsFlat {X : Type*} (P : PMF X) : Prop :=
  ∃ (Z : Finset X) (hZ : Z.Nonempty), P = PMF.uniformOfFinset Z hZ

end SSNonExt
