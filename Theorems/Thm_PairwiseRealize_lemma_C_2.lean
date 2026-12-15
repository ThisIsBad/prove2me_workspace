import Mathlib
import Definitions.Def_PairwiseRealize_PartialColoring

namespace PairwiseRealize

open PartialColoring

/-- **Lemma C.2, p.16 (PDF p.17).** K. Shi, H. Sun, *Robust Exact Realization of Pairwise Boolean
Statistics*, STOC 2027 submission (manuscript sha256 62090516…): "Lemma C.2. The potential never
increases and every weight stays below one." The procedure is the partial coloring of §C.1
(p.15): `m` binary rows, `s` active variables, `16 ≤ s ≤ m`.

For every `0/1` matrix `A ∈ {0,1}^{m×s}` with `16 ≤ s ≤ m` and every run `(x(t), w(t))_{t ≤ T}` of the
partial coloring, `Φ(w(t+1)) ≤ Φ(w(t))` for every `t < T`, and `wᵢ(t) < 1` for every `t ≤ T` and
every normal `i`.

**Formalization Note** A run is any sequence of states satisfying the §C.1 step specification
(`PartialColoring.IsRun`), which contains the paper's rational implementation of §C.2; the lemma is
stated for all of them. -/
theorem lemma_C_2 (m s : ℕ) (hs : 16 ≤ s) (hsm : s ≤ m) (A : Fin m → Fin s → Bool) (T : ℕ)
    (x : Fin (T + 1) → Fin s → ℝ) (w : Fin (T + 1) → Fin m × Bool → ℝ) (hrun : IsRun A T x w) :
    (∀ t : Fin T, Phi (w t.succ) ≤ Phi (w t.castSucc)) ∧ ∀ t i, w t i < 1 := by sorry

end PairwiseRealize

