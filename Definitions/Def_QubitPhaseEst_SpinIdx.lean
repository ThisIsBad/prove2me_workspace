import Mathlib
import Definitions.Def_QubitPhaseEst_spinRotY

namespace QubitPhaseEst

/-- **The multiplicity `d_j` of the spin-`j` representation in `N` qubits**, arXiv:quant-ph/0411133v3,
Sec. II, Eq. (14), p. 2: `d_j = C(2J, J−j) − C(2J, J−j−1)`, with `2J = N` and `k = J − j`.

**Formalization Note.** `C(N, −1) = 0`, so `k = 0` gives `1`; it is guarded explicitly, because the
natural-number subtraction `k - 1` at `k = 0` would give `N.choose 0 = 1`. For `1 ≤ k ≤ N/2` the
binomials increase, so the outer natural-number subtraction does not truncate. -/
def mult (N k : ℕ) : ℕ :=
  if k = 0 then 1 else N.choose k - N.choose (k - 1)

/-- **The labels `(j, m, α)` of the angular-momentum basis** of `N` qubits, arXiv:quant-ph/0411133v3,
Sec. II, Eqs. (11)–(13), p. 2: `k ∈ {0, …, ⌊N/2⌋}` with `j = N/2 − k`, then an index `i` with
`m = j − i` (so `N − 2k + 1 = 2j + 1` values), and the multiplicity index `α` (`d_j` values). -/
abbrev SpinIdx (N : ℕ) :=
  Σ k : Fin (N / 2 + 1), Fin (N - 2 * (k : ℕ) + 1) × Fin (mult N k)

/-- The eigenvalue `m = j − i` of `J_z` at the label `s = (k, i, α)`, where `j = N/2 − k`
(arXiv:quant-ph/0411133v3, Sec. II, p. 2: `m` the eigenvalue of `J_z`). -/
noncomputable def SpinIdx.weight {N : ℕ} (s : SpinIdx N) : ℝ :=
  spinM (N - 2 * (s.1 : ℕ)) s.2.1

/-- The label of `|m + 1, jα⟩` in an adjacent pair (arXiv:quant-ph/0411133v3, Sec. II, Eq. (15), p. 2). An adjacent pair of the block `(k, α)` is given
by `i : Fin (N − 2k)` (there are `2j` of them): `m + 1` is at index `i`, `m` at index `i + 1`. -/
def spinTop {N : ℕ} (k : Fin (N / 2 + 1)) (α : Fin (mult N k)) (i : Fin (N - 2 * (k : ℕ))) :
    SpinIdx N :=
  ⟨k, (i.castSucc, α)⟩

/-- The label of `|m, jα⟩` in the adjacent pair of `spinTop`: index `i + 1` (arXiv:quant-ph/0411133v3, Sec. II, Eq. (15), p. 2). -/
def spinBot {N : ℕ} (k : Fin (N / 2 + 1)) (α : Fin (mult N k)) (i : Fin (N - 2 * (k : ℕ))) :
    SpinIdx N :=
  ⟨k, (i.succ, α)⟩

end QubitPhaseEst
