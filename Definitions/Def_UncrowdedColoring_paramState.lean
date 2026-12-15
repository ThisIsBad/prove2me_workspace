import Mathlib

namespace UncrowdedColoring

/-- `η := ε/6` (eq. (13), p.16). (Dhawan, Methuku, Vo, manuscript sha256 2e7243ce…, p.16.) -/
noncomputable def eta (ε : ℝ) : ℝ := ε / 6

/-- `α := η / log d` (eq. (13), p.16). -/
noncomputable def alpha (ε d : ℝ) : ℝ := eta ε / Real.log d

/-- `δ := d^{−(η/6)/(k−1)}` (eq. (13), p.16). -/
noncomputable def delta (k : ℕ) (ε d : ℝ) : ℝ :=
  d ^ (-(eta ε / 6) / ((k : ℝ) - 1))

/-- `s := ⌈(1 + η) log d log log d / (η(1 − η))⌉` (eq. (13), p.16). -/
noncomputable def numSteps (ε d : ℝ) : ℕ :=
  ⌈(1 + eta ε) * Real.log d * Real.log (Real.log d) / (eta ε * (1 - eta ε))⌉₊

/-- The state `(t_i, q_i, β_i, γ_i)` of the parameter recursion (eqs. (14)–(17), p.16). -/
structure ParamState where
  /-- `t_i` -/
  t : ℝ
  /-- `q_i` -/
  q : ℝ
  /-- `β_i` -/
  β : ℝ
  /-- `γ_i` -/
  γ : ℝ

/-- `keep_i` computed from the state at `i`, using `γ_{i+1} = γ_i + β_i` (eqs. (16), (17), p.16):
`keep_i := 1 − (α^{k−1} t_i / q_i^{k−1}) (γ_{i+1}^{k−1} − γ_i^{k−1})`. -/
noncomputable def keepOf (k : ℕ) (ε d : ℝ) (S : ParamState) : ℝ :=
  1 - alpha ε d ^ (k - 1) * S.t / S.q ^ (k - 1) * ((S.γ + S.β) ^ (k - 1) - S.γ ^ (k - 1))

/-- One step of the recursion (eqs. (15)–(17), p.16):
`t_{i+1} = (1 + δ)^{k−1} t_i keep_i^{k−1}`, `q_{i+1} = (1 − δ) q_i keep_i`,
`β_{i+1} = β_i uncolor_i` with `uncolor_i = 1 − α keep_i`, and `γ_{i+1} = γ_i + β_i`. -/
noncomputable def nextState (k : ℕ) (ε d : ℝ) (S : ParamState) : ParamState where
  t := (1 + delta k ε d) ^ (k - 1) * S.t * keepOf k ε d S ^ (k - 1)
  q := (1 - delta k ε d) * S.q * keepOf k ε d S
  β := S.β * (1 - alpha ε d * keepOf k ε d S)
  γ := S.γ + S.β

/-- The parameter recursion (eqs. (14)–(17), p.16). `paramState k ε d n` is the state at index
`i = n + 1`, with `t_1 = d`, `q_1 = (1 + ε)((k − 1) d / log d)^{1/(k−1)}`, `β_1 = 1` and `γ_1 = 0`.

Dhawan, Methuku, Vo, *List Coloring Uncrowded Hypergraphs at the Shattering Threshold*, STOC 2027
submission (manuscript sha256 2e7243ce…), eqs. (13)–(17), p.16.

**Formalization Note.** The paper's displays (14)–(17) are mutually recursive and are well founded
in the order the paper explains below (17): `β_i` gives `γ_{i+1}`, which with `t_i`, `q_i` gives
`keep_i`, then `uncolor_i`, `t_{i+1}`, `q_{i+1}`, `β_{i+1}`. That the closed forms
`β_i = ∏_{j<i} uncolor_j` and `γ_i = ∑_{j<i} β_j` of (17) hold is proved in
`Solutions/verification/UncrowdedColoring_sanity.lean`. All powers with exponent `k − 1`, `k − ℓ`,
`ℓ − 1` are natural powers with `k ≥ 2`, `2 ≤ ℓ ≤ k`, so the subtraction does not truncate. -/
noncomputable def paramState (k : ℕ) (ε d : ℝ) : ℕ → ParamState
  | 0 =>
    { t := d
      q := (1 + ε) * (((k : ℝ) - 1) * (d / Real.log d)) ^ (1 / ((k : ℝ) - 1))
      β := 1
      γ := 0 }
  | n + 1 => nextState k ε d (paramState k ε d n)

/-- `t_i` for `i ≥ 1` (index base 1, as in the paper; `i = 0` is never used). -/
noncomputable def tSeq (k : ℕ) (ε d : ℝ) (i : ℕ) : ℝ := (paramState k ε d (i - 1)).t

/-- `q_i` for `i ≥ 1` (index base 1). -/
noncomputable def qSeq (k : ℕ) (ε d : ℝ) (i : ℕ) : ℝ := (paramState k ε d (i - 1)).q

/-- `β_i` for `i ≥ 1` (index base 1). -/
noncomputable def betaSeq (k : ℕ) (ε d : ℝ) (i : ℕ) : ℝ := (paramState k ε d (i - 1)).β

/-- `γ_i` for `i ≥ 1` (index base 1). -/
noncomputable def gammaSeq (k : ℕ) (ε d : ℝ) (i : ℕ) : ℝ := (paramState k ε d (i - 1)).γ

/-- `keep_i` for `i ≥ 1` (eq. (16), p.16). -/
noncomputable def keep (k : ℕ) (ε d : ℝ) (i : ℕ) : ℝ := keepOf k ε d (paramState k ε d (i - 1))

/-- `uncolor_i := 1 − α keep_i` for `i ≥ 1` (eq. (17), p.16). -/
noncomputable def uncolor (k : ℕ) (ε d : ℝ) (i : ℕ) : ℝ := 1 - alpha ε d * keep k ε d i

end UncrowdedColoring
