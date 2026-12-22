import Mathlib

open scoped Matrix

namespace QubitPhaseEst

/-- The weight `m = j − i` of the index `i` in the spin-`j` representation, with `j2 = 2j`
(arXiv:quant-ph/0411133v3, Sec. II, Eq. (12), p. 2: `m = −j, …, j`).
Index `0` is the highest weight `m = j`. -/
noncomputable def spinM (j2 i : ℕ) : ℝ :=
  (j2 : ℝ) / 2 - (i : ℝ)

/-- The ladder coefficient `√(j(j+1) − m(m+1))` of `J₊|j, m⟩` (unnumbered; the standard basis
`|j, m⟩` of arXiv:quant-ph/0411133v3, Sec. II, Eqs. (12)–(13), p. 2), Condon–Shortley convention, where
`j2 = 2j` and `m = spinM j2 i`. -/
noncomputable def ladderCoeff (j2 i : ℕ) : ℝ :=
  Real.sqrt (((j2 : ℝ) / 2) * ((j2 : ℝ) / 2 + 1) - spinM j2 i * (spinM j2 i + 1))

/-- `J_z` in the spin-`j` representation (`j2 = 2j`), indexed by `Fin (j2 + 1)` with `i ↦ m = j − i`.
arXiv:quant-ph/0411133v3, Sec. II, p. 2 (`m` the eigenvalue of `J_z`). -/
noncomputable def spinJz (j2 : ℕ) : Matrix (Fin (j2 + 1)) (Fin (j2 + 1)) ℂ :=
  Matrix.diagonal fun i => (spinM j2 i : ℂ)

/-- `J₊` in the spin-`j` representation (arXiv:quant-ph/0411133v3, Sec. II, unnumbered): `J₊|m⟩ = √(j(j+1) − m(m+1))|m+1⟩`. Raising `m` lowers the
index, so the nonzero entries are `(i − 1, i)`. -/
noncomputable def spinJplus (j2 : ℕ) : Matrix (Fin (j2 + 1)) (Fin (j2 + 1)) ℂ :=
  Matrix.of fun i' i => if (i' : ℕ) + 1 = i then (ladderCoeff j2 i : ℂ) else 0

/-- `J_y = (J₊ − J₋)/(2i)` in the spin-`j` representation; arXiv:quant-ph/0411133v3, Sec. II, p. 3, after Eq. (21):
`J_y = ½ Σ_k σ_y^{(k)}` restricted to one irreducible block. -/
noncomputable def spinJy (j2 : ℕ) : Matrix (Fin (j2 + 1)) (Fin (j2 + 1)) ℂ :=
  (1 / (2 * Complex.I)) • (spinJplus j2 - (spinJplus j2)ᴴ)

/-- **The rotation `T^{(j)} = e^{iθJ_y}`** of arXiv:quant-ph/0411133v3, Sec. II, after Eq. (21),
p. 3, in the spin-`j` representation (`j2 = 2j`).

**Formalization Note.** Mathlib's `NormedSpace.exp`, the sum of the exponential series in the
entrywise topology of matrices. -/
noncomputable def spinRotY (j2 : ℕ) (θ : ℝ) : Matrix (Fin (j2 + 1)) (Fin (j2 + 1)) ℂ :=
  NormedSpace.exp (((θ : ℂ) * Complex.I) • spinJy j2)

/-- The rotation `e^{−iψJ_z}` in the spin-`j` representation (`j2 = 2j`); with `spinRotY` it is the
`T^{(j)}(g_b)` of arXiv:quant-ph/0411133v3, Sec. II, p. 2–3, for a Bloch direction with azimuth `ψ` (the paper has `ψ = 0`). -/
noncomputable def spinRotZ (j2 : ℕ) (ψ : ℝ) : Matrix (Fin (j2 + 1)) (Fin (j2 + 1)) ℂ :=
  NormedSpace.exp ((-(ψ : ℂ) * Complex.I) • spinJz j2)

end QubitPhaseEst
