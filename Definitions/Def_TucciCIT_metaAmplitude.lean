import Mathlib

namespace TucciCIT

/-- Tucci, *Quantum Entanglement and Conditional Information Transmission*,
arXiv:quant-ph/9909041v2, eq. (4.2), p.8 (PDF p.8), and the first table on p.8.

The amplitude of the meta state `|ψ_meta⟩ = Σ_{x,y} ψ(x,y) |e = (x,y), x, y⟩` of the QB net of
Fig. 3 (p.7). A basis index of `H_e ⊗ H_x ⊗ H_y` is `(e, x, y)` with `e = (e₁, e₂) ∈ S_x × S_y`,
`x ∈ S_x`, `y ∈ S_y`. The amplitude is `ψ(e₁, e₂)` when `x = e₁` and `y = e₂` (the table's
`δ(x, e₁)` at node x and `δ(y, e₂)` at node y), and `0` otherwise.

**Formalization Note.** `X`, `Y` are the paper's finite sets `S_x`, `S_y`; the rectangular
matrix `ψ : Matrix X Y ℂ` has entries `ψ x y = ψ(x,y)`. For the a priori net of the first table
on p.8, `ψ` is the rotated amplitude `ψ = U ψ⁰ V†` (eq. (4.9)); the definition takes `ψ` as given.
No normalization is imposed here; the theorems that need `Σ|ψ(x,y)|² = 1` assume it. -/
def metaAmplitude {X Y : Type*} [DecidableEq X] [DecidableEq Y] (ψ : Matrix X Y ℂ)
    (i : (X × Y) × X × Y) : ℂ :=
  if i.1 = i.2 then ψ i.2.1 i.2.2 else 0

end TucciCIT
