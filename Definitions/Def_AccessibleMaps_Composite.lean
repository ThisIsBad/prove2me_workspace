import Mathlib

namespace AccessibleMaps

/-- The composite Hilbert space `ℂ^a ⊗ H` of the system `A` (a finite-dimensional space with
orthonormal basis indexed by `a`) and the ancilla `H`, as vectors of `a` blocks in `H`.

Carteret, Terno & Życzkowski, arXiv:quant-ph/0512167v3, §I, p.1 (PDF p.1), "the combined state of
a system (A) and its environment (B)".

**Formalization Note.** `PiLp 2 (fun _ : a => H)` is the `ℓ²` direct sum of `card a` copies of `H`,
which is isometric to `ℂ^a ⊗ H` for every Hilbert space `H`, including infinite-dimensional ones,
with no completed tensor product needed. -/
abbrev Composite (a H : Type*) : Type _ := PiLp 2 (fun _ : a => H)

end AccessibleMaps
