import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.Basic
import Mathlib.Data.List.FinRange

/-!
Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, §16.6 (Sequential
Decoding), eq. (16.82), p. 499.
-/

open Matrix
open scoped ComplexOrder

namespace WildeQIT.Packing

/-- **Success probability of the sequential decoder** (Wilde, arXiv:1106.1445v8, eq. (16.82),
p. 499). For a code `c_1, …, c_{|ℳ|}`, a code subspace projector `Π`, codeword subspace projectors
`{Π_x}` and a state `σ`, the probability that the sequential decoder, applied to `σ`, answers
"yes" to the code subspace test `{Π, I − Π}`, "no" to the tests `{Π_{c_i}, I − Π_{c_i}}` for
`i = 1, …, m − 1`, and "yes" to the `m`-th test is
`Tr{Π_{c_m} Π̂_{c_{m−1}} ⋯ Π̂_{c_1} Π σ Π Π̂_{c_1} ⋯ Π̂_{c_{m−1}} Π_{c_m}}`, with `Π̂_x ≡ I − Π_x`.

**Formalization Note.** Messages are `Fin M` (index base `0`: the book's message `m` is
`m - 1` here, and the tests before message `m` are those of the messages `i < m`). The product
`Π̂_{c_1} ⋯ Π̂_{c_{m−1}}` is the list product of `I − Π_{c_i}` over `i < m` in increasing order,
and `Π̂_{c_{m−1}} ⋯ Π̂_{c_1}` is the product of the reversed list; for the first message both are
`I`. The value is the real part of the complex trace; `P` stands for the book's `Π` and `Px x` for `Π_x` (`Π` is reserved Lean syntax) (the trace is real when `σ` is Hermitian and
the projectors are Hermitian). The decoder applies to the received state `σ`; in §16.6 it is
`σ_{c_m}`. -/
noncomputable def seqDecodeSuccess {X n : Type} [Fintype n] [DecidableEq n] {M : ℕ}
    (P : Matrix n n ℂ) (Px : X → Matrix n n ℂ) (c : Fin M → X) (m : Fin M)
    (σ : Matrix n n ℂ) : ℝ :=
  let L : List (Matrix n n ℂ) :=
    ((List.finRange M).filter (fun i => decide (i < m))).map (fun i => 1 - Px (c i))
  (Px (c m) * L.reverse.prod * P * σ * P * L.prod * Px (c m)).trace.re

end WildeQIT.Packing
