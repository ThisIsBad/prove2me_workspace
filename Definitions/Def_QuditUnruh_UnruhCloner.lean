import Mathlib

/-!
# The qudit Unruh channel and the 1 → k universal qudit cloner

Jochym-O'Connor, Brádler, Wilde, arXiv:1103.0286v2.

* Definition 1 and Eq. (3) (p. 3): for a single-excitation input `|ψ⟩ = ∑_i β_i a_i†|vac⟩`,
  "`U|ψ⟩_{AE} = (1/cosh^{d+1} r) ∑_{k=1}^∞ tanh^{k-1} r ∑_{N(k-1)} ∑_{i=1}^d √(1+n_i) β_i
  |(n_1, …, 1+n_i, …, n_d)⟩_B |(n_1, …, n_d)⟩_E` (3), where `N(k) = {n_i, 1 ≤ i ≤ d |
  ∑_i n_i = k}`", with `z = tanh² r` (p. 3), so `1/cosh^{d+1} r = (1-z)^{(d+1)/2}` and
  `tanh^{k-1} r = z^{(k-1)/2}`.
* Definition 2 (p. 4), `N = 1`, `M = k`: `U|n⃗⟩ ⊗ R = ∑_{j⃗} α_{n⃗ j⃗} |n⃗ + j⃗⟩ ⊗ R_{j⃗}`
  (8), the sum over `j⃗` with `∑_i j_i = M - N`, the `R_{j⃗}` orthonormal, and
  `α_{n⃗ j⃗} = √((M-N)!(N+d-1)!/(M+d-1)!) √(∏_i (n_i+j_i)!/(n_i! j_i!))` (9).
* `p_k(z) = (1-z)^{d+1} z^{k-1} C(k+d-1, d)` (p. 16).
-/

namespace QuditUnruh

/-- The finite set `N(m) = B(m)` of `d`-mode occupation vectors `(n_1, …, n_d) ∈ ℕ^d` with
`∑_i n_i = m` (p. 3), as a type: the basis of the `m`-photon block of the `d`-mode Fock space,
equivalently of the completely symmetric subspace of `m` qudits (Definition 2, Remark 7). -/
abbrev Occ (d m : ℕ) : Type := ↥(Finset.Nat.antidiagonalTuple d m)

/-- `M_k = C(k+d-1, d)` (Eq. (32), Theorem 16). -/
def Mk (d k : ℕ) : ℕ := Nat.choose (k + d - 1) d

/-- The block weight `p_k(z) = (1-z)^{d+1} z^{k-1} C(k+d-1, d)` (p. 16). -/
noncomputable def pk (d : ℕ) (z : ℝ) (k : ℕ) : ℝ :=
  (1 - z) ^ (d + 1) * z ^ (k - 1) * (Nat.choose (k + d - 1) d : ℝ)

/-- **Isometric extension of the qudit Unruh channel** (Eq. (3)) with `z = tanh² r ∈ [0, 1)`,
from the input `ℂ^d` (basis `|i⟩ = a_i†|vac⟩`, `i : Fin d`) into the tensor product of Bob's and
Eve's `d`-mode Fock spaces, both with the occupation-number basis `|(n_1, …, n_d)⟩`,
`n : Fin d → ℕ`:
`⟨n_B, n_E|V_z|i⟩ = (1-z)^{(d+1)/2} z^{(∑ n_E)/2} √(1 + (n_E)_i)` if `n_B = n_E + e_i`, and `0`
otherwise (`k - 1 = ∑_j (n_E)_j` is Eve's photon number, `k` Bob's). -/
noncomputable def unruhV (d : ℕ) (z : ℝ) : (Fin d → ℕ) × (Fin d → ℕ) → Fin d → ℂ :=
  fun be i =>
    if be.1 = be.2 + Pi.single i 1 then
      ((Real.sqrt ((1 - z) ^ (d + 1) * z ^ (∑ j, be.2 j) * (1 + (be.2 i : ℝ))) : ℝ) : ℂ)
    else 0

/-- **Isometric extension of the `1 → k` universal qudit cloner** `Cl^{(d)}_{1→k}`
(Definition 2 with `N = 1`, `M = k`): the input qudit `|i⟩` is the symmetric state `n⃗ = e_i`;
Bob's output space is spanned by the completely symmetric states `|n⃗⟩`, `n⃗ ∈ N(k)`, and the
auxiliary states `R_{j⃗}`, `j⃗ ∈ N(k-1)`, are an orthonormal basis of the environment. By (9),
`α_{e_i, j⃗} = √((k-1)! d!/(k+d-1)!) √(1 + j_i) = √((1 + j_i)/M_k)`, so
`⟨n⃗, j⃗|V_k|i⟩ = √((1 + j_i)/C(k+d-1, d))` if `n⃗ = e_i + j⃗`, and `0` otherwise. -/
noncomputable def clonerV (d k : ℕ) : Occ d k × Occ d (k - 1) → Fin d → ℂ :=
  fun be i =>
    if (be.1 : Fin d → ℕ) = (be.2 : Fin d → ℕ) + Pi.single i 1 then
      ((Real.sqrt ((1 + ((be.2 : Fin d → ℕ) i : ℝ)) / (Mk d k : ℝ)) : ℝ) : ℂ)
    else 0

end QuditUnruh
