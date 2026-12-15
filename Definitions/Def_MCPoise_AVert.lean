import Mathlib

namespace MCPoise

/-- A root copy `r_{j,ℓ}`: a root `j ∈ [M]` (`M = k`) and a bucket `ℓ = 0, …, ⌈log₂ M⌉ + 2` (p.11). -/
abbrev Copy (k : ℕ) : Type := Fin k × Fin (Nat.clog 2 k + 3)

/-- **The vertices of the auxiliary graph.**
Jain, Niaparast, Ravi, *Polylog Pairwise Poise: Approximating Multicommodity Multicast*, STOC 2027 submission (manuscript sha256 2c6a7cc5…), §2.1, p.11: "On one side, we add a vertex z_i for each (s_i, t_i) pair in D′; these are referred to as pair
vertices. The other side consists of vertices r_{j,ℓ} for each root r_j and bucket B_ℓ; these vertices are referred to
as root copies."

`Sum.inl i` is `z_i` and `Sum.inr (j, ℓ)` is `r_{j,ℓ}`.

**Formalization Note.** The page's "ℓ = 0, . . . , log M + 2" is read with the ceiling `⌈log₂ M⌉`: every surviving
`λ_{i,j}` lies in `(1/(8M), 1]`, and `1/(8M) < 1/2^ℓ` gives `2^ℓ < 8M`, so `ℓ ≤ ⌈log₂ M⌉ + 2`. -/
abbrev AVert (k : ℕ) : Type := Fin k ⊕ Copy k

/-- The weight `w(e) = 1/2^{ℓ+1}` of an auxiliary edge at the root copy `r_{j,ℓ}` (p.11). -/
noncomputable def wt {k : ℕ} (c : Copy k) : ℝ := 1 / 2 ^ (c.2.val + 1)

end MCPoise
