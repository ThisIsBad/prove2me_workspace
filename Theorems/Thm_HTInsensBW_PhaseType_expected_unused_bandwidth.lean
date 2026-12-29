import Mathlib
import Definitions.Def_HTInsensBW_PhaseType_Model

namespace HTInsensBW.PhaseType

/-- **`E[U_ℓ] = ε C_ℓ`, p. 32.** (Wang, Maguluri, Srikant, Ying, Heavy-traffic insensitive bounds for weighted proportionally fair bandwidth sharing policies, arXiv:1808.02120v2, p. 32, proof of Theorem 4, step (ii).)
For `0 < ε < 1`, every stationary distribution `π` of the `ε`-th system and every critically
loaded link `ℓ ∈ L_s`, the expected unused bandwidth is finite and equals `ε C_ℓ`.

**Formalization Note** The standing hypotheses of §2 and §6 are explicit: `H` has 0/1 entries and full row rank
(p. 5); every route uses at least one link and every capacity is positive (implicit on p. 5 and in
(31): without them the allocation problem (2)–(4) has no optimum); `κ_r > 0` and `λ^(0)_r > 0`
(pp. 5, 7); `λ^(0)` is on the boundary of the capacity region, encoded as (7)–(8):
`Σ_{r : ℓ ∈ r} ρ^(0)_r ≤ C_ℓ` for all links with at least one link critical (`L_s ≠ ∅`); and `x` is
the weighted proportionally fair allocation (2)–(4), as a function of the route totals. The class
`D` (p. 22) is carried by the fields of `PhaseTypeD`.
The page derives `Δw_ℓ = -ε C_ℓ + U_ℓ` using `δ_ℓ = 0`, so the identity is for `ℓ ∈ L_s`, which
is how the proof uses it (for other links `E[U_ℓ] = δ_ℓ + ε (C_ℓ - δ_ℓ)`). -/
theorem expected_unused_bandwidth {L R : ℕ} (N : BWNetwork L R)
    (hH01 : ∀ ℓ r, N.H ℓ r = 0 ∨ N.H ℓ r = 1) (hrank : N.H.rank = L)
    (hroute : ∀ r, ∃ ℓ, N.H ℓ r = 1) (hC : ∀ ℓ, 0 < N.C ℓ)
    (hκ : ∀ r, 0 < N.κ r) (hlam0 : ∀ r, 0 < N.lam0 r)
    (hload : ∀ ℓ, ∑ r, N.H ℓ r * routeLoad0 N r ≤ N.C ℓ) (hLs : (critical N).Nonempty)
    (x : (Fin R → ℕ) → Fin R → ℝ) (hx : ∀ m, IsWPFAllocation N m (x m)) :
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ π : State N → ℝ, IsStationary (rates N x ε) π →
      ∀ ℓ ∈ critical N, Summable (fun n => π n * unused N x n ℓ) ∧
        ∑' n, π n * unused N x n ℓ = ε * N.C ℓ := by sorry

end HTInsensBW.PhaseType

