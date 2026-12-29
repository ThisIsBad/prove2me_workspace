import Mathlib
import Definitions.Def_HTInsensBW_PhaseType_Model
import Definitions.Def_HTInsensBW_PhaseType_InnerProduct

namespace HTInsensBW.PhaseType

open Matrix MeasureTheory

/-- **(80), p. 30 — the steady-state drift identity for `‖n^s_∥‖²`.** (Wang, Maguluri, Srikant, Ying, Heavy-traffic insensitive bounds for weighted proportionally fair bandwidth sharing policies, arXiv:1808.02120v2, p. 30, (79)–(80).)
For `0 < ε < 1` and every stationary distribution `π` of the `ε`-th system, the three expectations
below are finite and
`ε E[⟨N̄^s_∥, (-Sᵀ)ρ^(0)⟩] = E[⟨N̄^s_∥, (-Sᵀ)(ρ^(0) - N̄x)⟩] + ½ E[B_1(N̄)]`,
where `n^s_∥` is the `M`-orthogonal projection of `n` onto the span of `b^(ℓ)`, `ℓ ∈ L_s`, and `B_1`
is the p. 30 term.

**Formalization Note** The standing hypotheses of §2 and §6 are explicit: `H` has 0/1 entries and full row rank
(p. 5); every route uses at least one link and every capacity is positive (implicit on p. 5 and in
(31): without them the allocation problem (2)–(4) has no optimum); `κ_r > 0` and `λ^(0)_r > 0`
(pp. 5, 7); `λ^(0)` is on the boundary of the capacity region, encoded as (7)–(8):
`Σ_{r : ℓ ∈ r} ρ^(0)_r ≤ C_ℓ` for all links with at least one link critical (`L_s ≠ ∅`); and `x` is
the weighted proportionally fair allocation (2)–(4), as a function of the route totals. The class
`D` (p. 22) is carried by the fields of `PhaseTypeD`.
The printed (80) drops the closing `⟩` of both inner products (typo). -/
theorem eq_80 {L R : ℕ} (N : BWNetwork L R)
    (hH01 : ∀ ℓ r, N.H ℓ r = 0 ∨ N.H ℓ r = 1) (hrank : N.H.rank = L)
    (hroute : ∀ r, ∃ ℓ, N.H ℓ r = 1) (hC : ∀ ℓ, 0 < N.C ℓ)
    (hκ : ∀ r, 0 < N.κ r) (hlam0 : ∀ r, 0 < N.lam0 r)
    (hload : ∀ ℓ, ∑ r, N.H ℓ r * routeLoad0 N r ≤ N.C ℓ) (hLs : (critical N).Nonempty)
    (x : (Fin R → ℕ) → Fin R → ℝ) (hx : ∀ m, IsWPFAllocation N m (x m)) :
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ π : State N → ℝ, IsStationary (rates N x ε) π →
      Summable (fun n => π n * mInner N (projS N (toReal N n)) ((-Sfull N)ᵀ *ᵥ rho0 N)) ∧
      Summable (fun n => π n *
        mInner N (projS N (toReal N n)) ((-Sfull N)ᵀ *ᵥ (rho0 N - nx N x n))) ∧
      Summable (fun n => π n * B1 N x ε n) ∧
      ε * ∑' n, π n * mInner N (projS N (toReal N n)) ((-Sfull N)ᵀ *ᵥ rho0 N) =
        ∑' n, π n * mInner N (projS N (toReal N n)) ((-Sfull N)ᵀ *ᵥ (rho0 N - nx N x n)) +
          (1 / 2) * ∑' n, π n * B1 N x ε n := by sorry

end HTInsensBW.PhaseType

