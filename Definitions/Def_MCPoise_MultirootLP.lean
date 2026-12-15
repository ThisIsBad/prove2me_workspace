import Mathlib
import Definitions.Def_MCPoise_IsPathIn

namespace MCPoise

/-- **Feasibility for Multiroot-LP.**
Jain, Niaparast, Ravi, *Polylog Pairwise Poise: Approximating Multicommodity Multicast*, STOC 2027 submission (manuscript sha256 2c6a7cc5…), (Multiroot-LP), p.15, with "P^j_t to denote the set of all r_j-t paths of length at most L′_d":
```
Σ_{e∈δ(v)} Σ_{j∈[μ]} x̂_{e,j} ≤ L_∆          ∀v ∈ V
Σ_{p∈P^j_t : e∈p} f̂_p ≤ x̂_{e,j}             ∀e ∈ E, j ∈ [μ], t ∈ S_j
Σ_{p∈P^j_t} f̂_p = 1                          ∀t ∈ S_j, j ∈ [μ]
x̂_{e,j}, f̂_p ∈ [0, 1]                        ∀e ∈ E, j ∈ [μ], p ∈ ∪_{t,j} P^j_t
```
**Formalization Note.** `f j t` holds the flow variables for the terminal `t` of the group `j`; only its values on the finite
set `P^j_t` enter. -/
structure MultirootLP {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {μ : ℕ}
    (r : Fin μ → V) (S : Fin μ → Finset V) (LΔ : ℝ) (Lp : ℕ)
    (x : Sym2 V → Fin μ → ℝ) (f : Fin μ → V → List V → ℝ) : Prop where
  degree : ∀ v, ∑ e ∈ delta G v, ∑ j, x e j ≤ LΔ
  capacity : ∀ e ∈ G.edgeSet, ∀ j, ∀ t ∈ S j, pathLoad (pathSet G (r j) t Lp) (f j t) e ≤ x e j
  unit : ∀ j, ∀ t ∈ S j, ∑ᶠ p ∈ pathSet G (r j) t Lp, f j t p = 1
  x_mem : ∀ e ∈ G.edgeSet, ∀ j, 0 ≤ x e j ∧ x e j ≤ 1
  f_mem : ∀ j, ∀ t ∈ S j, ∀ p ∈ pathSet G (r j) t Lp, 0 ≤ f j t p ∧ f j t p ≤ 1

end MCPoise
