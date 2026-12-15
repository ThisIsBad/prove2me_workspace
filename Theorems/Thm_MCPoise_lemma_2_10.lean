import Mathlib
import Definitions.Def_MCPoise_MultirootLP
import Definitions.Def_MCPoise_IsStage1

namespace MCPoise

open scoped Classical in
/-- **Lemma 2.10 (aggregate fractional load).**
Jain, Niaparast, Ravi, *Polylog Pairwise Poise: Approximating Multicommodity Multicast*, STOC 2027 submission (manuscript sha256 2c6a7cc5…), Lemma 2.10, pp.18–19: "For every j ∈ [µ] and every edge e ∈ E, Σ_{t∈S′_j} Σ_{p∈Q^t_j, e∈E(p)} y^{j,t}_p ≤ 8x̂_{e,j}. (1) Consequently, for every vertex v ∈ V,
Σ_{e∈δ_G(v)} Σ_{j∈[µ]} Σ_{t∈S′_j} Σ_{p∈Q^t_j, e∈E(p)} y^{j,t}_p ≤ 8L_∆. (2)"

`Q^t_j` holds the surviving paths and `y` the weights after the scaling of p.18. Groups with empty `S_j` are skipped, as on p.17, and contribute `0`.

**Formalization Note.** `e ∈ E(p)` means a copy of `e` is an edge of `p`, read from the vertex list. -/
theorem lemma_2_10 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {μ : ℕ} (r : Fin μ → V)
    (S : Fin μ → Finset V) (LΔ : ℝ) (Lp : ℕ) (x : Sym2 V → Fin μ → ℝ) (f : Fin μ → V → List V → ℝ)
    (hLP : MultirootLP G r S LΔ Lp x f) (C : Fin μ → ℕ) (M : Fin μ → MGraph V)
    (Q : Fin μ → List (MPath V)) (Qt : ∀ j, V → Finset (Fin (Q j).length))
    (hst : ∀ j, (S j).Nonempty →
      IsStage1 G (r j) (S j) Lp (f j) (fun e => x e j) (C j) (M j) (Q j) (Qt j)) :
    (∀ j, ∀ e ∈ G.edgeSet,
      ∑ t ∈ Sprime (S j) Lp (C j) (Q j) (Qt j), ∑ q ∈ surv Lp (Q j) (Qt j) t,
        (if e ∈ pEdges (Q j)[q].vs then yWeight Lp (Q j) (Qt j) t else 0) ≤ 8 * x e j) ∧
    ∀ v, ∑ e ∈ delta G v, ∑ j, ∑ t ∈ Sprime (S j) Lp (C j) (Q j) (Qt j),
      ∑ q ∈ surv Lp (Q j) (Qt j) t,
        (if e ∈ pEdges (Q j)[q].vs then yWeight Lp (Q j) (Qt j) t else 0) ≤ 8 * LΔ := by sorry

end MCPoise

