import Mathlib
import Definitions.Def_MCPoise_MultirootLP
import Definitions.Def_MCPoise_IsStage1

namespace MCPoise

/-- **Lemma 2.9 and the count of `S′_j`.**
Jain, Niaparast, Ravi, *Polylog Pairwise Poise: Approximating Multicommodity Multicast*, STOC 2027 submission (manuscript sha256 2c6a7cc5…), Lemma 2.9, p.18: "The number of discarded paths is at most |S_j|C/4." And after it: "there must be at least |S_j|/3 terminals for which
Σ_{p∈Q^t_j} y^{j,t}_p ≥ 1."

For a feasible Multiroot-LP solution whose `x̂` is normalized, and the data of Stage 1 for a nonempty group `j`: at most `|S_j|C/4` packed paths have length greater
than `4L′_d`, and `|S_j| ≤ 3|S′_j|`.

**Formalization Note.** Both claims are in one item since the second is the page's use of the first. The first counts each path of the packing once ("each
discarded path in the packing is counted once"). -/
theorem lemma_2_9 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {μ : ℕ} (r : Fin μ → V)
    (S : Fin μ → Finset V) (LΔ : ℝ) (Lp : ℕ) (x : Sym2 V → Fin μ → ℝ) (f : Fin μ → V → List V → ℝ)
    (hLP : MultirootLP G r S LΔ Lp x f) (j : Fin μ) (C : ℕ) (M : MGraph V) (Q : List (MPath V))
    (Qt : V → Finset (Fin Q.length))
    (hst : IsStage1 G (r j) (S j) Lp (f j) (fun e => x e j) C M Q Qt) :
    (Q.filter fun p => 4 * Lp < p.es.length).length * 4 ≤ (S j).card * C ∧
      (S j).card ≤ 3 * (Sprime (S j) Lp C Q Qt).card := by sorry

end MCPoise

