import Mathlib
import Definitions.Def_RobertsonSeymour1986_GM5_IsTreeDecomposition
import Definitions.Def_MinrankTW_Fits
import Definitions.Def_MinrankTW_IsNormalizedFit
import Definitions.Def_MinrankTW_fitCount
import Definitions.Def_MinrankTW_IsCompletion
import Definitions.Def_MinrankTW_supportGraph
import Definitions.Def_MinrankTW_completionCount
import Definitions.Def_MinrankTW_graphConstraints

namespace MinrankTW

/-- **Section 4, "Finish the upper bounds"** (and §1, p.2), Perles–Weinstein, *Efficient Algorithms for Minrank and Index Coding for Low-Treewidth Graphs*, STOC 2027 submission manuscript (sha256 32a91384…c57991), p.15. For graph minrank:
1. replacing every vertex in every bag of a tree decomposition of `G` with bags of size at most
   `w + 1` by its row and column copies gives a tree decomposition of the support graph of the
   graph constraints `S_G` (`S_ii = {1}`, `S_ij = F_q` on edges, `{0}` otherwise), with bags of
   size at most `2w + 2` (support width at most `2w + 1`);
2. the completions of `S_G` are exactly the normalized fitting matrices of `G`;
3. hence the number of rank-`j` completions of `S_G` is the number of rank-`j` normalized
   fitting matrices;
4. by scaling rows, every fitting matrix has a normalized fitting matrix of the same rank (p.2);
5. `⌊(2w + 2)²/4⌋ = (w + 1)²`, so Theorem 2 gives `q^{(w+1)²} poly(n)`.

**Formalization Note** The row copy of `v` is `Sum.inl v` and the column copy `Sum.inr v`; the
new bag of node `s` is `X_s ⊔ X_s` (`Finset.disjSum`). -/
theorem support_doubling (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    (∀ (n : ℕ) (T : Type) (G : SimpleGraph (Fin n)) (t : SimpleGraph T) (X : T → Finset (Fin n))
      (w : ℕ), RobertsonSeymour1986.GM5.IsTreeDecomposition G t X → (∀ s, (X s).card ≤ w + 1) →
      RobertsonSeymour1986.GM5.IsTreeDecomposition (supportGraph (graphConstraints F G)) t
          (fun s => (X s).disjSum (X s)) ∧
        ∀ s, ((X s).disjSum (X s)).card ≤ 2 * w + 2) ∧
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (M : Matrix (Fin n) (Fin n) F),
      IsCompletion (graphConstraints F G) M ↔ IsNormalizedFit G M) ∧
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (j : ℕ),
      completionCount (graphConstraints F G) j = fitCount F G j) ∧
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (M : Matrix (Fin n) (Fin n) F),
      Fits G M → ∃ M' : Matrix (Fin n) (Fin n) F, IsNormalizedFit G M' ∧ M'.rank = M.rank) ∧
    ∀ w : ℕ, (2 * w + 2) ^ 2 / 4 = (w + 1) ^ 2 := by sorry

end MinrankTW

