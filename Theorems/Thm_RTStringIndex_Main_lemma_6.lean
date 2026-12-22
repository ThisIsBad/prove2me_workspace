import Mathlib
import Definitions.Def_RTStringIndex_Main_Leaves

set_option autoImplicit false

namespace RTStringIndex.Main

/-- **Lemma 6.** Kucherov, Nekrich, STOC 2027 submission #1543 (October 2026), p.15. "In any block
B, significant leaves are marked with O(log³ n) distinct symbols." p.14: "The list L_L is divided
into blocks of size Θ(log⁵ n)"; p.4: τ = log⁵ n, ρ = log² n.

**Formalization Note.** For every block-size constant `K` there is a constant `C` such that, for
every `n`, every main text `T` with `|T| ≤ n` (`n` is the current length of the whole text), every
admissible PST state with `τ = log₂⁵ n`, every leaf list `L_L` and every block `B` of `L_L` with at
most `K log₂⁵ n` leaves, the significant leaves of `B` (with `ρ = log₂² n`) carry at most
`C log₂³ n` distinct marks. At `n ≤ 1`, `τ = 0` and no admissible state exists. -/
theorem lemma_6 (K : ℝ) :
    ∃ C : ℝ, ∀ (n : ℕ) (T : List ℕ), T.length ≤ n →
      ∀ (Big : Set (List Chr)) (D : Finset CPath) (lev : CPath → ℕ),
        Admissible (sufSet T) (tauPar n) Big D lev →
        ∀ pos : List Chr → ℕ, IsLeafList (sufSet T) Big D pos →
        ∀ lo hi : ℕ, ((block (sufSet T) pos lo hi).card : ℝ) ≤ K * tauPar n →
          ((sigSymbols T Big D (rhoPar n) (block (sufSet T) pos lo hi)).card : ℝ) ≤
            C * Real.logb 2 n ^ 3 := by sorry

end RTStringIndex.Main

