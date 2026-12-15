import Mathlib
import Definitions.Def_SoSPlantedCSP_Reduction_Machine
import Definitions.Def_SoSPlantedCSP_Reduction_KXOR
import Definitions.Def_SoSPlantedCSP_Reduction_IO

namespace SoSPlantedCSP.Reduction

/-- Lemma 3.6 (sample splitting), Basu–Lin–Manohar, STOC 2027 submission #544, printed p. 11
(PDF p. 13), restated p. 14 (PDF p. 16). One randomized real-RAM program `S` and one constant
`C` such that, on input a bit `b`, `ε̂ ∈ (0,1)` and `t ∈ ℕ`, `S` halts within `C · 2^t` steps on
every tape; and if `b = s r` with `s ∈ {−1,1}` and `r ∼ Bias(ε)`, `0 ≤ ε ≤ 1`, the joint law of
the output `(b_1, …, b_t)` over `r` and the tape is `|ε̂ − ε|`-close in total variation to `t`
independent samples of `Bias(s ε / 2t)`, stated as: every event `A ⊆ {−1,1}^t` has probability at
most its target probability plus `|ε̂ − ε|`. -/
theorem lemma_3_6 :
    ∃ S : Program, ∃ C : ℝ, 0 < C ∧
      (∀ (b : ℤˣ) (εhat : ℝ) (t : ℕ), 0 < εhat → εhat < 1 →
        ∀ ω : Tape, HaltsWithin S (encSplit b εhat t) ω ⌊C * 2 ^ t⌋₊) ∧
      (∀ (s : ℤˣ) (ε εhat : ℝ) (t : ℕ), 0 < εhat → εhat < 1 → 0 ≤ ε → ε ≤ 1 →
        ∀ A : Set (Fin t → ℤˣ),
          jointProb (biasMass ε)
              (fun r ω => splitOut t (finalMem S (encSplit (s * r) εhat t) ω) ∈ A) ≤
            prob (iidMass (biasMass (((s : ℤ) : ℝ) * ε / (2 * (t : ℝ))))) (· ∈ A) +
              |εhat - ε|) := by sorry

end SoSPlantedCSP.Reduction

