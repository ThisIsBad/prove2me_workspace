import Mathlib
import Definitions.Def_SyncPrefix_Huffman_Automata
import Definitions.Def_ResetThreshold748_Words

namespace ResetThreshold748

/-! The maximum corank `D(t)` and the plateau words of Lemma 3.1 (Sungbin Hong, *A uniform 7/48 cubic upper bound for reset thresholds*, hexagon:2611.00506v1, Section 3, pp. 4–5).
Throughout `n = Nat.card σ` and `h = n − 1`. -/

variable {σ α : Type}

/-- `D(t) = max_{|w| ≤ t} (n − rk(w))` (p. 4).

**Formalization Note.** The set of coranks is nonempty (the empty word) and bounded by `n`, so this supremum
of natural numbers is the maximum. -/
noncomputable def maxCorank (A : σ → α → σ) (t : ℕ) : ℕ :=
  sSup {c | ∃ w : List α, w.length ≤ t ∧ corank A w = c}

/-- `ℓ = (2^{j+1} − 1) h` with `h = n − 1` (Lemma 3.1, p. 4). -/
def plateauLength (n j : ℕ) : ℕ := (2 ^ (j + 1) - 1) * (n - 1)

/-- `a₀ = D(2ℓ + h) − C` with `C = D(ℓ)` (equation (3.2), p. 4). The subtraction never truncates, since `D`
is nondecreasing. -/
noncomputable def plateauDefect (A : σ → α → σ) (j : ℕ) : ℕ :=
  maxCorank A (2 * plateauLength (Nat.card σ) j + (Nat.card σ - 1)) -
    maxCorank A (plateauLength (Nat.card σ) j)

/-- `v` is a plateau word for `J` at the index `j`: it has the properties by which Lemma 3.1 (p. 4) selects
the pair `(j, v)`. The word called `v` in Sections 3–5 of the paper is such a word. -/
structure IsPlateauWord (A : σ → α → σ) (J j : ℕ) (v : List α) : Prop where
  /-- `j < J`. -/
  index_lt : j < J
  /-- `|v| ≤ ℓ`. -/
  length_le : v.length ≤ plateauLength (Nat.card σ) j
  /-- `rk(v) = m = n − C`, where `C = D(ℓ)`. -/
  rank_eq : rank A v = Nat.card σ - maxCorank A (plateauLength (Nat.card σ) j)
  /-- `a₀ ≤ ⌊(n − 1)/J⌋`. -/
  defect_le : plateauDefect A j ≤ (Nat.card σ - 1) / J

end ResetThreshold748
