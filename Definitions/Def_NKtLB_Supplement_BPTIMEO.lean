import Mathlib
import Definitions.Def_NKtLB_Machine
import Definitions.Def_NKtLB_prob

namespace NKtLB.Supplement

/-- **`BPTIME^O[T(n)]`** (for `BPP^{NP}` and `BPTIME^{NP}[n^{poly(log n)}]`, Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), Theorem 4, p.9;
standard): languages decided with two-sided error `1/3` by a randomized machine with (adaptive)
access to the oracle `O` in time `O(T(n))`. There are `M` and `c` such that, with `τ = c·T(|x|) + c`
and `r ∈ {0,1}^τ` on the randomness tape, `x ∈ L` implies `Pr_r[M^O(x; r)` halts within `τ` steps with
output `1] ≥ 2/3`, and `x ∉ L` implies that probability is `≤ 1/3`. -/
def BPTIMEO (O : Set (List Bool)) (T : ℕ → ℕ) : Set (Set (List Bool)) :=
  {L | ∃ (M : Machine) (c : ℕ), ∀ x : List Bool,
    (x ∈ L → (2 / 3 : ℝ) ≤
        prob (c * T x.length + c) (fun r => M.HaltsWith O ⟨x, [], [], r⟩ (c * T x.length + c) [Sym.one])) ∧
    (x ∉ L →
        prob (c * T x.length + c) (fun r => M.HaltsWith O ⟨x, [], [], r⟩ (c * T x.length + c) [Sym.one])
          ≤ (1 / 3 : ℝ))}

end NKtLB.Supplement
