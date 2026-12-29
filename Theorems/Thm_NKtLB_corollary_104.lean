import Mathlib
import Definitions.Def_NKtLB_IsValidUniversal
import Definitions.Def_NKtLB_IsReconstructivePRG
import Definitions.Def_NKtLB_rK
import Definitions.Def_NKtLB_toEReal

namespace NKtLB

/-- **Corollary 104 (an `rK` upper bound from a distinguisher)** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), Corollary 104, p.70): "For
sufficiently large `n, m ∈ ℕ` such that `m ≤ 2^n`, and any `ε ∈ (0, 1)`, let `G` be the generator
of Lemma 31. Consider any string `x ∈ {0,1}^n`, oracle `O`, parameters `l, n′, t ∈ ℕ`, string
`y ∈ {0,1}^{n′}`, and algorithm `B^{(-)} : {0,1}^m × {0,1}^{n′} × {0,1}^{r′} → {0,1}` running in time
`t`. If it holds that `Pr_{z∼U_d, w′∼U_{r′}}[B^{O^{≤l}}(G(x; z), y, w′) = 1] −
Pr_{w∼U_m, w′∼U_{r′}}[B^{O^{≤l}}(w, y, w′) = 1] ≥ 2ε`, then we have
`rK^{(poly(n·t/ε);O(r′+m)),O^{≤l}}(x | y) ≤ m + |B| + O(log³(n/ε))`, where `|B|` is the description
length of `B`."

**Formalization Note.** `G` is `F.G n m k` with `k = ⌈1/ε⌉` for a family `F` satisfying
`IsReconstructivePRG c F`. `B` is a program run by `U` with `(s, y)` (encoded by `tupleEnc`) on the
auxiliary tape and `w′` on the randomness tape, oracle `O` with queries of length at most `l`;
"running in time `t`" is: on every `s ∈ {0,1}^m`, `w′ ∈ {0,1}^{r′}` it halts within `t` steps with
output `0` or `1`. "`= 1`" is output `1`. `poly(n·t/ε)` is `⌈C·(n·t/ε)^C⌉ + C`, `O(r′+m)` is
`C·(r′+m) + C`, `O(log³(n/ε))` is `C·log₂³(n/ε) + C`; `C` and the threshold `N₀` come after `U, F`
and before all data. -/
theorem corollary_104 (U : Machine) (code : Machine → List Bool) (hU : IsValidUniversal U code)
    (c : ℕ) (F : PRGFamily) (hF : IsReconstructivePRG c F) :
    ∃ C N₀ : ℕ, ∀ n m : ℕ, N₀ ≤ n → N₀ ≤ m → m ≤ 2 ^ n → ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ x : List Bool, x.length = n → ∀ (O : Set (List Bool)) (l n' t : ℕ) (y : List Bool),
      y.length = n' → ∀ (r' : ℕ) (B : List Bool),
        (∀ s w' : List Bool, s.length = m → w'.length = r' →
          U.QueryBounded O l ⟨B, tupleEnc [s, y], [], w'⟩ t ∧
          (U.HaltsWith O ⟨B, tupleEnc [s, y], [], w'⟩ t [Sym.zero] ∨
            U.HaltsWith O ⟨B, tupleEnc [s, y], [], w'⟩ t [Sym.one])) →
        2 * ε ≤ prob (F.d n m ⌈1 / ε⌉₊ + r') (fun v =>
            U.HaltsWith O ⟨B, tupleEnc [F.G n m ⌈1 / ε⌉₊ x (v.take (F.d n m ⌈1 / ε⌉₊)), y], [],
              v.drop (F.d n m ⌈1 / ε⌉₊)⟩ t [Sym.one]) -
          prob (m + r') (fun v =>
            U.HaltsWith O ⟨B, tupleEnc [v.take m, y], [], v.drop m⟩ t [Sym.one]) →
        toEReal (rK U O l (⌈(C : ℝ) * ((n : ℝ) * t / ε) ^ C⌉₊ + C) (C * (r' + m) + C) (2 / 3) x y) ≤
          ((m + B.length + C * (Real.logb 2 ((n : ℝ) / ε)) ^ 3 + C : ℝ) : EReal) := by sorry

end NKtLB

