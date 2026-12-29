import Mathlib
import Definitions.Def_NKtLB_IsValidUniversal
import Definitions.Def_NKtLB_IsReconstructivePRG
import Definitions.Def_NKtLB_rK
import Definitions.Def_NKtLB_nKt
import Definitions.Def_NKtLB_NTIME
import Definitions.Def_NKtLB_coNTIME
import Definitions.Def_NKtLB_expBound
import Definitions.Def_NKtLB_RnKt

namespace NKtLB

/-- **Claim 106 (a guessed string of high `nKt` derandomizes `rK^L`)** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), Claim 106, p.72), in
the setting of the proof of Lemma 105: "Let `n′ = C₁(n + m + l + r + ⌈log t⌉ + ⌈1/γ⌉)`, where `C₁` is
some constant whose value will be determined later, and let `N′ = ⌈n′/γ⌉`. Let
`G : {0,1}^{N′} × {0,1}^d → {0,1}^r` be the pseudorandom generator of Lemma 31, with `ε = 1/6`. Let
`M^{(-)}` be the program of `rK^{(t;r),L^{≤l}}(x | y)`, such that `Pr_{w∼U_r}[M^{L^{≤l}}(y, w) = x in t
steps] ≥ 2/3`. … Claim 106. If `C₁` is some large enough constant, then for any `s ∈ {0,1}^{N′}`
satisfying `nKt(s) ≥ n′`, it holds that `Pr_{z∼U_d}[M^{L^{≤l}}(y, G(s, z)) = x in t steps] > 1/2`."

The setting of Lemma 105: `ε, γ ∈ (0, 1)`, `L ∈ NTIME[2^{εn}] ∩ coNTIME[2^{εn}]`, `nKt(x) ≥ γ|x|`
for all `x ∈ L`, and `L ∩ {0,1}^n ≠ ∅` for every `n`; `n, m` large enough, `x ∈ {0,1}^n`,
`y ∈ {0,1}^m`.

**Formalization Note.** "The program of `rK`" is a program `M` of length exactly
`rK^{(t;r),L^{≤l}}(x | y)` that qualifies (query bound on every `w`, success at least `2/3`); for
an arbitrary long qualifying program the claim fails (a program can hard-wire one `s` and fail
exactly on `G(s, ·)`). `G = F.G N′ r 6`. "`C₁` large enough" is `C₁ ≥ C₁₀` with `C₁₀` before
`ε, γ, L`, and "large enough `n, m`" is a threshold `N₀` after `L`, as in Lemma 105. -/
theorem claim_106 (U : Machine) (code : Machine → List Bool) (hU : IsValidUniversal U code)
    (c : ℕ) (F : PRGFamily) (hF : IsReconstructivePRG c F) :
    ∃ C₁₀ : ℕ, ∀ C₁ : ℕ, C₁₀ ≤ C₁ → ∀ ε γ : ℝ, 0 < ε → ε < 1 → 0 < γ → γ < 1 →
      ∀ L : Set (List Bool), L ∈ NTIME (expBound ε) → L ∈ coNTIME (expBound ε) →
        L ⊆ RnKt U (fun k => γ * k) →
        (∀ n : ℕ, ∃ x ∈ L, x.length = n) →
      ∃ N₀ : ℕ, ∀ n m : ℕ, N₀ ≤ n → N₀ ≤ m → ∀ (l t r : ℕ) (x y : List Bool),
        x.length = n → y.length = m →
        ∀ M : List Bool, (M.length : ℕ∞) = rK U L l t r (2 / 3) x y →
          (∀ w : List Bool, w.length = r → U.QueryBounded L l ⟨M, y, [], w⟩ t) →
          (2 / 3 : ℝ) ≤ prob r (fun w => U.HaltsWith L ⟨M, y, [], w⟩ t (bitsSym x)) →
        ∀ n' N' : ℕ, n' = C₁ * (n + m + l + r + Nat.clog 2 t + ⌈1 / γ⌉₊) →
          N' = ⌈(n' : ℝ) / γ⌉₊ →
        ∀ s : List Bool, s.length = N' → (n' : ℕ∞) ≤ nKt U ∅ ⊤ s [] [] →
          (1 / 2 : ℝ) < prob (F.d N' r 6)
            (fun z => U.HaltsWith L ⟨M, y, [], F.G N' r 6 s z⟩ t (bitsSym x)) := by sorry

end NKtLB

