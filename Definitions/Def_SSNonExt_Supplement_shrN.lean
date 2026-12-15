import Mathlib
import Definitions.Def_SSNonExt_scheme

namespace SSNonExt.Supplement

open SSNonExt

/-- The key set `𝒦_n = {C_i^{(c)} : c ∈ [n−1], i ∈ V} ∪ {X_i^{(j)} : j ∈ [n], i ∈ V}` of §4.1 (p.8).
D. Aggarwal, *Secret Sharing Despite Non-Extractable Randomness*, arXiv:2610.20173 (version of
2026-11-03, sha256 438a7f71…), §4.1, p.8 (PDF p.8).

**Formalization Note.** `Sum.inl (c, i)` is the central key `C_i^{(c+1)}` (`c : Fin (n − 1)`) and
`Sum.inr (j, i)` is the side key `X_i^{(j+1)}` (`j : Fin n`); indices `[n−1]`, `[n]` are counted from
`0`. The `n − 1` central keys at one index are distinct keys. -/
abbrev KeyN (b n : ℕ) : Type := (Fin (n - 1) × V b) ⊕ (Fin n × V b)

/-- The index `i ∈ V` of a key `C_i^{(c)}` or `X_i^{(j)}` (§4.1, p.8). -/
def keyIndexN {b n : ℕ} : KeyN b n → V b
  | Sum.inl (_, i) => i
  | Sum.inr (_, i) => i

/-- The scheme `Π_{b,n}` of display (5), p.8: party `j` receives
`Shr_j(m, C_i^{(c)}) = α_j i + m`, `Shr_j(m, X_i^{(j′)}) = ī` (tagged `i`) if `j = j′` and
`α_j i + m` if `j ≠ j′`.
arXiv:2610.20173 (version of 2026-11-03, sha256 438a7f71…), §4.1, display (5), p.8.

**Formalization Note.** A sharing map in the format of Definition 2.1 (`SSNonExt.shrJ`):
`shrN α m k j` is party `j`'s share, in the alphabet `Share b = {0,1} × V`, `(false, x)` untagged `x`,
`(true, x)` tagged `x̄`. The elements `α_1, …, α_n` are the function `α : Fin n → V b`. -/
noncomputable def shrN {b n : ℕ} (α : Fin n → V b) (m : V b) : KeyN b n → Fin n → Share b
  | Sum.inl (_, i), j => (false, α j * i + m)
  | Sum.inr (j', i), j => if j = j' then (true, i) else (false, α j * i + m)

/-- The support `Ω_T = {C_i^{(c)} : i ∈ T, c ∈ [n−1]} ∪ {X_i^{(j)} : i ∉ T, j ∈ [n]}` of display (6),
p.8: all central keys at indices in `T`, all side keys at indices outside `T`.
`Finset.disjSum A B` is the set `{inl a : a ∈ A} ∪ {inr b : b ∈ B}`.
arXiv:2610.20173 (version of 2026-11-03, sha256 438a7f71…), §4.1, display (6), p.8. -/
noncomputable def OmegaN {b n : ℕ} (T : Finset (V b)) : Finset (KeyN b n) :=
  (Finset.univ ×ˢ T).disjSum (Finset.univ ×ˢ Tᶜ)

/-- For `n ≥ 2`, `Ω_T` is nonempty: it contains `C_0^{(1)}` if `0 ∈ T` and `X_0^{(1)}` otherwise. -/
theorem OmegaN_nonempty {b n : ℕ} (hn : 2 ≤ n) (T : Finset (V b)) :
    (OmegaN (n := n) T).Nonempty := by
  by_cases h : (0 : V b) ∈ T
  · exact ⟨Sum.inl (⟨0, by omega⟩, 0), by simp [OmegaN, Finset.mem_disjSum, h]⟩
  · exact ⟨Sum.inr (⟨0, by omega⟩, 0), by simp [OmegaN, Finset.mem_disjSum, h]⟩

/-- The source `P_T = U_{Ω_T}` of display (6), p.8 (uniform on `Ω_T`). -/
noncomputable def srcPN {b n : ℕ} (hn : 2 ≤ n) (T : Finset (V b)) : PMF (KeyN b n) :=
  PMF.uniformOfFinset (OmegaN T) (OmegaN_nonempty hn T)

/-- The source class `𝒮_{b,n} = {P_T : T ⊆ V}` (§4.1, p.8). It depends neither on `α`, on the
message nor on any extractor. -/
def srcClassN {b n : ℕ} (hn : 2 ≤ n) : Set (PMF (KeyN b n)) :=
  Set.range (srcPN (b := b) hn)

/-- For `n ≥ 2` the key set `𝒦_n` is nonempty (needed to speak of the min-entropy of a source on it). -/
theorem keyN_nonempty {b n : ℕ} (hn : 2 ≤ n) : Nonempty (KeyN b n) :=
  ⟨Sum.inr (⟨0, by omega⟩, 0)⟩

end SSNonExt.Supplement
