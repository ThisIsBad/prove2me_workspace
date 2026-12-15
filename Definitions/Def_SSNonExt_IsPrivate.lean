import Mathlib
import Definitions.Def_SSNonExt_TV

namespace SSNonExt

/-- The shares `Shr_J(m, k)` of the parties in `J ⊆ [n]` (Definition 2.1, p.5).
D. Aggarwal, *Secret Sharing Despite Non-Extractable Randomness*, arXiv:2610.20173 (version of
2026-11-03, sha256 438a7f71…), Definition 2.1, p.5.

**Formalization Note.** A deterministic sharing map `Shr = (Shr₁, …, Shrₙ) : M × K → C₁ × ⋯ × Cₙ` is
`shr : M → K → Fin n → C`, with party `j` receiving `shr m k j`; all parties share one alphabet `C`
(in this paper both share alphabets are `{0,1} × V`). Parties are indexed from `0`. -/
def shrJ {M K C : Type*} {n : ℕ} (shr : M → K → Fin n → C) (J : Finset (Fin n)) (m : M) (k : K) :
    J → C :=
  fun j => shr m k j

/-- **Perfect correctness** of a `t`-out-of-`n` scheme (Definition 2.1, p.5): for every set `J` of at
least `t` parties there is a reconstruction map `Rec_J` with `Rec_J(Shr_J(m, k)) = m` for all messages
`m` and all keys `k`.
arXiv:2610.20173 (version of 2026-11-03, sha256 438a7f71…), Definition 2.1, p.5.

**Formalization Note.** The reconstruction map of `J` is a function of the shares of `J` alone; it
may not depend on the key or the message. -/
def PerfectlyCorrect {M K C : Type*} {n : ℕ} (t : ℕ) (shr : M → K → Fin n → C) : Prop :=
  ∀ J : Finset (Fin n), t ≤ J.card → ∃ rec : (J → C) → M, ∀ m k, rec (shrJ shr J m k) = m

/-- **δ-privacy for a source class** `S` (Definition 2.1, p.5): for every `P ∈ S`, every set `J` of
fewer than `t` parties and all messages `m, m′`,
`TV(Shr_J(m, K), Shr_J(m′, K)) ≤ δ` with `K ∼ P`. The scheme is perfectly private when `δ = 0`.
arXiv:2610.20173 (version of 2026-11-03, sha256 438a7f71…), Definition 2.1, p.5.

**Formalization Note.** `TV` is the `½ ℓ¹` distance of §2 between the push-forwards
`P.map (Shr_J(m, ·))` and `P.map (Shr_J(m′, ·))`; with `δ = 0` it says that the two laws are equal. -/
def IsPrivate {M K C : Type*} [Fintype C] {n : ℕ} (t : ℕ) (δ : ℝ) (S : Set (PMF K))
    (shr : M → K → Fin n → C) : Prop :=
  ∀ P ∈ S, ∀ J : Finset (Fin n), J.card < t → ∀ m m' : M,
    TV (P.map (shrJ shr J m)) (P.map (shrJ shr J m')) ≤ δ

end SSNonExt
