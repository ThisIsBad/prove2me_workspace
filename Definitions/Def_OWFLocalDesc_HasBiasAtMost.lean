import Mathlib
set_option autoImplicit false

namespace OWFLocalDesc

/-- **Bias of a map into `𝔽₂^L`.** Myrisiotis, *One-Way Functions and Local Descriptions of Random Data*, STOC 2027 submission
(held manuscript, sha256 d818fa43…4c4e), Theorem 4.3, p.17 and
Lemma 4.4, p.18: `S : {0,1}^h → 𝔽₂^L` has bias at most `ε` on uniform inputs if
`|E_{z∼U_h} (−1)^{⟨v,S(z)⟩}| ≤ ε` for every nonzero `v ∈ 𝔽₂^L`.

**Formalization Note.** `𝔽₂ = ZMod 2`; `⟨v,u⟩` is `dotProduct v u` in `ZMod 2`; `(−1)^a` is
`1` for `a = 0` and `−1` for `a = 1`. -/
def HasBiasAtMost {h L : ℕ} (S : (Fin h → Bool) → (Fin L → ZMod 2)) (ε : ℝ) : Prop :=
  ∀ v : Fin L → ZMod 2, v ≠ 0 →
    |(∑ z : Fin h → Bool, (if dotProduct v (S z) = 0 then (1 : ℝ) else -1)) / (2 : ℝ) ^ h| ≤ ε

/-- The bit list of a vector of `𝔽₂^L`. -/
def vecBits {L : ℕ} (u : Fin L → ZMod 2) : List Bool := List.ofFn fun i => decide (u i = 1)

end OWFLocalDesc
