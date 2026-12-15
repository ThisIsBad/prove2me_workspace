import Definitions.Def_ClonableQMASep_Main_Channels

set_option autoImplicit false

namespace ClonableQMASep.Main

/-- Lemma 2 (Hybrid Bound for Quantum Channels, pp. 11–12), interleaved form. Let `Φ_t`, `Φ̃_t`
(`t < T`) be quantum channels and `Ψ_t` arbitrary quantum channels interleaved after them, let
`ρ_0 = ρ̃_0` be a fixed density operator, `ρ_{t+1} = Ψ_t(Φ_t(ρ_t))` and
`ρ̃_{t+1} = Ψ_t(Φ̃_t(ρ̃_t))`. If `D(Φ_t(ρ̃_t), Φ̃_t(ρ̃_t)) ≤ ε_t` for every `t < T`, then
`D(ρ_T, ρ̃_T) ≤ ∑_{t<T} ε_t`. (With `Ψ_t = id` this is the basic form.) -/
theorem lemma_2 (T : ℕ) (d e : ℕ → Type) [∀ t, Fintype (d t)] [∀ t, DecidableEq (d t)]
    [∀ t, Fintype (e t)] [∀ t, DecidableEq (e t)]
    (Φ Φt : ∀ t, Matrix (d t) (d t) ℂ → Matrix (e t) (e t) ℂ)
    (Ψ : ∀ t, Matrix (e t) (e t) ℂ → Matrix (d (t + 1)) (d (t + 1)) ℂ)
    (hΦ : ∀ t, IsChannel (Φ t)) (hΦt : ∀ t, IsChannel (Φt t)) (hΨ : ∀ t, IsChannel (Ψ t))
    (ρ₀ : Matrix (d 0) (d 0) ℂ) (hρ₀ : IsDensity ρ₀) (ε : ℕ → ℝ)
    (hε : ∀ t, t < T →
      traceDist (Φ t (chainState Φt Ψ ρ₀ t)) (Φt t (chainState Φt Ψ ρ₀ t)) ≤ ε t) :
    traceDist (chainState Φ Ψ ρ₀ T) (chainState Φt Ψ ρ₀ T) ≤ ∑ t ∈ Finset.range T, ε t := by sorry

end ClonableQMASep.Main

