import Definitions.Def_ShendeQSD_Synthesis_muxRot
import Definitions.Def_ShendeQSD_Synthesis_cnotFromSelect
import Definitions.Def_ShendeQSD_Synthesis_rz
import Definitions.Def_ShendeQSD_Synthesis_ry

namespace ShendeQSD.Synthesis

/-- **Theorem 8: demultiplexing multiplexed `R_k` gates, `k = y, z`.**
Shende, Bullock, Markov, *Synthesis of Quantum Logic Circuits*, arXiv:quant-ph/0406176v5,
Theorem 8, p. 11: a multiplexed `R_k` whose selects are a top qubit `s₀` and a bus equals, read
left to right, a multiplexed `R_k` with the bus as selects, a CNOT from `s₀` to the target, a
multiplexed `R_k` with the bus as selects, a CNOT from `s₀` to the target. "It is worth noting
that since every gate appearing in Theorem 8 is symmetric, the order of gates in this
decomposition may be reversed."

For `R = R_z` and `R = R_y`, on the index (target, (`s₀`, bus `σ`)), with `C` = `cnotFromSelect`:
1. every `muxRot R θ` equals `C · muxRot R (θ'' ∘ snd) · C · muxRot R (θ' ∘ snd)` for some
   angles `θ', θ''` of the bus alone;
2. conversely, every such product is a multiplexed `R` with selects (`s₀`, bus);
3. reversed order: every `muxRot R θ` equals `muxRot R (θ' ∘ snd) · C · muxRot R (θ'' ∘ snd) · C`;
4. conversely, every product of the reversed shape is a multiplexed `R`.

**Formalization Note.** Generalization: the bus is any finite type `σ` (the paper's is a register
of qubits, `σ = Qubits (k-1)`). Encoding: the target is the first factor (`muxRot`'s orientation); the
paper draws it at the bottom. `θ' ∘ Prod.snd` is a multiplexed rotation that ignores `s₀`. The
matrix product is the diagram read right to left. -/
theorem demux_rot {σ : Type*} [Fintype σ] [DecidableEq σ] (R : ℝ → Matrix Bool Bool ℂ)
    (hR : R = rz ∨ R = ry) :
    (∀ θ : Bool × σ → ℝ, ∃ θ' θ'' : σ → ℝ,
      muxRot R θ = cnotFromSelect (σ := σ) * muxRot R (θ'' ∘ Prod.snd) *
        cnotFromSelect (σ := σ) * muxRot R (θ' ∘ Prod.snd)) ∧
    (∀ θ' θ'' : σ → ℝ, ∃ θ : Bool × σ → ℝ,
      cnotFromSelect (σ := σ) * muxRot R (θ'' ∘ Prod.snd) *
        cnotFromSelect (σ := σ) * muxRot R (θ' ∘ Prod.snd) = muxRot R θ) ∧
    (∀ θ : Bool × σ → ℝ, ∃ θ' θ'' : σ → ℝ,
      muxRot R θ = muxRot R (θ' ∘ Prod.snd) * cnotFromSelect (σ := σ) *
        muxRot R (θ'' ∘ Prod.snd) * cnotFromSelect (σ := σ)) ∧
    (∀ θ' θ'' : σ → ℝ, ∃ θ : Bool × σ → ℝ,
      muxRot R (θ' ∘ Prod.snd) * cnotFromSelect (σ := σ) *
        muxRot R (θ'' ∘ Prod.snd) * cnotFromSelect (σ := σ) = muxRot R θ) := by sorry

end ShendeQSD.Synthesis

