import Mathlib
import Definitions.Def_AdvFTQC_LargeAlphabet_Compilation

open scoped BigOperators Matrix

namespace AdvFTQC.LargeAlphabet

/-- **Fact 6.13** (arXiv:2608.16857v2, p. 70). For every `a ∈ F_q`:
1. the gate `CX^a` can be implemented using one ancilla qudit initialized to `|0⟩` along with one
   `CCX^{+1}` gate and two `X*` gates: on the qudits `0, 1` (data, control then target) and `2`
   (ancilla), some sequence of exactly these three gates maps `ρ ⊗ |0⟩⟨0|` to
   `CX^a ρ (CX^a)† ⊗ |0⟩⟨0|` for every operator `ρ`;
2. the gate `CCX^a` can be implemented using two ancilla qudits initialized to `|0⟩` along with two
   `CCX^{+1}` gates, one `CCX^{−1}` gate and two `X*` gates: on the qudits `0, 1, 2` (data) and
   `3, 4` (ancillas), some sequence of exactly these five gates maps `ρ ⊗ |00⟩⟨00|` to
   `CCX^a ρ (CCX^a)† ⊗ |00⟩⟨00|`. -/
theorem fact_6_13 {F : Type} [Field F] [Fintype F] [DecidableEq F] (a : F) :
    (∃ gs : List (Gate F (Fin 3) Empty),
      (∃ (e : Fin 3 ↪ Fin 3) (v₁ v₂ : Fin 3) (b₁ b₂ : F),
        gs.Perm [Gate.ccx 1 e, Gate.pauliX b₁ v₁, Gate.pauliX b₂ v₂]) ∧
      ∀ ρ : Op F (Fin 2),
        gateSeqSup gs (fun _ => 1) (embedZero (Fin.castLEEmb (by norm_num)) ρ) =
          embedZero (Fin.castLEEmb (by norm_num)) (sandwich (gateCX a) (gateCX a)ᴴ ρ)) ∧
    (∃ gs : List (Gate F (Fin 5) Empty),
      (∃ (e₁ e₂ e₃ : Fin 3 ↪ Fin 5) (v₁ v₂ : Fin 5) (b₁ b₂ : F),
        gs.Perm [Gate.ccx 1 e₁, Gate.ccx 1 e₂, Gate.ccx (-1) e₃, Gate.pauliX b₁ v₁,
          Gate.pauliX b₂ v₂]) ∧
      ∀ ρ : Op F (Fin 3),
        gateSeqSup gs (fun _ => 1) (embedZero (Fin.castLEEmb (by norm_num)) ρ) =
          embedZero (Fin.castLEEmb (by norm_num)) (sandwich (gateCCX a) (gateCCX a)ᴴ ρ)) := by sorry

end AdvFTQC.LargeAlphabet

