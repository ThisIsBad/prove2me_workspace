import Definitions.Def_SubspaceEvasion312_Explicit_Supplement_codes

namespace SubspaceEvasion312.Explicit.Supplement
/-- Theorem 28, printed p.14 (PDF p.15). Enc is an encoder of C (linear, image C,
k = dim C). The encoding time T_A + T_Enc is up to one absolute factor K. -/
theorem evasive_subcode :
    ∃ K : ℕ, 0 < K ∧
    ∀ (F : Type) [Field F] [Fintype F] (s n k r c ℓ : ℕ) (R ε ρ : ℝ),
      1 ≤ s → 1 ≤ n → 1 ≤ k → 1 ≤ r → 1 ≤ c → 1 ≤ ℓ → 0 < R → 0 < ε → 0 < ρ →
    ∀ (A : Set (Vec F k)) (C : Code F s n) (E : Vec F k →ₗ[F] Blocks F s n),
      Evasive (F := F) A r c →
      (Fintype.card F : ℝ) ^ ((1 - ε / 2) * k) ≤ (A.ncard : ℝ) →
      IsEncoder C E → R + ε ≤ (k : ℝ) / ((s * n : ℕ) : ℝ) →
      DimensionListRecoverable C ρ ℓ r →
      SetListRecoverable (E '' A) ρ ℓ c ∧ R ≤ setRate (E '' A) ∧
      ∀ (alphabet : Fin (Fintype.card F) ≃ F) (PA PE : Program F) (TA TE BA BE : ℕ),
        Constructable A alphabet PA [] TA BA →
        EvaluatesBlocks PE (fun x => E x) TE BE →
        ∃ (P : Program F) (B : ℕ), B ≤ (BA + BE + TA + TE + 2) ^ K ∧
          EncodableSet (E '' A) alphabet P [] (K * (TA + TE)) B := by sorry
end SubspaceEvasion312.Explicit.Supplement

