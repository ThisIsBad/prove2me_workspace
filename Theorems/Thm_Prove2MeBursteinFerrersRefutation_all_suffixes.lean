import Definitions.Def_Prove2MeBursteinFerrersRefutation

open Prove2MeBursteinFerrersRefutation

open scoped BigOperators

theorem Prove2MeBursteinFerrersRefutation.all_suffixes (k : ℕ) (σ : Perm k) :
    fiberCount σ ![2,3,1] = (k+3)^(k+1)-1 ∧
      fiberCount σ ![3,1,2] = (k+3)^(k+1) := by sorry

