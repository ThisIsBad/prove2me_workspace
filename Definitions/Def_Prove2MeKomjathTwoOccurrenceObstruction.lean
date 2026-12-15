import Mathlib

namespace Prove2MeKomjathTwoOccurrenceObstruction

def support (x : ℕ → Bool) : Set ℕ := {i | x i=true}

abbrev InfiniteSetCode := {x : ℕ → Bool // (support x).Infinite}

def ClosedOnInfinite (F : Set (Set ℕ)) : Prop :=
  IsClosed {x : InfiniteSetCode | support x.val ∈ F}

end Prove2MeKomjathTwoOccurrenceObstruction