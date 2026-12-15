import Definitions.Def_SubspaceEvasion312_Explicit_construction

noncomputable section

namespace SubspaceEvasion312.Explicit.Supplement
open scoped BigOperators

/-- The words of a (not necessarily additive) code within block Hamming distance
rho * m of some word of the product list S_1 x ... x S_m. -/
def listRecovered {F : Type} {s m : ℕ} (C : Set (Blocks F s m))
    (S : Fin m → Finset (Vec F s)) (ρ : ℝ) : Set (Blocks F s m) :=
  {c | c ∈ C ∧ ∃ y : Blocks F s m, (∀ i, y i ∈ S i) ∧ (hamming c y : ℝ) ≤ ρ * m}

/-- Standard (rho, ell, L) list recovery (printed p. 2), for any set of words.
Every finite subset of the list is bounded, so an infinite list never passes. -/
def SetListRecoverable {F : Type} {s m : ℕ} (C : Set (Blocks F s m))
    (ρ : ℝ) (ℓ L : ℕ) : Prop :=
  ∀ S : Fin m → Finset (Vec F s), (∀ i, (S i).card ≤ ℓ) →
    ∀ T : Finset (Blocks F s m), (↑T : Set (Blocks F s m)) ⊆ listRecovered C S ρ →
      T.card ≤ L

/-- Definition 27: every recovered list lies in a subspace of dimension at most r. -/
def DimensionListRecoverable {F : Type} [Field F] {s m : ℕ} (C : Code F s m)
    (ρ : ℝ) (ℓ r : ℕ) : Prop :=
  ∀ S : Fin m → Finset (Vec F s), (∀ i, (S i).card ≤ ℓ) →
    ∃ U : Submodule F (Blocks F s m), Module.finrank F U ≤ r ∧
      listRecovered (C : Set (Blocks F s m)) S ρ ⊆ (U : Set (Blocks F s m))

/-- Rate log_q |C| / (s m) of a not necessarily additive code over F_q^s. -/
def setRate {F : Type} [Fintype F] {s m : ℕ} (C : Set (Blocks F s m)) : ℝ :=
  Real.logb (Fintype.card F) (C.ncard : ℝ) / ((s * m : ℕ) : ℝ)

/-- The d least-significant-first base-q digits of the integer i, as field symbols. -/
def digitVector {F : Type} [Field F] [Fintype F]
    (alphabet : Fin (Fintype.card F) ≃ F) (d i : ℕ) : Vec F d :=
  fun j => alphabet ⟨(i / (Fintype.card F) ^ j.val) % Fintype.card F,
    Nat.mod_lt _ Fintype.card_pos⟩

/-- Printed p. 7: A is constructable in time T when one program computes a bijection
from the indices {0, ..., |A|-1}, given as d base-q digits with q^d >= |A|, onto A.
All preprocessing happens inside every charged run. -/
def Constructable {F : Type} [Field F] [Fintype F] {k : ℕ} (A : Set (Vec F k))
    (alphabet : Fin (Fintype.card F) ≃ F) (P : Program F) (params : List ℕ)
    (T B : ℕ) : Prop :=
  A.Finite ∧ ∃ (d : ℕ) (e : Fin A.ncard ≃ A), A.ncard ≤ (Fintype.card F) ^ d ∧
    ∀ i : Fin A.ncard, RunsWithin P params (vectorData (digitVector alphabet d i.val))
      T B (vectorData (e i).val)

/-- A not necessarily additive code is encodable in time T when one program maps
each index (base-q digits) to its codeword, through a bijection onto the code. -/
def EncodableSet {F : Type} [Field F] [Fintype F] {s m : ℕ} (C : Set (Blocks F s m))
    (alphabet : Fin (Fintype.card F) ≃ F) (P : Program F) (params : List ℕ)
    (T B : ℕ) : Prop :=
  C.Finite ∧ ∃ (d : ℕ) (e : Fin C.ncard ≃ C), C.ncard ≤ (Fintype.card F) ^ d ∧
    ∀ i : Fin C.ncard, RunsWithin P params (vectorData (digitVector alphabet d i.val))
      T B (blockData (e i).val)

/-- Theorem 25's proof: ell = ceil(50 r^2 / eps) in Case A (Corollary 21). -/
def polyQuadraticList (r : ℕ) (ε : ℝ) : ℕ := ⌈50 * (r : ℝ) ^ 2 / ε⌉₊

/-- Theorem 25's list bound L = 2 ell, the better of Case A and Case B
(Case B: ell = ceil(256 r (1 + log2(r/eps)) / eps), the published logarithmicList). -/
def polyFieldBound (r : ℕ) (ε : ℝ) : ℕ :=
  min (2 * polyQuadraticList r ε) (2 * logarithmicList r ε)

end SubspaceEvasion312.Explicit.Supplement
