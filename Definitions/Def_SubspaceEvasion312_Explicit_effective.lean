import Definitions.Def_SubspaceEvasion312_Explicit_algebra
import Definitions.Def_SubspaceEvasion312_Explicit_machine

noncomputable section

namespace SubspaceEvasion312.Explicit
open scoped BigOperators ENNReal

def vectorData {F : Type} {n : ℕ} (x : Vec F n) : List F := List.ofFn x

def blockData {F : Type} {s m : ℕ} (x : Blocks F s m) : List F :=
  (List.ofFn (fun i => vectorData (x i))).flatten

def basisData {F : Type} [Field F] {s m k : ℕ}
    (E : Vec F k →ₗ[F] Blocks F s m) : List F :=
  (List.ofFn (fun j : Fin k => blockData (E (Pi.single j 1)))).flatten

/-- A family is computed by two fixed programs, including its basis and encoder.
B bounds every natural register, so B polynomial in m gives logarithmic words. -/
def CodeAlgorithms {F : Type} [Field F] {s : ℕ} (k : ℕ → ℕ)
    (E : ∀ m, Vec F (k m) →ₗ[F] Blocks F s m)
    (gen enc : Program F) (T B : ℕ → ℕ) (m₀ : ℕ) : Prop :=
  ∀ m ≥ m₀,
    RunsWithin gen [m] [] (T m) (B m) (basisData (E m)) [k m] ∧
    ∀ x, RunsWithin enc [m] (vectorData x) (T m) (B m) (blockData (E m x))

/-- An evaluator includes all setup on every invocation. -/
def Evaluates {F : Type} [Field F] {a b : ℕ} (P : Program F)
    (f : Vec F a → Vec F b) (T B : ℕ) : Prop :=
  ∀ x, RunsWithin P [] (vectorData x) T B (vectorData (f x))

def EvaluatesBlocks {F : Type} [Field F] {a b m : ℕ} (P : Program F)
    (f : Vec F a → Blocks F b m) (T B : ℕ) : Prop :=
  ∀ x, RunsWithin P [] (vectorData x) T B (blockData (f x))

/-- The standard base-q input digits are field symbols. An alphabet ordering
identifies these k digits with the integers 0,...,q^k−1 (or 1,...,q^k).
The graph equivalence establishes the indexed bijection; its evaluation is charged. -/
def GraphAlgorithms {F : Type} [Field F] {k b m : ℕ}
    (g : Vec F k → Blocks F b m) (eval index member : Program F)
    (T B : ℕ) : Prop := by
  classical
  exact EvaluatesBlocks eval g T B ∧
  (∀ x, RunsWithin index [] (vectorData x) T B (vectorData x ++ blockData (g x))) ∧
  (∀ x y, RunsWithin member [] (vectorData x ++ blockData y) T B
    [if y = g x then 1 else 0])

/-- The rational local-score computation in Theorem 9 may use counters with
O((s+b+r+d)^3 log q) bits. This is a word-RAM bound, not an oracle. -/
def localWordBound (q s b r d : ℕ) : ℕ := q ^ ((s + b + r + d + 1) ^ 3)

end SubspaceEvasion312.Explicit
