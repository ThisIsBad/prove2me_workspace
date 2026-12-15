import Mathlib
import Definitions.Def_GrossmanInevitable_Intersection_Relation

namespace GrossmanInevitable.Intersection

open MeasureTheory

/-- A player's **private random string**: an infinite sequence of independent fair coin flips,
`ω : ℕ → Bool` distributed as the product of uniform measures on `Bool`. -/
noncomputable def coins : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ => (PMF.uniformOfFintype Bool).toMeasure)

/-- What happens next in a protocol after a given transcript prefix: the protocol stops with an
output `o`, or Alice sends the next bit, or Bob does. -/
inductive Turn (O : Type) : Type
  | output (o : O) : Turn O
  | alice : Turn O
  | bob : Turn O

/-- A **Las Vegas protocol with shared advice** (zero-error protocol using private randomness;
§2.1, printed p. 14 / PDF 16, and Definition 1.2, printed p. 3 / PDF 5), before its zero-error
requirement, which `ZeroErrorOn` states.

* The advice `σ : List Bool` is known to both players.
* `next σ h` says, from the advice and the bits `h` exchanged so far, whether the protocol stops
  and with which output, or who sends the next bit. It depends on nothing else, so the output is
  determined by the advice and the transcript and is known to both players.
* When Alice speaks, her bit `aliceBit σ h a ωA` is a function of the advice, the bits so far, her
  input `a` and her own private random string `ωA`; likewise Bob's bit uses only `σ`, `h`, `b`
  and `ωB`. There are no public coins; the two random strings are independent (`coins.prod coins`).
* Each bit is a measurable function of the sender's random string.

Runs are not bounded: the protocol may run forever on some random strings. -/
structure LVProtocol (A B O : Type) where
  next : List Bool → List Bool → Turn O
  aliceBit : List Bool → List Bool → A → (ℕ → Bool) → Bool
  bobBit : List Bool → List Bool → B → (ℕ → Bool) → Bool
  aliceBit_measurable : ∀ σ h a, Measurable (aliceBit σ h a)
  bobBit_measurable : ∀ σ h b, Measurable (bobBit σ h b)

namespace LVProtocol

variable {A B O : Type}

/-- The bits exchanged during the first `k` steps of the run with advice `σ`, inputs `a`, `b` and
private random strings `ωA`, `ωB`. Once the protocol has stopped, the transcript no longer
changes. -/
def hist (P : LVProtocol A B O) (σ : List Bool) (a : A) (b : B) (ωA ωB : ℕ → Bool) :
    ℕ → List Bool
  | 0 => []
  | k + 1 =>
    match P.next σ (hist P σ a b ωA ωB k) with
    | .output _ => hist P σ a b ωA ωB k
    | .alice => hist P σ a b ωA ωB k ++ [P.aliceBit σ (hist P σ a b ωA ωB k) a ωA]
    | .bob => hist P σ a b ωA ωB k ++ [P.bobBit σ (hist P σ a b ωA ωB k) b ωB]

/-- The **number of bits communicated** in the run: the first step `k` at which the protocol
stops (each earlier step sends exactly one bit), and `∞` if it never stops. -/
noncomputable def bitsSent (P : LVProtocol A B O) (σ : List Bool) (a : A) (b : B)
    (ωA ωB : ℕ → Bool) : ENNReal :=
  ⨅ (k : ℕ) (_ : ∃ o, P.next σ (P.hist σ a b ωA ωB k) = .output o), (k : ENNReal)

/-- The **expected communication** `E|π(a, b, σ)|` of the protocol on inputs `(a, b)` with advice
`σ`, over the two independent private random strings; `∞` if the protocol fails to stop with
positive probability. -/
noncomputable def expCost (P : LVProtocol A B O) (σ : List Bool) (a : A) (b : B) : ENNReal :=
  ∫⁻ ω, P.bitsSent σ a b ω.1 ω.2 ∂(coins.prod coins)

/-- **Zero error** on the input `(a, b)` with advice `σ` for the search problem of `R`: with
probability 1 the protocol stops, and its output `o ∈ W ∪ {⊥}` is correct (`CorrectOut`): a
witness of `(a, b)` if one exists and `⊥` otherwise. -/
def ZeroErrorOn {W : Type} (P : LVProtocol A B (Option W)) (R : A → B → W → Prop)
    (σ : List Bool) (a : A) (b : B) : Prop :=
  ∀ᵐ ω ∂(coins.prod coins), ∃ k : ℕ, ∃ o : Option W,
    P.next σ (P.hist σ a b ω.1 ω.2 k) = .output o ∧ CorrectOut R a b o

end LVProtocol

end GrossmanInevitable.Intersection
