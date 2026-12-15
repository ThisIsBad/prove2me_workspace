import Mathlib
import Definitions.Def_QAlgorithms_Defs_Circuit
import Definitions.Def_PvsNP
import Definitions.Def_WildeQIT_traceNorm
import Definitions.Def_TightPQRepetition_Main_Complexity
import Definitions.Def_TightPQRepetition_Main_Quantum

set_option autoImplicit false

open scoped ComplexOrder

namespace QuantumLeash

/-!
# The pinned-down model: states, channels, circuits, interaction, distinguishers

Y. T. Kalai, D. Khurana, J. Raizes, *The Entire Quantum Computer on a Classical Leash*,
arXiv:2610.31775 (version of 2026-11-03, sha256 fee8507d…), §3.1 "Notation and Conventions",
pp. 24–25 (PDF pp. 27–28), and Figure 1 / Figure 3.

The paper defines its interactive model, its efficiency classes and `≈`, `≈^{ϵ}` in prose
(§3.1, p. 25). This module fixes one precise reading of that prose (the operator-requested
pinned-down version); every choice below is declared as a difference in the theorem items.

**Formalization Note.**
* An `n`-qubit register has basis `QAlgorithms.Qubits n = Fin n → Bool`. Mixed states are
  matrices `Mat ι`; a linear map on matrices is given by its kernel `Ker α β`
  (`(Φ ρ) b b' = Σ_{a,a'} K b b' a a' ρ a a'`), so unitary conjugation, embedding of basis
  states, measurement branches and partial traces are all kernels.
* Gate sets (decision 5): `realGates` = {X, Z, H, CNOT, CZ, Toffoli, CCZ, Ĝ} for the computed
  circuit `G`; `honestGates` = `realGates ∪ {S, T}` for honest parties and simulators;
  adversaries and distinguishers use every unitary on at most two qubits
  (`TightPQRepetition.Main.smallGates`).
* Interaction (decision 6): two parties exchange classical messages; move `j` is made by the
  classical side when `j` is even and by the quantum side when `j` is odd. A party writes the
  last received message into its wires `inW` (`loadX`), applies its circuit, and measures its
  wires `outW` in the computational basis; the outcome, post-processed classically, is the
  message. Executions are lists of branches (transcript, subnormalized joint state).
* Classical labels of an experiment's output (transcripts, ⊥ flags, keys) are carried as the
  labels of a classical–quantum ensemble `Ens`; a distinguisher reads the label as classical
  input (`loadX`) and the matrix as quantum input, and has quantum advice.
* `GapLe real ideal δ` (decision 7): for every non-uniform polynomial-size distinguisher family
  there is a negligible `μ` with `|Pr[D(real)=1] − Pr[D(ideal)=1]| ≤ δ(λ) + μ(λ)` for every
  `λ`; "for all sufficiently large λ" is absorbed into `μ`. `≈` is `δ = 0`, `≈^{1/n}` is
  `δ = 1/n`.
-/

open QAlgorithms TightPQRepetition.Main

/-! ### Matrices and kernels -/

/-- Square complex matrices on the basis `ι`. -/
abbrev Mat (ι : Type) := Matrix ι ι ℂ

/-- A density matrix: positive semidefinite with trace `1`. -/
def IsDensity {ι : Type} [Fintype ι] (ρ : Mat ι) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The kernel of a linear map from matrices on `α` to matrices on `β`. -/
abbrev Ker (α β : Type) := β → β → α → α → ℂ

/-- Applying a kernel: `(Φ ρ) b b' = Σ_{a,a'} K b b' a a' ρ a a'`. -/
noncomputable def kapp {α β : Type} [Fintype α] (K : Ker α β) (ρ : Mat α) : Mat β :=
  Matrix.of fun b b' => ∑ a, ∑ a', K b b' a a' * ρ a a'

/-- Composition of kernels: first `K1`, then `K2`. -/
noncomputable def kcomp {α β γ : Type} [Fintype β] (K2 : Ker β γ) (K1 : Ker α β) : Ker α γ :=
  fun c c' a a' => ∑ b, ∑ b', K2 c c' b b' * K1 b b' a a'

/-- The tensor product of two kernels (acting on the two factors of a product basis). -/
def kprod {α β γ δ : Type} (K : Ker α β) (L : Ker γ δ) : Ker (α × γ) (β × δ) :=
  fun p p' q q' => K p.1 p'.1 q.1 q'.1 * L p.2 p'.2 q.2 q'.2

/-- The identity kernel. -/
def kid (α : Type) [DecidableEq α] : Ker α α :=
  fun b b' a a' => if a = b ∧ a' = b' then 1 else 0

/-- Conjugation by an operator: `ρ ↦ U ρ U†`. -/
def conjK {α : Type} (U : Mat α) : Ker α α :=
  fun b b' a a' => U b a * star (U b' a')

/-- Pushing basis states forward along a map: `|a⟩⟨a'| ↦ |f a⟩⟨f a'|`. For an injective `f`
this is an isometric embedding (for instance, appending ancillas in `|0⟩`). -/
def pushK {α β : Type} [DecidableEq β] (f : α → β) : Ker α β :=
  fun b b' a a' => if f a = b ∧ f a' = b' then 1 else 0

/-- The partial trace along a decomposition `a ↦ (π a, rest a)`: keeps `π a`, traces out
`rest a`. -/
def ptK {α β γ : Type} [DecidableEq β] [DecidableEq γ] (π : α → β) (rest : α → γ) : Ker α β :=
  fun b b' a a' => if π a = b ∧ π a' = b' ∧ rest a = rest a' then 1 else 0

/-- `|ψ⟩⟨ψ|` for a vector `ψ`. -/
noncomputable def proj {ι : Type} (ψ : EuclideanSpace ℂ ι) : Mat ι :=
  Matrix.vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ))

/-! ### Registers -/

/-- `Qubits (a + b) ≃ Qubits a × Qubits b`: the first `a` wires and the last `b` wires. -/
def qsplit (a b : ℕ) : Qubits (a + b) ≃ Qubits a × Qubits b :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow (Fin a) (Fin b) Bool)

/-- Relabelling a register along an equality of sizes. -/
def qcast {a b : ℕ} (h : a = b) : Qubits a ≃ Qubits b :=
  Equiv.arrowCongr (finCongr h) (Equiv.refl Bool)

/-- Reindexing a matrix on a two-register basis as a matrix on one register. -/
def qjoin {a b : ℕ} (ρ : Mat (Qubits a × Qubits b)) : Mat (Qubits (a + b)) :=
  Matrix.reindex (qsplit a b).symm (qsplit a b).symm ρ

/-- Placement in a register of `n` wires: the classical prefix `pre` on the first wires, then
the `k`-qubit input `z`, then `|0⟩` on the remaining wires. -/
def place (pre : Bits) (k n : ℕ) (z : Qubits k) : Qubits n := fun i =>
  if (i : ℕ) < pre.length then pre.getD i false
  else if h : (i : ℕ) - pre.length < k then z ⟨(i : ℕ) - pre.length, h⟩ else false

/-- Keeping the wires `w` (in the order of `w`) and tracing out all the others. -/
def pickK {k n : ℕ} (w : Fin k ↪ Fin n) : Ker (Qubits n) (Qubits k) :=
  ptK (fun z => z ∘ w) (fun z a => if ∃ i, w i = a then false else z a)

/-- Keeping the wires listed in `ow` (in list order) and tracing out the others. -/
def pickL {n : ℕ} (ow : List (Fin n)) : Ker (Qubits n) (Qubits ow.length) :=
  ptK (fun z i => z (ow.get i)) (fun z a => if a ∈ ow then false else z a)

/-- The all-zero basis string. -/
def zeroQ (b : ℕ) : Qubits b := fun _ => false

/-- Tracing out a register and replacing it by `|0^b⟩`: the encoding of a register that holds
`⊥` (its content is discarded; the ⊥ itself is recorded in the classical label). -/
def botK (n b : ℕ) : Ker (Qubits n) (Qubits b) :=
  fun y y' z z' => if y = zeroQ b ∧ y' = zeroQ b ∧ z = z' then 1 else 0

/-- All bit strings of length `k`. -/
def allBits : ℕ → List Bits
  | 0 => [[]]
  | k + 1 => (allBits k).flatMap fun l => [false :: l, true :: l]

/-- The unary string `1^n`. -/
def unary (n : ℕ) : Bits := List.replicate n true

/-- The binary encoding of a natural number (least significant bit first). -/
def encNat (n : ℕ) : Bits := Nat.bits n

/-- Encoding a list of wires. -/
def encWires {n : ℕ} (l : List (Fin n)) : Bits := pack (l.map fun i => encNat i)

/-- Encoding an optional output: `⊥ ↦ []`, `y ↦ 1y`. -/
def encOpt : Option Bits → Bits
  | none => []
  | some y => true :: y

/-- Decoding an optional output (`[]` and strings starting with `0` read as `⊥`). -/
def decOpt (c : ℕ) : Bits → Option (Qubits c)
  | true :: y => some (ofBits c y)
  | _ => none

/-! ### Gate sets (decision 5) -/

/-- Names of the gates used by this development. -/
inductive HG
  | X | Z | H | S | T | CNOT | CZ | Tof | CCZ | Ghat
  deriving DecidableEq

/-- The Hadamard gate on both qubits of a two-qubit register. -/
noncomputable def hadamard2 : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Matrix.kroneckerMap (· * ·) hadamard hadamard

/-- The matrices of the named gates. Toffoli and CCZ are the controlled CNOT and controlled
CZ; `Ĝ = (H ⊗ H) CZ (H ⊗ H)` (p. 28). -/
noncomputable def HG.gate : HG → Gate
  | .X => Gate.ofMatrix1 pauliX
  | .Z => Gate.ofMatrix1 pauliZ
  | .H => Gate.ofMatrix1 hadamard
  | .S => Gate.ofMatrix1 phaseS
  | .T => Gate.ofMatrix1 gateT
  | .CNOT => Gate.ofMatrix2 cnot
  | .CZ => Gate.ofMatrix2 (controlled pauliZ)
  | .Tof => ⟨3, controlledQubits (Gate.ofMatrix2 cnot).mat⟩
  | .CCZ => ⟨3, controlledQubits (Gate.ofMatrix2 (controlled pauliZ)).mat⟩
  | .Ghat => Gate.ofMatrix2 (hadamard2 * controlled pauliZ * hadamard2)

/-- A four-bit code of each gate name. -/
def HG.code : HG → Bits
  | .X => [false, false, false, false]
  | .Z => [true, false, false, false]
  | .H => [false, true, false, false]
  | .S => [true, true, false, false]
  | .T => [false, false, true, false]
  | .CNOT => [true, false, true, false]
  | .CZ => [false, true, true, false]
  | .Tof => [true, true, true, false]
  | .CCZ => [false, false, false, true]
  | .Ghat => [true, false, false, true]

/-- The real gates. -/
def HG.real : HG → Bool
  | .S => false
  | .T => false
  | _ => true

/-- §3.1, p. 25: "we will by default consider real unitary gates". The gate set of the computed
circuit `G`: {X, Z, H, CNOT, CZ, Toffoli, CCZ, Ĝ}; it contains `𝒢_XZ` and the real-universal
set {H, Toffoli}. -/
def realGates : Set Gate := {g | ∃ c : HG, c.real = true ∧ c.gate = g}

/-- The gate set of honest parties and simulators: the real gates together with `S` and `T`
(Clifford+T up to gates with exact Clifford+T circuits). -/
def honestGates : Set Gate := Set.range HG.gate

/-- p. 28: `𝒢_XZ = {X, CZ, CCZ, Ĝ}`. -/
def gxzGates : Set Gate := {g | ∃ c : HG, (c = .X ∨ c = .CZ ∨ c = .CCZ ∨ c = .Ghat) ∧ c.gate = g}

/-! ### Encodings of circuits (for uniformity) -/

open Classical in
/-- Encoding of a gate application: the code of its name (empty for an unnamed gate) and its
wires. -/
noncomputable def encGateApp {S : Set Gate} {n : ℕ} (g : GateApp S n) : Bits :=
  pack [(if h : ∃ c : HG, c.gate = g.gate then (Classical.choose h).code else []),
    pack (List.ofFn fun i => encNat (g.wires i))]

/-- Encoding of a circuit. -/
noncomputable def encCirc {S : Set Gate} {n : ℕ} (c : Circuit S n) : Bits :=
  pack (c.map encGateApp)

/-- Encoding of a step of an oracle circuit. -/
noncomputable def encOStep {S : Set Gate} {r : ℕ} {a : Fin r → ℕ} {n : ℕ} :
    OracleStep S a n → Bits
  | .gate g => pack [[false], encGateApp g]
  | .query k adj ctrl wires _ =>
      pack [[true], encNat k, [adj], (match ctrl with | none => [] | some c => true :: encNat c),
        pack (List.ofFn fun i => encNat (wires i))]

/-- Encoding of an oracle circuit. -/
noncomputable def encOCirc {S : Set Gate} {r : ℕ} {a : Fin r → ℕ} {n : ℕ}
    (c : OracleCircuit S a n) : Bits :=
  pack (c.map encOStep)

/-- Encoding of an embedding of wires. -/
def encEmb {k n : ℕ} (w : Fin k ↪ Fin n) : Bits := pack (List.ofFn fun i => encNat (w i))

/-- §3.1, p. 25: "It is uniform if the family is generated via a deterministic polynomial-time
(classical) Turing machine". `Generated true f`: `f λ x = g(1^λ, x)` for a polynomial-time `g`.
`Generated false f`: the same with a polynomial-length advice string per `λ` (a non-uniform
polynomial-size family). -/
def Generated (unif : Bool) (f : ℕ → Bits → Bits) : Prop :=
  if unif then ∃ g : Bits → Bits, PvsNP.PolyTimeComputable g ∧ ∀ lam x, f lam x = g (pack [unary lam, x])
  else ∃ (adv : ℕ → Bits) (g : Bits → Bits), PolyBound (fun lam => (adv lam).length) ∧
    PvsNP.PolyTimeComputable g ∧ ∀ lam x, f lam x = g (pack [unary lam, adv lam, x])

/-! ### Rounds of a quantum party and the interactive model -/

/-- One move of a quantum party: write the incoming message into `inW`, apply `circ`, measure
`outW` in the computational basis. -/
structure GStep (S : Set Gate) (n : ℕ) where
  /-- Wires receiving the incoming classical message (by bit flips). -/
  inW : List (Fin n)
  /-- The circuit of this move. -/
  circ : Circuit S n
  /-- Wires measured to produce the outgoing message. -/
  outW : List (Fin n)

instance {S : Set Gate} {n : ℕ} : Inhabited (GStep S n) := ⟨⟨[], [], []⟩⟩

/-- The unitary of a move once the incoming message `x` has been written. -/
noncomputable def GStep.op {S : Set Gate} {n : ℕ} (s : GStep S n) (x : Bits) : Mat (Qubits n) :=
  s.circ.unitary * loadX s.inW x

/-- The size of a move. -/
def GStep.size {S : Set Gate} {n : ℕ} (s : GStep S n) : ℕ :=
  s.inW.length + s.circ.size + s.outW.length

/-- Encoding of a move. -/
noncomputable def GStep.enc {S : Set Gate} {n : ℕ} (s : GStep S n) : Bits :=
  pack [encWires s.inW, encCirc s.circ, encWires s.outW]

/-- A party at a fixed security parameter: a register of `n` qubits, the move it makes at
move `j` given the transcript so far, and the classical post-processing of its measured
outcome into the outgoing message. A classical party has `n = 0` and computes its message
from the transcript alone. -/
structure Party (S : Set Gate) where
  /-- Register size. -/
  n : ℕ
  /-- The move at move index `j`, from the transcript so far. -/
  step : ℕ → List Bits → GStep S n
  /-- The outgoing message, from the move index, the transcript and the measured outcome. -/
  post : ℕ → List Bits → Bits → Bits

/-- The joint basis: quantum side, classical side, external reference `E`. -/
abbrev JIdx (a b e : ℕ) := Qubits a × Qubits b × Qubits e

/-- One move of an execution on one branch: the classical side moves when `j` is even, the
quantum side when `j` is odd; every outcome of the measurement opens a branch. -/
noncomputable def moveBr {S1 S2 : Set Gate} (PQ : Party S1) (PC : Party S2) {e : ℕ} (j : ℕ)
    (br : List Bits × Mat (JIdx PQ.n PC.n e)) : List (List Bits × Mat (JIdx PQ.n PC.n e)) :=
  let t := br.1
  let x := t.getLastD []
  if j % 2 = 0 then
    let s := PC.step j t
    (allBits s.outW.length).map fun c =>
      (t ++ [PC.post j t c],
        kapp (kprod (kid _) (kprod (conjK (outcomeProj s.outW c * s.op x)) (kid _))) br.2)
  else
    let s := PQ.step j t
    (allBits s.outW.length).map fun c =>
      (t ++ [PQ.post j t c], kapp (kprod (conjK (outcomeProj s.outW c * s.op x)) (kid _)) br.2)

/-- An execution of `R` moves from the joint initial state `ρ0`: the list of branches
(transcript, subnormalized joint state). -/
noncomputable def run {S1 S2 : Set Gate} (PQ : Party S1) (PC : Party S2) {e : ℕ} (R : ℕ)
    (ρ0 : Mat (JIdx PQ.n PC.n e)) : List (List Bits × Mat (JIdx PQ.n PC.n e)) :=
  (List.range R).foldl (fun brs j => brs.flatMap (moveBr PQ PC j)) [([], ρ0)]

/-- A classical party (deterministic for fixed coins): no qubits; its message at move `j` is
`next j t`. -/
def cParty (next : ℕ → List Bits → Bits) : Party ∅ :=
  ⟨0, fun _ _ => default, fun j t _ => next j t⟩

/-- A non-uniform QPT adversary at one security parameter (§3.1, p. 25; decision 6): a
register of `n` qubits whose first wires receive its input and its quantum advice (`a`
qubits, part of the joint input state, possibly entangled with `E`), and one move per move
index over `smallGates`. Its moves do not depend on the transcript classically (purified,
footnote 8): received messages are written into its register. -/
structure Adv where
  /-- Register size. -/
  n : ℕ
  /-- Size of the advice register. -/
  a : ℕ
  /-- The move at each move index. -/
  step : ℕ → GStep smallGates n

/-- The adversary as a party: its message is its measured outcome. -/
def Adv.party (A : Adv) : Party smallGates := ⟨A.n, fun j _ => A.step j, fun _ _ c => c⟩

/-- The size of an adversary over `R` moves. -/
def Adv.size (A : Adv) (R : ℕ) : ℕ :=
  A.n + A.a + ((List.range R).map fun j => (A.step j).size).sum

/-- The adversary's move unitaries, the oracles of a black-box simulator (decision 6). -/
noncomputable def Adv.orc (A : Adv) (R : ℕ) : Fin R → Mat (Qubits A.n) :=
  fun j => (A.step j).circ.unitary

/-- The adversary's public interface over `R` moves (register sizes and message wires): the
classical input of a black-box simulator. -/
def Adv.iface (A : Adv) (R : ℕ) : Bits :=
  pack [unary A.n, unary A.a,
    pack ((List.range R).map fun j => pack [encWires (A.step j).inW, encWires (A.step j).outW])]

/-- A family of adversaries is QPT for `R` moves and inputs of `need` qubits: its register
holds the input and the advice, and its size is polynomial. -/
def IsAdvFamily (A : ℕ → Adv) (R need : ℕ → ℕ) : Prop :=
  (∀ lam, need lam + (A lam).a ≤ (A lam).n) ∧ PolyBound (fun lam => (A lam).size (R lam))

/-! ### Classical–quantum ensembles and distinguishers (decision 7) -/

/-- A classical–quantum ensemble: a list of (classical label, subnormalized state on `N`
qubits) branches. -/
abbrev Ens := List (Bits × (Σ N : ℕ, Mat (Qubits N)))

/-- A non-uniform quantum distinguisher on `N`-qubit inputs with classical input: quantum
advice on `k` ancillas, the classical label written into `inW`, a circuit over `smallGates`,
and the measured output wire `out`. -/
structure QDist (N : ℕ) where
  /-- Number of advice qubits. -/
  k : ℕ
  /-- The quantum advice. -/
  adv : EuclideanSpace ℂ (Qubits k)
  /-- Wires receiving the classical label. -/
  inW : List (Fin (N + k))
  /-- The circuit. -/
  circ : QCircuit (N + k)
  /-- The measured output wire. -/
  out : Fin (N + k)

/-- The size of a distinguisher. -/
def QDist.size {N : ℕ} (D : QDist N) : ℕ := N + D.k + D.inW.length + D.circ.size

/-- The probability that `D` outputs `1` on the label `x` and the (subnormalized) state `ρ`. -/
noncomputable def QDist.accept {N : ℕ} (D : QDist N) (x : Bits) (ρ : Mat (Qubits N)) : ℝ :=
  let σ : Mat (Qubits (N + D.k)) := qjoin (Matrix.kroneckerMap (· * ·) ρ (proj D.adv))
  let V := D.circ.unitary * loadX D.inW x
  (Matrix.trace (outcomeProj [D.out] [true] * V * σ * star V)).re

/-- The acceptance probability of a distinguisher (one per input size) on an ensemble. -/
noncomputable def acc (D : (N : ℕ) → QDist N) (ens : Ens) : ℝ :=
  (ens.map fun t => (D t.2.1).accept t.1 t.2.2).sum

/-- A non-uniform polynomial-size family of distinguishers with quantum advice. -/
def IsQDistFamily (D : ℕ → (N : ℕ) → QDist N) : Prop :=
  (∀ lam N, IsState (D lam N).adv) ∧
    ∃ P : Polynomial ℕ, ∀ lam N, (D lam N).size ≤ P.eval (lam + N)

/-- §3.1, p. 25: "`≈^{ϵ}` denotes that the distributions may be computationally
distinguished with at most probability `ϵ + negl(λ)`". -/
def GapLe (real ideal : ℕ → Ens) (δ : ℕ → ℝ) : Prop :=
  ∀ D : ℕ → (N : ℕ) → QDist N, IsQDistFamily D →
    ∃ μ : ℕ → ℝ, Negligible μ ∧
      ∀ lam, |acc (D lam) (real lam) - acc (D lam) (ideal lam)| ≤ δ lam + μ lam

/-- The block of an ensemble with label `x` and size `N`. -/
noncomputable def ensAt (e : Ens) (x : Bits) (N : ℕ) : Mat (Qubits N) :=
  (e.map fun t => if h : t.1 = x ∧ t.2.1 = N then
      cast (congrArg (fun M => Mat (Qubits M)) h.2) t.2.2 else 0).sum

/-- The trace distance of two ensembles (blocks with different labels or sizes are
orthogonal). -/
noncomputable def ensTD (e1 e2 : Ens) : ℝ :=
  ((((e1 ++ e2).map fun t => (t.1, t.2.1)).dedup).map
    fun p => TD (ensAt e1 p.1 p.2) (ensAt e2 p.1 p.2)).sum

/-- A trace distance between states of possibly different sizes; different sizes count as
distance `1`. -/
noncomputable def tdQ {a b : ℕ} (ρ : Mat (Qubits a)) (σ : Mat (Qubits b)) : ℝ :=
  if h : a = b then TD (cast (congrArg (fun M => Mat (Qubits M)) h) ρ) σ else 1

/-- The uniform average over strings of length `c` of a family of ensembles. -/
noncomputable def avgEns (c : ℕ) (f : Bits → Ens) : Ens :=
  (allBits c).flatMap fun u =>
    (f u).map fun t => (t.1, ⟨t.2.1, ((2 : ℂ) ^ c)⁻¹ • t.2.2⟩)

end QuantumLeash
