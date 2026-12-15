import Mathlib
import Definitions.Def_QROMSuccinctQMA_Oracle
import Definitions.Def_QROMSuccinctQMA_Circuit

set_option autoImplicit false
set_option synthInstance.maxSize 4096

open scoped Kronecker Matrix

/-!
# Quantum state commitments and their extractability (Definitions 4.1-4.7)

Chiesa and Hu, arXiv:2609.37429v2, Section 4 (pp. 19-21).

* The random oracle has output length `m`, the message has `n` qubits, and the oracle's (finite)
  query domain is `X` (p. 8). Everything is stated at one pair `(m, n)`; the family-level
  notions (`IsExtractable`) quantify over all `(m, n)`.
* A canonical commitment (Definition 4.1) is an oracle-aided unitary circuit `C^{RO}_{m,n}` on the
  message register `M` (`n` qubits) and an ancilla register `A` (basis `A`, initialized to the
  basis state `zeroA`), whose output registers are regrouped as the commitment `C` and the
  opening `O` (`split`). Check applies the inverse circuit and measures `A`.
* A stateful oracle `U(S)` for the random oracle has interface `X × {0,1}^m` (query and answer
  registers) and state `S`, initialized to `s0` (the paper's `|⊥⟩`).
* Adversaries are `OracleAlg`s (Section 2.2) with access to `U_Sim` and `U_Ext` through a
  selection qubit (`false ↦ U_Sim`, `true ↦ U_Ext`) and an interface `(X × {0,1}^m) × I_Ext`; a
  `t`-query adversary makes at most `t` queries in total. Its query masses are computed on the
  run of the game `SimWorld`, where its two stages run back to back (so they are the masses of
  the adversary run on its own).
* A distinguisher is a POVM effect on the registers it receives (`IsEffect`); `Pr[G]` is the
  probability that `G` outputs `1`.
-/

namespace QROMSuccinctQMA

noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

/-! ### Definition 4.1 and 4.2 -/

/-- **Definition 4.1** (canonical quantum state commitment in the QROM), at output length `m` and
message length `n`: an ancilla register with basis `A` and all-zero state `zeroA`, an oracle-aided
unitary circuit `circ = C^{RO}_{m,n}` on `(M, A)` making queries to the random oracle (interface
`X × {0,1}^m`), and the division `split` of its output registers into the commitment `C` and the
opening `O`. (The size of the circuit is not restricted here.) -/
structure CanonicalQSC (X : Type) [Fintype X] [DecidableEq X] (m n : ℕ) (A C O : Type)
    [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C] [Fintype O] [DecidableEq O] where
  zeroA : A
  split : Bits n × A ≃ C × O
  circ : OCirc (Bits n × A) (X × Bits m)

variable {m n : ℕ} {A C O : Type} [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
  [Fintype O] [DecidableEq O]
variable {S : Type} [Fintype S] [DecidableEq S]

/-- `Com^{U(S)}`: initialize `A` to `zeroA`, apply `C_{m,n}` (oracle calls answered by `V` with
state `S`), output `(C, O)`. As a linear map from `(M, S)` to `((C, O), S)`. -/
def CanonicalQSC.comOp (Q : CanonicalQSC X m n A C O) (V : Matrix ((X × Bits m) × S) ((X × Bits m) × S) ℂ) :
    Matrix ((C × O) × S) (Bits n × S) ℂ :=
  Matrix.of fun p q => Q.circ.eval V (Q.split.symm p.1, p.2) ((q.1, Q.zeroA), q.2)

/-- `Check^{U(S)}` on its accepting branch: apply the inverse circuit to `(C, O)` (oracle calls
answered by `V`) and keep the outcome "`A` is all-zero" (`b = 1`), outputting `M`. As a linear map
from `((C, O), S)` to `(M, S)`. -/
def CanonicalQSC.checkOp (Q : CanonicalQSC X m n A C O) (V : Matrix ((X × Bits m) × S) ((X × Bits m) × S) ℂ) :
    Matrix (Bits n × S) ((C × O) × S) ℂ :=
  Matrix.of fun p q => Q.circ.inv.eval V ((p.1, Q.zeroA), p.2) (Q.split.symm q.1, q.2)

/-- The full state after `Com^{RO}` then the inverse circuit of `Check^{RO}` (before the
measurement of `A`), on `(M, A, E)`, from an input `|φ⟩` on `(M, E)`; `RO` a fixed function. -/
def CanonicalQSC.comThenUncompute {E : Type} [Fintype E] [DecidableEq E]
    (Q : CanonicalQSC X m n A C O) (f : X → Bits m) (φ : Bits n × E → ℂ) :
    (Bits n × A) × E → ℂ :=
  fun p => ∑ x : Bits n, ∑ c : C × O,
    Q.circ.inv.eval (S := Unit) (onFst (roUnitary f)) ((p.1, ()) ) (Q.split.symm c, ()) *
      Q.circ.eval (S := Unit) (onFst (roUnitary f)) (Q.split.symm c, ()) ((x, Q.zeroA), ()) *
      φ (x, p.2)

/-- **Definition 4.2** (perfect correctness), for one function `RO = f`. The adversary's output
`(M, E)` is an arbitrary vector `φ` (an unbounded adversary prepares any state; a mixed state is a
mixture of these) and the distinguisher is an arbitrary effect `Λ` on `(b, M, E)`. The left side
is `Pr[1 ← D(b, M, E)]` after `Com` then `Check`: the branch `b = 1` keeps `M`; the branch `b = 0`
(any nonzero outcome `a` of `A`) replaces `M` by `|0^n⟩` (so `M` is traced out and reset). The
right side is `Pr[1 ← D(1, M, E)]`. -/
def PerfectlyCorrectAt (Q : CanonicalQSC X m n A C O) (f : X → Bits m) : Prop :=
  ∀ (E : Type) [Fintype E] [DecidableEq E] (φ : Bits n × E → ℂ)
    (Λ : Matrix (Bool × Bits n × E) (Bool × Bits n × E) ℂ), IsEffect Λ →
    let ψ := Q.comThenUncompute f φ
    expect Λ (fun p => if p.1 then ψ ((p.2.1, Q.zeroA), p.2.2) else 0) +
        ∑ a ∈ Finset.univ.filter (fun a : A => a ≠ Q.zeroA), ∑ x : Bits n,
          expect Λ (fun p => if p.1 = false ∧ p.2.1 = zeros n then ψ ((x, a), p.2.2) else 0) =
      expect Λ (fun p => if p.1 then φ (p.2.1, p.2.2) else 0)

/-! ### Definition 4.4: quantum simulators -/

/-- The run of a single-oracle algorithm (interface `X × {0,1}^m`, selection register trivial)
from the basis state `start`, with the stateful oracle `V` whose state starts at `s0`. -/
def runSingle {R : Type} [Fintype R] [DecidableEq R]
    (A : OracleAlg Unit (X × Bits m) R) (start : Unit × (X × Bits m) × R)
    (V : Matrix ((X × Bits m) × S) ((X × Bits m) × S) ℂ) (s0 : S) :
    (Unit × (X × Bits m) × R) × S → ℂ :=
  runSteps (A.steps fun _ => V) (ket (start, s0))

/-- **Definition 4.4** (at output length `m`): the stateful oracle `V` with state register `S`
(initialized to `s0 = |⊥⟩`) is a `ξ_Sim(t, m)`-quantum simulator for the random oracle on the
domain `X`: for every `t` and every algorithm making at most `t` queries (any workspace `R`, any
start state, any output effect `Λ` on its registers),
`|Pr[1 ← A^{U_Sim(S)}(|⊥⟩_S)] − Pr[1 ← A^{RO} | RO ← U(m)]| ≤ ξ_Sim(t, m)`. -/
def IsQSimulatorAt (m : ℕ) (ξ : ℕ → ℕ → ℝ) (V : Matrix ((X × Bits m) × S) ((X × Bits m) × S) ℂ)
    (s0 : S) : Prop :=
  ∀ (t : ℕ) (R : Type) [Fintype R] [DecidableEq R] (A : OracleAlg Unit (X × Bits m) R)
    (start : Unit × (X × Bits m) × R) (Λ : Matrix (Unit × (X × Bits m) × R) (Unit × (X × Bits m) × R) ℂ),
    A.q ≤ t → IsEffect Λ →
    |expect (onFst Λ) (runSingle A start V s0) -
        avgRO X m (fun f => expect (onFst Λ) (runSingle (S := Unit) A start (onFst (roUnitary f)) ()))|
      ≤ ξ t m

/-! ### Definition 4.6: quantum message extractors -/

/-- **Definition 4.6** (quantum message extractor for a commitment with message length `n`,
commitment register `C`, opening register `O`), at output length `m`: `ExtMsg` is an oracle-aided
circuit with access to `U_Sim` (interface `X × {0,1}^m`) and `U_Ext` (interface `I`) acting on
`C` and its own working registers `W` (initialized to `zeroW`), whose output registers are
regrouped (`split`) as the extracted message `M` (`n` qubits) and the auxiliary register `Aux`;
`AltCheck` is the projective measurement `{altCheck, I − altCheck}` on `(O, Aux)` (outcome `1` =
valid opening). -/
structure QSCExtractor (X : Type) [Fintype X] [DecidableEq X] (m n : ℕ) (C O I W Aux : Type)
    [Fintype C] [DecidableEq C] [Fintype O] [DecidableEq O] [Fintype I] [DecidableEq I]
    [Fintype W] [DecidableEq W] [Fintype Aux] [DecidableEq Aux] where
  zeroW : W
  split : C × W ≃ Bits n × Aux
  extMsg : OCirc2 (C × W) (X × Bits m) I
  altCheck : Matrix (O × Aux) (O × Aux) ℂ

/-! ### Definition 4.7: the games `SimWorld` and `ExtWorld` -/

/-- An adversary of Definition 4.7 (registers: selection qubit `N`, interface `I` for `U_Sim`
and `U_Ext`, commitment `C`, opening `O`, environment `E`): it starts in the basis state `start`;
its first stage (all registers) produces the commitment in `C`; its second stage acts on
`(N, I, O, E)` only (the commitment has been sent) and produces the opening in `O`. -/
structure QSCAdversary (ι I C O E : Type) [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
    [Fintype C] [DecidableEq C] [Fintype O] [DecidableEq O] [Fintype E] [DecidableEq E] where
  start : ι × I × (C × O × E)
  commitStage : OracleAlg ι I (C × O × E)
  openStage : OracleAlg ι I (O × E)

variable {I W Aux E : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
  [Fintype Aux] [DecidableEq Aux] [Fintype E] [DecidableEq E]

/-- The adversary's interface for Definition 4.7: `U_Sim` on `X × {0,1}^m`, `U_Ext` on `I`. -/
abbrev Iface47 (X : Type) (m : ℕ) (I : Type) := (X × Bits m) × I

/-- The second-stage operator (on `(N, I, O, E)` and `S`) lifted to all adversary registers
(identity on `C`). -/
def liftOpenStage {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    (U : Matrix ((ι × J × (O × E)) × S) ((ι × J × (O × E)) × S) ℂ) :
    Matrix ((ι × J × (C × O × E)) × S) ((ι × J × (C × O × E)) × S) ℂ :=
  Matrix.of fun p q =>
    if p.1.2.2.1 = q.1.2.2.1 then
      U ((p.1.1, p.1.2.1, (p.1.2.2.2.1, p.1.2.2.2.2)), p.2)
        ((q.1.1, q.1.2.1, (q.1.2.2.2.1, q.1.2.2.2.2)), q.2)
    else 0

/-- The steps of the adversary's two stages run back to back with the oracles `V` (the
adversary part of `SimWorld`, steps (b)-(c)). -/
def QSCAdversary.steps {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    (Adv : QSCAdversary ι J C O E) (V : ι → Matrix (J × S) (J × S) ℂ) :
    List (Step ((ι × J × (C × O × E)) × S)) :=
  Adv.commitStage.steps V ++ (Adv.openStage.steps V).map (Step.mapOp liftOpenStage)

/-- The number of queries of the adversary (both stages). -/
def QSCAdversary.numQ {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    (Adv : QSCAdversary ι J C O E) : ℕ :=
  Adv.commitStage.q + Adv.openStage.q

/-- `TotalMass(A, U_Sim)` (`sel = false`) or `TotalMass(A, U_Ext)` (`sel = true`) in `SimWorld`
(Definitions 2.1, 2.3). -/
def QSCAdversary.totalMass (Adv : QSCAdversary Bool (Iface47 X m I) C O E)
    (USim : Matrix ((X × Bits m) × S) ((X × Bits m) × S) ℂ) (UExt : Matrix (I × S) (I × S) ℂ)
    (s0 : S) (sel : Bool) : ℝ :=
  massAlong (onFst (selProj sel)) (Adv.steps (pairOracles USim UExt)) (ket (Adv.start, s0))

/-- `Pr[SimWorld(A, D)]` with a given check operator (the accepting branch `b = 1` of `Check`,
a linear map from `((C, O), S)` to `(M, S)`): (a) `S ← |⊥⟩`; (b), (c) the adversary's two stages;
(d) `Check` on `(C, O)`; (e) on `b = 1` the distinguisher `D(M, E, S)`, an effect on `M`, the
adversary's remaining registers `(N, I, E)` and `S`. -/
def simWorldWith (Adv : QSCAdversary Bool (Iface47 X m I) C O E)
    (USim : Matrix ((X × Bits m) × S) ((X × Bits m) × S) ℂ) (UExt : Matrix (I × S) (I × S) ℂ)
    (s0 : S) (check : Matrix (Bits n × S) ((C × O) × S) ℂ)
    (Λ : Matrix ((Bits n × (Bool × Iface47 X m I × E)) × S) ((Bits n × (Bool × Iface47 X m I × E)) × S) ℂ) :
    ℝ :=
  let ψ := runSteps (Adv.steps (pairOracles USim UExt)) (ket (Adv.start, s0))
  expect Λ fun p => ∑ c : C, ∑ o : O, ∑ s : S,
    check (p.1.1, p.2) ((c, o), s) * ψ ((p.1.2.1, p.1.2.2.1, (c, o, p.1.2.2.2)), s)

/-- `Pr[SimWorld(A, D)]` (Definition 4.7), with `Check^{U_Sim(S)}`. -/
def simWorld (Q : CanonicalQSC X m n A C O) (Adv : QSCAdversary Bool (Iface47 X m I) C O E)
    (USim : Matrix ((X × Bits m) × S) ((X × Bits m) × S) ℂ) (UExt : Matrix (I × S) (I × S) ℂ)
    (s0 : S)
    (Λ : Matrix ((Bits n × (Bool × Iface47 X m I × E)) × S) ((Bits n × (Bool × Iface47 X m I × E)) × S) ℂ) :
    ℝ :=
  simWorldWith Adv USim UExt s0 (Q.checkOp USim) Λ

/-- The `ExtMsg` operator of an extractor run with `U_Sim`, `U_Ext`: from `(C, S)` (working
registers initialized to `zeroW`) to `((M, Aux), S)`. -/
def QSCExtractor.extOp (Ext : QSCExtractor X m n C O I W Aux)
    (USim : Matrix ((X × Bits m) × S) ((X × Bits m) × S) ℂ) (UExt : Matrix (I × S) (I × S) ℂ) :
    Matrix ((Bits n × Aux) × S) (C × S) ℂ :=
  Matrix.of fun p q => Ext.extMsg.eval USim UExt (Ext.split.symm p.1, p.2) ((q.1, Ext.zeroW), q.2)

/-- The second-stage operator lifted to the registers `((M, Aux), (N, I, O, E))` of `ExtWorld`
after extraction (identity on `(M, Aux)`). -/
def liftOpenStageExt {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    (U : Matrix ((ι × J × (O × E)) × S) ((ι × J × (O × E)) × S) ℂ) :
    Matrix (((Bits n × Aux) × (ι × J × (O × E))) × S) (((Bits n × Aux) × (ι × J × (O × E))) × S) ℂ :=
  Matrix.of fun p q => if p.1.1 = q.1.1 then U (p.1.2, p.2) (q.1.2, q.2) else 0

/-- `Pr[ExtWorld(A, D)]` with a given extraction operator `ext` (from `(C, S)` to `((M, Aux), S)`)
and alternative-check projector `P` on `(O, Aux)`: (a) `S ← |⊥⟩`; (b) commitment stage; (c)
`(M, Aux) ← E.ExtMsg(C)`; (d) opening stage; (e) `b ← E.AltCheck(O, Aux)`; (f) on `b = 1` the
distinguisher `D(M, E, S)`; the registers `O`, `Aux` are discarded (traced out). -/
def extWorldWith (Adv : QSCAdversary Bool (Iface47 X m I) C O E)
    (USim : Matrix ((X × Bits m) × S) ((X × Bits m) × S) ℂ) (UExt : Matrix (I × S) (I × S) ℂ)
    (s0 : S) (ext : Matrix ((Bits n × Aux) × S) (C × S) ℂ) (P : Matrix (O × Aux) (O × Aux) ℂ)
    (Λ : Matrix ((Bits n × (Bool × Iface47 X m I × E)) × S) ((Bits n × (Bool × Iface47 X m I × E)) × S) ℂ) :
    ℝ :=
  let V := pairOracles USim UExt
  let ψ1 := runSteps (Adv.commitStage.steps V) (ket (Adv.start, s0))
  let ψ2 : ((Bits n × Aux) × (Bool × Iface47 X m I × (O × E))) × S → ℂ := fun p =>
    ∑ c : C, ∑ s : S, ext (p.1.1, p.2) (c, s) * ψ1 ((p.1.2.1, p.1.2.2.1, (c, p.1.2.2.2.1, p.1.2.2.2.2)), s)
  let ψ3 := runSteps ((Adv.openStage.steps V).map (Step.mapOp liftOpenStageExt)) ψ2
  let ψ4 : ((Bits n × Aux) × (Bool × Iface47 X m I × (O × E))) × S → ℂ := fun p =>
    ∑ o' : O, ∑ a' : Aux, P (p.1.2.2.2.1, p.1.1.2) (o', a') *
      ψ3 (((p.1.1.1, a'), (p.1.2.1, p.1.2.2.1, (o', p.1.2.2.2.2))), p.2)
  ∑ o : O, ∑ a : Aux, expect Λ fun p => ψ4 (((p.1.1, a), (p.1.2.1, p.1.2.2.1, (o, p.1.2.2.2))), p.2)

/-- `Pr[ExtWorld(A, D)]` (Definition 4.7). -/
def extWorld (Ext : QSCExtractor X m n C O I W Aux) (Adv : QSCAdversary Bool (Iface47 X m I) C O E)
    (USim : Matrix ((X × Bits m) × S) ((X × Bits m) × S) ℂ) (UExt : Matrix (I × S) (I × S) ℂ)
    (s0 : S)
    (Λ : Matrix ((Bits n × (Bool × Iface47 X m I × E)) × S) ((Bits n × (Bool × Iface47 X m I × E)) × S) ℂ) :
    ℝ :=
  extWorldWith Adv USim UExt s0 (Ext.extOp USim UExt) Ext.altCheck Λ

/-- Two copies of a stateful oracle on separate interface registers and the shared state
commute ("two parallel `U` oracles commute", Definition 4.7 item 2). -/
def ParallelCommute {J : Type} [Fintype J] [DecidableEq J] (V : Matrix (J × S) (J × S) ℂ) : Prop :=
  comm (pairOracles V V false) (pairOracles V V true) = 0

/-- **Definition 4.7** at output length `m` and message length `n`, for named simulator
`U_Sim` (state `S`, initial `s0`), extractor oracle `U_Ext` and extractor `E` (the polynomial-time
requirement on `E` is part of `IsExtractableQSC` below): `E.AltCheck` is a projective
measurement; `U_Sim` is a `ξ⁽¹⁾`-simulator; (1)
`‖[U_Ext, U_Sim]‖² ≤ ξ⁽²⁾(m)`; (2) two parallel `U_Sim` commute and two parallel `U_Ext` commute;
(3) for all `t`, reals `w₁, w₂ ∈ [0, t]` with `w₁ + w₂ ≤ t`, every adversary with at most `t`
queries, `TotalMass(A, U_Sim) ≤ w₁`, `TotalMass(A, U_Ext) ≤ w₂`, and every distinguisher,
`|√Pr[SimWorld] − √Pr[ExtWorld]|² ≤ ξ⁽³⁾(t, w₁, w₂, m)`. -/
def ExtractableWithAt (Q : CanonicalQSC X m n A C O) (USim : Matrix ((X × Bits m) × S) ((X × Bits m) × S) ℂ)
    (s0 : S) (UExt : Matrix (I × S) (I × S) ℂ) (Ext : QSCExtractor X m n C O I W Aux)
    (ξ1 : ℕ → ℕ → ℝ) (ξ2 : ℕ → ℝ) (ξ3 : ℕ → ℝ → ℝ → ℕ → ℝ) : Prop :=
  IsProj Ext.altCheck ∧
  IsQSimulatorAt m ξ1 USim s0 ∧
  opNorm (comm (pairOracles USim UExt true) (pairOracles USim UExt false)) ^ 2 ≤ ξ2 m ∧
  (ParallelCommute USim ∧ ParallelCommute UExt) ∧
  ∀ (t : ℕ) (w1 w2 : ℝ), 0 ≤ w1 → w1 ≤ t → 0 ≤ w2 → w2 ≤ t → w1 + w2 ≤ t →
    ∀ (E : Type) [Fintype E] [DecidableEq E] (Adv : QSCAdversary Bool (Iface47 X m I) C O E)
      (Λ : Matrix ((Bits n × (Bool × Iface47 X m I × E)) × S) ((Bits n × (Bool × Iface47 X m I × E)) × S) ℂ),
      Adv.numQ ≤ t → Adv.totalMass USim UExt s0 false ≤ w1 → Adv.totalMass USim UExt s0 true ≤ w2 →
      IsEffect Λ →
      |Real.sqrt (simWorld Q Adv USim UExt s0 Λ) - Real.sqrt (extWorld Ext Adv USim UExt s0 Λ)| ^ 2 ≤
        ξ3 t w1 w2 m

/-! ### Polynomial-time extractors and the family-level Definition 4.7 -/

/-- The two oracles of an extractor, as gate-level oracles on qubit-encoded interfaces:
oracle `0` is `U_Sim`, oracle `1` is `U_Ext`. -/
def simExtOracles {J : Type} [Fintype J] [DecidableEq J] [QubitEnc J] [QubitEnc X]
    (USim : Matrix ((X × Bits m) × S) ((X × Bits m) × S) ℂ) (UExt : Matrix (J × S) (J × S) ℂ) :
    ℕ → (k : ℕ) → Matrix (Bits k × S) (Bits k × S) ℂ :=
  fun o k => if o = 0 then atArity _ (encOracle USim) k else atArity _ (encOracle UExt) k

/-- A family of quantum message extractors (Definition 4.6), indexed by `(m, n)`, is
**polynomial-time**: uniformly generated polynomial-size gate circuits (`UniformPoly`) with
oracle calls to `U_Sim` and `U_Ext` implement `E.ExtMsg` (from `C` and zero working registers to
`(M, Aux)`, with the oracle state), and uniformly generated polynomial-size circuits implement the
measurement `E.AltCheck`. -/
def PolyTimeQSCExtractor (Xf : ℕ → Type) [∀ n, Fintype (Xf n)] [∀ n, DecidableEq (Xf n)]
    [∀ n, QubitEnc (Xf n)]
    (Cf Of If Wf Auxf Sf : ℕ → ℕ → Type)
    [∀ m n, Fintype (Cf m n)] [∀ m n, DecidableEq (Cf m n)] [∀ m n, QubitEnc (Cf m n)]
    [∀ m n, Fintype (Of m n)] [∀ m n, DecidableEq (Of m n)] [∀ m n, QubitEnc (Of m n)]
    [∀ m n, Fintype (If m n)] [∀ m n, DecidableEq (If m n)] [∀ m n, QubitEnc (If m n)]
    [∀ m n, Fintype (Wf m n)] [∀ m n, DecidableEq (Wf m n)] [∀ m n, QubitEnc (Wf m n)]
    [∀ m n, Fintype (Auxf m n)] [∀ m n, DecidableEq (Auxf m n)] [∀ m n, QubitEnc (Auxf m n)]
    [∀ m n, Fintype (Sf m n)] [∀ m n, DecidableEq (Sf m n)]
    (USim : ∀ m n, Matrix ((Xf n × Bits m) × Sf m n) ((Xf n × Bits m) × Sf m n) ℂ)
    (UExt : ∀ m n, Matrix (If m n × Sf m n) (If m n × Sf m n) ℂ)
    (Ext : ∀ m n, QSCExtractor (Xf n) m n (Cf m n) (Of m n) (If m n) (Wf m n) (Auxf m n)) : Prop :=
  ∃ F G : ℕ → ℕ → GCirc, UniformPoly F ∧ UniformPoly G ∧
    ∀ m n, Realizes (F m n) (simExtOracles (USim m n) (UExt m n))
        ((Ext m n).extMsg.eval (USim m n) (UExt m n)) ∧
      RealizesProj (G m n) (Ext m n).altCheck

/-- The data that **Definition 4.7** asks to exist, for a family of commitments indexed by
`(m, n)`: a simulator `U_Sim` with state register `S` (initial basis state `s0 = |⊥⟩`), an
extractor oracle `U_Ext` on the same state, and an extractor `E` (Definition 4.6). -/
structure QSCExtractorData (Xf : ℕ → Type) [∀ n, Fintype (Xf n)] [∀ n, DecidableEq (Xf n)]
    (Cf Of : ℕ → ℕ → Type) [∀ m n, Fintype (Cf m n)] [∀ m n, DecidableEq (Cf m n)]
    [∀ m n, Fintype (Of m n)] [∀ m n, DecidableEq (Of m n)] where
  S : ℕ → ℕ → Type
  [instFS : ∀ m n, Fintype (S m n)]
  [instDS : ∀ m n, DecidableEq (S m n)]
  I : ℕ → ℕ → Type
  [instFI : ∀ m n, Fintype (I m n)]
  [instDI : ∀ m n, DecidableEq (I m n)]
  [instQI : ∀ m n, QubitEnc (I m n)]
  W : ℕ → ℕ → Type
  [instFW : ∀ m n, Fintype (W m n)]
  [instDW : ∀ m n, DecidableEq (W m n)]
  [instQW : ∀ m n, QubitEnc (W m n)]
  Aux : ℕ → ℕ → Type
  [instFA : ∀ m n, Fintype (Aux m n)]
  [instDA : ∀ m n, DecidableEq (Aux m n)]
  [instQA : ∀ m n, QubitEnc (Aux m n)]
  USim : ∀ m n, Matrix ((Xf n × Bits m) × S m n) ((Xf n × Bits m) × S m n) ℂ
  s0 : ∀ m n, S m n
  UExt : ∀ m n, Matrix (I m n × S m n) (I m n × S m n) ℂ
  Ext : ∀ m n, QSCExtractor (Xf n) m n (Cf m n) (Of m n) (I m n) (W m n) (Aux m n)

attribute [instance] QSCExtractorData.instFS QSCExtractorData.instDS QSCExtractorData.instFI
  QSCExtractorData.instDI QSCExtractorData.instQI QSCExtractorData.instFW QSCExtractorData.instDW
  QSCExtractorData.instQW QSCExtractorData.instFA QSCExtractorData.instDA QSCExtractorData.instQA

/-- **Definition 4.7** (extractability of a family of canonical commitments, indexed by the
oracle output length `m` and the message length `n`, with oracle domains `X n`): there exist a
`ξ⁽¹⁾`-simulator `U_Sim`, an extractor oracle `U_Ext` on the same state register and a
polynomial-time extractor `E` satisfying items 1-3 (`ExtractableWithAt`) for every `(m, n)`. -/
def IsExtractableQSC (Xf : ℕ → Type) [∀ n, Fintype (Xf n)] [∀ n, DecidableEq (Xf n)]
    [∀ n, QubitEnc (Xf n)]
    (Af Cf Of : ℕ → ℕ → Type)
    [∀ m n, Fintype (Af m n)] [∀ m n, DecidableEq (Af m n)]
    [∀ m n, Fintype (Cf m n)] [∀ m n, DecidableEq (Cf m n)] [∀ m n, QubitEnc (Cf m n)]
    [∀ m n, Fintype (Of m n)] [∀ m n, DecidableEq (Of m n)] [∀ m n, QubitEnc (Of m n)]
    (Q : ∀ m n, CanonicalQSC (Xf n) m n (Af m n) (Cf m n) (Of m n))
    (ξ1 : ℕ → ℕ → ℝ) (ξ2 : ℕ → ℝ) (ξ3 : ℕ → ℝ → ℝ → ℕ → ℝ) : Prop :=
  ∃ B : QSCExtractorData Xf Cf Of,
    (∀ m n, ExtractableWithAt (Q m n) (B.USim m n) (B.s0 m n) (B.UExt m n) (B.Ext m n) ξ1 ξ2 ξ3) ∧
      PolyTimeQSCExtractor Xf Cf Of B.I B.W B.Aux B.S B.USim B.UExt B.Ext

end

end QROMSuccinctQMA
