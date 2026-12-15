import Mathlib
import Definitions.Def_PvsNP
import Definitions.Def_QROMSuccinctQMA_Basic

set_option autoImplicit false

open scoped Kronecker Matrix

/-!
# Gate-level oracle circuits over `{H, CNOT, T}` and uniform polynomial-time families

Chiesa and Hu, arXiv:2609.37429v2, Section 2.1 (p. 6: "We fix the universal gate set
`{H, CNOT, T}` … The size of a unitary quantum circuit C is the number of gates in C"; quantum
algorithms are unitary circuits with `|0⟩` ancillas, by deferred measurement) and Section 2.2
(p. 7: oracle-aided circuits whose query gates act on query, answer and oracle-state registers).

Efficiency ("polynomial-time quantum algorithm", "QPT", "poly(m, n)-size") is expressed here:
* `GCirc`: a circuit on `wires` qubits, a list of gates `H`, `T`, `CNOT` and oracle calls
  `call o ws` (the stateful oracle number `o` applied to the wires `ws`, in order, and to its own
  state, which no other gate touches); its size is the number of gates.
* `GCirc.sem`: its operator on `Bits wires × S` given the oracles.
* `Realizes`: the circuit implements an operator `W` on qubit-encoded registers `α` (and the
  oracle state), using extra ancilla wires that start (and, `W` being an isometry on them,
  end) in `|0⟩`.
* `UniformPoly`: a two-parameter family of circuits is generated, from the unary parameters, by
  a polynomial-time computable map (`PvsNP.PolyTimeComputable`, Mathlib's multi-stack machines)
  in a fixed binary description format, so in particular has polynomial size.
-/

namespace QROMSuccinctQMA

/-- A gate on `w` wires: Hadamard, `T`, `CNOT` (control, target), or a call of the stateful
oracle number `o` on the listed wires. -/
inductive Gate (w : ℕ) where
  | h (i : Fin w)
  | t (i : Fin w)
  | cnot (c tg : Fin w)
  | call (o : ℕ) (ws : List (Fin w))

/-- A gate-level oracle circuit. -/
structure GCirc where
  wires : ℕ
  gates : List (Gate wires)

/-- The size of a circuit: its number of gates (p. 6). -/
def GCirc.size (C : GCirc) : ℕ := C.gates.length

/-- Well-formedness: `CNOT` has distinct wires and every oracle call uses distinct wires. -/
def GCirc.Valid (C : GCirc) : Prop :=
  ∀ g ∈ C.gates, match g with
    | .cnot c tg => c ≠ tg
    | .call _ ws => ws.Nodup
    | _ => True

/-- Unary code `1^n 0`. -/
def unary (n : ℕ) : List Bool := List.replicate n true ++ [false]

/-- Binary description of a gate (tag, then unary numbers). -/
def Gate.encode {w : ℕ} : Gate w → List Bool
  | .h i => [false, false] ++ unary i
  | .t i => [false, true] ++ unary i
  | .cnot c tg => [true, false] ++ unary c ++ unary tg
  | .call o ws => [true, true] ++ unary o ++ unary ws.length ++ (ws.map fun i => unary i).flatten

/-- Binary description of a circuit: the number of wires, then the gates. -/
def GCirc.encode (C : GCirc) : List Bool :=
  unary C.wires ++ (C.gates.map Gate.encode).flatten

/-- A family of circuits indexed by two natural parameters (e.g. `(m, n)` or `(λ, ν)`) is
uniformly generated in polynomial time: a polynomial-time computable map sends `1^a 0 1^b 0`
to the description of the circuit with parameters `(a, b)`. -/
def UniformPoly (F : ℕ → ℕ → GCirc) : Prop :=
  (∀ a b, (F a b).Valid) ∧
    ∃ g : PvsNP.Str → PvsNP.Str, PvsNP.PolyTimeComputable g ∧
      ∀ a b, g (unary a ++ unary b) = (F a b).encode

/-- A family of circuits indexed by three natural parameters (e.g. `(λ, ν, j)`) is uniformly
generated in polynomial time (from `1^a 0 1^b 0 1^c 0`). -/
def UniformPoly3 (F : ℕ → ℕ → ℕ → GCirc) : Prop :=
  (∀ a b c, (F a b c).Valid) ∧
    ∃ g : PvsNP.Str → PvsNP.Str, PvsNP.PolyTimeComputable g ∧
      ∀ a b c, g (unary a ++ unary b ++ unary c) = (F a b c).encode

/-- The largest number of wires of an oracle call in the circuit (`0` if none). -/
def GCirc.maxCallWidth (C : GCirc) : ℕ :=
  (C.gates.map fun g => match g with
    | .call _ ws => ws.length
    | _ => 0).foldr max 0

noncomputable section

variable {S : Type} [Fintype S] [DecidableEq S]

/-- An operator on the wires listed in `ws` (in that order) and the oracle state, lifted to all
`w` wires (identity on the other wires). -/
def wireLift {w : ℕ} (ws : List (Fin w)) (V : Matrix (Bits ws.length × S) (Bits ws.length × S) ℂ) :
    Matrix (Bits w × S) (Bits w × S) ℂ :=
  Matrix.of fun p q =>
    if ∀ j, j ∉ ws → p.1 j = q.1 j then
      V ((fun i => p.1 (ws.get i)), p.2) ((fun i => q.1 (ws.get i)), q.2)
    else 0

/-- The single-qubit `T` gate `diag(1, e^{iπ/4})`. -/
def tGate : Matrix (Bits 1) (Bits 1) ℂ :=
  Matrix.diagonal fun b => if b 0 then Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) else 1

/-- `CNOT` on two qubits (bit 0 control, bit 1 target). -/
def cnot2 : Matrix (Bits 2) (Bits 2) ℂ :=
  basisMap fun b : Bits 2 => fun j => if j = 1 then xor (b 1) (b 0) else b j

/-- An oracle of fixed arity `a` (number of interface qubits), extended to every arity by the
identity (a call with the wrong number of wires does nothing). -/
def atArity (a : ℕ) (V : Matrix (Bits a × S) (Bits a × S) ℂ) (k : ℕ) :
    Matrix (Bits k × S) (Bits k × S) ℂ :=
  if h : a = k then h ▸ V else 1

/-- The operator of one gate, given the oracles `orc o k` (oracle `o` on `k` interface qubits). -/
def Gate.op {w : ℕ} (orc : ℕ → (k : ℕ) → Matrix (Bits k × S) (Bits k × S) ℂ) :
    Gate w → Matrix (Bits w × S) (Bits w × S) ℂ
  | .h i => wireLift [i] (onFst (hadamard 1))
  | .t i => wireLift [i] (onFst tGate)
  | .cnot c tg => wireLift [c, tg] (onFst cnot2)
  | .call o ws => wireLift ws (orc o ws.length)

/-- The operator of a circuit: its gates applied in order. -/
def GCirc.sem (C : GCirc) (orc : ℕ → (k : ℕ) → Matrix (Bits k × S) (Bits k × S) ℂ) :
    Matrix (Bits C.wires × S) (Bits C.wires × S) ℂ :=
  (C.gates.map (Gate.op orc)).foldl (fun acc G => G * acc) 1

/-- Registers whose basis is encoded injectively in qubits. -/
class QubitEnc (α : Type) where
  size : ℕ
  enc : α → Bits size
  enc_inj : Function.Injective enc

instance (n : ℕ) : QubitEnc (Bits n) := ⟨n, id, fun _ _ h => h⟩

instance : QubitEnc Bool := ⟨1, fun b _ => b, fun a b h => congrFun h 0⟩

instance : QubitEnc Unit := ⟨0, fun _ => zeros 0, fun a b _ => rfl⟩

instance {α β : Type} [QubitEnc α] [QubitEnc β] : QubitEnc (α × β) where
  size := QubitEnc.size α + QubitEnc.size β
  enc p := Fin.append (QubitEnc.enc p.1) (QubitEnc.enc p.2)
  enc_inj := by
    intro p q h
    have h1 : QubitEnc.enc p.1 = QubitEnc.enc q.1 := by
      funext i; simpa using congrFun h (Fin.castAdd _ i)
    have h2 : QubitEnc.enc p.2 = QubitEnc.enc q.2 := by
      funext i; simpa using congrFun h (Fin.natAdd _ i)
    exact Prod.ext (QubitEnc.enc_inj h1) (QubitEnc.enc_inj h2)

/-- An array of `k` encoded registers, concatenated. -/
instance {α : Type} [QubitEnc α] (k : ℕ) : QubitEnc (Fin k → α) where
  size := k * QubitEnc.size α
  enc f i := QubitEnc.enc (f (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2
  enc_inj := by
    intro f g h
    funext j
    apply QubitEnc.enc_inj
    funext b
    have := congrFun h (finProdFinEquiv (j, b))
    simpa using this

/-- A subset of `[n]` as its `n`-bit indicator. -/
instance (n : ℕ) : QubitEnc (Finset (Fin n)) where
  size := n
  enc Q i := decide (i ∈ Q)
  enc_inj := by
    intro Q Q' h
    ext i; simpa using congrFun h i

/-- The register encoding padded with `anc` ancilla wires in `|0⟩`. -/
def padAnc {α : Type} [QubitEnc α] {w anc : ℕ} (h : w = QubitEnc.size α + anc) (a : α) : Bits w :=
  fun i => Fin.append (QubitEnc.enc a) (zeros anc) (Fin.cast h i)

/-- The circuit `C` implements the operator `W` on the qubit-encoded registers `α` and the
oracle state: there are `anc ≥ 0` ancilla wires (after the register wires, starting in `|0⟩`)
and for all basis states the amplitudes of `C` between ancilla-zero encodings are those of `W`.
(For an isometry `W`, this forces the ancillas back to `|0⟩` and the output into the image of
the encoding.) -/
def Realizes {α : Type} [Fintype α] [DecidableEq α] [QubitEnc α] (C : GCirc)
    (orc : ℕ → (k : ℕ) → Matrix (Bits k × S) (Bits k × S) ℂ) (W : Matrix (α × S) (α × S) ℂ) :
    Prop :=
  ∃ anc : ℕ, ∃ h : C.wires = QubitEnc.size α + anc,
    ∀ a a' : α, ∀ s s' : S, C.sem orc (padAnc h a', s') (padAnc h a, s) = W (a', s') (a, s)

/-- The circuit `C` implements the two-outcome projective measurement `{P, I − P}` on the
registers `α` (no oracle access): running `C`, measuring the wire `out` (outcome `1` = `P`), and
running `C†` gives, between ancilla-zero encodings, the amplitudes of `P`. -/
def RealizesProj {α : Type} [Fintype α] [DecidableEq α] [QubitEnc α] (C : GCirc)
    (P : Matrix α α ℂ) : Prop :=
  ∃ anc : ℕ, ∃ h : C.wires = QubitEnc.size α + anc, ∃ out : Fin C.wires,
    let U := C.sem (S := Unit) (fun _ _ => 1)
    let flag : Matrix (Bits C.wires × Unit) (Bits C.wires × Unit) ℂ :=
      Matrix.diagonal fun p => if p.1 out then 1 else 0
    ∀ a a' : α, (Uᴴ * flag * U) (padAnc h a', ()) (padAnc h a, ()) = P a' a

/-- The qubit encoding of a stateful oracle on encoded interface registers `I` (identity on
non-codewords). -/
def encOracle {I : Type} [Fintype I] [DecidableEq I] [QubitEnc I]
    (V : Matrix (I × S) (I × S) ℂ) : Matrix (Bits (QubitEnc.size I) × S) (Bits (QubitEnc.size I) × S) ℂ :=
  Matrix.of fun p q =>
    if hp : ∃ a : I, QubitEnc.enc a = p.1 then
      if hq : ∃ b : I, QubitEnc.enc b = q.1 then V (hp.choose, p.2) (hq.choose, q.2) else 0
    else if p = q then 1 else 0

end

end QROMSuccinctQMA
