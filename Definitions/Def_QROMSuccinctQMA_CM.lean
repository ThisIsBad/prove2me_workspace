import Mathlib
import Definitions.Def_QROMSuccinctQMA_QSC

set_option autoImplicit false
set_option synthInstance.maxSize 4096

open scoped Kronecker Matrix

/-!
# The basic commitment `CM`, the oracle `Inv` and the extractor `E` (Section 5)

Chiesa and Hu, arXiv:2609.37429v2, Constructions 5.1, 5.2 and 5.4 (pp. 22-23), Equations (4)-(5),
the no-collision variants and the games `SimWorld*`, `OffExtWorld*` of Lemma 5.6 (pp. 24-25), the
offline game `OffExtWorld` (p. 25) and the operators `V_Check`, `V_ExtMsg`, `|ψ_Check⟩`,
`|ψ_AltCheck⟩` of Claim 5.10 (p. 31).

Conventions: the oracle domain is `X = {0,1}^n` (p. 22: "Without loss of generality, we can
assume X = {0,1}^n"), the simulator is the compressed oracle `O(D)` with state the database `D`
initialized to `|⊥⟩` (`botDB`), and the extractor oracle is `Inv(D)` with interface `(T, W)`,
`W = (B, M')`.
-/

namespace QROMSuccinctQMA

noncomputable section

/-- A lens whose laws hold by definitional unfolding (product-component lenses). -/
def mkLens {α β : Type} (get : α → β) (set : α → β → α)
    (h1 : ∀ a b, get (set a b) = b := by intros; rfl)
    (h2 : ∀ a, set a (get a) = a := by intros; rfl)
    (h3 : ∀ a b b', set (set a b) b' = set a b' := by intros; rfl) : Lens α β :=
  ⟨get, set, h1, h2, h3⟩

/-- `U` on the `β`-part of `α` (through a lens), identity on the rest. -/
def lensOp {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (L : Lens α β)
    (U : Matrix β β ℂ) : Matrix α α ℂ :=
  Matrix.of fun p q => if L.set q (L.get p) = p then U (L.get p) (L.get q) else 0

/-- The compressed oracle `O(D)` on domain `{0,1}^n` as a stateful oracle: interface
(query register `X`, answer register `Y`), state `D`. -/
def oracleO (n m : ℕ) : Matrix ((Bits n × Bits m) × DB (Bits n) m) ((Bits n × Bits m) × DB (Bits n) m) ℂ :=
  compO (Bits n) m

/-- The interface of `Inv`: `(T, W)` with `W = (B, M')`. -/
abbrev InvIface (n m : ℕ) := Bits m × (Bool × Bits n)

/-- `Inv(D)` (Eq. (5)) as a stateful oracle: interface `(T, (B, M'))`, state `D`. -/
def oracleInv (n m : ℕ) : Matrix (InvIface n m × DB (Bits n) m) (InvIface n m × DB (Bits n) m) ℂ :=
  Matrix.of fun p q => invOp n m (p.1.1, p.2, p.1.2) (q.1.1, q.2, q.1.2)

/-! ### Constructions 5.1 and 5.2 -/

/-- The registers of `C_{m,n}`: the message `M` (`n` qubits) and the ancilla `A = (Z1, Z2)`
(`2m` qubits: first half `Z1`, second half `Z2`). -/
abbrev CMReg (m n : ℕ) := Bits n × (Bits m × Bits m)

/-- The lens to `(M, Z1)` (query register `M`, answer register `Z1`). -/
def lensMZ1 (m n : ℕ) : Lens (CMReg m n) (Bits n × Bits m) :=
  mkLens (fun a => (a.1, a.2.1)) (fun a v => (v.1, (v.2, a.2.2)))

/-- The lens to `(M, Z2)`. -/
def lensMZ2 (m n : ℕ) : Lens (CMReg m n) (Bits n × Bits m) :=
  mkLens (fun a => (a.1, a.2.2)) (fun a v => (v.1, (a.2.1, v.2)))

/-- **Construction 5.1**: the circuit `C^{RO}_{m,n}`: query `U_RO` with query register `M` and
answer register `Z1`; Hadamard on every qubit of `M`; query with `(M, Z2)`; Hadamard on `M`. -/
def cmCircuit (m n : ℕ) : OCirc (CMReg m n) (Bits n × Bits m) where
  k := 2
  U := fun j => if j = 0 then 1 else onFst (hadamard n)
  qreg := fun j => if j = 0 then lensMZ1 m n else lensMZ2 m n

/-- **Construction 5.2**: the canonical commitment with ancilla `A = Z1 Z2` (`2m` qubits,
initialized to `|0^{2m}⟩`), circuit `C_{m,n}` of Construction 5.1, commitment `C := Z1 Z2` and
opening `O := M`. Oracle domain `X = {0,1}^n`. -/
def cmScheme (m n : ℕ) : CanonicalQSC (Bits n) m n (Bits m × Bits m) (Bits m × Bits m) (Bits n) where
  zeroA := (zeros m, zeros m)
  split := Equiv.prodComm _ _
  circ := cmCircuit m n

/-! ### Construction 5.4: the extractor `E` -/

/-- `E`'s working registers `W1 = (B1, M1)` and `W2 = (B2, M2)` (initialized to zero). -/
abbrev EWork (n : ℕ) := (Bool × Bits n) × (Bool × Bits n)

/-- `E.ExtMsg`'s registers: the commitment `C = (Z1, Z2)` and `(W1, W2)`. -/
abbrev EReg (m n : ℕ) := (Bits m × Bits m) × EWork n

/-- `Aux := B1 B2 M2 Z1 Z2`. -/
abbrev EAux (m n : ℕ) := Bool × Bool × Bits n × Bits m × Bits m

/-- Lens to `(Z2, W2)` (`Inv_{Z2 D W2}`). -/
def lensZ2W2 (m n : ℕ) : Lens (EReg m n) (InvIface n m) :=
  mkLens (fun a => (a.1.2, a.2.2)) (fun a v => ((a.1.1, v.1), (a.2.1, v.2)))

/-- Lens to `(M2, Z2)` (`O_{M2 Z2 D}`: query register `M2`, answer register `Z2`). -/
def lensM2Z2 (m n : ℕ) : Lens (EReg m n) (Bits n × Bits m) :=
  mkLens (fun a => (a.2.2.2, a.1.2)) (fun a v => ((a.1.1, v.2), (a.2.1, (a.2.2.1, v.1))))

/-- Lens to `(Z1, W1)` (`Inv_{Z1 D W1}`). -/
def lensZ1W1 (m n : ℕ) : Lens (EReg m n) (InvIface n m) :=
  mkLens (fun a => (a.1.1, a.2.1)) (fun a v => ((v.1, a.1.2), (v.2, a.2.2)))

/-- Lens to `(M1, Z1)` (`O_{M1 Z1 D}`). -/
def lensM1Z1 (m n : ℕ) : Lens (EReg m n) (Bits n × Bits m) :=
  mkLens (fun a => (a.2.1.2, a.1.1)) (fun a v => ((v.2, a.1.2), ((a.2.1.1, v.1), a.2.2)))

/-- Lens to `(M1, M2)`. -/
def lensM1M2 (m n : ℕ) : Lens (EReg m n) (Bits n × Bits n) :=
  mkLens (fun a => (a.2.1.2, a.2.2.2)) (fun a v => (a.1, ((a.2.1.1, v.1), (a.2.2.1, v.2))))

/-- Lens to `M2`. -/
def lensM2 (m n : ℕ) : Lens (EReg m n) (Bits n) :=
  mkLens (fun a => a.2.2.2) (fun a v => (a.1, (a.2.1, (a.2.2.1, v))))

/-- `E.ExtMsg` final step: Hadamard on every qubit of `M2`, then `CNOT_{M1 M2}` (control `M1`). -/
def eFinal (m n : ℕ) : Matrix (EReg m n) (EReg m n) ℂ :=
  lensOp (lensM1M2 m n) (cnotBits n) * lensOp (lensM2 m n) (hadamard n)

/-- `E.ExtMsg` as a two-oracle circuit (oracle 1 = `O(D)`, oracle 2 = `Inv(D)`):
(c) `Inv_{Z2 D W2}`, `O_{M2 Z2 D}`; (d) `Inv_{Z1 D W1}`, `O_{M1 Z1 D}`; (e) `H^{⊗n}_{M2}`;
(f) `CNOT_{M1 M2}`. (The idle qubit `B` of step (b), never acted on, is omitted.) -/
def eExtMsgCirc (m n : ℕ) : OCirc2 (EReg m n) (Bits n × Bits m) (InvIface n m) where
  k := 4
  U := fun j => if j = 4 then eFinal m n else 1
  qreg := fun j =>
    if j = 0 then Sum.inr (lensZ2W2 m n)
    else if j = 1 then Sum.inl (lensM2Z2 m n)
    else if j = 2 then Sum.inr (lensZ1W1 m n)
    else Sum.inl (lensM1Z1 m n)

/-- `E.ExtMsg`'s output: `M := M1`, `Aux := B1 B2 M2 Z1 Z2`. -/
def eSplit (m n : ℕ) : EReg m n ≃ Bits n × EAux m n where
  toFun a := (a.2.1.2, (a.2.1.1, a.2.2.1, a.2.2.2, a.1.1, a.1.2))
  invFun p := ((p.2.2.2.2.1, p.2.2.2.2.2), ((p.2.1, p.1), (p.2.2.1, p.2.2.2.1)))
  left_inv _ := rfl
  right_inv _ := rfl

/-- `|ψ_AltCheck⟩ = |X|^{-1/2} Σ_{x∈X} |0, 0, 0^m, 0^m, x, x⟩_{B1 B2 Z1 Z2 O M2}` (Construction
5.4), as a vector on `(O, Aux)` with `Aux = (B1, B2, M2, Z1, Z2)`. -/
def psiAltCheck (m n : ℕ) : Bits n × EAux m n → ℂ := fun p =>
  if p.2.1 = false ∧ p.2.2.1 = false ∧ p.2.2.2.1 = p.1 ∧ p.2.2.2.2.1 = zeros m ∧
      p.2.2.2.2.2 = zeros m then
    ((Real.sqrt (Fintype.card (Bits n)))⁻¹ : ℝ)
  else 0

/-- The rank-one projector `|v⟩⟨v|`. -/
def ketbra {G : Type} (v : G → ℂ) : Matrix G G ℂ := Matrix.of fun g g' => v g * star (v g')

/-- **Construction 5.4**: the extractor `E` for `CM`, with query access to `O(D)` and `Inv(D)`:
`E.ExtMsg` as above (working registers `W1 W2` initialized to zero), `E.AltCheck` the projective
measurement onto `|ψ_AltCheck⟩` on `(O, Aux)`. -/
def cmExtractor (m n : ℕ) :
    QSCExtractor (Bits n) m n (Bits m × Bits m) (Bits n) (InvIface n m) (EWork n) (EAux m n) where
  zeroW := ((false, zeros n), (false, zeros n))
  split := eSplit m n
  extMsg := eExtMsgCirc m n
  altCheck := ketbra (psiAltCheck m n)

/-! ### No-collision variants (p. 24) and the operators of Claim 5.10 -/

/-- `Π_NoCol` on the oracle state, as an operator on `(registers, D)`. -/
def piNoColOn (α : Type) [Fintype α] [DecidableEq α] (n m : ℕ) :
    Matrix (α × DB (Bits n) m) (α × DB (Bits n) m) ℂ :=
  onSnd (PiNoCol (Bits n) m)

/-- `V_Check := Π_NoCol O_{M Z1 D} Π_NoCol H^{⊗n}_M O_{M Z2 D} Π_NoCol H^{⊗n}_M` (Claim 5.10),
the operation of `Check_NoCollision` (the projective check `{Π_NoCol, I − Π_NoCol}` before and
after each oracle call, kept on its no-collision branch), on `((M, Z1, Z2), D)`. -/
def vCheck (m n : ℕ) : Matrix (CMReg m n × DB (Bits n) m) (CMReg m n × DB (Bits n) m) ℂ :=
  piNoColOn _ n m * lensLift (lensMZ1 m n) (oracleO n m) * piNoColOn _ n m *
    onFst (onFst (hadamard n)) * lensLift (lensMZ2 m n) (oracleO n m) * piNoColOn _ n m *
    onFst (onFst (hadamard n))

/-- `V_ExtMsg` of Claim 5.10 without its final renaming `SWAP_{M1 M}`:
`CNOT_{M1 M2} H^{⊗n}_{M2} Π_NoCol O_{M1 Z1 D} Π_NoCol Inv_{Z1 D W1} O_{M2 Z2 D} Π_NoCol Inv_{Z2 D W2}`,
the operation of `E.ExtMsg_NoCollision` (the checks around `Inv` calls are redundant: `Inv` is
block-diagonal in the database basis), on `((Z1, Z2, W1, W2), D)`. -/
def vExtMsg (m n : ℕ) : Matrix (EReg m n × DB (Bits n) m) (EReg m n × DB (Bits n) m) ℂ :=
  onFst (eFinal m n) * piNoColOn _ n m * lensLift (lensM1Z1 m n) (oracleO n m) *
    piNoColOn _ n m * lensLift (lensZ1W1 m n) (oracleInv n m) *
    lensLift (lensM2Z2 m n) (oracleO n m) * piNoColOn _ n m *
    lensLift (lensZ2W2 m n) (oracleInv n m)

/-- `Check_NoCollision^{O(D)}` on its accepting branch (`b_NoCollision = 1` and `b = 1`): from
`((C, O), D)` to `(M, D)`. -/
def cmCheckNoColOp (m n : ℕ) :
    Matrix (Bits n × DB (Bits n) m) (((Bits m × Bits m) × Bits n) × DB (Bits n) m) ℂ :=
  Matrix.of fun p q => vCheck m n ((p.1, (zeros m, zeros m)), p.2) ((q.1.2, q.1.1), q.2)

/-- `E.ExtMsg_NoCollision^{O(D), Inv(D)}` on its branch `b_NoCollision = 1`: from `(C, D)` (working
registers zero) to `((M, Aux), D)`. -/
def cmExtNoColOp (m n : ℕ) :
    Matrix ((Bits n × EAux m n) × DB (Bits n) m) ((Bits m × Bits m) × DB (Bits n) m) ℂ :=
  Matrix.of fun p q =>
    vExtMsg m n ((eSplit m n).symm p.1, p.2) ((q.1, ((false, zeros n), (false, zeros n))), q.2)

/-! ### The games of Lemma 5.6 and the offline game `OffExtWorld` -/

variable {E : Type} [Fintype E] [DecidableEq E]

/-- An adversary against `CM` with query access to `O(D)` and `Inv(D)` (Definition 4.7). -/
abbrev CMAdversary (m n : ℕ) (E : Type) [Fintype E] [DecidableEq E] :=
  QSCAdversary Bool (Iface47 (Bits n) m (InvIface n m)) (Bits m × Bits m) (Bits n) E

/-- The distinguisher's registers `(M, (N, I, E), D)`. -/
abbrev CMDistReg (m n : ℕ) (E : Type) :=
  (Bits n × (Bool × Iface47 (Bits n) m (InvIface n m) × E)) × DB (Bits n) m

/-- `Pr[OffExtWorld(A, D)]`-type game with a given extraction operator `ext` and alternative
check `P`: (1) `D ← |⊥⟩`; (2), (3) the adversary's two stages; (4) `(M, Aux) ← ext(C)`;
(5) `b ← AltCheck(O, Aux)`; (6) on `b = 1`, `D(M, E, D)` (`O`, `Aux` discarded). -/
def offExtWorldWith {m n : ℕ} {Aux : Type} [Fintype Aux] [DecidableEq Aux]
    (Adv : CMAdversary m n E)
    (ext : Matrix ((Bits n × Aux) × DB (Bits n) m) ((Bits m × Bits m) × DB (Bits n) m) ℂ)
    (P : Matrix (Bits n × Aux) (Bits n × Aux) ℂ)
    (Λ : Matrix (CMDistReg m n E) (CMDistReg m n E) ℂ) : ℝ :=
  let ψ := runSteps (Adv.steps (pairOracles (oracleO n m) (oracleInv n m))) (ket (Adv.start, botDB))
  ∑ o : Bits n, ∑ a : Aux, expect Λ fun p =>
    ∑ o' : Bits n, ∑ a' : Aux, P (o, a) (o', a') *
      ∑ c : Bits m × Bits m, ∑ s : DB (Bits n) m,
        ext ((p.1.1, a'), p.2) (c, s) * ψ ((p.1.2.1, p.1.2.2.1, (c, o', p.1.2.2.2)), s)

/-- `Pr[SimWorld*(A, D)]` (Lemma 5.6): `SimWorld` with `Check` replaced by `Check_NoCollision`;
output `0` unless `b_NoCollision ∧ b = 1`, else `D(M, E, D)`. -/
def simWorldStar {m n : ℕ} (Adv : CMAdversary m n E) (Λ : Matrix (CMDistReg m n E) (CMDistReg m n E) ℂ) : ℝ :=
  simWorldWith Adv (oracleO n m) (oracleInv n m) botDB (cmCheckNoColOp m n) Λ

/-- `Pr[OffExtWorld*(A, D)]` (Lemma 5.6): extraction after the opening, with
`E.ExtMsg_NoCollision`; output `0` unless `b_NoCollision ∧ b = 1`, else `D(M, E, D)`. -/
def offExtWorldStar {m n : ℕ} (Adv : CMAdversary m n E) (Λ : Matrix (CMDistReg m n E) (CMDistReg m n E) ℂ) : ℝ :=
  offExtWorldWith Adv (cmExtNoColOp m n) (cmExtractor m n).altCheck Λ

/-- `TotalMass(A, O)` (`sel = false`) and `TotalMass(A, Inv)` (`sel = true`) of a `CM` adversary. -/
def cmTotalMass {m n : ℕ} (Adv : CMAdversary m n E) (sel : Bool) : ℝ :=
  Adv.totalMass (oracleO n m) (oracleInv n m) botDB sel

/-- `ξ⁽³⁾_Ext(t, w₁, w₂, m) := 2^{−m+14} (t + 2)² (w₁ + w₂ + 3)` (Theorem 5.5). -/
def xi3CM (t : ℕ) (w1 w2 : ℝ) (m : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(m : ℝ) + 14) * ((t : ℝ) + 2) ^ 2 * (w1 + w2 + 3)

end

end QROMSuccinctQMA
