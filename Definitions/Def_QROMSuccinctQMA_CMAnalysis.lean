import Mathlib
import Definitions.Def_QROMSuccinctQMA_CM

set_option autoImplicit false
set_option synthInstance.maxSize 4096

open scoped Kronecker Matrix

/-!
# Register layouts and operators of Claims 5.8-5.10 (proof of Lemma 5.6)

Chiesa and Hu, arXiv:2609.37429v2, Section 5.4 (pp. 26-34). The registers are
`M, M1, M2, M'` (`n` qubits), `T, Z1, Z2` (`m` qubits), `B, B1, B2` (one qubit), `W = B M'`,
`W1 = B1 M1`, `W2 = B2 M2`, an arbitrary environment `E`, and the database `D` over
`X = {0,1}^n`. Partial inner products `⟨0|_R` are evaluations of the vector at `R = 0`.
-/

namespace QROMSuccinctQMA

noncomputable section

variable {E : Type} [Fintype E] [DecidableEq E]

/-! ### Claim 5.8 -/

/-- The three `n`-qubit registers `(M, M1, M2)`. -/
abbrev Reg58 (n : ℕ) := Bits n × Bits n × Bits n

/-- Lens to `(M, M1)`. -/
def lens58MM1 (n : ℕ) : Lens (Reg58 n) (Bits n × Bits n) :=
  mkLens (fun a => (a.1, a.2.1)) (fun a v => (v.1, v.2, a.2.2))

/-- Lens to `(M, M2)`. -/
def lens58MM2 (n : ℕ) : Lens (Reg58 n) (Bits n × Bits n) :=
  mkLens (fun a => (a.1, a.2.2)) (fun a v => (v.1, a.2.1, v.2))

/-- Lens to `(M1, M2)`. -/
def lens58M1M2 (n : ℕ) : Lens (Reg58 n) (Bits n × Bits n) :=
  mkLens (fun a => (a.2.1, a.2.2)) (fun a v => (a.1, v.1, v.2))

/-- Lens to `M`. -/
def lens58M (n : ℕ) : Lens (Reg58 n) (Bits n) := mkLens (fun a => a.1) (fun a v => (v, a.2.1, a.2.2))

/-- Lens to `M2`. -/
def lens58M2 (n : ℕ) : Lens (Reg58 n) (Bits n) := mkLens (fun a => a.2.2) (fun a v => (a.1, a.2.1, v))

/-- `|ϕ_EPR⟩ = |X|^{-1/2} Σ_{z ∈ X} |z, z⟩`, `X = {0,1}^n`. -/
def eprVec (n : ℕ) : Bits n × Bits n → ℂ := fun p =>
  if p.1 = p.2 then ((Real.sqrt (Fintype.card (Bits n)))⁻¹ : ℝ) else 0

/-- The left side of Claim 5.8 as a linear map from `M` to `(M, M1, M2)`:
`|ψ⟩_M ↦ H^{⊗n}_M CNOT_{M M2} H^{⊗n}_M CNOT_{M M1} |ψ⟩_M |0, 0⟩_{M1 M2}`. -/
def claim58Left (n : ℕ) : Matrix (Reg58 n) (Bits n) ℂ :=
  lensOp (lens58M n) (hadamard n) * lensOp (lens58MM2 n) (cnotBits n) *
    lensOp (lens58M n) (hadamard n) * lensOp (lens58MM1 n) (cnotBits n) *
    basisMap (fun x : Bits n => (x, zeros n, zeros n))

/-- The right side of Claim 5.8 as a linear map from `M` to `(M, M1, M2)`:
`|ψ⟩_M ↦ H^{⊗n}_{M2} CNOT_{M1 M2} SWAP_{M1 M} |ψ⟩_M |ϕ_EPR⟩_{M1 M2}`. -/
def claim58Right (n : ℕ) : Matrix (Reg58 n) (Bits n) ℂ :=
  lensOp (lens58M2 n) (hadamard n) * lensOp (lens58M1M2 n) (cnotBits n) *
    lensOp (lens58MM1 n) swapOp *
    Matrix.of (fun (p : Reg58 n) (x : Bits n) => if p.1 = x then eprVec n (p.2.1, p.2.2) else 0)

/-! ### Claim 5.9: registers `(M, T, E, W)` with `W = (B, M')`, and `D` -/

/-- The registers `(M, T, E, W)`, `W = (B, M')`. -/
abbrev Reg59 (n m : ℕ) (E : Type) := Bits n × Bits m × E × (Bool × Bits n)

/-- Lens to `(T, W)`. -/
def lens59TW (n m : ℕ) (E : Type) : Lens (Reg59 n m E) (InvIface n m) :=
  mkLens (fun a => (a.2.1, a.2.2.2)) (fun a v => (a.1, v.1, a.2.2.1, v.2))

/-- Lens to `(M', T)` (query register `M'`, answer register `T`). -/
def lens59M'T (n m : ℕ) (E : Type) : Lens (Reg59 n m E) (Bits n × Bits m) :=
  mkLens (fun a => (a.2.2.2.2, a.2.1)) (fun a v => (a.1, v.2, a.2.2.1, (a.2.2.2.1, v.1)))

/-- Lens to `(M, T)`. -/
def lens59MT (n m : ℕ) (E : Type) : Lens (Reg59 n m E) (Bits n × Bits m) :=
  mkLens (fun a => (a.1, a.2.1)) (fun a v => (v.1, v.2, a.2.2))

/-- Lens to `(M, M')`. -/
def lens59MM' (n m : ℕ) (E : Type) : Lens (Reg59 n m E) (Bits n × Bits n) :=
  mkLens (fun a => (a.1, a.2.2.2.2)) (fun a v => (v.1, a.2.1, a.2.2.1, (a.2.2.2.1, v.2)))

/-- `CNOT_{M M'} O_{M' T D} Inv_{T D W}` on `((M, T, E, W), D)`. -/
def claim59Ext (n m : ℕ) (E : Type) [Fintype E] [DecidableEq E] :
    Matrix (Reg59 n m E × DB (Bits n) m) (Reg59 n m E × DB (Bits n) m) ℂ :=
  onFst (lensOp (lens59MM' n m E) (cnotBits n)) * lensLift (lens59M'T n m E) (oracleO n m) *
    lensLift (lens59TW n m E) (oracleInv n m)

/-- `Inv_{T D W} O_{M' T D} CNOT_{M M'}` on `((M, T, E, W), D)`. -/
def claim59ExtRev (n m : ℕ) (E : Type) [Fintype E] [DecidableEq E] :
    Matrix (Reg59 n m E × DB (Bits n) m) (Reg59 n m E × DB (Bits n) m) ℂ :=
  lensLift (lens59TW n m E) (oracleInv n m) * lensLift (lens59M'T n m E) (oracleO n m) *
    onFst (lensOp (lens59MM' n m E) (cnotBits n))

/-- `O_{M T D}` on `((M, T, E, W), D)`. -/
def claim59O (n m : ℕ) (E : Type) [Fintype E] [DecidableEq E] :
    Matrix (Reg59 n m E × DB (Bits n) m) (Reg59 n m E × DB (Bits n) m) ℂ :=
  lensLift (lens59MT n m E) (oracleO n m)

/-- `|ϕ⟩_{M T E D} |0⟩_W`. -/
def embedW0 {n m : ℕ} (φ : (Bits n × Bits m × E) × DB (Bits n) m → ℂ) :
    Reg59 n m E × DB (Bits n) m → ℂ := fun p =>
  if p.1.2.2.2 = (false, zeros n) then φ ((p.1.1, p.1.2.1, p.1.2.2.1), p.2) else 0

/-- `|ψ⟩_{M E D} |0⟩_{W T}`. -/
def embedWT0 {n m : ℕ} (ψ : (Bits n × E) × DB (Bits n) m → ℂ) :
    Reg59 n m E × DB (Bits n) m → ℂ := fun p =>
  if p.1.2.1 = zeros m ∧ p.1.2.2.2 = (false, zeros n) then ψ ((p.1.1, p.1.2.2.1), p.2) else 0

/-- `⟨0|_{W T}` applied to a vector on `((M, T, E, W), D)`: a vector on `((M, E), D)`. -/
def braWT0 {n m : ℕ} (v : Reg59 n m E × DB (Bits n) m → ℂ) : (Bits n × E) × DB (Bits n) m → ℂ :=
  fun p => v ((p.1.1, zeros m, p.1.2, (false, zeros n)), p.2)

/-- `Π_NoCol` and `Π_NoHatZero` on `((registers), D)`. -/
def piNHZOn (α : Type) [Fintype α] [DecidableEq α] (n m : ℕ) :
    Matrix (α × DB (Bits n) m) (α × DB (Bits n) m) ℂ :=
  onSnd (PiNoHatZero (Bits n) m)

/-! ### Claim 5.10: registers `C = (Z1, Z2)`, `O = M`, `E`, `W1 = (B1, M1)`, `W2 = (B2, M2)`, `D` -/

/-- The registers `(M, (Z1, Z2), E, (W1, W2))` (`M = O` the opening, `C = Z1 Z2`). -/
abbrev Reg510 (n m : ℕ) (E : Type) := Bits n × (Bits m × Bits m) × E × EWork n

/-- The code registers `(M, (Z1, Z2), E)` (`CODE` with `D` kept separately). -/
abbrev Code510 (n m : ℕ) (E : Type) := Bits n × (Bits m × Bits m) × E

/-- Lens from `CODE` to `(M, Z1, Z2)` (the registers of `V_Check`). -/
def lens510Check (n m : ℕ) (E : Type) : Lens (Code510 n m E) (CMReg m n) :=
  mkLens (fun a => (a.1, a.2.1)) (fun a v => (v.1, v.2, a.2.2))

/-- Lens from the full registers to `((Z1, Z2), (W1, W2))` (the registers of `V_ExtMsg`). -/
def lens510Ext (n m : ℕ) (E : Type) : Lens (Reg510 n m E) (EReg m n) :=
  mkLens (fun a => (a.2.1, a.2.2.2)) (fun a v => (a.1, v.1, a.2.2.1, v.2))

/-- Lens from the full registers to `(M1, M)` (for `SWAP_{M1 M}`). -/
def lens510M1M (n m : ℕ) (E : Type) : Lens (Reg510 n m E) (Bits n × Bits n) :=
  mkLens (fun a => (a.2.2.2.1.2, a.1)) (fun a v => (v.2, a.2.1, a.2.2.1, ((a.2.2.2.1.1, v.1), a.2.2.2.2)))

/-- Lens from the full registers to `(M, Z1, Z2)`. -/
def lens510CheckFull (n m : ℕ) (E : Type) : Lens (Reg510 n m E) (CMReg m n) :=
  mkLens (fun a => (a.1, a.2.1)) (fun a v => (v.1, v.2, a.2.2.1, a.2.2.2))

/-- `V_Check` (Claim 5.10) on `(CODE, D)`. -/
def vCheckCode (n m : ℕ) (E : Type) [Fintype E] [DecidableEq E] :
    Matrix (Code510 n m E × DB (Bits n) m) (Code510 n m E × DB (Bits n) m) ℂ :=
  lensLift (lens510Check n m E) (vCheck m n)

/-- `V_Check` on all registers `(M, Z1, Z2, E, W1, W2)` and `D`. -/
def vCheckFull (n m : ℕ) (E : Type) [Fintype E] [DecidableEq E] :
    Matrix (Reg510 n m E × DB (Bits n) m) (Reg510 n m E × DB (Bits n) m) ℂ :=
  lensLift (lens510CheckFull n m E) (vCheck m n)

/-- `V_ExtMsg := SWAP_{M1 M} CNOT_{M1 M2} H^{⊗n}_{M2} Π_NoCol O_{M1 Z1 D} Π_NoCol Inv_{Z1 D W1}
O_{M2 Z2 D} Π_NoCol Inv_{Z2 D W2}` (Claim 5.10) on all registers and `D`. -/
def vExtMsgFull (n m : ℕ) (E : Type) [Fintype E] [DecidableEq E] :
    Matrix (Reg510 n m E × DB (Bits n) m) (Reg510 n m E × DB (Bits n) m) ℂ :=
  onFst (lensOp (lens510M1M n m E) swapOp) * lensLift (lens510Ext n m E) (vExtMsg m n)

/-- `H^{⊗n}_M` on `(CODE, D)`. -/
def hMCode (n m : ℕ) (E : Type) [Fintype E] [DecidableEq E] :
    Matrix (Code510 n m E × DB (Bits n) m) (Code510 n m E × DB (Bits n) m) ℂ :=
  onFst (lensOp (mkLens (fun a : Code510 n m E => a.1) (fun a v => (v, a.2))) (hadamard n))

/-- `O_{M Z1 D}` and `O_{M Z2 D}` on `(CODE, D)`. -/
def oMZ1Code (n m : ℕ) (E : Type) [Fintype E] [DecidableEq E] :
    Matrix (Code510 n m E × DB (Bits n) m) (Code510 n m E × DB (Bits n) m) ℂ :=
  lensLift (mkLens (fun a : Code510 n m E => (a.1, a.2.1.1))
    (fun a v => (v.1, (v.2, a.2.1.2), a.2.2))) (oracleO n m)

def oMZ2Code (n m : ℕ) (E : Type) [Fintype E] [DecidableEq E] :
    Matrix (Code510 n m E × DB (Bits n) m) (Code510 n m E × DB (Bits n) m) ℂ :=
  lensLift (mkLens (fun a : Code510 n m E => (a.1, a.2.1.2))
    (fun a v => (v.1, (a.2.1.1, v.2), a.2.2))) (oracleO n m)

/-- `⟨ψ_Check| = ⟨0^{2m}|_{Z1 Z2}` on `(CODE, D)`: a vector on `((M, E), D)`. -/
def braCheck {n m : ℕ} (v : Code510 n m E × DB (Bits n) m → ℂ) : (Bits n × E) × DB (Bits n) m → ℂ :=
  fun p => v ((p.1.1, (zeros m, zeros m), p.1.2), p.2)

/-- `|ψ_AltCheck⟩ := |X|^{-1/2} Σ_x |0, 0, 0^m, 0^m, x, x⟩_{B1 B2 Z1 Z2 M1 M2}` (Claim 5.10), as
an amplitude function of `(Z1, Z2)` and `(W1, W2) = ((B1, M1), (B2, M2))`. -/
def psiAltCheck510 (n m : ℕ) (z : Bits m × Bits m) (w : EWork n) : ℂ :=
  if z = (zeros m, zeros m) ∧ w.1.1 = false ∧ w.2.1 = false ∧ w.1.2 = w.2.2 then
    ((Real.sqrt (Fintype.card (Bits n)))⁻¹ : ℝ)
  else 0

/-- `⟨ψ_AltCheck|_{B1 B2 Z1 Z2 M1 M2}` applied to a vector on all registers: a vector on
`((M, E), D)`. -/
def braAltCheck {n m : ℕ} (v : Reg510 n m E × DB (Bits n) m → ℂ) : (Bits n × E) × DB (Bits n) m → ℂ :=
  fun p => ∑ z : Bits m × Bits m, ∑ w : EWork n,
    star (psiAltCheck510 n m z w) * v ((p.1.1, z, p.1.2, w), p.2)

/-- `|ϕ⟩_{CODE} |0⟩_{W1 W2}`. -/
def embedW12 {n m : ℕ} (φ : Code510 n m E × DB (Bits n) m → ℂ) : Reg510 n m E × DB (Bits n) m → ℂ :=
  fun p => if p.1.2.2.2 = ((false, zeros n), (false, zeros n)) then
    φ ((p.1.1, p.1.2.1, p.1.2.2.1), p.2) else 0

/-- `|ψ⟩_{M E D} |ψ_Check⟩_{Z1 Z2} |0⟩_{W1 W2}` on all registers. -/
def embedCheckW {n m : ℕ} (ψ : (Bits n × E) × DB (Bits n) m → ℂ) : Reg510 n m E × DB (Bits n) m → ℂ :=
  fun p => if p.1.2.1 = (zeros m, zeros m) ∧ p.1.2.2.2 = ((false, zeros n), (false, zeros n)) then
    ψ ((p.1.1, p.1.2.2.1), p.2) else 0

/-- `|ψ⟩_{M E D} |ψ_AltCheck⟩_{B1 B2 Z1 Z2 M1 M2}` on all registers. -/
def embedAltCheck {n m : ℕ} (ψ : (Bits n × E) × DB (Bits n) m → ℂ) : Reg510 n m E × DB (Bits n) m → ℂ :=
  fun p => psiAltCheck510 n m p.1.2.1 p.1.2.2.2 * ψ ((p.1.1, p.1.2.2.1), p.2)

/-- `|ψ⟩_{M E D} |ψ_Check⟩_{Z1 Z2}` on `(CODE, D)`. -/
def embedCheck {n m : ℕ} (ψ : (Bits n × E) × DB (Bits n) m → ℂ) : Code510 n m E × DB (Bits n) m → ℂ :=
  fun p => if p.1.2.1 = (zeros m, zeros m) then ψ ((p.1.1, p.1.2.2), p.2) else 0

end

end QROMSuccinctQMA
