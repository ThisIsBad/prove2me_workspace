import Mathlib
import Definitions.Def_AdvFTQC_AlphabetReduction_FieldExt

open scoped BigOperators Matrix

namespace AdvFTQC.AlphabetReduction

/-!
# Concatenated codes `(C, Enc) ⋄ (C', Enc')` (Definition 7.13)

N. P. Breuckmann, L. Golowich, U. Vazirani, *Fault-Tolerant Quantum Computation with Adversarial
Errors*, arXiv:2608.16857v2, Definition 7.13 (p. 98).

**Formalization Note.**
* The inner code `(C, Enc)` is an encoded CSS code over `F = F_q` on the qudits `V` with logical
  register `K` (`|K| = κ`) and empty gauge register; the outer code `(C', Enc')` is over
  `F' = F_{q'}` on `V'` with logical register `K'`. Encoding maps are stored by linear lifts
  (mission I): `Enc(x) = enc(x) + (C_Z ∩ C_X^⊥)`.
* Physical qudits of the concatenated code: `V' × V` (the paper's `(F_q^n)^{n'}`, outer index
  first); logical qudits: `K' × K` (the paper's `(F_q^κ)^{k'}`).
* `Ẽnc(x) = ⋃ Enc^{⊔n'}((ϕ^{-1})^{⊔n'}(Enc'(ϕ^{⊔k'}(x))))` is the coset `Ψ(x) + W` with
  `Ψ = Enc^{⊔n'} ∘ (ϕ^{-1})^{⊔n'} ∘ enc' ∘ ϕ^{⊔k'}` (on lifts; `F_q`-linear, as `ϕ` is `F_q`-linear and
  `enc'` is `F_{q'}`-linear) and `W = Ẽnc(0) = Enc^{⊔n'}((ϕ^{-1})^{⊔n'}(C'_Z ∩ C'^⊥_X)) + (C_Z ∩ C_X^⊥)^{n'}`.
  Then `C̃_X = Ẽnc(0)^⊥ = W^⊥` and `C̃_Z = ⋃ Ẽnc((F_q^κ)^{k'}) = range Ψ + W`, as on p. 98.
-/

section Curry

variable {R : Type} [Semiring R] {X Y : Type}

/-- `(X × Y → R) → (X → Y → R)` as a linear map. -/
def curryLin : ((X × Y) → R) →ₗ[R] (X → Y → R) :=
  LinearMap.pi fun x => LinearMap.pi fun y => LinearMap.proj (x, y)

/-- `(X → Y → R) → (X × Y → R)` as a linear map. -/
def uncurryLin : (X → Y → R) →ₗ[R] ((X × Y) → R) :=
  LinearMap.pi fun p => LinearMap.proj p.2 ∘ₗ LinearMap.proj p.1

end Curry

variable {F F' : Type} [Field F] [Fintype F] [DecidableEq F] [Field F'] [Fintype F']
  [DecidableEq F'] [Algebra F F']
variable {V K V' K' : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K] [Fintype V']
  [DecidableEq V'] [Fintype K'] [DecidableEq K']

/-- `ϕ^{⊔k'}` on logical inputs: `x ∈ (F_q^K)^{K'} ↦ (k' ↦ φ(x(k', ·))) ∈ F_{q'}^{K'}` (with empty
gauge registers). -/
def concatInLin (φ : (K → F) ≃ₗ[F] F') : (((K' × K) ⊕ Empty) → F) →ₗ[F] ((K' ⊕ Empty) → F') :=
  LinearMap.funLeft F F' (Sum.elim id Empty.elim) ∘ₗ LinearMap.compLeft φ.toLinearMap K' ∘ₗ
    curryLin ∘ₗ LinearMap.funLeft F F Sum.inl

/-- `Enc^{⊔n'} ∘ (ϕ^{-1})^{⊔n'}` on lifts: `w ∈ F_{q'}^{V'} ↦ ((v', v) ↦ enc(φ^{-1}(w(v')))(v))`. -/
def concatInner (C : EncodedCode F V K Empty) (φ : (K → F) ≃ₗ[F] F') :
    (V' → F') →ₗ[F] ((V' × V) → F) :=
  uncurryLin ∘ₗ LinearMap.compLeft (C.enc ∘ₗ LinearMap.funLeft F F (Sum.elim id Empty.elim)) V' ∘ₗ
    LinearMap.compLeft φ.symm.toLinearMap V'

/-- `Ψ = Enc^{⊔n'} ∘ (ϕ^{-1})^{⊔n'} ∘ enc' ∘ ϕ^{⊔k'}`, a linear lift of `Ẽnc`. -/
def concatEnc (C : EncodedCode F V K Empty) (C' : EncodedCode F' V' K' Empty)
    (φ : (K → F) ≃ₗ[F] F') : (((K' × K) ⊕ Empty) → F) →ₗ[F] ((V' × V) → F) :=
  concatInner C φ ∘ₗ C'.enc.restrictScalars F ∘ₗ concatInLin φ

/-- `W = Ẽnc(0) = Enc^{⊔n'}((ϕ^{-1})^{⊔n'}(C'_Z ∩ C'^⊥_X)) + (C_Z ∩ C_X^⊥)^{n'}`. -/
def concatStab (C : EncodedCode F V K Empty) (C' : EncodedCode F' V' K' Empty)
    (φ : (K → F) ≃ₗ[F] F') : Submodule F ((V' × V) → F) :=
  (C'.stab.restrictScalars F).map (concatInner C φ) ⊔
    (Submodule.pi Set.univ fun _ : V' => C.stab).map uncurryLin

/-- **The concatenated code and encoding map `(C̃, Ẽnc) = (C, Enc) ⋄ (C', Enc')`**
(Definition 7.13, p. 98): `C̃_X = Ẽnc(0)^⊥`, `C̃_Z = ⋃ Ẽnc((F_q^κ)^{k'})`, encoding map `Ẽnc` with lift
`Ψ`, on the qudits `V' × V` with logical qudits `K' × K`. -/
def concatCode (C : EncodedCode F V K Empty) (C' : EncodedCode F' V' K' Empty)
    (φ : (K → F) ≃ₗ[F] F') : EncodedCode F (V' × V) (K' × K) Empty where
  CX := dual (concatStab C C' φ)
  CZ := LinearMap.range (concatEnc C C' φ) ⊔ concatStab C C' φ
  enc := concatEnc C C' φ

end AdvFTQC.AlphabetReduction
