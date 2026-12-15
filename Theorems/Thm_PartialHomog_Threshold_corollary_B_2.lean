import Mathlib
import Definitions.Def_PartialHomog_Threshold_Components
import Definitions.Def_PartialHomog_Threshold_Circuit

open MvPolynomial

namespace PartialHomog.Threshold

/-- Corollary B.2 (Degree two structure), p. 17. For a division-free circuit `Φ` over a
commutative ring `R`, whose product gates are listed in gate order (a topological order):
(1) degree-one parts propagate linearly through sum gates, and through a product gate with
inputs `u_1, …, u_s` by `v̂^{[1]} = ∑_j (∏_{l ≠ j} û_l^{[0]}) û_j^{[1]}`; in particular it lies in the
span of the inputs' degree-one parts; (2) every gate computes `∑_q λ_{v,q} q̂ + a_v` with `a_v` of
degree at most one, `λ_{v,q} = 0` unless `q` is a product gate equal to `v` or a predecessor of
`v`, hence `v̂^{[k]} = ∑_q λ_{v,q} q̂^{[k]}` for all `k ≥ 2`; and the part of degree at least two
of every input of a product gate `q` lies in the span of the parts `q̂'^{[≥2]}` of the product
gates `q' < q`. -/
theorem corollary_B_2 {R : Type*} [CommRing R] {N K : ℕ} (Φ : Circuit R N K) :
    (∀ v : Fin Φ.size, ∀ terms : List (R × Fin v.val), Φ.gate v = Gate.sum terms →
      homogeneousComponent 1 (Φ.value v) =
        (terms.map fun e =>
          e.1 • homogeneousComponent 1 (Φ.value ⟨e.2.val, lt_trans e.2.isLt v.isLt⟩)).sum) ∧
    (∀ v : Fin Φ.size, Φ.IsProdGate v →
      homogeneousComponent 1 (Φ.value v) =
        ∑ j : Fin (Φ.prodInputs v).length,
          C (∏ l ∈ Finset.univ.erase j, constantCoeff (Φ.value (Φ.prodInputs v)[l])) *
            homogeneousComponent 1 (Φ.value (Φ.prodInputs v)[j])) ∧
    (∀ v : Fin Φ.size, Φ.IsProdGate v →
      homogeneousComponent 1 (Φ.value v) ∈
        Submodule.span R
          ((fun u => homogeneousComponent 1 (Φ.value u)) '' {u | u ∈ Φ.prodInputs v})) ∧
    (∀ v : Fin Φ.size, ∃ lam : Fin Φ.size → R,
      (∀ q, lam q ≠ 0 → Φ.IsProdGate q ∧ (q = v ∨ Φ.IsPredecessor q v)) ∧
      (Φ.value v - ∑ q ∈ Φ.prodGates, lam q • Φ.value q).totalDegree ≤ 1 ∧
      ∀ k : ℕ, 2 ≤ k →
        homogeneousComponent k (Φ.value v) =
          ∑ q ∈ Φ.prodGates, lam q • homogeneousComponent k (Φ.value q)) ∧
    (∀ q : Fin Φ.size, Φ.IsProdGate q → ∀ u ∈ Φ.prodInputs q,
      partGe 2 (Φ.value u) ∈
        Submodule.span R
          ((fun q' => partGe 2 (Φ.value q')) '' {q' | Φ.IsProdGate q' ∧ q' < q})) := by sorry

end PartialHomog.Threshold

