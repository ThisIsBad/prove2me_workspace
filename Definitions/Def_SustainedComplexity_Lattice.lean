import Mathlib
import Definitions.Def_SustainedComplexity_Qubits

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

noncomputable section

namespace SustainedComplexity

open Classical MeasureTheory

/-!
# The lattice, Pauli-string Hamiltonians with (P1)-(P3), temperature scales, Gibbs states and the
product-state ensembles

arXiv:2609.26885v2, SM Sec. I A (SM p. 2, PDF 11); Sec. I D, Eq. (16), (P1)-(P3) (SM p. 4,
PDF 13); Sec. I E, Eqs. (17)-(18) (SM p. 4, PDF 13); Sec. I F (SM p. 5, PDF 14); Eqs. (74)-(75)
(SM p. 14, PDF 23); footnote 1 (SM p. 21, PDF 30); Corollary S6 (SM p. 31, PDF 40).

**Lattice.** The `D`-dimensional hypercubic lattice of side `L` has vertices `Fin D → Fin L`
(`n = L^D`). The graph distance is the ℓ¹ distance, coordinatewise `|a − b|` (open boundary) or
`min(|a − b|, L − |a − b|)` (periodic boundary conditions, `periodic = true`).

**Haar random qubits.** A Haar random single-qubit pure state `U|0⟩` is a uniformly distributed
unit vector of `ℂ² ≅ ℝ⁴`: the normalized surface measure on the unit sphere `S³ ⊂ ℝ⁴`, with
`(w₀, w₁, w₂, w₃) ↦ (w₀ + i w₁, w₂ + i w₃)`. Its law on the Bloch sphere is uniform.
-/

/-- Vertices of the `D`-dimensional hypercubic lattice of side `L`. -/
abbrev Site (D L : ℕ) := Fin D → Fin L

/-- Distance between two coordinates in `Fin L`, open or periodic. -/
def coordDist (L : ℕ) (periodic : Bool) (a b : Fin L) : ℕ :=
  if periodic then min (Int.natAbs ((a : ℤ) - b)) (L - Int.natAbs ((a : ℤ) - b))
  else Int.natAbs ((a : ℤ) - b)

/-- The graph distance `d(i, j)` of the lattice (minimum number of edges of a path). -/
def latDist {D L : ℕ} (periodic : Bool) (x y : Site D L) : ℕ :=
  ∑ i, coordDist L periodic (x i) (y i)

/-- The ball `B_r(v) = {i ∈ Λ | d(i, v) ≤ r}`. -/
def ball {D L : ℕ} (periodic : Bool) (r : ℕ) (v : Site D L) : Finset (Site D L) :=
  Finset.univ.filter (fun w => latDist periodic v w ≤ r)

/-- `diam(A) = max_{i,j ∈ A} d(i, j)` (`0` for the empty set). -/
def diam {D L : ℕ} (periodic : Bool) (A : Finset (Site D L)) : ℕ :=
  (A ×ˢ A).sup (fun p => latDist periodic p.1 p.2)

/-- `𝒱`, the number of vertices in a ball of radius `r` of the `D`-dimensional hypercubic lattice:
the points `z ∈ ℤ^D` with `∑ |z_i| ≤ r` (`z_i − r` is encoded by `z_i ∈ {0, …, 2r}`). In a finite
lattice every ball has at most `𝒱` vertices, and `2Dr + 1 ≤ 𝒱 ≤ (2r + 1)^D`. -/
def ballCount (D r : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin D → Fin (2 * r + 1))).filter
    (fun z => ∑ i, Int.natAbs ((z i : ℤ) - r) ≤ r)).card

/-- Pauli strings on the sites `S`: label `0 ↦ I`, `1 ↦ X`, `2 ↦ Y`, `3 ↦ Z` at each site. -/
abbrev PauliString (S : Type*) := S → Fin 4

/-- The single-qubit Pauli matrices `I, X, Y, Z`. -/
def pauli1 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | 3 => !![1, 0; 0, -1]

/-- The operator `P = ⊗_v P_v` of a Pauli string. -/
def pauliMat {S : Type*} [Fintype S] (P : PauliString S) : Op S :=
  fun x y => ∏ v, pauli1 (P v) (x v) (y v)

/-- The support `supp(P) = {v | P_v ≠ I}`. -/
def psupp {S : Type*} [Fintype S] (P : PauliString S) : Finset S :=
  Finset.univ.filter (fun v => P v ≠ 0)

/-- The Hamiltonian `H = ∑_P c_P P` (Eq. (16)) of a real coefficient function on Pauli strings. -/
def pauliHam {S : Type*} [Fintype S] [DecidableEq S] (c : PauliString S → ℝ) : Op S :=
  ∑ P, (c P : ℂ) • pauliMat P

/-- The Hamiltonian `∑_{P ∈ 𝒫} c_P P` of a coefficient tuple `(c_P)_{P ∈ 𝒫}`. -/
def hamOf {S : Type*} [Fintype S] [DecidableEq S] (Ps : Finset (PauliString S))
    (c : Ps → ℝ) : Op S :=
  ∑ P : Ps, (c P : ℂ) • pauliMat P.1

/-- A coefficient tuple on `𝒫`, extended by zero to all Pauli strings. -/
def extendCoeff {S : Type*} (Ps : Finset (PauliString S)) (c : Ps → ℝ) : PauliString S → ℝ :=
  fun P => if h : P ∈ Ps then c ⟨P, h⟩ else 0

/-- The coefficient cube `[−1, 1]^{|𝒫|}` (Lebesgue measure `volume` on `𝒫 → ℝ`). -/
def coeffCube {S : Type*} (Ps : Finset (PauliString S)) : Set (Ps → ℝ) :=
  Set.pi Set.univ (fun _ => Set.Icc (-1) 1)

/-- `𝒫_r`: the non-identity Pauli strings whose support has diameter at most `r` (footnote 1). -/
def pauliRange (D L : ℕ) (periodic : Bool) (r : ℕ) : Finset (PauliString (Site D L)) :=
  Finset.univ.filter (fun P => (psupp P).Nonempty ∧ diam periodic (psupp P) ≤ r)

/-- (P2) Extensivity with constant `h_min` and range `r`: every ball `B_r(v)` contains the support
of a (non-identity) Pauli term with `|c_P| ≥ h_min`. -/
def Extensive {D L : ℕ} (periodic : Bool) (r : ℕ) (hmin : ℝ)
    (c : PauliString (Site D L) → ℝ) : Prop :=
  ∀ v : Site D L, ∃ P, (psupp P).Nonempty ∧ psupp P ⊆ ball periodic r v ∧ hmin ≤ |c P|

/-- (P1) Locality with range `r`, together with `c_I = 0` (SM p. 4). -/
def Local {D L : ℕ} (periodic : Bool) (r : ℕ) (c : PauliString (Site D L) → ℝ) : Prop :=
  c 0 = 0 ∧ ∀ P, r < diam periodic (psupp P) → c P = 0

/-- The Hamiltonian `∑ c_P P` satisfies `c_I = 0` and (P1)-(P3) with range `r ≥ 1` and constant
`h_min > 0` (SM p. 4): locality, extensivity and boundedness `|c_P| ≤ 1`. -/
def SatisfiesP123 {D L : ℕ} (periodic : Bool) (r : ℕ) (hmin : ℝ)
    (c : PauliString (Site D L) → ℝ) : Prop :=
  1 ≤ r ∧ 0 < hmin ∧ Local periodic r c ∧ Extensive periodic r hmin c ∧ ∀ P, |c P| ≤ 1

/-- `β_c^{−1} = 2^{5D+5+6𝒱} 𝒱 (D+1)! r^{2D} / h_min²` (Eq. (74)). -/
def betaC (D r : ℕ) (hmin : ℝ) : ℝ :=
  1 / ((2 : ℝ) ^ (5 * D + 5 + 6 * ballCount D r) * (ballCount D r : ℝ) * ((D + 1).factorial : ℝ) *
    (r : ℝ) ^ (2 * D) / hmin ^ 2)

/-- `β_th` with `β_th^{−1} = β_c^{−1} h_min / 2^{2𝒱}` (Eq. (75)). -/
def betaTh (D r : ℕ) (hmin : ℝ) : ℝ :=
  1 / ((1 / betaC D r hmin) * hmin / (2 : ℝ) ^ (2 * ballCount D r))

/-- The constant `c = 4 (4^{𝒱+1} e 𝒱 / h_min)^{4𝒱}` of Theorem S1 and Proposition S5. -/
def dispersionConst (D r : ℕ) (hmin : ℝ) : ℝ :=
  4 * ((4 : ℝ) ^ (ballCount D r + 1) * Real.exp 1 * (ballCount D r : ℝ) / hmin) ^ (4 * ballCount D r)

/-- The Gibbs state `g_β = e^{−βH} / tr e^{−βH}`. -/
def gibbs {ι : Type*} [Fintype ι] [DecidableEq ι] (β : ℝ) (H : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ((NormedSpace.exp ((-(β : ℂ)) • H)).trace)⁻¹ • NormedSpace.exp ((-(β : ℂ)) • H)

/-- The thermal energy `E(β) = tr(e^{−βH} H) / tr(e^{−βH})` (real part; it is real for Hermitian
`H`). -/
def thermalEnergy {ι : Type*} [Fintype ι] [DecidableEq ι] (β : ℝ) (H : Matrix ι ι ℂ) : ℝ :=
  ((gibbs β H * H).trace).re

/-- The energy `⟨ψ|H|ψ⟩` (real part; it is real for Hermitian `H`). -/
def energy {ι : Type*} [Fintype ι] (H : Matrix ι ι ℂ) (ψ : ι → ℂ) : ℝ := (expect ψ H).re

/-- `ℝ⁴ ≅ ℂ²`. -/
abbrev R4 := EuclideanSpace ℝ (Fin 4)

/-- Unit vectors of `ℂ² ≅ ℝ⁴` (the sphere `S³`). -/
abbrev QubitSphere := Metric.sphere (0 : R4) 1

/-- The single-qubit vector `(w₀ + i w₁, w₂ + i w₃) ∈ ℂ²` of a point of `S³`. -/
def qubitVec (w : QubitSphere) : Fin 2 → ℂ :=
  ![⟨(w : R4) 0, (w : R4) 1⟩, ⟨(w : R4) 2, (w : R4) 3⟩]

/-- `Haar(ℂ²)`: the law of a Haar random single-qubit pure state, the normalized surface measure on
`S³` (a probability measure). -/
def qubitHaar : Measure QubitSphere :=
  ((((volume : Measure R4).toSphere Set.univ).toNNReal)⁻¹ : NNReal) • (volume : Measure R4).toSphere

/-- The product vector `⊗_v |ψ_v⟩` of single-qubit unit vectors. -/
def prodVec {S : Type*} [Fintype S] (w : S → QubitSphere) : Vec S :=
  fun x => ∏ v, qubitVec (w v) (x v)

/-- `E_0` (Eq. (17)) and `E_Haar^{⊗n}`: independent Haar random qubits on every site; the state is
`prodVec w`. -/
def ensE0 (S : Type*) [Fintype S] : Measure (S → QubitSphere) :=
  Measure.pi (fun _ => qubitHaar)

/-- The energy window `|⟨ψ|H|ψ⟩ − E(β)| < δ √n` of Eq. (18). -/
def energyWindow {S : Type*} [Fintype S] [DecidableEq S] (β δ : ℝ) (H : Op S) :
    Set (S → QubitSphere) :=
  {w | |energy H (prodVec w) - thermalEnergy β H| < δ * Real.sqrt (Fintype.card S)}

/-- `E_{β,δ}` (Eq. (18)): `E_0` conditioned on the energy window. -/
def ensEbd {S : Type*} [Fintype S] [DecidableEq S] (β δ : ℝ) (H : Op S) :
    Measure (S → QubitSphere) :=
  ProbabilityTheory.cond (ensE0 S) (energyWindow β δ H)

/-- `H_v`: the sum of the Pauli terms of `H` whose supports lie in the ball `B_r(v)` (SM p. 14). -/
def localTerm {D L : ℕ} (periodic : Bool) (r : ℕ) (c : PauliString (Site D L) → ℝ)
    (v : Site D L) : Op (Site D L) :=
  ∑ P, (if psupp P ⊆ ball periodic r v then (c P : ℂ) else 0) • pauliMat P

/-- `supp(H_v)`: the union of the supports of the Pauli terms of `H_v` with nonzero coefficient. -/
def localTermSupp {D L : ℕ} (periodic : Bool) (r : ℕ) (c : PauliString (Site D L) → ℝ)
    (v : Site D L) : Finset (Site D L) :=
  (Finset.univ.filter (fun P => psupp P ⊆ ball periodic r v ∧ c P ≠ 0)).biUnion psupp

/-- The lattice translation `v ↦ v + x` acting on a Pauli string (periodic lattice). -/
def translatePauli {D L : ℕ} (x : Site D L) (P : PauliString (Site D L)) :
    PauliString (Site D L) :=
  fun v => P (v + x)

/-- `H = ∑ c_P P` commutes with every lattice translation `T^x` of the periodic lattice:
`c_{T^x P T^{−x}} = c_P` for every translation `x` (equivalent, by uniqueness of the Pauli
expansion, to `T^x H T^{−x} = H`). -/
def TranslationInvariant {D L : ℕ} (c : PauliString (Site D L) → ℝ) : Prop :=
  ∀ x P, c (translatePauli x P) = c P

/-- `A` is a `D`-dimensional cubic region of the periodic lattice: the vertices
`a + w`, `w ∈ {0, …, s − 1}^D` (coordinates mod `L`), for a corner `a` and a side `1 ≤ s ≤ L`. -/
def IsCubicRegion {D L : ℕ} (A : Finset (Site D L)) : Prop :=
  ∃ (a : Site D L) (s : ℕ), 1 ≤ s ∧ s ≤ L ∧
    A = Finset.univ.filter (fun v => ∀ i, ((v i : ℕ) + L - (a i : ℕ)) % L < s)

end SustainedComplexity
