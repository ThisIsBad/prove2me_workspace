import Mathlib
import Definitions.Def_ConstructiveMOE_Channel
import Definitions.Def_ConstructiveMOE_TA
import Definitions.Def_ConstructiveMOE_Net

open Matrix

/-!
# The damping operator `F = (I + R)^{−1}` (3.13) and the channel `Φ` (1.3)

Shou–Gorshkov, arXiv:2609.23946v2, Section 3.2, p. 8, (3.13); Theorem 1.1, p. 2, (1.3).

* `R := Σ_{q ∈ {−η,…,η}^r \ {0}} (T_{A_q}/L)^{2m}` (3.13), a sum over the integer coordinate vectors
  `q` as printed (two `q` giving the same net point each contribute), and `F := (I + R)^{−1}`.
* For a family `W = (W_s)_{s ∈ ι}` of `D × D` matrices, `K = |ι|`, and a matrix `F`, the channel of
  the form (1.3)/(1.6):
  `[Φ(ρ)]_st = (1/K) Tr(W_s F ρ F W_t*) + (δ_st/K) Tr((I − F²)ρ)`.
* `Φ : M_d(C) → M_k(C)` (1.3) is this channel with `W = (U_j)_j` and the `F` of (3.13), for the
  Section 3 parameters `k`, `m`, `η`, `L`.
-/

namespace ConstructiveMOE

noncomputable section

/-- `R := Σ_{q ∈ {−η,…,η}^r \ {0}} (T_{A_q}/L)^{2m}` (3.13), summed over integer vectors `q`. -/
def Rdamp (k m η : ℕ) [NeZero k] (L : ℝ) : Matrix (SLmod k m) (SLmod k m) ℂ :=
  ∑ q ∈ qBox (Fin k) η, ((L : ℂ)⁻¹ • TA k m (Aq q)) ^ (2 * m)

/-- The damping operator `F := (I + R)^{−1}` (3.13). -/
def Fdamp (k m η : ℕ) [NeZero k] (L : ℝ) : Matrix (SLmod k m) (SLmod k m) ℂ :=
  (1 + Rdamp k m η L)⁻¹

/-- The channel of the form (1.3)/(1.6): `[Φ(ρ)]_st = (1/K) Tr(W_s F ρ F W_t*) + (δ_st/K) Tr((I − F²)ρ)`,
`K = |ι|`. -/
def dampedChannel {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    (W : ι → Matrix n n ℂ) (F : Matrix n n ℂ) (ρ : Matrix n n ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun s t =>
    (Fintype.card ι : ℂ)⁻¹ * (W s * F * ρ * F * (W t)ᴴ).trace +
      if s = t then (Fintype.card ι : ℂ)⁻¹ * ((1 - F * F) * ρ).trace else 0

/-- The channel `Φ : M_d(C) → M_k(C)` of (1.3),
`[Φ(ρ)]_ij = (1/k) Tr(U_i F ρ F U_j*) + (δ_ij/k) Tr((I_d − F²)ρ)`, with the `U_j` of (3.3) and the
`F` of (3.13), for Section 3 parameters `k`, `m`, `η`, `L`. -/
def Phi (k m η : ℕ) [NeZero k] (L : ℝ) :
    Matrix (SLmod k m) (SLmod k m) ℂ → Matrix (Fin k) (Fin k) ℂ :=
  dampedChannel (Ugen k m) (Fdamp k m η L)

end

end ConstructiveMOE
