import Mathlib

namespace ListHashFurstenberg.Main

open MeasureTheory

/-- The uniform probability measure on `F^d`, with every subset measurable. -/
noncomputable def uniformVec (F : Type*) [Fintype F] [Nonempty F] (d : ℕ) :
    @Measure (Fin d → F) ⊤ :=
  @PMF.toMeasure (Fin d → F) ⊤ (PMF.uniformOfFintype (Fin d → F))

/-- The law of a **uniformly random linear map** `V → F^d` on an arbitrary `F`-vector space `V`
(finite- or infinite-dimensional), written in the coordinates of a fixed basis `(e_i)_{i ∈ ι}` of
`V`: the images `f(e_i) ∈ F^d` are independent and uniform. This is the product of the uniform
measures, i.e. the Haar probability measure of the compact group `Hom_F(V, F^d) ≅ (F^d)^ι`. -/
noncomputable def linLaw (F : Type*) [Field F] [Fintype F] (V : Type*) [AddCommGroup V]
    [Module F V] (d : ℕ) :
    @Measure (Module.Free.ChooseBasisIndex F V → Fin d → F)
      (@MeasurableSpace.pi (Module.Free.ChooseBasisIndex F V) (fun _ => Fin d → F) fun _ => ⊤) :=
  @Measure.infinitePi (Module.Free.ChooseBasisIndex F V) (fun _ => Fin d → F) (fun _ => ⊤)
    (fun _ => uniformVec F d)

/-- The linear map `V → F^d` with prescribed images `g i` of the chosen basis vectors. -/
noncomputable def linOfCoords (F : Type*) [Field F] (V : Type*) [AddCommGroup V] [Module F V]
    (d : ℕ) (g : Module.Free.ChooseBasisIndex F V → Fin d → F) : V →ₗ[F] (Fin d → F) :=
  (Module.Free.chooseBasis F V).constr F g

/-- **Probability over a uniformly random surjective linear map** `f : V → F^d`
(Lemma 2.19, p.19, Theorem 2.20's proof, p.19, and Theorem 3.2, p.20, of Kumar–Mon, *List
Decoding, Linear Hashing, and Furstenberg over F_q*, STOC 2027 submission #1578): the uniform law
of linear maps `V → F^d` (`linLaw`) conditioned on surjectivity,
`Pr_f[P f] = μ{f surjective ∧ P f} / μ{f surjective}`.

**Formalization Note** For finite-dimensional `V` this is the number of surjective linear maps
satisfying `P` divided by the number of all surjective linear maps. For infinite-dimensional `V`
it is the Haar-measure conditional law (the surjections then have full measure). The measure of a
set is its outer measure when the set is not measurable. When no surjection `V → F^d` exists the
quotient is `0 / 0 = 0`; statements assume a surjection exists, as the source does when it samples
one. -/
noncomputable def probSurj (F : Type*) [Field F] [Fintype F] (V : Type*) [AddCommGroup V]
    [Module F V] (d : ℕ) (P : (V →ₗ[F] (Fin d → F)) → Prop) : ℝ :=
  (linLaw F V d {g | Function.Surjective (linOfCoords F V d g) ∧ P (linOfCoords F V d g)}).toReal /
    (linLaw F V d {g | Function.Surjective (linOfCoords F V d g)}).toReal

end ListHashFurstenberg.Main
