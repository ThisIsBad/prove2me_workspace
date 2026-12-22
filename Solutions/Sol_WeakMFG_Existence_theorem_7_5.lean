import Mathlib
import Definitions.Def_WeakMFG_Existence_UHC

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Matrix
open WeakMFG.Existence

theorem uhcAt_of_closed_graph {X K : Type*} [TopologicalSpace X] [MetricSpace K] [CompactSpace K]
    (Γ : X → Set K) (hG : IsClosed {p : X × K | p.2 ∈ Γ p.1}) (x : X) : UHCAt Γ x := by
  intro ε hε
  have hU : IsOpen {a : K | ∃ b ∈ Γ x, dist a b < ε} := by
    have : {a : K | ∃ b ∈ Γ x, dist a b < ε} = ⋃ b ∈ Γ x, Metric.ball b ε := by
      ext a; simp
    rw [this]
    exact isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hF : IsClosed ({p : X × K | p.2 ∈ Γ p.1} ∩ {p | p.2 ∈ {a : K | ∃ b ∈ Γ x, dist a b < ε}ᶜ}) :=
    hG.inter (hU.isClosed_compl.preimage continuous_snd)
  have hP := isClosedMap_fst_of_compactSpace _ hF
  have hx : x ∉ Prod.fst '' ({p : X × K | p.2 ∈ Γ p.1} ∩
      {p | p.2 ∈ {a : K | ∃ b ∈ Γ x, dist a b < ε}ᶜ}) := by
    rintro ⟨⟨x', y⟩, ⟨h1, h2⟩, rfl⟩
    exact h2 ⟨y, h1, by simpa using hε⟩
  filter_upwards [hP.isOpen_compl.mem_nhds hx] with y hy a ha
  by_contra hcon
  exact hy ⟨(y, a), ⟨ha, hcon⟩, rfl⟩

theorem solution {E K : Type*} [MetricSpace E] [MetricSpace K] [CompactSpace K] [Nonempty K]
    (φ : E × K → ℝ) (hφ : Continuous φ) :
    Continuous (fun x => ⨆ y, φ (x, y)) ∧
    ∀ x : E, UHCAt (fun x : E => {y : K | (⨆ y', φ (x, y')) = φ (x, y)}) x ∧
      IsCompact {y : K | (⨆ y', φ (x, y')) = φ (x, y)} := by
  have hc : Continuous (fun x => ⨆ y, φ (x, y)) := by
    have h := (isCompact_univ (X := K)).continuous_sSup (f := fun (x : E) (y : K) => φ (x, y))
      (by simpa [Function.HasUncurry.uncurry] using hφ)
    simpa [Set.image_univ, iSup] using h
  refine ⟨hc, fun x => ⟨?_, ?_⟩⟩
  · refine uhcAt_of_closed_graph (X := E) (fun x : E => {y : K | (⨆ y', φ (x, y')) = φ (x, y)}) ?_ x
    exact isClosed_eq (f := fun p : E × K => ⨆ y', φ (p.1, y')) (g := fun p => φ p)
      (hc.comp continuous_fst) hφ
  · exact (isClosed_eq (f := fun _ : K => ⨆ y', φ (x, y')) (g := fun y => φ (x, y))
      continuous_const (hφ.comp (by fun_prop))).isCompact
