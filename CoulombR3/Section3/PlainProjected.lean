import CoulombR3.Section3.PlainMarginal
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.FirstEquality
open Section1 Section2 SimpleGraph Section2.Sync
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}



open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground} {A b₀ : ℝ}
  {i j : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {r : Coordinates.Range}
  {q : Branch H} {m₀ : Mode H} {J : H.coe.Subgraph}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine

open Repeat Reduction
variable {ε D₀ Z : ℝ} {ξ : J.verts} {cut : Option (Sym2 J.verts)}

open TreeVolume
variable {U : Pins.Calibration} {d bM : ℝ} {b : ℕ} {x₀ : H.verts}
  {o : Orientation q} {v : TreeVolume.Times q} {τ : State n → ℝ}
  {μ : Sym2 (Fin n) → Measure ℝ} [∀ e, IsFiniteMeasure (μ e)]

def omitted (q : Branch H) := Reduction.edges H \ retained H q.tree

lemma mem_retained (q : Branch H) {j : Sym2 (Fin n)} :
    j ∈ retained H q.tree ↔ j ∈ Set.range (label q) := by
  simp only [retained,Finset.mem_image,SimpleGraph.mem_edgeFinset]
  exact ⟨fun ⟨e,h,s⟩ => ⟨⟨e,h⟩,s⟩,fun ⟨e,h⟩ => ⟨_,e.2,h⟩⟩

lemma mem_label (s : q.tree ≤ H.coe) (e : Ed q) :
    label q e ∈ H.edgeSet := embedded (edges_iff.mpr (edgeSet_mono s e.2))

lemma mass_rest (q : Branch H) :
    (∏ e : Rest (label q), Pins.along H μ e.val univ) =
      ∏ e ∈ omitted q, μ e univ := by
  let S := Finset.univ.filter fun e : Rest (label q) => e.val ∈ H.edgeSet
  rw [← Finset.prod_subset (Finset.subset_univ S) (f:=fun e => Pins.along H μ e.val univ)
    (fun e _ m => by
      have a : e.val ∉ H.edgeSet := fun l => m (Finset.mem_filter.mpr ⟨Finset.mem_univ _,l⟩)
      simp [Pins.along,a])]
  apply Finset.prod_bij (fun e _ => e.val)
  · intro e m
    rw [omitted,Finset.mem_sdiff,mem_retained,Reduction.edges,Set.Finite.mem_toFinset]
    exact ⟨(Finset.mem_filter.mp m).2,e.2⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro j m
    rw [omitted,Finset.mem_sdiff,mem_retained,Reduction.edges,Set.Finite.mem_toFinset] at m
    exact ⟨⟨j,m.2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,m.1⟩,rfl⟩
  · intro e m
    simp [Pins.along,(Finset.mem_filter.mp m).2]

theorem project_times (s : q.tree ≤ H.coe) :
    (Pins.timeProduct μ H).map (project q) =
      (∏ e ∈ omitted q, μ e univ) • Measure.pi (μ ∘ label q) := by
  have a : Pins.along H μ ∘ label q = μ ∘ label q :=
    funext fun e => by simp [Pins.along,mem_label s e]
  exact (marginal (label_injective q) (Pins.along H μ)).trans (by rw [mass_rest,a])
end
end CoulombR3.Section3.FirstEquality
