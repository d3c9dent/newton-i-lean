import CoulombR3.Section3.SpeedOrbit
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.VelocityTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {p p' : V → RoughPin} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {I₀ Y : Full n} {k₀ : ℕ} {E₁ E₂ : Finset (Sym2 V)}
    {e f e₀ : Sym2 (Fin n)} {Λ : Sym2 (Fin n) → ℝ}
    (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)
    (g : Grown r B A b₀ η k₀ (labels hn hc) I₀ (a.J.map H.hom))

def keptSet (a : Route r H) := retained H a.q.tree ∩ Reduction.edges (a.J.map H.hom)

def imageEdge (a : Route r H) := embedEdge H ∘ embedEdge a.J
lemma upEdge (m : e ∈ (a.J.map H.hom).edgeSet) :
    ∃ j ∈ a.J.coe.edgeSet, imageEdge a j = e := by
  rw [Subgraph.edgeSet_map] at m
  obtain ⟨i,hi,rfl⟩ := m
  rw [← a.J.image_coe_edgeSet_coe] at hi
  obtain ⟨j,hj,rfl⟩ := hi
  exact ⟨j,hj,rfl⟩

lemma downEdge {j : Sym2 a.J.verts} (m : j ∈ (twig a.q a.J).edgeSet) :
    imageEdge a j ∈ keptSet a := by
  have u : j ∈ a.J.coe.edgeSet := SimpleGraph.edgeSet_mono (show twig a.q a.J ≤ a.J.coe
    from inf_le_left) m
  have t : embedEdge a.J j ∈ a.q.tree.edgeSet := by
    induction j using Sym2.ind with
    | _ i l => exact (show (twig a.q a.J).Adj i l from m).2
  refine Finset.mem_inter.mpr ⟨Finset.mem_image.mpr
    ⟨embedEdge a.J j,SimpleGraph.mem_edgeFinset.mpr t,rfl⟩,?_⟩
  rw [mapped_edges]
  refine Finset.mem_image.mpr ⟨embedEdge a.J j,?_,rfl⟩
  apply (Set.Finite.mem_toFinset _).mpr
  rw [← a.J.image_coe_edgeSet_coe]
  exact ⟨j,u,rfl⟩

include vc
lemma keep_one (ap : 0 < A) (gt : coarse r H a.mode < x)
    (p : e ∈ (a.J.map H.hom).edgeSet)
    (l : (n:ℝ)^x ≤ Section3.total B A (labels hn hc) e) :
    ∃ j ∈ keptSet a, (n:ℝ)^x ≤ Section3.total B A (labels hn hc) j := by
  have h : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  obtain ⟨i,u,rfl⟩ := upEdge p
  obtain ⟨j,v,z⟩ := one_high inf_le_left (vc.threshold ap)
    (Real.rpow_lt_rpow_of_exponent_lt h gt) u l
  exact ⟨_,downEdge v,z⟩

lemma keep_next (ap : 0 < A) (gt : coarse r H a.mode < x)
    (p : e ∈ (a.J.map H.hom).edgeSet) (ne : e ≠ f)
    (l : (n:ℝ)^x ≤ Section3.total B A (labels hn hc) e) :
    ∃ j ∈ keptSet a, (n:ℝ)^x ≤ Section3.total B A (labels hn hc) j ∧ j ≠ f := by
  by_cases u : f ∈ (a.J.map H.hom).edgeSet
  · have h : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
    obtain ⟨i,v,rfl⟩ := upEdge p
    obtain ⟨k,t,rfl⟩ := upEdge u
    obtain ⟨j,y,z,b⟩ := another_high inf_le_left (vc.threshold ap)
      (Real.rpow_lt_rpow_of_exponent_lt h gt) (ne_of_apply_ne (imageEdge a) ne) v l
    exact ⟨_,downEdge y,z,fun e => b ((embed_inj H).comp (embed_inj a.J) e)⟩
  obtain ⟨j,y,z⟩ := keep_one vc ap gt p l
  refine ⟨j,y,z,?_⟩
  rintro rfl
  exact u ((Set.Finite.mem_toFinset _).mp (Finset.mem_inter.mp y).2)

end
end CoulombR3.Section3.VelocityTest
