import CoulombR3.Section3.SpreadAdjacent
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Spread
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest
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
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


variable {D₀' I₀ : Full n} {S₀ : Finset (Sym2 (Fin n))} {E : Finset (Sym2 J.verts)}
  {e₀ f₀ : Sym2 (Fin n)} {a₁ b₁ F : ℝ}
  {w₀ : Sym2 (Fin n) → ℝ} {q₀ : Sym2 (Fin n) → ℝ → ℝ}

variable {e : LocalEdge P} {Y₁ Y₂ : Set ℝ}
    (tab : Pins.Timetable P B U r.base A d bM)

variable (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)
  (win : Windows B A hn hc S₀)
  (g : Grown r B A b₀ η k (labels hn hc) I₀ (a.J.map H.hom))

def removed (a : Route r H) := a.cut.map (onEdges a.J)
def selectCut (r : Coordinates.Range) (U : Pins.Calibration) (B : ExtendedBackground)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (e : Sym2 (Fin n)) :=
  if Pins.weak B U r.base (labels hn hc e) then some e else none

lemma lift_cut (cy : loopSet ⊤ S₀) (sub : (↑S₀ : Set _) ⊆ (J.map H.hom).edgeSet)
    (m : e₀ ∈ S₀) (lic : Licensed r U P B A) :
    ∃ cut : Option (Sym2 J.verts), Allowed r B A hn hc cut ∧
    cut.map (onEdges J) = selectCut r U B hn hc e₀ := by
  obtain ⟨E,c,rfl⟩ := inner_loop cy sub
  obtain ⟨e,u,rfl⟩ := Finset.mem_image.mp m
  unfold selectCut
  split
  next h =>
    refine ⟨some e,?_,rfl⟩
    rintro f hf
    have he : e = f := Option.some.inj hf
    subst f
    rw [onEdges_eq] at h
    exact ⟨cyclic_iff.mpr ⟨E,c,u⟩,le_of_not_ge (fun y => h.1 (lic _ y)),h.2⟩
  exact ⟨none,fun _ v => by contradiction,rfl⟩

include vc
lemma off_tree (h : removed a = some e₀) :
    e₀ ∉ Set.range (label a.q) := by
  obtain ⟨e,u,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨_,_,_,_,_,_,_,_,_,d,_⟩ := vc.2.1.info
  rintro ⟨j,h⟩
  rw [onEdges_eq] at h
  have y : j.val = embedEdge a.J e := embed_inj H h
  exact (d e u).2 (y ▸ j.property)

lemma exempt (sel : removed a = selectCut r U B hn hc e₀) : Exempt a B U hn hc e₀ := by
  rintro h ⟨_,_,_,_,_,_,_,p,f,u,j,v⟩
  rw [selectCut,ite_eq_left h] at sel
  exact off_tree vc sel ⟨⟨f,edgeSet_mono a.sub (p f u j)⟩,v⟩

end
end CoulombR3.Section3.Spread
