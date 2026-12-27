import CoulombR3.Section3.SpreadCable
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

variable {pair : a.J.verts × a.J.verts} (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)

variable (l₀ : p₁.Lives B U bM d Z A k b hn hc t₀)
    (rel : p₁.RelationAt P (project a.q t₀) z₂) (c : clear a)

def discrepancy (p₁ : Seat a) (P : GroupSystem n) (B : ExtendedBackground) (L : RoughSpatialField)
    (t : Pins.Times n) (z : Phases (Ed a.q) × PhasePoint) (y : a.J.verts) (s : ℝ) :=
  trajectory p₁ B L (project a.q t) z y s - actual P (code a y) s

lemma pin_identity (y : a.J.verts) (h : 0 < (twig a.q a.J).dist a.entry y) {j : Core a.q a.J}
    (e : a.turn.child j.val = y.val)
    (d₁ : a.turn.father j.val = (treeParent _ a.twigs a.entry y h).val)
    (hs : project a.q t₀ j.val ∈ Kick.span B) :
    discrepancy p₁ P B L t₀ z₂ y (project a.q t₀ j.val) -
      discrepancy p₁ P B L t₀ z₂ (treeParent _ a.twigs a.entry y h) (project a.q t₀ j.val) =
      z₂.1 j.val - truth a.turn (project a.q t₀) P j.val := by
  have eq := local_eq (a:=a) (v₀:=project a.q t₀) (z₂:=z₂) _ _ e
  have i := child (B:=B) (L:=L) (tree:=a.twigs) (p:=localPins a (project a.q t₀) z₂)
    (s:=rootAt p₁ (project a.q t₀)) (z:=z₂.2) h (by rw [eq]; exact hs)
  rw [eq] at i
  unfold discrepancy trajectory
  rw [sub_sub_sub_comm]
  dsimp only at i
  rw [i,add_sub_cancel_left,truth,e,d₁,actual,actual,←cast_sub]
  rfl

def BridgeRoom (a : Route r H) (B : ExtendedBackground) (A : ℝ)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (w : a.J.verts × a.J.verts) (W : ℝ) :=
  Section3.total B A (labels hn hc) (side a w) ≤ (n:ℝ)^coarse r H a.mode → shift a ≤ W

include vc l₀ rel c
lemma discrepancy_at (ap : 0 < A) (g : loose a pair)
    (room : BridgeRoom a B A hn hc pair W) (wn : 0 ≤ W)
    (y : a.J.verts) (h : 0 < (twig a.q a.J).dist a.entry y)
    (m : s(y,treeParent _ a.twigs a.entry y h) ∈ (treePath _ a.twigs pair.1 pair.2).edges) :
    ∃ s ∈ Icc (-B.Tbar) P.t₁, |t₀ (side a pair)-s| ≤ spread a t₀ pair ∧
      ‖discrepancy p₁ P B L t₀ z₂ y s -
        discrepancy p₁ P B L t₀ z₂ (treeParent _ a.twigs a.entry y h) s‖ ≤ W := by
  obtain ⟨j,e,f⟩ := points a y h
  let v := treeParent _ a.twigs a.entry y h
  have k : OnPath a.tree pair.1.val pair.2.val j.val := by
    unfold OnPath
    rw [←map_twig a.tree a.twigs,Walk.edges_map]
    exact List.mem_map.mpr ⟨_,m,by rw [a.turn.names,e,f];rfl⟩
  have o := l₀.realizes vc
  refine ⟨_,o.clock j.val,?_,?_⟩
  · have mid : s(y,v) ∈ ringOf a.twigs s(pair.1,pair.2) :=
      by rw [ring_mk]; exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr m)
    have n₁ : project a.q t₀ j.val = localTime a t₀ s(y,v) := by
      unfold project label; rw [Function.comp_apply,a.turn.names,e,f];rfl
    rw [n₁]
    exact exceeds (t:=localTime a t₀) (self_mem ..) mid
  rw [pin_identity (j:=j) y h e f (Icc_subset_Icc_right o.ends (o.clock _))]
  by_cases d : lost a.q j.val
  · exact (error_at l₀ vc rel c j).trans (room (lost_small vc ap g k d))
  have u : j.val.val ∉ a.q.order.R.edgeSet := fun b => c j (o.pair_tag _ b)
  rw [rel.kept j.val (not_not.mp d),datum,ite_eq_right (fun x => u x.1),sub_self,norm_zero]
  exact wn

end
end CoulombR3.Section3.Spread
