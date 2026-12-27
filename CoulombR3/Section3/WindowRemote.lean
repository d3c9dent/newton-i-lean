import CoulombR3.Section3.WindowDisjoint
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open SimpleGraph Reduction.Blocks Layout
namespace Replay
variable {V : Set (Fin n)} {M : SimpleGraph V} {L : Layout V}
  {W : Type} [Fintype W] {D R : SimpleGraph W} {f : W → V} {d : V → ℕ}
  {o : Option R.ConnectedComponent} {S J B : Finset (Live D R)} {e g : Live D R}
  {v w : R.ConnectedComponent} {x y : W}
attribute [local instance high] liveEq

open Sync
variable {D₀ F₀ : SimpleGraph V} {A₀ : D₀.Subgraph} {z : V → V}
  {X P₀ : List (Sym2 V)} {Y : List (Sym2 A₀.verts)} {o₀ : A₀.verts}
  {zi : A₀.verts → A₀.verts}

variable {N η α b₀ : ℝ} {g₀ k : ℕ} {w₀ : Sym2 V → ℝ}

variable {rate : Rates V} {δ : ℝ} {β γ : ℕ → ℝ} {q₀ : Sym2 V → ℝ → ℝ}
    {i j : ℕ} {Z : Finset (Sym2 V)}
attribute [local instance high] liveEq

variable (h : EndData A₀ M w₀ q₀ N δ η α b₀ g₀ k rate γ β)
    (o' : A₀.verts) (ac : (A₀.spanningCoe.deleteEdges {e | e ∈ P₀}).IsAcyclic)
include h

include ac in
theorem EndData.remote (o' : A₀.verts) (ex : Export D₀ F₀ id w₀ q₀ N γ k rate) (hj : j ≤ 2*g₀) :
    let R := shell A₀ M P₀
    let D := trim D₀ A₀.spanningCoe P₀
    Pays (D:=D) (fixed R o'.val) id (separated A₀ F₀ rate) (priority R w₀) (BatchSync D₀ F₀ q₀ w₀ N γ) j := by
  intro R D i hi B T link core ready tk tr ch pay e he
  have ext := h.split.exterior o' ac
  have small := hi.trans_le hj
  obtain ⟨r,l,wa⟩ := h.low i small
  obtain ⟨bp,bu,wb,ab,fu,d⟩ := h.main.prof i small
  have high (f) (m : f ∈ R.edgeSet) (nA : f ∉ A₀.edgeSet) : N^(β i) < w₀ f := by
    dsimp only [R,shell] at m
    rw [edgeSet_sup] at m
    have mm := m.resolve_left (fun t => nA (edgeSet_mono (restoreBridges_le _ _) t))
    rw [← wb]
    exact fu f (edgeSet_mono (show M.deleteEdges A₀.edgeSet ≤ M from deleteEdges_le _) mm)
  have m := (Finset.mem_sdiff.mp he).1

  have no := root_excluded ext h.main.hn h.ha r l bp bu h.main.hd h.main.hs h.ended
    (h.main.cap i small) h.main.rank d.1 high link core wa wb ab ready
  have away (u) (m : R.connectedComponentMk u ∈ active B) : u ∉ A₀.verts :=
    fun z => no (((ext.2.2.1 u).mpr z) ▸ m)
  obtain ⟨C,v,b,path,_⟩ := pay e he
  refine ⟨h.pay ac o' ex hj i hi B T link core ready tk tr ch pay e he,?_⟩
  rw [across,Sym2.map_id]
  refine ⟨C,v,b,?_⟩
  intro f hf ne
  refine ⟨(path f hf ne).2.1,?_⟩
  intro inside
  obtain ⟨u,p,_,eq⟩ := b
  subst C
  letI : DecidableEq V := fun a b => Classical.propDecidable (a=b)
  have inc (g) (a : g ∈ p.edges) : g ∈ (liftGraph B).edgeSet := by
    by_cases r : g = e.val
    · rw [r]; exact (lift_mem B e).mpr m
    exact edgeSet_mono (lift_mono tk) (path _ (List.mem_toFinset.mpr a) r).1
  let t := p.transfer (liftGraph B) inc
  have both (g) (a : g ∈ p.edges.toFinset) : g ∈ t.toSubgraph.edgeSet := by
    rw [Walk.edgeSet_toSubgraph]; change g ∈ t.edges
    simpa [t,Walk.edges_transfer] using a
  have start : (ends e.val).1 ∈ t.toSubgraph.verts := by
    have b := both _ v
    rw [← ends_eq e.val] at b
    exact t.toSubgraph.edge_vert b
  have go (u) (z : u ∈ t.toSubgraph.verts) : u ∉ A₀.verts := by
    have reach : (liftGraph B).Reachable u (ends e.val).1 :=
      (t.toSubgraph_connected.coe.preconnected ⟨u,z⟩ ⟨_,start⟩).map t.toSubgraph.hom
    exact away u ((active_lift ext.2.1 link m u).mp (ConnectedComponent.sound reach))
  have a := both f hf
  clear ne
  induction f using Sym2.inductionOn with
  | _ u v => exact go u (t.toSubgraph.edge_vert a) (A₀.edge_vert inside)

end Replay

end
end CoulombR3.Section3.Coordinates
