import CoulombR3.Section3.CoarseMany
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size

open Replay Reduction.Blocks Coordinates.Range Restoration
variable {q q' : Branch H} {m m' : Mode H} {b₀ η : ℝ}
    {t₀ : H.verts → ℝ} {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
    {x y z : H.verts}

open Kick
variable {o : Orientation q} {v : Times q} {use : Set (Ed q)} {cp : 1 ≤ C}

variable {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
    {p : H.verts → RoughPin} {L : RoughSpatialField} {z₃ : PhasePoint}

variable {a₁ b₁ y₁ y₂ : H.verts}
open Section2.Reduction

variable {J₁ : Board q x} {ask short : H.verts → H.verts → Prop}
  {data : RoughFieldData B.Tbar B.T}

variable {μ : H.verts → Measure RoughPin} {ν : Ed q → Measure RoughPin}
    {M₀ r₀ : ℕ} {free : H.verts → Prop}

variable (panel : Panel w B U M ε d Z D A C k b n data)
  {anchor : (Ed q → RoughPin) → ℝ} {a : Ed q → RoughPin} {z₂ : Phases (Ed q) × PhasePoint}
  {E₁ : Set (Config (Ed q))}

variable {J : H.coe.Subgraph} {ξ : J.verts} {cut : Option (Sym2 J.verts)}

def outside (J : H.coe.Subgraph) (y : H.verts) := y ∉ J.verts

structure Held (tree : q.tree.IsTree) (J : H.coe.Subgraph) : Prop where
  connect : ∀ u ∈ J.verts, ∀ v ∈ J.verts, (q.tree ⊓ J.spanningCoe).Reachable u v
  long : eight J q.tree

lemma walk_held (D : SimpleGraph H.verts) (s : D ≤ J.spanningCoe)
    {a b : H.verts} (p : D.Walk a b) (h : a ∈ J.verts) :
    ∀ z ∈ p.support, z ∈ J.verts := by
  induction p with
  | nil => simpa
  | cons e p ih =>
    rw [Walk.support_cons,List.forall_mem_cons]
    exact ⟨h,ih (J.edge_vert (s e.symm))⟩

namespace Held
variable (h : Held tree J)
include h

lemma closed (r : x ∈ J.verts) : cutOK tree x (outside J) := by
  intro v a b u
  have l := h.connect _ r _ (not_not.mp a)
  let p := l.some
  have t := treePath_support_subset_of_walk q.tree tree (p.mapLe inf_le_left) b u
  rw [Walk.support_mapLe_eq_support] at t
  exact not_not.mpr (walk_held _ inf_le_right p r _ t)

lemma internal {a b : H.verts} (ha : a ∈ J.verts) (hb : b ∈ J.verts) (e : q.tree.Adj a b) :
    s(a,b) ∈ J.edgeSet := by
  let p := (h.connect a ha b hb).some
  have r := isBridge_iff_forall_walk_mem_edges.mp (isAcyclic_iff_forall_adj_isBridge.mp
    tree.isAcyclic e) (p.mapLe inf_le_left)
  rw [Walk.edges_mapLe_eq_edges] at r
  exact (show (q.tree ⊓ J.spanningCoe).Adj a b from p.edges_subset_edgeSet r).2
end Held

variable {v₁ : ℝ} (ev : Evidence w B U M ε d Z D A k b (.specified J ξ cut)
  o x F₀ use a z₃ v₁)
include ev in
lemma Evidence.held : Held ev.earlier.span.2.2 J := by
  obtain ⟨_,_,hn,hc,u,g,_⟩ := ev.earlier
  have p : SeedInfo w B A ev.base k hn hc J cut := u.permit
  obtain ⟨I,η,_,done⟩ := p.done
  have con := (transfer_seed J w.ha done).2.2.2.1
  obtain ⟨X,Y,_,_,_,eq,_,_,s,_⟩ := g.info
  refine ⟨?_,s⟩
  intro l hl r hr
  let f : J.coe →g J.spanningCoe := ⟨Subtype.val,fun h => h⟩
  have a : J.spanningCoe.Reachable l r := (con.coe.preconnected ⟨l,hl⟩ ⟨r,hr⟩).map f
  have lt : restoreBridges J.spanningCoe (Y.map (embedEdge J)) ≤ q.tree := eq.symm.le.trans inf_le_left
  have ac : (J.spanningCoe.deleteEdges {e | e ∈ Y.map (embedEdge J)}).IsAcyclic := by
    intro u p h
    have z := (survive _ _).trans lt
    exact g.tree.isAcyclic (p.mapLe z) (h.mapLe z)
  rw [eq]
  exact ((restoreBridges_isAcyclic_and_reachable _ _ ac).2 l r).mpr a

include ev panel in
lemma Evidence.frozen (r : x ∈ J.verts) (u : Marked B ev.system A o σ)
    {y : H.verts} (a : (flags σ).Adj x y) : y ∈ J.verts := by
  obtain ⟨_,_,hn,hc,k₁,_,_⟩ := ev.earlier
  have t : SeedInfo w B A ev.base k hn hc J cut := k₁.permit
  obtain ⟨I,η,l,done⟩ := t.done
  have end₁ := transfer_seed J w.ha done
  have adj := ev.earlier.span.2.1 (flags_le σ a)
  have e : s(x,y) ∈ J.edgeSet := by
    by_contra n
    apply end₁.2.1 (J ⊔ H.coe.subgraphOfAdj adj)
    refine .inl ⟨x,r,y,adj,n,?_,rfl⟩
    have p : 1 ≤ ev.system.N := by rw [ev.earlier.physical_copy.size]; linarith [panel.size]
    change ev.system.N^η < Pins.weight B A (labels hn hc s(x.val,y.val))
    rw [physical_price ev.earlier.prefixes hn hc panel.pos (fun e => a.ne (Subtype.ext e))]
    exact (Real.rpow_le_rpow_of_exponent_le p (by linarith : η ≤ 7/10)).trans_lt (u.heavy a)
  exact J.edge_vert (show J.Adj y x from (show J.Adj x y from e).symm)

end
end CoulombR3.Section3.TreeVolume
