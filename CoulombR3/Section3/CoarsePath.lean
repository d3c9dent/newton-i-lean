import CoulombR3.Section3.CoarseShift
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
variable {v : Times q} {o : Orientation q} {r : Rows q x}
    {c : Scene H} {z₀ z₁ : Phases H.verts} {a₀ : State n} {s : ℝ}
    {l : Extra q x → Cell}

variable {use : Set (Ed q)} {u : Times q → H.verts → ℝ}
    {R : Set (State n × Times q)} {f : State n × Times q → ℝ≥0∞}
    {g : Config (Ed q) → ℝ≥0∞} {ρ : Ed q → RoughPin → ℝ≥0∞} {K : ℝ≥0∞}


variable {τ : State n → ℝ}

variable (r₁ : Realizes w B U M ε d Z D A b₀ k b i q m v t₀ F₀ S₀ P)

open Kick
variable {z₂ : Phases (Ed q) × PhasePoint} {j₀ i₀ : Fin n}
variable (lit : Light w B U M ε d Z D A C k b n)
    (rel : Related o x use v (scene q i v t₀ F₀ S₀) (TreeVolume.radius w H m) P z₂)

variable {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
    {p : H.verts → RoughPin} {L : RoughSpatialField} {z₃ : PhasePoint}

variable (fld : Kick.Field B L) (h : Marked B P A o σ) (fix₁ : IndexFit o v z₂ p)
    (fine₁ : Fine w B U Z D k b n) (acc : Accurate w B A P) (cp : 1 ≤ C)
    (base : p x = 0)

variable {a₁ b₁ y₁ y₂ : H.verts}
open Section2.Reduction

lemma subgraph_edge {V : Type} {G : SimpleGraph V} (t : G.IsAcyclic) (J : G.Subgraph)
    (c : J.Connected) {v w : V} (u : v ∈ J.verts) (h : w ∈ J.verts)
    (a : G.Adj v w) : J.Adj v w := by
  obtain ⟨p,r⟩ := (Subgraph.preconnected_iff_forall_exists_walk_subgraph J).mp c.preconnected u h
  have b := isAcyclic_iff_forall_adj_isBridge.mp t a
  exact r.2 (Walk.adj_toSubgraph_iff_mem_edges.mpr
    (isBridge_iff_forall_walk_mem_edges.mp b p))

lemma path_edge (tree : q.tree.IsTree) (e : q.tree.Adj y₁ y₂)
    (a : y₁ ∈ chordCycleVerts q.tree tree s(a₁,b₁))
    (b : y₂ ∈ chordCycleVerts q.tree tree s(a₁,b₁)) :
    s(y₁,y₂) ∈ (treePath q.tree tree a₁ b₁).edges := by
  let u := treePath q.tree tree a₁ b₁
  apply Walk.adj_toSubgraph_iff_mem_edges.mp
  exact subgraph_edge tree.isAcyclic u.toSubgraph u.toSubgraph_connected
    ((u.mem_verts_toSubgraph).mpr (List.mem_toFinset.mp a))
    ((u.mem_verts_toSubgraph).mpr (List.mem_toFinset.mp b)) e

def OnPath (tree : q.tree.IsTree) (a₁ b₁ : H.verts) (j : Ed q) :=
  j.val ∈ (treePath q.tree tree a₁ b₁).edges

def TestedPath (B : ExtendedBackground) (P : GroupSystem n) (A d : ℝ)
    (o : Orientation q) (tree : q.tree.IsTree) (v : Times q) (a₁ b₁ : H.verts) :=
  ∀ j, OnPath tree a₁ b₁ j →
    Seen B A P (o.child j) (o.father j) ∧ PointCheck B A d P v j

lemma Away.uses (away : Away o x) (tree : q.tree.IsTree) (y : H.verts)
    (a : roughPathPin q.tree tree x s(a₁,b₁) y) :
    ∃ j, OnPath tree a₁ b₁ j ∧ o.child j = y := by
  obtain ⟨u,g,h⟩ := a
  obtain ⟨j,r,v⟩ := away.link tree g rfl
  refine ⟨j,?_,r⟩
  rw [OnPath,o.names,r,v]
  exact path_edge tree (treeParent_spec q.tree tree x y g).1 u h

include r₁ lit rel fine₁ cp fix₁ in
lemma Realizes.tiny_pins (tree : q.tree.IsTree) (away : Away o x)
    (d₁ : d ≤ 1/100) (test : TestedPath B P A d o tree v a₁ b₁) :
    ∀ y, roughPathPin q.tree tree x s(a₁,b₁) y → ‖(p y).2.1‖ ≤ budget w B C * brush n := by
  intro y h
  obtain ⟨j,u,rfl⟩ := away.uses tree y h
  rw [fix₁]
  exact r₁.shifted lit rel fine₁ cp j d₁ (test j u).1 (test j u).2

end
end CoulombR3.Section3.TreeVolume
