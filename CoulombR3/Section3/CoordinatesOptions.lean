import CoulombR3.Section3.CoordinatesSpec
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


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D : ℝ} {k i j b : ℕ} {t : Pins.Times n} {r : Pins.Request n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
attribute [local irreducible] wide levels fine size

namespace Range
variable {w : Range} {ε : ℝ}

open Replay CoulombR3.Section3.Coordinates.Tree Reduction.Blocks
variable {π : Plan H.verts} {M₀ : SimpleGraph H.verts} {z : H.verts → H.verts}
    {r₀ : H.verts → ℝ} {S : Set (Sym2 (Fin n))} {F₀ : SimpleGraph H.verts}

variable {b₀ : ℝ} {I : Full n} {J : H.coe.Subgraph} {η : ℝ}

variable {c : Order H} {X : List (Sym2 H.verts)}

variable {Y : List (Sym2 J.verts)} {P₀ : List (Sym2 H.verts)}
    {zi : J.verts → J.verts} {o : J.verts} {p : Option (Sym2 J.verts)}
attribute [local instance high] Replay.liveEq

inductive Mode (H : Full n)
  | plain
  | specified (J : H.coe.Subgraph) (o : J.verts) (p : Option (Sym2 J.verts))

def Permit (w : Range) (B : ExtendedBackground) (A b₀ : ℝ) (k : ℕ)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) : Mode H → Prop
  | .plain => True
  | .specified J _ p => w.SeedInfo B A b₀ k hn hc J p

def Given (H : Full n) : Mode H → Option (Sym2 H.verts)
  | .plain => none
  | .specified J _ p => p.map (embedEdge J)

structure Branch (H : Full n) where
  order : Order H
  deleted : List (Sym2 H.verts)

def Branch.tree (q : Branch H) := restoreBridges H.coe q.deleted

def Honors (B : ExtendedBackground) (A : ℝ) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (q : Branch H) : Mode H → Prop
  | .plain => q.order.π.inside = []
  | .specified J _ p =>
    ∃ X Y, q.deleted = removals J X Y ∧ covered q.order.π.outside = X.toFinset ∧
      q.order.π.core = lift Subtype.val Y ∧
      q.tree ⊓ J.spanningCoe = restoreBridges J.spanningCoe (Y.map (embedEdge J)) ∧
      (∀ x y, q.order.forest.Reachable x y → y ∈ J.verts → q.order.z x ∈ J.verts) ∧
      (∀ u v, u ∈ J.verts → v ∈ J.verts → ∀ t : q.order.forest.Walk u v, t.IsPath →
         ∀ e ∈ t.edges, e ∈ J.edgeSet) ∧
      eight J q.tree ∧ (∀ f, p = some f → embedEdge J f ∈ q.deleted ∧ embedEdge J f ∉ q.tree.edgeSet) ∧
      (p = none → graphNullity J.coe = 1 → ∃ x, Y = [x] ∧ x ∈ cyclic J.coe ∧
        ∀ e ∈ cyclic J.coe, cost B A H hn hc (embedEdge J x) ≤ cost B A H hn hc (embedEdge J e))

structure Result (w : Range) (B : ExtendedBackground) (A : ℝ) (k i : ℕ)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (m : Mode H) (q : Branch H) : Prop where
  gen : Generated w B A k i hn hc q.order
  choice : q.order.π.middle = Given H m
  nd : q.deleted.Nodup
  eq : q.order.π.omitted = q.deleted.toFinset
  tree : q.tree.IsTree
  info : Honors B A hn hc q m

variable {m : Mode H} {q : Branch H}
theorem Result.sub (h : Result w B A k i hn hc m q) :
    q.order.forest ≤ q.tree ∧ q.tree ≤ H.coe := by
  rw [Order.forest,forest_eq _ h.eq]
  exact ⟨survive ..,restoreBridges_le ..⟩

theorem Assets.result (h : w.Assets B A b₀ k i H hn hc) (m : Mode H)
    (p : Permit w B A b₀ k hn hc m) :
    ∃ q, Result w B A k i hn hc m q := by
  cases m with
  | plain =>
    obtain ⟨c,g,u,v,X,d,r,t⟩ := h.plain
    exact ⟨⟨c,X⟩,g,u,d,r,t,v⟩
  | specified J o r =>
    obtain ⟨c,g,m,X,Y,eq,nd,t,a,b,_,_,res,root,path,long,off,least⟩ := h.specified p o
    have e : c.forest = leftOver J X Y := forest_eq _ eq
    rw [← e] at root path
    exact ⟨⟨c,removals J X Y⟩,g,m,nd,eq,t,X,Y,rfl,a,b,res,root,path,long,off,least⟩

end Range

end
end CoulombR3.Section3.Coordinates
