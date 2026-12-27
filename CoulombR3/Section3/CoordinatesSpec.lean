import CoulombR3.Section3.CoordinatesSeedOrder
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

variable (a₁ : w.Assets B A b₀ k i H hn hc) (s : w.SeedInfo B A b₀ k hn hc J p)
def eight {V : Type} [Fintype V] {G : SimpleGraph V}
    (J : G.Subgraph) (T : SimpleGraph V) :=
  ∀ u v, G.Adj u v → ¬ T.Adj u v → s(u,v) ∉ J.edgeSet →
    ∀ path : T.Walk v u, path.IsPath → (∃ e ∈ path.edges, e ∈ J.edgeSet) →
      8 ≤ (path.edges.toFinset \ Reduction.edges J).card

include a₁ s

theorem Assets.specified (o : J.verts) :
    ∃ c : Order H, Generated w B A k i hn hc c ∧ c.π.middle = p.map (embedEdge J) ∧
      ∃ X Y, let L := removals J X Y
             let U := leftOver J X Y
             let T := restoreBridges H.coe L
             c.π.omitted = L.toFinset ∧ L.Nodup ∧ T.IsTree ∧
             covered c.π.outside = X.toFinset ∧ c.π.core = lift Subtype.val Y ∧
             c.π.outside.length ≤ X.length ∧ c.π.outside.length + Y.length < 2*w.g ∧
             T ⊓ J.spanningCoe = restoreBridges J.spanningCoe (Y.map (embedEdge J)) ∧
             (∀ x y, U.Reachable x y → y ∈ J.verts → c.z x ∈ J.verts) ∧
             (∀ u v, u ∈ J.verts → v ∈ J.verts → ∀ t : U.Walk u v, t.IsPath →
               ∀ e ∈ t.edges, e ∈ J.edgeSet) ∧
             eight J T ∧
             (∀ f, p = some f → embedEdge J f ∈ L ∧ embedEdge J f ∉ T.edgeSet) ∧
             (p = none → graphNullity J.coe = 1 → ∃ x, Y = [x] ∧ x ∈ cyclic J.coe ∧
               ∀ e ∈ cyclic J.coe, cost B A H hn hc (embedEdge J x) ≤ cost B A H hn hc (embedEdge J e)) := by
  obtain ⟨X,Y,P₀,j,js,_,ac,_,off,nd,sz,sub,keep,tree,restore,res,_,_,bound,path,long,ask,least,
    S,Q,W,T,pre,_,inner,z,ins,tr,ass,ori,rt,stay,rd,reach⟩ := seed_result a₁ s o
  have log : PairedLog J (w.blk H hn hc i) o P₀ X Y p (cost B A H hn hc)
      (PinMoment.clocks B A H hn hc) P.N (w.aCut P i) (w.bCut P i) (w.lo i) j z inner :=
    ⟨⟨S,Q,W,T,pre,tr,rd⟩,ins,ac,⟨off,nd,ass,rt,reach⟩,keep⟩
  obtain ⟨c,g,eq,m,root,pj,x,y⟩ := seed_order a₁ s sub tree ori sz bound log
  refine ⟨c,g,m,X,Y,eq,nd,restore,x,y,pj.trans_le js,by rw [pj]; exact bound,res,
    by rw [root]; exact stay,path,long,ask,?_⟩
  intro r rank
  obtain ⟨x,l,m,b,_⟩ := least r rank
  exact ⟨x.val,l,m,b⟩

end Range

end
end CoulombR3.Section3.Coordinates
