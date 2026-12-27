-- Smooth comparison for Newton-I, adapted from SpeedFlow and SpeedBranch.
import NewtonI.Lag.Theorem
import CoulombR3.Section3.SpreadBridge
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Spread
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread
open VelocityTest hiding gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag
noncomputable section
set_option maxHeartbeats 1400000
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {B : Coarse.Kit} {L : RoughSpatialField} {tree : G.IsTree} {o y : V}
  {s : ℝ} {z : PhasePoint} {p : V → RoughPin}

class Short (B : Coarse.Kit) : Prop where
  time : B.T ≤ 1

lemma shortTime (B : Coarse.Kit) [Short B] : B.T ≤ 1 := Short.time

def still (B : Coarse.Kit) (V : Type) : RoughVertexForces V (-B.Tbar) B.T :=
  ⟨fun _ _ => 0, fun _ => integrableOn_zero⟩

def start' (B : Coarse.Kit) (L : RoughSpatialField) (s : B.interval) (z : PhasePoint) :=
  (L.flow s.property (g:=fun _ => 0) integrableOn_zero).atPhase z 0

def start (B : Coarse.Kit) (L : RoughSpatialField) (s : ℝ) (z : PhasePoint) :=
  start' B L (Coarse.rootTime B s) z

def smooth (B : Coarse.Kit) (L : RoughSpatialField) (tree : G.IsTree) (o : V)
    (p : V → RoughPin) (s : ℝ) (z : PhasePoint) (y : V) :=
  (roughArrayForest G tree o (still B V) (B.zero) ∅ p).vertexPhase
    L (B.zero) (fun _ => start B L s z) y

def atTime (B : Coarse.Kit) (L : RoughSpatialField) (tree : G.IsTree) (o : V)
    (p : V → RoughPin) (s : ℝ) (z : PhasePoint) (y : V) (t : ℝ) :=
  (L.flow (B.zero) (g:=fun _ => 0) integrableOn_zero).atPhase
    (smooth B L tree o p s z y) t

lemma root_eq (hs : s ∈ B.interval) :
    atTime B L tree o p s z o s = z := by
  have u : Coarse.rootTime B s = ⟨s,hs⟩ := projIcc_of_mem _ hs
  unfold atTime smooth
  rw [RoughRootedForest.vertexPhase_parent]
  simp only [roughArrayForest,dist_self,lt_self_iff_false,dite_false,ite_false,
    Finset.notMem_empty]
  unfold start
  rw [u]
  unfold start'
  exact (L.flow_restart hs (B.zero) hs (g:=fun _ => 0) integrableOn_zero z).trans
    ((L.flow hs _).initial hs _)
lemma child (h : 0 < G.dist o y) (m : (p y).1 ∈ B.interval) :
    atTime B L tree o p s z y (p y).1 =
      atTime B L tree o p s z (treeParent G tree o y h) (p y).1 + (p y).2 := by
  have a := roughArrayForest_child_at_raw G tree o (still B V) L (B.zero) p
    (fun _ => start B L s z) h m m (p y).2.1 (p y).2.2 rfl
  dsimp only at a
  rw [(L.flow m _).initial m] at a
  exact a

end
end NewtonI.Spread
