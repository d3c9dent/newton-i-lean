import CoulombR3.Section3.SeedSuite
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

def gain (B : ExtendedBackground) (L : RoughSpatialField) :=
  Real.exp (max 1 L.lip * (B.T - -B.Tbar))

theorem gain_one (B : ExtendedBackground) (L : RoughSpatialField) : 1 ≤ gain B L :=
  Real.one_le_exp (mul_nonneg ((zero_le_one' ℝ).trans (le_max_left _ _))
    (sub_nonneg.mpr ((Kick.zero B).1.trans (Kick.zero B).2)))

theorem gain_pos (B : ExtendedBackground) (L : RoughSpatialField) : 0 < gain B L := Real.exp_pos _

theorem velocitychange {F : PhasePoint → PhasePoint} {a b l : ℝ} {flag : Bool}
    (h : PhaseChain L a b flag s t l F) (x v w : R3) :
    ‖v-w‖ ≤ ‖F (x,v)-F (x,w)‖ * Real.exp (max 1 L.lip * l) :=
  (norm_snd_le ((x,v)-(x,w))).trans (h.both_lip _ _).2

theorem forward (L : RoughSpatialField) (hs : s ∈ Kick.span B) (ht : t ∈ Kick.span B)
    {f : ℝ → R3} (hf : IntegrableOn f (Kick.span B)) (z z' : PhasePoint) :
    ‖(L.flow hs hf).atPhase z t - (L.flow hs hf).atPhase z' t‖ ≤ gain B L * ‖z-z'‖ :=
  (L.flow_uniform_lip hs ht hf).norm_sub_le z z'

theorem backward (L : RoughSpatialField) (hs : s ∈ Kick.span B) (ht : t ∈ Kick.span B)
    {f : ℝ → R3} (hf : IntegrableOn f (Kick.span B)) (z z' : PhasePoint) :
    ‖z-z'‖ ≤ gain B L * ‖(L.flow hs hf).atPhase z t - (L.flow hs hf).atPhase z' t‖ := by
  simpa only [L.flow_restart hs ht hs,(L.flow hs hf).initial hs] using
    forward L ht hs hf ((L.flow hs hf).atPhase z t) ((L.flow hs hf).atPhase z' t)

def still (B : ExtendedBackground) (V : Type) : RoughVertexForces V (-B.Tbar) B.T :=
  ⟨fun _ _ => 0, fun _ => integrableOn_zero⟩

def start' (B : ExtendedBackground) (L : RoughSpatialField) (s : Kick.span B) (z : PhasePoint) :=
  (L.flow s.property (g:=fun _ => 0) integrableOn_zero).atPhase z 0

def start (B : ExtendedBackground) (L : RoughSpatialField) (s : ℝ) (z : PhasePoint) :=
  start' B L (rootTime B s) z

def smooth (B : ExtendedBackground) (L : RoughSpatialField) (tree : G.IsTree) (o : V)
    (p : V → RoughPin) (s : ℝ) (z : PhasePoint) (y : V) :=
  (roughArrayForest G tree o (still B V) (Kick.zero B) ∅ p).vertexPhase
    L (Kick.zero B) (fun _ => start B L s z) y

def atTime (B : ExtendedBackground) (L : RoughSpatialField) (tree : G.IsTree) (o : V)
    (p : V → RoughPin) (s : ℝ) (z : PhasePoint) (y : V) (t : ℝ) :=
  (L.flow (Kick.zero B) (g:=fun _ => 0) integrableOn_zero).atPhase
    (smooth B L tree o p s z y) t

lemma root_eq (hs : s ∈ Kick.span B) :
    atTime B L tree o p s z o s = z := by
  have u : rootTime B s = ⟨s,hs⟩ := projIcc_of_mem _ hs
  unfold atTime smooth
  rw [RoughRootedForest.vertexPhase_parent]
  simp only [roughArrayForest,dist_self,lt_self_iff_false,dite_false,ite_false,
    Finset.notMem_empty]
  unfold start
  rw [u]
  unfold start'
  exact (L.flow_restart hs (Kick.zero B) hs (g:=fun _ => 0) integrableOn_zero z).trans
    ((L.flow hs _).initial hs _)

end
end CoulombR3.Section3.VelocityTest
