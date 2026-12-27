import NewtonI.Anchor.Frame

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Anchor
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread (cycle_rank rank_formula rank_map rising only_grow)
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag NewtonI.Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ : ℝ} {w : Sym2 V → ℝ}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
variable {A : Cover.Family} {P Q : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full A.n} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}

attribute [local instance high] smulPair smulPhase
variable {y₁ y₂ v₁ v₂ : V} {j₁ j₂ : I} {p : I → RoughPin} {Z₃ : V → PhasePoint}
  {ρ ρ₀ bM H₁ D₁ δ₁ τ Δ O : ℝ} {x : Pair} {fixed mode : Bool}

namespace Frame
variable (h : Frame D I)

def view (B : Coarse.Kit) (L : RoughSpatialField) (X : ℝ → Pair)
    (i : V) (t : ℝ) (z : PhasePoint) :=
  if i = h.left then (X t).1 else if i = h.right then (X t).2 else NewtonI.Lag.move B L t z

def plant (B : Coarse.Kit) (L : RoughSpatialField) (X : ℝ → Pair)
    (p : I → RoughPin) (i : V) : PhasePoint :=
  if _g : h.free i then
    let j := h.idx i
    let k := h.pred i
    NewtonI.Spread.start B L (p j).1
      (h.view B L X k (p j).1 (plant B L X p k) + h.direct j (p j).2)
  else 0
termination_by D.dist h.left i
decreasing_by
  have d := far_pos h.layout.tree _g.1
  rw [pred, first_stem d]
  exact Nat.lt_of_succ_le (treeParent_spec ..).2.le

def walk (B : Coarse.Kit) (L : RoughSpatialField) (X : ℝ → Pair)
    (p : I → RoughPin) (i : V) (t : ℝ) := h.view B L X i t (h.plant B L X p i)

lemma walk_left (B : Coarse.Kit) (L : RoughSpatialField) (X : ℝ → Pair)
    (p : I → RoughPin) (t : ℝ) : h.walk B L X p h.left t = (X t).1 := by simp [walk,view]
lemma walk_right (B : Coarse.Kit) (L : RoughSpatialField) (X : ℝ → Pair)
    (p : I → RoughPin) (t : ℝ) : h.walk B L X p h.right t = (X t).2 := by simp [walk,view,h.ne.symm]
lemma walk_free (g : h.free y₁) (B : Coarse.Kit) (L : RoughSpatialField) (X : ℝ → Pair)
    (p : I → RoughPin) (t : ℝ) :
    h.walk B L X p y₁ t = NewtonI.Lag.move B L t (h.plant B L X p y₁) := by
  rw [walk,view,ite_eq_right g.1,ite_eq_right g.2]

lemma move_start (B : Coarse.Kit) (L : RoughSpatialField) (t : ℝ) (z : PhasePoint) :
    NewtonI.Lag.move B L t (NewtonI.Spread.start B L t z) = z := by
  have i := (Coarse.rootTime B t).property
  exact (L.flow_restart i (B.zero) i (g:=fun _ => 0) integrableOn_zero z).trans
    ((L.flow i _).initial i _)

lemma step (g : h.free y₁) (B : Coarse.Kit) (L : RoughSpatialField) (X : ℝ → Pair)
    (p : I → RoughPin) :
    let j := h.idx y₁
    h.walk B L X p y₁ (p j).1 = h.walk B L X p (h.pred y₁) (p j).1 + h.direct j (p j).2 := by
  intro j
  rw [h.walk_free g,plant,dite_eq_left g]
  exact move_start .. 

lemma reads (g : j₁ ≠ h.slot) (B : Coarse.Kit) (L : RoughSpatialField) (X : ℝ → Pair)
    (p : I → RoughPin) :
    h.walk B L X p (h.old j₁) (p j₁).1 - h.walk B L X p (h.before (h.old j₁)) (p j₁).1 =
      (p j₁).2 := by
  have m := h.step ((h.free_iff _).mpr g) B L X p
  simp only [idx_out] at m
  have u := h.orient j₁ (fun y => h.walk B L X p y (p j₁).1)
  rw [m,add_sub_cancel_left] at u
  exact (h.direct_sq j₁ _).symm.trans ((congrArg (h.direct j₁) u).trans (h.direct_sq _ _))
end Frame

end
end NewtonI.Anchor
