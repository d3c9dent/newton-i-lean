import CoulombR3.Section3.AnchorFrame
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.Anchor
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


variable {u v a₀ ρ ρ₀ t₁ t₂ c₀ : ℝ} {f : R3 → R3}

attribute [local instance high] smulPair smulPhase
variable {x y : Pair} {X : ℝ → Pair} {F : Cut N ρ} {p₀ p₁' : PhasePoint}

variable {i₀ j₀ : Fin n} {e : LocalEdge P} {G₁ : PulseProfile P e.left e.right}
    {Y₀ Q O D' H₁ τ δ₁ : ℝ} {z₀ : R3}

variable {y₁ y₂ v₁ v₂ : V} {j₁ j₂ : I} {p : I → RoughPin} {Z₃ : V → PhasePoint}

namespace Frame
variable (h : Frame D I)

def view (B : ExtendedBackground) (L : RoughSpatialField) (X : ℝ → Pair)
    (i : V) (t : ℝ) (z : PhasePoint) :=
  if i = h.left then (X t).1 else if i = h.right then (X t).2 else Lag.move B L t z

def plant (B : ExtendedBackground) (L : RoughSpatialField) (X : ℝ → Pair)
    (p : I → RoughPin) (i : V) : PhasePoint :=
  if _g : h.free i then
    let j := h.idx i
    let k := h.pred i
    VelocityTest.start B L (p j).1
      (h.view B L X k (p j).1 (plant B L X p k) + h.direct j (p j).2)
  else 0
termination_by D.dist h.left i
decreasing_by
  have d := far_pos h.layout.tree _g.1
  rw [pred, first_stem d]
  exact Nat.lt_of_succ_le (treeParent_spec ..).2.le

def walk (B : ExtendedBackground) (L : RoughSpatialField) (X : ℝ → Pair)
    (p : I → RoughPin) (i : V) (t : ℝ) := h.view B L X i t (h.plant B L X p i)

lemma walk_left (B : ExtendedBackground) (L : RoughSpatialField) (X : ℝ → Pair)
    (p : I → RoughPin) (t : ℝ) : h.walk B L X p h.left t = (X t).1 := by simp [walk,view]
lemma walk_right (B : ExtendedBackground) (L : RoughSpatialField) (X : ℝ → Pair)
    (p : I → RoughPin) (t : ℝ) : h.walk B L X p h.right t = (X t).2 := by simp [walk,view,h.ne.symm]
lemma walk_free (g : h.free y₁) (B : ExtendedBackground) (L : RoughSpatialField) (X : ℝ → Pair)
    (p : I → RoughPin) (t : ℝ) :
    h.walk B L X p y₁ t = Lag.move B L t (h.plant B L X p y₁) := by
  rw [walk,view,ite_eq_right g.1,ite_eq_right g.2]

lemma move_start (B : ExtendedBackground) (L : RoughSpatialField) (t : ℝ) (z : PhasePoint) :
    Lag.move B L t (VelocityTest.start B L t z) = z := by
  have i := (rootTime B t).property
  exact (L.flow_restart i (Kick.zero B) i (g:=fun _ => 0) integrableOn_zero z).trans
    ((L.flow i _).initial i _)

lemma step (g : h.free y₁) (B : ExtendedBackground) (L : RoughSpatialField) (X : ℝ → Pair)
    (p : I → RoughPin) :
    let j := h.idx y₁
    h.walk B L X p y₁ (p j).1 = h.walk B L X p (h.pred y₁) (p j).1 + h.direct j (p j).2 := by
  intro j
  rw [h.walk_free g,plant,dite_eq_left g]
  exact move_start .. 

lemma reads (g : j₁ ≠ h.slot) (B : ExtendedBackground) (L : RoughSpatialField) (X : ℝ → Pair)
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
end CoulombR3.Section3.Anchor
