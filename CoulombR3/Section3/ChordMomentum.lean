import CoulombR3.Section3.ChordZone
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.OneChord
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread Anchor
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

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


variable {a₀ ρ ρ₀ t₁ t₂ c₀ : ℝ}

variable {T a₁ F₁ d₁ d₂ p₁' m₁ τ₁ δ u₁ α₁ : ℝ}
  {i₀ i₁ : Fin n} {x y u v w : V} {j₁ j₂ : I} {p p' : I → RoughPin}
  {X : ℝ → Pair} {z₁ z₂' : R3} {mode : Bool}
  {ν₁ : I → Measure RoughPin} {ξ : I}

namespace Pivot
variable (h : Frame D I)

variable {j : RoughPin} {π : PinsLeft h.slot} {o : Input h.slot}

variable {Y : Pair} {μ : Others h.slot → Measure RoughPin} {E F : Set (Input h.slot)}
  {K₁ K₂ : ℝ≥0∞} {i₁ i₂ : Others h.slot}

attribute [local instance high] smulPair smulPhase

def momentum (z : Pair) := z.1.2 + z.2.2
def accel (B : ExtendedBackground) (t : ℝ) (z : Pair) :=
  B.E (Anchor.clock B t) z.1.1 + B.E (Anchor.clock B t) z.2.1

lemma momentum_deriv (pn : 0 < N) (ht : t ∈ Icc 0 B.T) (R s : ℝ) (z : Pair) :
    HasDerivAt (fun u => momentum (Anchor.run B N R s z u))
      (accel B t (Anchor.run B N R s z t)) t := by
  let F := truncate pn (th_pos B pn R)
  have d := F.deriv s z ht
  have a := (ContinuousLinearMap.fst ℝ PhasePoint PhasePoint).hasFDerivAt.comp_hasDerivAt t d
  have b := (ContinuousLinearMap.snd ℝ PhasePoint PhasePoint).hasFDerivAt.comp_hasDerivAt t d
  have i := (ContinuousLinearMap.snd ℝ R3 R3).hasFDerivAt.comp_hasDerivAt t a
  have j := (ContinuousLinearMap.snd ℝ R3 R3).hasFDerivAt.comp_hasDerivAt t b
  have e : (dyn B F.force t (F.solve B s z t)).1.2 + (dyn B F.force t (F.solve B s z t)).2.2 =
      accel B t (F.solve B s z t) := by unfold accel dyn;dsimp;abel
  simp only [Anchor.run,dite_eq_left pn]
  rw [←e]
  exact i.add j

lemma momentum_move (pn : 0 < N) (ht : t ∈ Icc 0 B.T) (hs : s ∈ Icc 0 B.T)
    (R a₀ : ℝ) (z : Pair) :
    ‖momentum (follow B N R a₀ z t)-momentum (follow B N R a₀ z s)‖ ≤
      2*B.Emax*|t-s| := by
  rw [follow_eq ht,follow_eq hs]
  refine (convex_Icc (0:ℝ) B.T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun u => momentum (Anchor.run B N R a₀ z u))
    (f':=fun u => accel B u (Anchor.run B N R a₀ z u))
    (fun u hu => (momentum_deriv pn hu R a₀ z).hasDerivWithinAt) ?_ hs ht
  intro u hu
  rw [two_mul]
  exact (norm_add_le ..).trans (add_le_add (B.hE_bound_global ..) (B.hE_bound_global ..))

lemma free_motion (fld : Kick.Field B L) (m : h.free x) (ht : t ∈ Icc 0 B.T)
    (hs : s ∈ Icc 0 B.T) :
    ‖(h.walk B L X p x t).2 - (h.walk B L X p x s).2‖ ≤ B.L0*|t-s| := by
  let z := h.plant B L X p x
  let F : RoughLeg (Kick.span B) L.value 0 :=
    RoughLeg.ofSpatialFlow L (Kick.zero B) integrableOn_zero z
  rw [h.walk_free m,h.walk_free m,Lag.move_at (wide ht),Lag.move_at (wide hs)]
  change ‖F.v t-F.v s‖ ≤ _
  rw [F.v_equation _ (wide hs) _ (wide ht)]
  simp only [Pi.zero_apply,add_zero]
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    (fun _ _ => (L.value_bound _ _).trans_eq fld.bound)
end Pivot

end
end CoulombR3.Section3.OneChord
