import NewtonI.Chord.Speed

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.Chord
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread (cycle_rank rank_formula rank_map rising only_grow)
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Anchor NewtonI.Lag NewtonI.Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {n : ℕ} {N M ζ : ℝ} {w : V}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
variable {A : Cover.Family} {P : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}

attribute [local instance high] smulPair smulPhase
variable {y₁ y₂ v₁ v₂ : V} {j₁ j₂ : I} {p : I → RoughPin} {Z₃ : V → PhasePoint}
  {ρ ρ₀ bM H₁ D₁ δ₁ τ Δ O : ℝ} {x : V} {fixed mode : Bool}


open TreeVolume.Kick (cast_sub)
open CoulombR3.Section3.Anchor (Input PinsLeft Others rest merge merge_same merge_other merge_m)
variable {T a₁ F₁ d₁ d₂ p₁' m₁ τ₁ δ u₁ α₁ : ℝ}
  {i₀ : Fin A.n} {p' : I → RoughPin}
  {X : ℝ → Pair} {z₁ z₂' : R3} 
  {ν₁ : I → Measure RoughPin} {ξ : I} {c₀ t₁ t₂ : ℝ}
variable {π₀ : Pilot B n} [Short B]

open CoulombR3.Section3.Anchor (pay)

namespace Pivot
variable (h : Frame D I)

variable {j : RoughPin} {π : PinsLeft h.slot} {o : Input h.slot}

variable {Y : Pair} {μ : Others h.slot → Measure RoughPin} {E F : Set (Input h.slot)}
  {K₁ K₂ : ℝ≥0∞} {i₁ i₂ : Others h.slot}

attribute [local instance high] smulPair smulPhase

def momentum (z : Pair) := z.1.2 + z.2.2
variable {F₀ : NewtonBackground}
def accel (B : NewtonBackground) (t : ℝ) (z : Pair) :=
  B.E (NewtonI.Anchor.clock B t) z.1.1 + B.E (NewtonI.Anchor.clock B t) z.2.1

lemma momentum_deriv (pn : 0 < N) (ht : t ∈ Icc 0 F₀.T) (R s : ℝ) (z : Pair) (hr : 0 < R) :
    HasDerivAt (fun u => momentum (NewtonI.Anchor.run F₀ N R s z u))
      (accel F₀ t (NewtonI.Anchor.run F₀ N R s z t)) t := by
  let F := truncate pn (hr)
  have d := F.deriv s z ht
  have a := (ContinuousLinearMap.fst ℝ PhasePoint PhasePoint).hasFDerivAt.comp_hasDerivAt t d
  have b := (ContinuousLinearMap.snd ℝ PhasePoint PhasePoint).hasFDerivAt.comp_hasDerivAt t d
  have i := (ContinuousLinearMap.snd ℝ R3 R3).hasFDerivAt.comp_hasDerivAt t a
  have j := (ContinuousLinearMap.snd ℝ R3 R3).hasFDerivAt.comp_hasDerivAt t b
  have e : (dyn F₀ F.force t (F.solve F₀ s z t)).1.2 + (dyn F₀ F.force t (F.solve F₀ s z t)).2.2 =
      accel F₀ t (F.solve F₀ s z t) := by unfold accel dyn;dsimp;abel
  simp only [NewtonI.Anchor.run,dite_eq_left (And.intro pn hr)]
  rw [←e]
  exact i.add j

lemma momentum_move (pn : 0 < N) (ht : t ∈ Icc 0 F₀.T) (hs : s ∈ Icc 0 F₀.T)
    (R a₀ : ℝ) (z : Pair) (hr : 0 < R) :
    ‖momentum (follow F₀ N R a₀ z t)-momentum (follow F₀ N R a₀ z s)‖ ≤
      2*F₀.Emax*|t-s| := by
  rw [follow_eq ht,follow_eq hs]
  refine (convex_Icc (0:ℝ) F₀.T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun u => momentum (NewtonI.Anchor.run F₀ N R a₀ z u))
    (f':=fun u => accel F₀ u (NewtonI.Anchor.run F₀ N R a₀ z u))
    (fun u hu => (momentum_deriv pn hu R a₀ z hr).hasDerivWithinAt) ?_ hs ht
  intro u hu
  rw [two_mul]
  exact (norm_add_le ..).trans (add_le_add (F₀.hE_bound_global ..) (F₀.hE_bound_global ..))

lemma free_motion (m : h.free x) (ht : t ∈ Icc 0 B.T)
    (hs : s ∈ Icc 0 B.T) :
    ‖(h.walk B L X p x t).2 - (h.walk B L X p x s).2‖ ≤ L.bound*|t-s| := by
  let z := h.plant B L X p x
  let F : RoughLeg (B.interval) L.value 0 :=
    RoughLeg.ofSpatialFlow L (B.zero) integrableOn_zero z
  rw [h.walk_free m,h.walk_free m,NewtonI.Lag.move_at (wide ht),NewtonI.Lag.move_at (wide hs)]
  change ‖F.v t-F.v s‖ ≤ _
  rw [F.v_equation _ (wide hs) _ (wide ht)]
  simp only [Pi.zero_apply,add_zero]
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    (fun _ _ => L.value_bound _ _)
end Pivot

end
end NewtonI.Chord
