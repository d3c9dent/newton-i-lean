import NewtonI.Chord.Inject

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

namespace Pivot
variable (h : Frame D I)

variable {j : RoughPin} {π : PinsLeft h.slot} {o : Input h.slot}

variable {Y : Pair} {q₁ : PinsLeft h.slot} (m : h.free v)

def cost (W : ℝ) := 8 * (257 * unitBallVolumeR3) * ((2 + 2 * W) / (1/3))^2

include m in
lemma fibre (pn : 0 < (n:ℝ)) (field : RoughShortField L B.Tbar B.T) (fine : Fine L B δ)
    (pw : 0 ≤ W) (pos : 0 < d₂) (le : d₂ ≤ d₁) (R : ℝ) (j : RoughPin) (Y : Pair)
    (π : PinsLeft h.slot) (s : ℝ) (z₁ : R3) :
    roughPinVelocityLaw R {u | insert h m j Y π (s,z₁,u) ∈
        watch h B π₀ L mode W δ d₁ d₂ v x y} ≤ ENNReal.ofReal (cost W * (d₂/d₁)) := by
  let O (u : R3) := insert h m j Y π (s,z₁,u)
  let E := {u | O u ∈ watch h B π₀ L mode W δ d₁ d₂ v x y}
  change roughPinVelocityLaw R E ≤ _
  rcases E.eq_empty_or_nonempty with e|⟨a,ha⟩
  · rw [e,measure_empty]; exact bot_le
  obtain ⟨⟨⟨_,fy⟩,b,edge⟩,ok,_,my,_⟩ := ha
  let C := fun u => curve h B π₀ L mode (O u)
  let J := {t | t ∈ Icc 0 B.T ∧ |t-tick h (h.bundle (O a)) x| ≤ allowance δ v x}
  refine (measure_mono ?_).trans (roughPin_restricted_hit (R:=R) (S:=E)
    (X:=fun u t => (C u x t).1) (Z:=fun t => (C a y t).1) (I:=J)
    (a:=s) pos le (by norm_num : (0 : ℝ) < 1/3) pw ?_ ?_ ?_)
  · intro u hu
    refine ⟨hu,?_⟩
    obtain ⟨_,_,_,_,t,ht,near,gap,last⟩ := hu
    refine ⟨t,⟨ht,?_⟩,?_,?_⟩
    · rw [←same_times h m b u a]; exact last
    · rw [tick,inserted] at gap; exact gap
    · change ‖(C u x t).1 - (curve h B π₀ L mode (insert h m j Y π (s,z₁,a)) y t).1‖ ≤ d₂
      rw [unchanged h m fy _ (s,z₁,u)]
      exact near
  · intro u w t ht
    exact expansion h field fine m b edge (agree h m (s,z₁,u) (s,z₁,w))
      (inserted h m j Y π _) (inserted h m j Y π _) (align h m b a u ok) ht.1
      (by rw [same_times h m b u a]; exact ht.2)
  · intro u hu t ht s hs
    exact gentle h π₀ pn hu.2.2.1 t ht.1 s hs.1
  · intro t ht s hs
    exact gentle h π₀ pn my t ht.1 s hs.1
end Pivot

end
end NewtonI.Chord

