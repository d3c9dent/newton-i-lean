import NewtonI.Chord.Expansion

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

def insert (m : h.free v) (j : RoughPin) (Y : Pair) (π : PinsLeft h.slot) (q : RoughPin) : Input h.slot :=
  (j,Y,Function.update π (ticket h v m) q)

include m
lemma inserted (j : RoughPin) (Y : Pair) (π : PinsLeft h.slot) (q : RoughPin) :
    h.bundle (insert h m j Y π q) (h.idx v) = q := by
  let d := ticket h v m
  exact (merge_other _ _ _ d).trans (Function.update_self ..)

lemma agree (q q' : RoughPin) :
    Same h v (h.bundle (insert h m j Y π q)) (h.bundle (insert h m j Y π q')) := by
  intro i b
  by_cases y : i = h.slot
  · rw [y,Frame.bundle,Frame.bundle,merge_same,merge_same];rfl
  let l : Others h.slot := ⟨i,y⟩
  have u : l ≠ ticket h v m := fun e => b (congrArg Subtype.val e)
  exact (merge_other _ _ _ l).trans ((Function.update_of_ne u ..).trans
    ((Function.update_of_ne u ..).symm.trans (merge_other _ _ _ l).symm))

lemma unchanged (f : Quiet h v y) (q q' : RoughPin) (t : ℝ) :
    curve h B π₀ L mode (insert h m j Y π q) y t =
      curve h B π₀ L mode (insert h m j Y π q') y t :=
  f.walk h (agree h m q q') t

lemma same_times (b : h.free x) (u v' : R3) :
    tick h (h.bundle (insert h m j Y π (s,z₁,u))) x =
      tick h (h.bundle (insert h m j Y π (s,z₁,v'))) x := by
  refine (fixedTime h m b (agree h m (s,z₁,u) (s,z₁,v')) ?_).1
  rw [tick,tick,inserted,inserted]

lemma align (b : h.free x) (z u : R3)
    (e : Open h B δ (h.bundle (insert h m j Y π (s,z₁,z))) v x) :
    Open h B δ (h.bundle (insert h m j Y π (s,z₁,u))) v x := by
  unfold Open at *
  rw [same_times h m b u z,same_times h m m u z]
  exact e
end Pivot

end
end NewtonI.Chord

