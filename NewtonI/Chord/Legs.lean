import NewtonI.Chord.Watch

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
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ : ℝ} {w : V}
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
  {ρ ρ₀ bM H₁ D₁ δ₁ τ Δ O : ℝ} {x : V} {fixed mode : Bool}


open TreeVolume.Kick (cast_sub)
open CoulombR3.Section3.Anchor (Input PinsLeft Others rest merge merge_same merge_other merge_m)
variable {T a₁ F₁ d₁ d₂ p₁' m₁ τ₁ δ u₁ α₁ : ℝ}
  {i₀ i₁ : Fin A.n} {p' : I → RoughPin}
  {X : ℝ → Pair} {z₁ z₂' : R3} 
  {ν₁ : I → Measure RoughPin} {ξ : I} {c₀ t₁ t₂ : ℝ}
variable {π₀ : Pilot B n} [Short B]

namespace Pivot
variable (h : Frame D I)

variable {j : RoughPin} {π : PinsLeft h.slot} {o : Input h.slot}

def fly (L : RoughSpatialField) (hs : s ∈ B.interval) :=
  (L.flow hs (g:=fun _ => 0) integrableOn_zero).atPhase
lemma restart (m : h.free v) (hs : s ∈ B.interval) (ht : t ∈ B.interval) :
    h.walk B L X p v t = fly L hs (h.walk B L X p v s) t := by
  rw [h.walk_free m,h.walk_free m,NewtonI.Lag.move_at ht,NewtonI.Lag.move_at hs,fly,
    L.flow_restart (B.zero) hs ht integrableOn_zero]

def offset (p : I → RoughPin) (v x : V) :=
  if x = v then 0 else h.direct (h.idx x) (p (h.idx x)).2

lemma fixedTime (m : h.free v) (b : h.free x) (e : Same h v p p')
    (t : tick h p v = tick h p' v) :
    tick h p x = tick h p' x ∧ offset h p v x = offset h p' v x := by
  by_cases u : x = v
  · subst x;simp [offset,t]
  simp only [offset,tick,e _ (diff h b m u),and_self]

lemma representation (m : h.free v) (b : h.free x) (edge : x = v ∨ h.pred x = v)
    (hs : tick h p v ∈ B.interval) (hm : tick h p x ∈ B.interval)
    (ht : t ∈ B.interval) :
    h.walk B L X p x t =
      fly L hm (fly L hs (h.walk B L X p (h.pred v) (tick h p v) +
        h.direct (h.idx v) (p (h.idx v)).2) (tick h p x) + offset h p v x) t := by
  have a : h.walk B L X p v (tick h p v) = h.walk B L X p (h.pred v) (tick h p v) +
        h.direct (h.idx v) (p (h.idx v)).2 := h.step m B L X p
  rw [restart h b hm ht,←a,←restart h m hs hm,offset]
  by_cases g : x = v
  · subst v;simp
  rw [ite_eq_right g]
  have u : h.walk B L X p x (tick h p x) = h.walk B L X p (h.pred x) (tick h p x) +
        h.direct (h.idx x) (p (h.idx x)).2 := h.step b B L X p
  rw [u,edge.resolve_left g]

lemma spatial (i : I) (z : R3) (u v : R3) :
    (h.direct i (z,u)).1 = (h.direct i (z,v)).1 ∧
    ‖(h.direct i (z,u)).2 - (h.direct i (z,v)).2‖ = ‖u-v‖ := by
  unfold Frame.direct
  split;exact ⟨rfl,rfl⟩
  simp only [Prod.fst_neg,Prod.snd_neg,true_and,neg_sub_neg,norm_sub_rev v]
end Pivot

end
end NewtonI.Chord
