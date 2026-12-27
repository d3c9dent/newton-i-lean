import CoulombR3.Section3.ChordWatch
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.OneChord
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread Anchor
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


variable {a₀ ρ ρ₀ t₁ t₂ c₀ : ℝ}

variable {T a₁ F₁ d₁ d₂ p₁' m₁ τ₁ δ u₁ α₁ : ℝ}
  {i₀ i₁ : Fin n} {x y u v w : V} {j₁ j₂ : I} {p p' : I → RoughPin}
  {X : ℝ → Pair} {z₁ z₂' : R3} {mode : Bool}
  {ν₁ : I → Measure RoughPin} {ξ : I}

namespace Pivot
variable (h : Frame D I)

variable {j : RoughPin} {π : PinsLeft h.slot} {o : Input h.slot}

def fly (L : RoughSpatialField) (hs : s ∈ Kick.span B) :=
  (L.flow hs (g:=fun _ => 0) integrableOn_zero).atPhase
lemma restart (m : h.free v) (hs : s ∈ Kick.span B) (ht : t ∈ Kick.span B) :
    h.walk B L X p v t = fly L hs (h.walk B L X p v s) t := by
  rw [h.walk_free m,h.walk_free m,Lag.move_at ht,Lag.move_at hs,fly,
    L.flow_restart (Kick.zero B) hs ht integrableOn_zero]

def offset (p : I → RoughPin) (v x : V) :=
  if x = v then 0 else h.direct (h.idx x) (p (h.idx x)).2

lemma fixedTime (m : h.free v) (b : h.free x) (e : Same h v p p')
    (t : tick h p v = tick h p' v) :
    tick h p x = tick h p' x ∧ offset h p v x = offset h p' v x := by
  by_cases u : x = v
  · subst x;simp [offset,t]
  simp only [offset,tick,e _ (diff h b m u),and_self]

lemma representation (m : h.free v) (b : h.free x) (edge : x = v ∨ h.pred x = v)
    (hs : tick h p v ∈ Kick.span B) (hm : tick h p x ∈ Kick.span B)
    (ht : t ∈ Kick.span B) :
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
end CoulombR3.Section3.OneChord
