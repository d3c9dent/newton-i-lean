import CoulombR3.Section3.ChordInject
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

variable {Y : Pair} {q₁ : PinsLeft h.slot} (m : h.free v)

def cost (W : ℝ) := 8 * (257 * unitBallVolumeR3) * ((2 + 2 * W) / (1/3))^2

include m in
lemma fibre (pn : 0 < (n:ℝ)) (field : RoughShortField L B.Tbar B.T) (fine : Fine L B δ)
    (pw : 0 ≤ W) (pos : 0 < d₂) (le : d₂ ≤ d₁) (R : ℝ) (j : RoughPin) (Y : Pair)
    (π : PinsLeft h.slot) (s : ℝ) (z₁ : R3) :
    roughPinVelocityLaw R {u | insert h m j Y π (s,z₁,u) ∈
        watch h r B U L n mode W δ d₁ d₂ v x y} ≤ ENNReal.ofReal (cost W * (d₂/d₁)) := by
  let O (u : R3) := insert h m j Y π (s,z₁,u)
  let E := {u | O u ∈ watch h r B U L n mode W δ d₁ d₂ v x y}
  change roughPinVelocityLaw R E ≤ _
  rcases E.eq_empty_or_nonempty with e|⟨a,ha⟩
  · rw [e,measure_empty]; exact bot_le
  obtain ⟨⟨⟨_,fy⟩,b,edge⟩,ok,_,my,_⟩ := ha
  let C := fun u => curve h r B U L n mode (O u)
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
    · change ‖(C u x t).1 - (curve h r B U L n mode (insert h m j Y π (s,z₁,a)) y t).1‖ ≤ d₂
      rw [unchanged h m fy _ (s,z₁,u)]
      exact near
  · intro u w t ht
    exact expansion h field fine m b edge (agree h m (s,z₁,u) (s,z₁,w))
      (inserted h m j Y π _) (inserted h m j Y π _) (align h m b a u ok) ht.1
      (by rw [same_times h m b u a]; exact ht.2)
  · intro u hu t ht s hs
    exact gentle h pn hu.2.2.1 t ht.1 s hs.1
  · intro t ht s hs
    exact gentle h pn my t ht.1 s hs.1
end Pivot

end
end CoulombR3.Section3.OneChord
