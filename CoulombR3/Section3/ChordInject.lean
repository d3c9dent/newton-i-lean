import CoulombR3.Section3.ChordExpansion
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
    curve h r B U L n mode (insert h m j Y π q) y t =
      curve h r B U L n mode (insert h m j Y π q') y t :=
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
end CoulombR3.Section3.OneChord
