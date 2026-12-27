import CoulombR3.Section3.ChordChoice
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

def Limited (B : ExtendedBackground) (W : ℝ) (Z : ℝ → PhasePoint) :=
  ∀ t ∈ Kick.span B, ‖(Z t).2‖ ≤ W
def Gentle (B : ExtendedBackground) (W : ℝ) (Z : ℝ → PhasePoint) :=
  ∀ t ∈ Icc 0 B.T, ∀ s ∈ Icc 0 B.T, ‖(Z t).1-(Z s).1‖ ≤ W*|t-s|

lemma wide (ht : t ∈ Icc 0 B.T) : t ∈ Kick.span B :=
  ⟨by linarith [ht.1,B.hTbar],ht.2⟩

lemma moves (z : PhasePoint) (bd : Limited B W (fun s => Lag.move B L s z)) :
    Gentle B W (fun s => Lag.move B L s z) := by
  intro t ht s hs
  dsimp only
  rw [Lag.move_at (wide ht),Lag.move_at (wide hs)]
  refine L.position_speed (Kick.zero B) (f:=fun _ => 0) integrableOn_zero z
    ?_ ⟨t,wide ht⟩ ⟨s,wide hs⟩
  intro t ht
  simpa only [Lag.move_at ht] using bd t ht

attribute [local instance high] smulPair smulPhase
lemma run_deriv (pn : 0 < N) (ht : t ∈ Icc 0 B.T) (R s : ℝ) (z : Pair) :
    let Y := Anchor.run B N R s z
    HasDerivAt (fun u => (Y u).1.1) (Y t).1.2 t ∧
      HasDerivAt (fun u => (Y u).2.1) (Y t).2.2 t := by
  have d := (truncate pn (th_pos B pn R)).deriv s z ht
  have a := (ContinuousLinearMap.fst ℝ PhasePoint PhasePoint).hasFDerivAt.comp_hasDerivAt t d
  have b := (ContinuousLinearMap.snd ℝ PhasePoint PhasePoint).hasFDerivAt.comp_hasDerivAt t d
  simp only [Anchor.run,dite_eq_left pn]
  exact ⟨(ContinuousLinearMap.fst ℝ R3 R3).hasFDerivAt.comp_hasDerivAt t a,
    (ContinuousLinearMap.fst ℝ R3 R3).hasFDerivAt.comp_hasDerivAt t b⟩

lemma pair_motion {Z Y : ℝ → PhasePoint} (bd : Limited B W Z)
    (eq : ∀ t ∈ Icc 0 B.T, Z t = Y t)
    (d : ∀ t ∈ Icc 0 B.T, HasDerivAt (fun s => (Y s).1) (Y t).2 t) : Gentle B W Z := by
  intro t ht s hs
  rw [eq _ ht,eq _ hs]
  have m := (convex_Icc (0:ℝ) B.T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun t => (Y t).1) (f':=fun t => (Y t).2)
    (fun t h => (d t h).hasDerivWithinAt)
    (fun t h => by rw [←eq t h]; exact bd _ (wide h)) hs ht
  exact m

lemma gentle {z : Pair} (pn : 0 < N)
    (bd : Limited B W (h.walk B L (follow B N R s z) p x)) :
    Gentle B W (h.walk B L (follow B N R s z) p x) := by
  by_cases a : x = h.left
  · subst x
    rw [show h.walk B L (follow B N R s z) p h.left = fun t => (follow B N R s z t).1 from funext fun _ => h.walk_left ..] at bd ⊢
    exact pair_motion (Y:=fun t => (Anchor.run B N R s z t).1) bd
      (fun t ht => congrArg Prod.fst (follow_eq ht _ _ _ _))
      (fun t ht => (run_deriv pn ht R s z).1)
  by_cases b : x = h.right
  · subst x
    rw [show h.walk B L (follow B N R s z) p h.right = fun t => (follow B N R s z t).2 from funext fun _ => h.walk_right ..] at bd ⊢
    exact pair_motion (Y:=fun t => (Anchor.run B N R s z t).2) bd
      (fun t ht => congrArg Prod.snd (follow_eq ht _ _ _ _))
      (fun t ht => (run_deriv pn ht R s z).2)
  have g : h.free x := ⟨a,b⟩
  have d : h.walk B L (follow B N R s z) p x = fun t =>
      Lag.move B L t (h.plant B L (follow B N R s z) p x) := funext fun _ => h.walk_free g ..
  rw [d] at bd ⊢
  exact moves _ bd
end Pivot

end
end CoulombR3.Section3.OneChord
