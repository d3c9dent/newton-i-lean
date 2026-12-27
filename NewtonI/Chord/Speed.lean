import NewtonI.Chord.Choice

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
structure Pilot (B : Coarse.Kit) (n : ℕ) where
  space : Cover.Family
  count : space.n = n
  time : space.T = B.T
  D₀ : ℝ
  fixed : Bool
  safe : 0 < radius space.n D₀ fixed

namespace Pivot
variable (h : Frame D I)

def Limited (B : Coarse.Kit) (W : ℝ) (Z : ℝ → PhasePoint) :=
  ∀ t ∈ B.interval, ‖(Z t).2‖ ≤ W
def Gentle (B : Coarse.Kit) (W : ℝ) (Z : ℝ → PhasePoint) :=
  ∀ t ∈ Icc 0 B.T, ∀ s ∈ Icc 0 B.T, ‖(Z t).1-(Z s).1‖ ≤ W*|t-s|

lemma wide (ht : t ∈ Icc 0 B.T) : t ∈ B.interval :=
  ⟨by linarith [ht.1,B.early],ht.2⟩

lemma moves (z : PhasePoint) (bd : Limited B W (fun s => NewtonI.Lag.move B L s z)) :
    Gentle B W (fun s => NewtonI.Lag.move B L s z) := by
  intro t ht s hs
  dsimp only
  rw [NewtonI.Lag.move_at (wide ht),NewtonI.Lag.move_at (wide hs)]
  refine L.position_speed (B.zero) (f:=fun _ => 0) integrableOn_zero z
    ?_ ⟨t,wide ht⟩ ⟨s,wide hs⟩
  intro t ht
  simpa only [NewtonI.Lag.move_at ht] using bd t ht

attribute [local instance high] smulPair smulPhase
lemma run_deriv {F : NewtonBackground} (pn : 0 < N) (ht : t ∈ Icc 0 F.T) (R s : ℝ) (z : Pair) (pr : 0 < R) :
    let Y := NewtonI.Anchor.run F N R s z
    HasDerivAt (fun u => (Y u).1.1) (Y t).1.2 t ∧
      HasDerivAt (fun u => (Y u).2.1) (Y t).2.2 t := by
  have d := (truncate pn pr).deriv s z ht
  have a := (ContinuousLinearMap.fst ℝ PhasePoint PhasePoint).hasFDerivAt.comp_hasDerivAt t d
  have b := (ContinuousLinearMap.snd ℝ PhasePoint PhasePoint).hasFDerivAt.comp_hasDerivAt t d
  simp only [NewtonI.Anchor.run,dite_eq_left (And.intro pn pr)]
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

lemma gentle {z : Pair} (u : Pilot B n) (pn : 0 < (n:ℝ))
    (bd : Limited B W (h.walk B L (followAt u.space u.D₀ u.fixed s z) p x)) :
    Gentle B W (h.walk B L (followAt u.space u.D₀ u.fixed s z) p x) := by
  have hx (t : ℝ) (ht : t ∈ Icc 0 B.T) : t ∈ Icc 0 u.space.D.B.T := by
    change t ∈ Icc 0 u.space.T
    rwa [u.time]
  have hp : 0 < (u.space.n:ℝ) := by rwa [u.count]
  by_cases a : x = h.left
  · subst x
    rw [show h.walk B L (followAt u.space u.D₀ u.fixed s z) p h.left = fun t => (followAt u.space u.D₀ u.fixed s z t).1 from funext fun _ => h.walk_left ..] at bd ⊢
    exact pair_motion (Y:=fun t => (NewtonI.Anchor.run u.space.D.B u.space.n (radius u.space.n u.D₀ u.fixed) s z t).1) bd
      (fun t ht => congrArg Prod.fst (follow_eq (hx t ht) _ _ _ _))
      (fun t ht => (run_deriv hp (hx t ht) _ s z u.safe).1)
  by_cases b : x = h.right
  · subst x
    rw [show h.walk B L (followAt u.space u.D₀ u.fixed s z) p h.right = fun t => (followAt u.space u.D₀ u.fixed s z t).2 from funext fun _ => h.walk_right ..] at bd ⊢
    exact pair_motion (Y:=fun t => (NewtonI.Anchor.run u.space.D.B u.space.n (radius u.space.n u.D₀ u.fixed) s z t).2) bd
      (fun t ht => congrArg Prod.snd (follow_eq (hx t ht) _ _ _ _))
      (fun t ht => (run_deriv hp (hx t ht) _ s z u.safe).2)
  have g : h.free x := ⟨a,b⟩
  have d : h.walk B L (followAt u.space u.D₀ u.fixed s z) p x = fun t =>
      NewtonI.Lag.move B L t (h.plant B L (followAt u.space u.D₀ u.fixed s z) p x) := funext fun _ => h.walk_free g ..
  rw [d] at bd ⊢
  exact moves _ bd
end Pivot

end
end NewtonI.Chord
