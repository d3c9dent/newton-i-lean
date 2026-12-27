import CoulombR3.Section3.SpreadDiscrepancy
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Spread
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}

variable {pair : a.J.verts × a.J.verts} (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)

variable (l₀ : p₁.Lives B U bM d Z A k b hn hc t₀)
    (rel : p₁.RelationAt P (project a.q t₀) z₂) (c : clear a)

def Tame (p₁ : Seat a) (P : GroupSystem n) (B : ExtendedBackground) (L : RoughSpatialField)
    (t₀ : Pins.Times n) (z₂ : Phases (Ed a.q) × PhasePoint) (W : ℝ) :=
  ∀ y, ∀ t ∈ Icc (-B.Tbar) P.t₁, ‖discrepancy p₁ P B L t₀ z₂ y t‖ ≤ W

variable (field : Kick.Field B L) (ap : 0 < A) (g : loose a pair)
    (sm : Fintype.card a.J.verts ≤ l) (wn : 0 ≤ W)
    (tame : Tame p₁ P B L t₀ z₂ W)
    (room : BridgeRoom a B A hn hc pair (W*spread a t₀ pair))

include vc l₀ rel c field ap g sm wn tame room
theorem closespread (ht : t₀ (side a pair) ∈ Icc (-B.Tbar) P.t₁) :
    ‖(discrepancy p₁ P B L t₀ z₂ pair.1 (t₀ (side a pair))).1 -
      (discrepancy p₁ P B L t₀ z₂ pair.2 (t₀ (side a pair))).1‖ ≤
      (3*l+2)*W*spread a t₀ pair := by
  have o := l₀.realizes vc
  let f (y : a.J.verts) (s : ℝ) := (discrepancy p₁ P B L t₀ z₂ y s).1
  let t := t₀ (side a pair)
  let b := W*spread a t₀ pair
  have bn : 0 ≤ b := mul_nonneg wn (width_nn ..)
  have d (y : a.J.verts) (s : ℝ) (hs : s ∈ Icc (-B.Tbar) P.t₁)
      (m : |t-s| ≤ spread a t₀ pair) : ‖f y t - f y s‖ ≤ b :=
    (sliding (Y₀:=ray B L (localPins a (project a.q t₀) z₂) a.twigs a.entry
      (rootAt p₁ (project a.q t₀)) z₂.2 y)
      (i₀:=code a y) o.physical_copy o.ends field (tame y) hs ht).trans
        (mul_le_mul_of_nonneg_left m wn)
  have r₁ : ∀ y z, s(y,z) ∈ (treePath _ a.twigs pair.1 pair.2).edges →
      ‖f y t - f z t‖ ≤ b+b+b := by
    refine orient_step (f:=fun y => f y t) (o:=a.entry) (tree:=a.twigs)
      (u:=pair.1) (v:=pair.2) ?_
    intro y h m
    obtain ⟨s,hs,i,e⟩ := discrepancy_at vc l₀ rel c ap g room bn y h m
    exact step_close (d y s hs i) (d _ s hs i) ((norm_fst_le _).trans e)
  have u := cable _ _ r₁
  rw [treePath_length] at u
  have lt : (↑((twig a.q a.J).dist pair.1 pair.2) : ℝ) ≤ l :=
    by exact_mod_cast (path_short a.twigs pair.1 pair.2).le.trans sm
  refine u.trans ((mul_le_mul_of_nonneg_right lt (by positivity : 0 ≤ b+b+b)).trans ?_)
  rw [mul_assoc,show W * spread a t₀ pair = b from rfl]
  linarith

end
end CoulombR3.Section3.Spread
