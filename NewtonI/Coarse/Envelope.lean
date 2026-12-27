import NewtonI.Coarse.Playing

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Coarse
noncomputable section
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6600
set_option synthInstance.maxHeartbeats 95000
open TreeVolume CoulombR3.Section3.Coordinates CoulombR3.Section3.Coordinates.Range
open Reduction.Blocks Replay
attribute [local instance high] Replay.liveEq

open NewtonI.Particles Physical Physical.Trial
open NewtonI.Coordinates NewtonI.Tree Physical.PinLedger Physical.SyncPin Timing
open NewtonI.Tree.PriceData
variable {A : Cover.Family} {P Q : Trial A}
  {bg : Physical.Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y z : H.verts} {d a s C G K : ℝ} {L : Layout H.verts}
  {v : Times q} {o : Orientation q} {use : Set (Ed q)}
  {w : FixedLabels p} {tag : Set (Ed q)} {B : Kit}
  {j : Ed q} {e : Edge A.n} {i i₀ i₁ : Fin A.n} {t : ℝ}
  {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
  {g : H.verts → RoughPin} {D : RoughSpatialField} {z₃ : PhasePoint}
  {a₁ b₁ y₁ y₂ : H.verts}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size

variable {z₂ : Phases (Ed q) × PhasePoint}
  {F₁ : H.verts → ℝ → R3}
  {Y₁ : ∀ y, RoughLeg B.interval D.value (F₁ y)}
  {data : RoughFieldData B.Tbar B.T}
  {W Z : ℝ}
open Rough
structure Bounds (bg : Physical.Background) {err : ℝ} (h : 0 < err) (C₀ : ℝ)
    (n : ℕ) (B : Kit) (D : RoughSpatialField) : Prop where
  rad : rangeX bg h ≤ allowance bg n
  vel : ceilingV bg h + Real.sqrt C₀ ≤ allowance bg n
  field : D.bound ≤ allowance bg n
  c : Rough.cap n ≤ B.C
  r : Rough.cap n ≤ B.R
  m : bg.M ≤ allowance bg n

lemma source_speed {f : ℝ → R3} (Y : RoughLeg B.interval D.value f)
    (u : Source P i Z f) (h : B.T ≤ 1) (hs : s ∈ B.interval) :
    ‖Y.v s‖ ≤ ‖Y.v 0‖ + D.bound + Z := by
  have z := Y.v_equation _ B.zero _ hs
  rw [intervalIntegral.integral_add (Y.field_integrable _ B.zero _ hs) u.int.intervalIntegrable] at z
  have c : ‖∫ t in (0:ℝ)..s, D.value t (Y.x t)‖ ≤ D.bound := by
    have b : |s-0| ≤ 1 := by
      rw [sub_zero,abs_le]
      constructor <;> linarith only [hs.1,hs.2,B.span,h]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const (fun r _ =>
      D.value_bound r (Y.x r))).trans (mul_le_of_le_one_right D.bound_nonneg b)
  have d : ‖∫ t in (0:ℝ)..s, f t‖ ≤ Z :=
    intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
      ((setIntegral_le_integral u.int.norm (Eventually.of_forall fun _ => norm_nonneg _)).trans u.mass)
  have k := norm_le_norm_sub_add (Y.v s) (Y.v 0)
  rw [z] at k
  exact k.trans ((add_le_add ((norm_add_le ..).trans (add_le_add c d)) le_rfl).trans_eq (by ring))

namespace View
variable (r₁ : View P ch Mp C₀ B p l q x d o v t₀ use z₂)
variable (rel : Relates P B bg v) (c₀ : Bounds bg h₀ C₀ A.n B D)
include r₁ rel c₀

lemma bounded (y : H.verts) {t : ℝ} (ht : t ∈ P.P.J) :
    ‖P.P.z t y‖ ≤ allowance bg A.n^2 := by
  have h := rel.big
  obtain ⟨a,b⟩ := rootrange r₁.ready.toPrefixOK r₁.matchA r₁.setup.cut r₁.light ht y
  rw [Prod.norm_def]
  refine max_le ((a.trans c₀.rad).trans (le_self_pow₀ h.up (by decide))) (b.trans ?_)
  rw [rangeV,sq]
  have y₀ := (Real.rpow_le_rpow_of_exponent_le P.one
    (show dg bg err / 2 ≤ df bg err by linarith only [df_pos bg h₀,dg_df bg h₀])).trans
      (depth_le r₁.ready.choice)
  exact mul_le_mul c₀.vel y₀ (Real.rpow_nonneg P.nn.le _) h.xp.le

lemma pin_vel (j : Ed q) : ‖(z₂.1 j).2‖ ≤ B.R := by
  have h := rel.big
  have u : ‖(z₂.1 j).2 - (Tree.actual o v P j).2‖ ≤ 2 :=
    (norm_snd_le (z₂.1 j-Tree.actual o v P j)).trans
      ((r₁.crossing j).trans (mul_le_of_le_one_right (by norm_num)
        (Real.rpow_le_one_of_one_le_of_nonpos P.one (by norm_num))))
  have k := (r₁.timing j).2
  have a : ‖(Tree.actual o v P j).2‖ ≤ allowance bg A.n^2+allowance bg A.n^2 :=
    (norm_sub_le ..).trans (add_le_add
      ((norm_snd_le _).trans (r₁.bounded rel c₀ (o.child j) k))
      ((norm_snd_le _).trans (r₁.bounded rel c₀ (o.father j) k)))
  have X := (h.unit h.xp.le le_rfl).pow 2
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add u a).trans
    ((absorb P.one ((h.fixed (by norm_num) (by norm_num)).add (X.add X)) (by decide)).trans c₀.r))
end View

end
end NewtonI.Coarse

