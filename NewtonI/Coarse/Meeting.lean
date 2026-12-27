import NewtonI.Coarse.Linear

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

open Reduction
variable {z₂ : Phases (Ed q) × PhasePoint}
  {F₁ : H.verts → ℝ → R3}
  {Y₁ : ∀ y, RoughLeg B.interval D.value (F₁ y)}
  {data : RoughFieldData B.Tbar B.T}
  {W Z : ℝ}
variable (r₁ : View P ch Mp C₀ B p l q x d o v t₀ use z₂)
variable (run₁ : Played B P x o v z₂ D F₁ Y₁ Z ((lay p l q v t₀).anchor x))

variable (rel : Relates P B bg v) (c₀ : Bounds bg h₀ C₀ A.n B D)
  (h : Marks P o σ) (fit : IndexFit o v z₂ g)
include r₁ rel run₁ in
lemma Played.radii (a b : H.verts) (hs : s ∈ P.P.J) :
    ‖P.P.X a s-P.P.X b s‖ ≤ ‖(Y₁ a).x s - (Y₁ b).x s‖+2*brush P.N ∧
    ‖(Y₁ a).x s - (Y₁ b).x s‖ ≤ ‖P.P.X a s-P.P.X b s‖+2*brush P.N := by
  exact split_dist
    ((norm_fst_le _).trans ((Played.close r₁ run₁ rel.big a hs).trans (brush_ge P.one)))
    ((norm_fst_le _).trans ((Played.close r₁ run₁ rel.big b hs).trans (brush_ge P.one)))

include r₁ rel run₁ c₀ in
lemma Played.meet (u : Live P a₁ b₁) :
    ∃ t ∈ P.P.J, ‖(Y₁ a₁).x t - (Y₁ b₁).x t‖ ≤ B.C * brush P.N := by
  obtain ⟨t,hs,d⟩ := reach_radius r₁.ready.stop r₁.tr u
  refine ⟨t,hs,(Played.radii r₁ run₁ rel a₁ b₁ hs).2.trans ?_⟩
  have k := d.trans ((under P.one).trans (brush_ge P.one))
  have f : 3 ≤ B.C := (absorb P.one
    (rel.big.fixed (by norm_num) (by norm_num)) (by decide)).trans c₀.c
  linarith only [k,mul_le_mul_of_nonneg_right f (brush_pos P.one).le]

include r₁ rel run₁ c₀ h fit in
lemma Played.apart (away : Away o x) (tree : q.tree.IsTree) (a b : H.verts)
    (m : roughChild q.tree tree x (flags σ) a b) (hs : s ∈ P.P.J) :
    B.U.speed (g b)*|s-(g b).1| ≤ B.C * ‖(Y₁ a).x s-(Y₁ b).x s‖ + B.C * brush P.N := by
  obtain ⟨k,e,t⟩ := m
  obtain ⟨j,rfl,rfl⟩ := away.link tree k e
  rw [fit]
  have z := rel.big
  have v₁ := (z.fixed (a:=4) (by norm_num) (by norm_num)).mul ((z.unit z.xp.le le_rfl).pow 2)
  have a₀ := (absorb P.one v₁ (by decide)).trans c₀.c
  have b₀ := (absorb P.one (v₁.mul (z.fixed (a:=2) (by norm_num) (by norm_num))) (by decide)).trans c₀.c
  apply (r₁.separation rel c₀ (h.heavy t.symm) hs).trans
  refine (mul_le_mul_of_nonneg_left
    (Played.radii r₁ run₁ rel _ _ hs).1 v₁.nonneg).trans ?_
  rw [mul_add,←mul_assoc _ 2]
  exact add_le_add (mul_le_mul_of_nonneg_right a₀ (norm_nonneg _))
    (mul_le_mul_of_nonneg_right b₀ (brush_pos P.one).le)

end
end NewtonI.Coarse
