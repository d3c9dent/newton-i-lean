import NewtonI.Coarse.Near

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
lemma physicalW (P : Trial A) (o : Orientation q) (j : Ed q) :
    P.G.w (physicalEdge P q j) = P.w (o.child j) (o.father j) := by
  change P.eventW (TreeVolume.label q j) = _
  rw [oriented_key o,P.event_pair (o.ne j)]

lemma clock_le (ht : t ∈ edgeSupport P e) :
    |min t 0| * (P.G.path e).q (max t 0) ≤ (P.G.path e).r (max t 0) := by
  rcases le_total t 0 with d|d
  · rw [min_eq_left d,max_eq_right d,abs_of_nonpos d]
    exact (le_div_iff₀ (P.G.QQ e)).mp ((neg_le.mp ht.1).trans (min_le_right ..))
  rw [min_eq_right d,abs_zero,zero_mul]
  exact ((P.G.path e).rad _ (⟨le_max_right ..,max_le ht.2 P.P.origin⟩)).le

namespace View
variable (r₁ : View P ch Mp C₀ B p l q x d o v t₀ use z₂)
include r₁

lemma cost_le : P.C ≤ allowance bg A.n :=
  (Local.Edges.common_large P.unit_C).trans
    ((P.pin_K_bound (matches_profile r₁.matchA) A.large).trans (paid r₁.ready.choice))

lemma moved_pin (j : Ed q) :
    ‖(Tree.actual o v P j).1‖ ≤ (1+P.C) * (P.G.path (physicalEdge P q j)).r (max (v j) 0) := by
  let e := physicalEdge P q j
  let b := max (v j) 0
  let z := P.P.z b (o.child j)-P.P.z b (o.father j)
  have p : ‖z.1‖ = (P.G.path e).r b := by
    have y := edge_rad (v:=v) P o j
    rw [Tree.actual,Restore.segment,pre_cast] at y
    exact y
  have a : ‖z.2‖ ≤ P.C * (P.G.path e).q b :=
    (edge_speed (v:=v) P o j).le.trans
      (speed_scale r₁.ready.stop r₁.tr r₁.light e (r₁.timing j).2)
  have s : ‖min (v j) 0 • z.2‖ ≤ P.C * (P.G.path e).r b := by
    rw [norm_smul,Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_left a (abs_nonneg _)).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (clock_le (edge_horizon r₁.scheme.toFrame r₁.ready j)) P.pos_C.le
  rw [add_mul,one_mul]
  exact (norm_add_le z.1 _).trans (add_le_add p.le s)

lemma shifted (rel : Relates P B bg v) (c₀ : Bounds bg h₀ C₀ A.n B D)
    (a : Live P (o.child j) (o.father j)) (k : v j ∉ P.pointBad (physicalEdge P q j) (d2 bg)) :
    ‖(z₂.1 j).1‖ ≤ B.C * brush P.N := by
  have h : P.N^(-alpha0) ≤ P.G.w (physicalEdge P q j) := by rw [physicalW P o];exact a
  have k₁ := test_radius h (edge_horizon r₁.scheme.toFrame r₁.ready j) k
  have a₁ := (r₁.moved_pin j).trans (mul_le_mul_of_nonneg_left
    (k₁.trans ((under P.one).trans (brush_ge P.one))) (by linarith only [P.unit_C]))
  have z := rel.big
  have v₁ := (z.fixed (a:=2) (by norm_num) (by norm_num)).add
    ((z.fixed zero_le_one (by norm_num)).add (z.unit P.pos_C.le r₁.cost_le))
  have w : slip P.N ≤ brush P.N :=
    (Real.rpow_le_rpow_of_exponent_le P.one (by norm_num)).trans (brush_ge P.one)
  have b : ‖(z₂.1 j).1 - (Tree.actual o v P j).1‖ ≤ 2 * brush P.N :=
    (norm_fst_le (z₂.1 j-Tree.actual o v P j)).trans ((r₁.crossing j).trans
      (mul_le_mul_of_nonneg_left w (by norm_num)))
  apply (norm_le_norm_sub_add _ (Tree.actual o v P j).1).trans
  apply (add_le_add b a₁).trans
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right ((absorb P.one v₁ (by decide)).trans c₀.c) (brush_pos P.one).le
end View

end
end NewtonI.Coarse

