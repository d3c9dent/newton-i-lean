import NewtonI.Coarse.Path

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
namespace View
variable (r₁ : View P ch Mp C₀ B p l q x d o v t₀ use z₂)
variable (rel : Relates P B bg v) (c₀ : Bounds bg h₀ C₀ A.n B D)
include r₁ rel

lemma linear (a : Hard P (o.child j) (o.father j)) (hs : s ∈ P.P.J) :
    P.G.Q (physicalEdge P q j) * |s-v j| ≤
      2*allowance bg A.n * (P.G.path (physicalEdge P q j)).r s := by
  let e := physicalEdge P q j
  have w := hard_edge o a
  have h := P.L.hlam_lt
  norm_num at h
  have iso : P.G.isolated P.L e := (P.proposition_local r₁.ready.stop).large _
    ((Real.rpow_le_rpow_of_exponent_le P.one (by linarith only [h])).trans w.le)
  have f := P.uniform r₁.ready.stop iso
  have nr := ((P.G.path e).rad _ hs).le
  have q₀ := P.G.QQ e
  have m := mul_le_mul_of_nonneg_left (rel.center j w) q₀.le
  rw [show P.G.Q e * (Predict.slack bg A * P.G.h (physicalEdge P q j)) =
    Predict.slack bg A * P.G.p e by change P.G.Q e * (_ * P.G.h e) = _;unfold Local.Edges.h; field_simp] at m
  have k : Predict.slack bg A * P.G.p e ≤ allowance bg A.n * (P.G.path e).r s :=
    mul_le_mul (paid r₁.ready.choice) (P.G.minimal e s hs) (P.G.pp e).le rel.big.xp.le
  have z : P.G.Q e * |s-P.G.τ e| ≤ allowance bg A.n * (P.G.path e).r s :=
    (f.linear _ hs).trans (mul_le_mul_of_nonneg_right r₁.cost_le nr)
  have u := abs_sub_le s (P.G.τ e) (v j)
  rw [abs_sub_comm (P.G.τ e)] at u
  refine (mul_le_mul_of_nonneg_left u q₀.le).trans ?_
  rw [mul_add,two_mul,add_mul]
  exact add_le_add z (m.trans k)

include c₀ in
lemma separation (a : Hard P (o.child j) (o.father j)) (hs : s ∈ P.P.J) :
    B.U.speed (v j,z₂.1 j) * |s-v j| ≤ (4*allowance bg A.n^2) *
      ‖P.P.X (o.father j) s - P.P.X (o.child j) s‖ := by
  let e := physicalEdge P q j
  have g : (P.G.path e).r s = ‖P.P.X (o.father j) s - P.P.X (o.child j) s‖ := by
    change ‖P.P.X (physicalEdge P q j).l s - P.P.X (physicalEdge P q j).r s‖ = _
    rw [physical_eq P o]
    rcases Edge.orientation (o.ne j) with ⟨k,u⟩|⟨k,u⟩
    · rw [k,u,norm_sub_rev]
    rw [k,u]
  have u := (r₁.forecast rel.guess rel.center rel.space a).speed.2
  have d := u.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (r₁.matchA.2.2.2.1.le.trans c₀.m) (by norm_num)) (P.G.QQ e).le)
  rw [←g]
  apply (mul_le_mul_of_nonneg_right d (abs_nonneg _)).trans
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (r₁.linear rel a hs) (by linarith only [rel.big.xp])).trans_eq ?_
  unfold e
  ring
end View

end
end NewtonI.Coarse
