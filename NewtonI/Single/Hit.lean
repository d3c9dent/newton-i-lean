import NewtonI.Single.Drift

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Coarse.Single
noncomputable section
set_option maxHeartbeats 510000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 480
set_option synthInstance.maxHeartbeats 95000
open TreeVolume CoulombR3.Section3.Coordinates CoulombR3.Section3.Coordinates.Range
open Reduction.Blocks Replay
attribute [local instance high] Replay.liveEq
open NewtonI.Single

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


def Hit (P : Trial A) (i j : Fin A.n) (t : ℝ) :=
  t ∈ P.P.J ∧ ‖P.P.X i t-P.P.X j t‖ ≤ here P.N ∧
    ‖P.P.X i t-P.P.X j t‖ * ‖P.P.V i t-P.P.V j t‖ ≤ P.N^(-(49:ℝ)/100)

lemma Hit.reverse (a : Hit P i i₀ t) : Hit P i₀ i t := by
  unfold Hit
  rw [norm_sub_rev,norm_sub_rev (P.P.V i₀ t)]
  exact a

namespace Rates
variable (m : Rates P bg)
include m

lemma present (a : Sides e i i₀) (ht : t ∈ P.P.J)
    (h : (P.G.path e).r t * (P.G.path e).q t ≤ P.N^(-(497:ℝ)/1000)) : Hit P i i₀ t := by
  have z : P.N^(-(497:ℝ)/1000) ≤ here P.N^2 := by
    rw [here,←Real.rpow_mul_natCast P.nn.le]
    exact Real.rpow_le_rpow_of_exponent_le P.one (by norm_num)
  have r : ‖P.P.V i t-P.P.V i₀ t‖ = ‖P.P.v e.l e.r t‖ := by
    change _ = ‖P.P.V e.l t-P.P.V e.r t‖
    rcases a with ⟨p,b⟩|⟨p,b⟩ <;> rw [p,b]
    exact norm_sub_rev ..
  refine ⟨ht,?_,?_⟩
  · rw [a.radius P t]
    exact small_distance P (e:=e) (t:=t) (h.trans z)
  rw [a.radius P t,r]
  apply (mul_le_mul_of_nonneg_left (speed_scale m.stop m.size m.light e ht)
    (norm_nonneg _)).trans
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left h P.pos_C.le).trans
    ((m.c.mul (mono m.big (-(497:ℝ)/1000))).bound (by norm_num [fee]))

lemma witness (a : Live P i i₀) : ∃ t, Hit P i i₀ t := by
  have ne : i ≠ i₀ := by
    intro h
    have le := (Real.rpow_pos_of_pos P.nn _).trans_le a
    simp [h,Trial.w,Mask.weight] at le
  unfold Live Trial.w at a
  rw [Mask.value _ ne] at a
  obtain ⟨t,ht,h⟩ := P.radius_trigger m.stop m.size a
  exact ⟨t,m.present (Edge.orientation ne) ht (h.trans
    (Real.rpow_le_rpow_of_exponent_le P.one (by norm_num [gamma0])))⟩

lemma pin (h : Live P (o.child j) (o.father j)) (ht : t ∈ edgeSupport P (physicalEdge P q j))
    (u : t ∉ P.pointBad (physicalEdge P q j) (d2 bg)) (l : 0 ≤ t) :
    Hit P (o.child j) (o.father j) t := by
  let e := physicalEdge P q j
  have a : Sides e (o.child j) (o.father j) := by
    rw [show e = Edge.make (o.ne j) from physical_eq P o j]
    exact Edge.orientation _
  have w : P.N^(-alpha0) ≤ P.G.w e := (show _ ≤ P.w _ _ from h).trans_eq (physicalW P o j).symm
  have d : (P.G.path e).clip t = t := by
    rw [Weights.Pulse.clip,max_eq_left l,min_eq_right ht.2]
  change t ∉ P.pointBad e (d2 bg) at u
  unfold pointBad Weights.Pulse.out at u
  simp only [Set.mem_setOf_eq,not_lt,d] at u
  refine m.present a ⟨l,ht.2⟩ (u.trans ?_)
  have b := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos P.nn _) w
    (by norm_num : (-(1:ℝ)/2) ≤ 0)
  refine (mul_le_mul_of_nonneg_left b (Real.rpow_nonneg P.nn.le _)).trans ?_
  rw [←Real.rpow_mul P.nn.le,←Real.rpow_add P.nn]
  apply Real.rpow_le_rpow_of_exponent_le P.one
  norm_num [alpha0,beta0,gamma0]
  linarith only [d2_lt bg]

end Rates

end
end NewtonI.Coarse.Single
