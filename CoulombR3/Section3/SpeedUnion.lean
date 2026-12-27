import CoulombR3.Section3.SpeedFibre
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.VelocityTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification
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
  {R M' W s t S : ℝ} {p p' : V → RoughPin} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {epoch : (V → RoughPin) → ℝ} {E : Set (Config V)}

def meet (B : ExtendedBackground) (L : RoughSpatialField) (tree : G.IsTree) (o : V)
    (epoch : (V → RoughPin) → ℝ) (W R : ℝ) (t : V × V) :=
  if t.1 ≠ t.2 ∧ G.dist o t.1 ≤ G.dist o t.2 then
    phaseBall W V ∩ cone B L tree o t.1 t.2 epoch R else ∅

def close (B : ExtendedBackground) (L : RoughSpatialField) (tree : G.IsTree) (o : V)
    (epoch : (V → RoughPin) → ℝ) (W R : ℝ) :=
  ⋃ t, meet B L tree o epoch W R t

lemma meet_meas (e : Timed epoch) (t : V × V) :
    MeasurableSet (meet B L tree o epoch W R t) := by
  unfold meet
  split
  · exact phase_meas.inter (cone_meas e)
  exact MeasurableSet.empty

lemma close_meas (e : Timed epoch) : MeasurableSet (close B L tree o epoch W R) :=
  MeasurableSet.iUnion (meet_meas e)

lemma close_mem (ne : u ≠ y) (b : ‖z‖ ≤ W)
    (m : ‖smooth B L tree o p (epoch p) z y - smooth B L tree o p (epoch p) z u‖ ≤ R) :
    (p,z) ∈ close B L tree o epoch W R := by
  have k : (p,z) ∈ phaseBall W V := Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using b)
  rcases le_total (G.dist o u) (G.dist o y) with d|d
  · apply Set.mem_iUnion.mpr
    refine ⟨(u,y),?_⟩
    rw [meet,ite_eq_left (show u ≠ y ∧ _ from ⟨ne,d⟩)]
    exact ⟨k,m⟩
  apply Set.mem_iUnion.mpr
  refine ⟨(y,u),?_⟩
  rw [meet,ite_eq_left (show y ≠ u ∧ _ from ⟨ne.symm,d⟩)]
  rw [norm_sub_rev] at m
  exact ⟨k,m⟩

theorem close_cost [∀ v, IsFiniteMeasure (ν v)] (e : Timed epoch)
    (small : Fintype.card V ≤ l) (mass : ∀ y, ν y univ ≤ ENNReal.ofReal (ceiling r B A))
    (ctl : ∀ y, y ≠ o → TreeVolume.Control B.Tbar B.T (extent r B) (ceiling r B A) (fee r B A n) (ν y))
    (hr : 0 < R) :
    ((Measure.pi ν).prod volume) (close B L tree o epoch W R) ≤
      (l*l:ℕ) * (factor r B A W l n * ballFee B L R) := by
  refine (measure_iUnion_fintype_le _ _).trans ?_
  have h (t : V × V) : ((Measure.pi ν).prod volume) (meet B L tree o epoch W R t) ≤
      factor r B A W l n * ballFee B L R := by
    have m := meet_meas (B:=B) (L:=L) (tree:=tree) (o:=o) (W:=W) (R:=R) e t
    by_cases live : t.1 ≠ t.2 ∧ G.dist o t.1 ≤ G.dist o t.2
    · have r₀ : t.2 ≠ o := by
        intro b
        have p := deeper_pos tree live.2 live.1
        rw [b,dist_self] at p; omega
      refine sliced m (by rw [meet,ite_eq_left live]; exact inter_subset_left) small mass (ctl _ r₀) ?_
      intro p z s ht x
      refine (measure_mono ?_).trans (slice (L:=L) (tree:=tree) e live.2 live.1 ht x p z hr _)
      intro w i
      rw [mem_ofPred_eq,meet,ite_eq_left live] at i
      exact i.2
    rw [meet,ite_eq_right live,measure_empty]
    exact bot_le
  refine (Finset.sum_le_sum fun t _ => h t).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod]
  exact mul_le_mul' (Nat.cast_le.mpr (Nat.mul_le_mul small small)) le_rfl

end
end CoulombR3.Section3.VelocityTest
