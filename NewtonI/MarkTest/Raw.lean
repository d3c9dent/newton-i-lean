import NewtonI.MarkTest.Stamp
import NewtonI.Spread.Tick

open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.TwoChords.Paper
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph CoulombR3.Section2.Sync TreeVolume
open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Weights
open NewtonI.Coarse (phaseAt)
open NewtonI.Spread (Short shortTime)
open CoulombR3.Section3.TwoChords.Residence (geometric negative_time)

set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 95000
set_option maxRecDepth 4500


open CoulombR3.Section3.Spread
open CoulombR3.Section3.TwoChords.Residence (base thick thin reserve trace_reward)
open CoulombR3.Section3.TwoChords.Paper (speed scaleFee scaleFee_le speed_pos tall_two
  wide_price bound_q bridge_point driftRadius reach_estimates)
open CoulombR3.Section3.Lag (box box_mem)
open CoulombR3.Section3.Coordinates.Replay
open NewtonI.Anchor (wallet mu₀ iota)
open NewtonI.Seed (mu₁)
open NewtonI.Timing
open NewtonI.Tree (PriceData priceData ceilingR capD floorCoeff)
open NewtonI.Spread (Exposure volumeFee Supply)
open scoped Sym2
variable {B : Coarse.Kit} {L : RoughSpatialField}
   {A : Cover.Family} {P : Trial A} {e f g : Physical.Edge A.n} {i j z₀ : Fin A.n}
   {n k l : ℕ} {s t p q Q H W a b c d C R K N M E T u v δ μ θ : ℝ}
   {X Y Z : ℝ → PhasePoint} {J : Set ℝ} {α β γ w₀ : ℝ≥0∞}
   {z z' : PhasePoint} {j₀ : RoughPin} {a₀ b₀ D C₀ : ℝ}
   {bg : Physical.Background} {err : ℝ} {h₀ : 0 < err}
   {ch : FixedChoice bg err h₀} {F : PriceData}



open NewtonI.Tree (boost boost_pos compare_free)
open CoulombR3.Section3.TreeVolume.Kick (cast_sub)
def opening (F : PriceData) := 20*(ceilingR F+4)
def zoom (F : PriceData) := scaleFee (ceilingR F) (opening F)
def trunk (A : Cover.Family) (F : PriceData) := ENNReal.ofReal (volumeFee F (capD A))
def raw (P : Trial A) (i j : Fin A.n) (t : ℝ) :=
  P.P.z (max t 0) i - P.P.z (max t 0) j

lemma real_scale (P : Trial A) (i j : Fin A.n) (t : ℝ) :
    TreeVolume.scale P.N (raw P i j t) = P.P.qAt i j (max t 0) := by
  rw [TreeVolume.scale,FreePin.q,←Real.sqrt_inv]
  rfl

lemma ceiling_ge (F : PriceData) : F.R ≤ ceilingR F :=
  le_add_of_nonneg_right (sq_nonneg _)
lemma opened (q₀ : Supply F) :
    1 ≤ opening F ∧ 2 * (4*(ceilingR F + 4) + 3) ≤ opening F ∧
    ceilingR F + 6 ≤ opening F ∧ ceilingR F + 3 ≤ opening F := by
  have x := q₀.big.rad
  unfold opening
  constructor; · linarith only [x]
  exact ⟨by linarith only [x],by linarith only [x],by linarith only [x]⟩

variable (s₀ : Exposure P ch C₀ F) (ne : i ≠ j) (ht : t ≤ P.P.s)

include s₀ ne ht in
lemma reading :
    P.N^(-(1/3:ℝ)) ≤ P.P.qAt i j (max t 0) ∧
    P.P.r i j (max t 0)+‖P.P.v i j (max t 0)‖ ≤ ceilingR F * P.P.qAt i j (max t 0) := by
  have h : max t 0 ∈ P.P.J := ⟨le_max_right ..,max_le ht P.P.origin⟩
  have x := NewtonI.Tree.segment_window s₀.pre s₀.matchA s₀.trace s₀.light ne (t:=t) h
  rw [s₀.back,←s₀.data,Restore.segment,pre_cast] at x
  have m : P.P.r i j (max t 0) + ‖P.P.v i j (max t 0)‖ ≤ ceilingR F :=
    add_le_add x.2.1 x.2.2
  have low : P.N^(-(1/3:ℝ)) ≤ P.P.qAt i j (max t 0) := by
    have w := (Residence.transport P (Timing.key_make ne) (max t 0)).2.2
    rw [w,←neg_div]
    exact (P.G.path (Edge.make ne)).scale_lower _ h
  refine ⟨low,?_⟩
  rcases lt_or_ge (P.P.qAt i j (max t 0)) 1 with a|a
  · refine le_trans ?_ (le_mul_of_one_le_left
      ((Real.rpow_nonneg P.nn.le _).trans low) s₀.supply.big.rad)
    change _ ≤ Pair.q A.n _ _
    rw [Pair.q_eq a (le_refl (P.P.qAt i j (max t 0)))]
    exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  exact m.trans (le_mul_of_one_le_right (zero_le_one.trans s₀.supply.big.rad) a)

include s₀ ne ht in
lemma original : Residence.Test P i j (opening F) ‖(raw P i j t).1‖
    (TreeVolume.scale P.N (raw P i j t)) := by
  have x : max t 0 ∈ P.P.J := ⟨le_max_right ..,max_le ht P.P.origin⟩
  obtain ⟨l,m⟩ := reading s₀ ne ht
  obtain ⟨o,k,_⟩ := opened s₀.supply
  have p : 0 < P.P.r i j (max t 0) := P.P.rr ne x
  have q := (Real.rpow_pos_of_pos P.nn _).trans_le l
  rw [real_scale]
  have u := le_mul_of_one_le_left q.le o
  refine ⟨p,q,l.trans u,_,x,le_mul_of_one_le_left p.le o,u,?_⟩
  exact (mul_le_mul_of_nonneg_left m (by norm_num : (0:ℝ) ≤ 2)).trans (by
    rw [←mul_assoc];exact mul_le_mul_of_nonneg_right
      (by linarith only [k,s₀.supply.big.rad]) q.le)


end
end NewtonI.TwoChords.Paper

