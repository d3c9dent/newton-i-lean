import NewtonI.MarkTest.Bridge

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



open CoulombR3.Section3.Coordinates.Range
open NewtonI.Tree (boost boost_pos compare_free)
open CoulombR3.Section3.TreeVolume.Kick (cast_sub)
open NewtonI.Spread (volumeFee_le)
variable (s₀ : Exposure P ch C₀ F) (ne : i ≠ j) (ht : t ≤ P.P.s)

include s₀ ne ht in
lemma free_read {b : ℝ → ℝ} (u : ∀ t ∈ Ioc 0 F.T, 0 ≤ b t ∧ b t ≤ capD A)
    (nz : F.ordinary b (t,Restore.segment P i j t) ≠ 0) :
    Permit P i j (zoom F) (Restore.segment P i j t)
      (F.ordinary b (t,Restore.segment P i j t)) (trunk A F) := by
  have y := mark_ordinary (z:=raw P i j t) s₀.supply (Tree.capD_pos A).le u nz
  rw [s₀.size] at y
  obtain ⟨o,_,m,_⟩ := opened s₀.supply
  exact permit (Stamp.make y (original s₀ ne ht) (by linarith only [m])) P.one s₀.supply.big.rad o
    (zero_le_one.trans (volumeFee_le s₀.supply (Tree.capD_pos A).le).2.1)

include s₀ ne ht in
lemma tree_read (lo : P.N⁻¹ ≤ boxScaleP0 P.N d) (hi : boxScaleP0 P.N d ≤ P.N^(-(1/3:ℝ)))
    (min_t : -1 ≤ t)
    {H₁ : Full A.n} (a : Branch H₁) (l₁ : Ed a) (P' : Trial A)
    (close : lost a l₁ → ‖z - Restore.segment P i j t‖ ≤ 2*boxScaleP0 P.N d)
    (eq : ¬lost a l₁ → z = Restore.segment P i j t)
    (nz : (Tree.ordinaryPrice P' F a d l₁).bill (t,z) ≠ 0) :
    Permit P i j (zoom F) z ((Tree.ordinaryPrice P' F a d l₁).bill (t,z)) (trunk A F) := by
  simp only [Tree.ordinaryPrice] at nz ⊢
  by_cases r : lost a l₁
  · rw [ite_eq_left r] at nz ⊢
    exact bridge_read s₀ ne ht lo hi min_t (close r) nz
  rw [ite_eq_right r,eq r] at nz ⊢
  refine free_read s₀ ne ht (b:=Tree.bonus P' (Tree.physicalEdge P' a l₁)) ?_ nz
  intro v hv
  rw [s₀.stop] at hv
  refine ⟨?_,Tree.bonus_upper P' _ _ hv⟩
  rw [Tree.bonus,indicator_of_mem hv]
  exact mul_nonneg (by norm_num) (Tree.bonus_nn ..)


end
end NewtonI.TwoChords.Paper

