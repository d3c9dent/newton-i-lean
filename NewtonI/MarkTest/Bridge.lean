import NewtonI.MarkTest.Price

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
open NewtonI.Spread (volumeFee_le)
variable (s₀ : Exposure P ch C₀ F) (ne : i ≠ j) (ht : t ≤ P.P.s)

include s₀ ne ht in
lemma bridge_read (lo : P.N⁻¹ ≤ boxScaleP0 P.N d) (hi : boxScaleP0 P.N d ≤ P.N^(-(1/3:ℝ)))
    (min_t : -1 ≤ t)
    (close : ‖z - Restore.segment P i j t‖ ≤ 2*boxScaleP0 P.N d)
    (nz : Tree.bridgeRate F d (t,z) ≠ 0) :
    Permit P i j (zoom F) z (Tree.bridgeRate F d (t,z)) (trunk A F) := by
  have a := s₀.supply
  have b := a.small
  rw [←s₀.size] at lo hi close
  obtain ⟨l,x⟩ := reading s₀ ne ht
  rw [←s₀.size] at l
  have u : max t 0 ∈ P.P.J := ⟨le_max_right ..,max_le ht P.P.origin⟩
  let y := raw P i j t
  have h : ‖z - Restoration.castPin t y‖ ≤ 2*boxScaleP0 F.N d := close
  have v := bridge_point b lo hi min_t h nz
  have q := bound_q (z:=y) b.pn b.rad hi l (M:=ceilingR F) x min_t h
  obtain ⟨d₁,d₂,_⟩ := reach_estimates b.one b.rad hi min_t h
  have pp : 0 < driftRadius F.N d (t,z) :=
    add_pos_of_pos_of_nonneg (boxScaleP0_pos b.pn) (reach_nn _)
  have qq := bridgeScale_pos b.pn d F.R z
  obtain ⟨o,k,m,g⟩ := opened a
  have zt : Residence.Test P i j (opening F) (driftRadius F.N d (t,z)) (bridgeScale F.N d F.R z) := by
    refine ⟨pp,qq,?_,_,u,d₁.trans (mul_le_mul_of_nonneg_right
      (by linarith only [m,a.big.rad]) pp.le),q.trans
        (mul_le_mul_of_nonneg_right g ((Real.rpow_nonneg b.pn.le _).trans l)),?_⟩
    · rw [←s₀.size]
      exact v.low.trans (le_mul_of_one_le_left qq.le o)
    refine (mul_le_mul_of_nonneg_left d₂ (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [k,ceiling_ge F]) qq.le
  have z₁ := Stamp.make v zt (by linarith only [m,ceiling_ge F])
  have cap : tall F.R ≤ tall (ceilingR F) := by
    unfold tall
    have := b.rad
    have := ceiling_ge F
    gcongr
  have z₂ : Stamp P i j F.N (ceilingR F) (volumeFee F (capD A)) (opening F)
      (driftRadius F.N d (t,z)) (bridgeScale F.N d F.R z) z (Tree.bridgeRate F d (t,z)) :=
    ⟨zt,z₁.pos,z₁.vel,z₁.low,z₁.cap.trans cap,z₁.order,z₁.box,z₁.cost.trans
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
        (volumeFee_le a (Tree.capD_pos A).le).2.2 (by positivity)))⟩
  have n : F.N = (A.n:ℝ) := s₀.size
  have r : Stamp P i j A.n (ceilingR F) (volumeFee F (capD A)) (opening F)
      (driftRadius F.N d (t,z)) (bridgeScale F.N d F.R z) z (Tree.bridgeRate F d (t,z)) := by
    exact Eq.mp (congrArg (fun N => Stamp P i j N (ceilingR F) (volumeFee F (capD A)) (opening F)
      (driftRadius F.N d (t,z)) (bridgeScale F.N d F.R z) z (Tree.bridgeRate F d (t,z))) n) z₂
  exact permit r P.one a.big.rad o (zero_le_one.trans (volumeFee_le a (Tree.capD_pos A).le).2.1)


end
end NewtonI.TwoChords.Paper
