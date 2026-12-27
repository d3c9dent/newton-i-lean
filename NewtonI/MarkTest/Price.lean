import NewtonI.MarkTest.Raw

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

lemma priced (s : Supply F) (v : 0 ≤ M)
    (c : α ≤ ENNReal.ofReal M * TreeVolume.free F.N (floorCoeff F) (ceilingR F) F.a F.T F.A₀
      (t,Restoration.castPin t z)) (nz : α ≠ 0) :
    Point F.N (ceilingR F) (M * fee F.N F.T F.a F.A₀ (ceilingR F)) ‖z.1‖ (TreeVolume.scale F.N z)
      (t,Restoration.castPin t z) α := by
  rw [TreeVolume.free,pre_cast] at c
  split at c
  next m =>
    have h : rate F.N F.a (blockLen F.T F.N) F.A₀ F.T (t,z) ≠ 0 :=
      fun e => nz (nonpos_iff_eq_zero.mp (c.trans (by rw [e,mul_zero])))
    have y := (s.big.actual m h le_rfl).2
    refine ⟨y.pos,y.vel,y.low,y.cap,y.order,y.box,c.trans ((mul_le_mul_right y.bound _).trans_eq ?_)⟩
    rw [←ENNReal.ofReal_mul v,←mul_div_assoc]
  exact (nz (nonpos_iff_eq_zero.mp (c.trans (by rw [mul_zero])))).elim

def load (F : PriceData) (M : ℝ) := (1+F.b^2)^8 * boost F M

lemma mark (s : Supply F) (v : 0 ≤ M)
    (c : α ≤ ENNReal.ofReal (load F M) * TreeVolume.free F.N (floorCoeff F) (ceilingR F)
      F.a F.T F.A₀ (t,Restoration.castPin t z)) (nz : α ≠ 0) :
    Point F.N (ceilingR F) (volumeFee F M) ‖z.1‖ (TreeVolume.scale F.N z)
      (t,Restoration.castPin t z) α := by
  have p := priced (M:=load F M) s (mul_nonneg (pow_nonneg (by positivity) _) (boost_pos s.basic v).le) c nz
  refine ⟨p.pos,p.vel,p.low,p.cap,p.order,p.box,p.bound.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  apply div_le_div_of_nonneg_right (le_add_of_nonneg_right (zero_le_one.trans s.small.paid))
  exact mul_nonneg (by positivity) ((Real.rpow_nonneg s.big.pn.le _).trans p.low)

lemma mark_ordinary (s : Supply F) (v : 0 ≤ M) {b : ℝ → ℝ}
    (u : ∀ t ∈ Ioc 0 F.T, 0 ≤ b t ∧ b t ≤ M)
    (nz : F.ordinary b (t,Restoration.castPin t z) ≠ 0) :
    Point F.N (ceilingR F) (volumeFee F M) ‖z.1‖ (TreeVolume.scale F.N z)
      (t,Restoration.castPin t z) (F.ordinary b (t,Restoration.castPin t z)) := by
  refine mark s v ((compare_free s.basic v u _).trans
    (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)) nz
  exact le_mul_of_one_le_left (boost_pos s.basic v).le
    (one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _)))


end
end NewtonI.TwoChords.Paper
