import NewtonI.MarkTest.Ordinary
import NewtonI.Occupy.Light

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


open CoulombR3.Section3.Spread hiding wave timeCharge loose side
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

open CoulombR3.Section3.Coordinates.Range (Branch)
open CoulombR3.Section3.Specification (Route)
open NewtonI.Spread (timeCharge loose side wave)
open CoulombR3.Section3.VelocityTest (code)
open FirstEquality (power)
variable {D₁ : Full A.n} {r : CoulombR3.Section3.Coordinates.Range}
    {a₁ : Route r D₁} {pair : a₁.J.verts × a₁.J.verts}

open NewtonI.Tree
lemma physical_fee (g : Exposure P ch C₀ F) (v : loose a₁ pair)
    (nz : timeCharge P a₁ pair t ≠ 0) :
    ∃ price, Point P.N (ceilingR F) (volumeFee F (capD A))
        ‖(raw P (code a₁ pair.1) (code a₁ pair.2) t).1‖
        (TreeVolume.scale P.N (raw P (code a₁ pair.1) (code a₁ pair.2) t))
        (t,wave P a₁ pair t) price ∧
      timeCharge P a₁ pair t ≤
        ENNReal.ofReal ((P.eventW (side a₁ pair))⁻¹ * F.N⁻¹) * price := by
  let j : RoughPin := (t,wave P a₁ pair t)
  let c := (1+F.b^2)^8
  let D : ℝ → ℝ := fun _ => capD A
  have h := NewtonI.Spread.Support_of_hit nz
  have hj : max t 0 ∈ P.P.J := ⟨le_max_right _ _,max_le h.2 P.P.origin⟩
  have z := segment_window g.pre g.matchA g.trace g.light v.ne hj
  rw [g.back,←g.data] at z
  have y : toll j ≤ ENNReal.ofReal c :=
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl z.2.2) 8)
  have u : 0 ≤ c := by unfold c; positivity
  have p := (capD_pos A).le
  have g₁ : timeCharge P a₁ pair t ≤
      ENNReal.ofReal ((P.eventW (side a₁ pair))⁻¹ * F.N⁻¹) * (ENNReal.ofReal c * F.ordinary D j) := by
    have h₁ := chord_rate g.pre g.matchA g.trace g.light v.ne h g.back g.data
    have pos := P.event_pos (side a₁ pair)
    have : IsFiniteMeasure (P.eventμ (side a₁ pair)) := P.event_finite _
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr pos.le),ENNReal.ofReal_inv_of_pos pos,
      ←P.event_mass,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),mul_assoc,
      mul_left_comm (ENNReal.ofReal F.N⁻¹),g.size]
    exact mul_le_mul_right (h₁.trans (mul_le_mul_left y _)) _
  have ne : ENNReal.ofReal c * F.ordinary D j ≠ 0 := by
    intro e
    exact nz (nonpos_iff_eq_zero.mp (g₁.trans (by rw [e,mul_zero])))
  refine ⟨_,?_,g₁⟩
  let z := raw P (code a₁ pair.1) (code a₁ pair.2) t
  have r : ENNReal.ofReal c * F.ordinary D j ≤ ENNReal.ofReal (load F (capD A)) *
      TreeVolume.free F.N (floorCoeff F) (ceilingR F) F.a F.T F.A₀ (t,Restoration.castPin t z) := by
    refine (mul_le_mul_right (compare_free g.supply.basic p (D:=D) (fun _ _ => ⟨p,le_rfl⟩) j) _).trans_eq ?_
    rw [←mul_assoc,←ENNReal.ofReal_mul u];rfl
  have k := mark (z:=z) g.supply p r ne
  rw [g.size] at k
  exact k

lemma expanded (l : Point N R H p q (t,z) w₀)
    (x : Residence.Test P i j K p q) (pn : 1 ≤ N) (mp : 0 ≤ μ)
    (sm : thick μ N ≤ N^(-(1/3:ℝ))) (g : base μ N ≤ p)
    (c : ‖z'-z‖ ≤ 2*thick μ N)
    (hH : 0 ≤ H) (r : 1 ≤ R) (k : R+6 ≤ K) :
    Stamp P i j N R (N^(12*μ)*H) K (max p (thick μ N)) q z' w₀ := by
  have a := x.positive
  have b := x.speed
  have s := sm.trans l.low
  have kp : 1 ≤ K := by linarith
  have m : p ≤ max p (thick μ N) := le_max_left ..
  have f : thick μ N ≤ max p (thick μ N) := le_max_right ..
  have d := a.trans_le m
  obtain ⟨y,j₁⟩ := box_mem.mp l.box
  have w := (norm_le_norm_sub_add z'.1 z.1).trans (add_le_add ((norm_fst_le _).trans c) y)
  have w' := (norm_le_norm_sub_add z'.2 z.2).trans (add_le_add ((norm_snd_le _).trans c) j₁)
  refine ⟨⟨d,b,x.above,?_⟩,⟨l.pos.1.trans m,max_le l.pos.2 (s.trans l.vel.2)⟩,l.vel,
    l.low,l.cap,max_le (l.order.trans ?_) (s.trans (le_mul_of_one_le_left b.le kp)),
    box_mem.mpr ⟨?_,?_⟩,
    l.bound.trans (ENNReal.ofReal_le_ofReal (wide_price a b hH pn mp g))⟩
  · obtain ⟨u,h,v,g,l⟩ := x.time
    exact ⟨u,h,v.trans (mul_le_mul_of_nonneg_left m (by linarith)),g,l⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) b.le
  · linarith only [w,mul_le_mul_of_nonneg_right k d.le,f,
      mul_le_mul_of_nonneg_left m (by linarith : 0 ≤ R+4)]
  linarith only [w',s,mul_le_mul_of_nonneg_right k b.le]

end
end NewtonI.TwoChords.Paper

