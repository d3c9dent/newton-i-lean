import CoulombR3.Section3.MarkedStamp
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.TwoChords
open Section1 Section2 SimpleGraph Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {B : ExtendedBackground} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open Section2.Particles Diagonal Orbit TreeVolume.Kick FirstEquality Specification
open PinMoment
open Spread VelocityTest Anchor Reduction Coordinates

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}

variable {pair : a.J.verts × a.J.verts} (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)

variable (s₀ : Sample n (minR r B) (sizeR r B) B.T B.Tbar A) (bd : TreeVolume.Bounded r B A n)
    {τ u₁ J₂ F Y₁ : ℝ} {cost : ℝ≥0∞}


open Residence
namespace Paper
include vc s₀ bd
theorem chord_rate (g : loose a pair) (nz : timeCharge a B A hn hc pair t ≠ 0) :
    t ∈ Icc (-B.Tbar) P.t₁ ∧ ∃ price,
    Point n (sizeR r B) (freight r B A n)
      ‖(realPhase P (code a pair.1) (code a pair.2) t).1‖
      (TreeVolume.scale n (realPhase P (code a pair.1) (code a pair.2) t))
      (t,wave P a pair t) price ∧
    timeCharge a B A hn hc pair t =
      ENNReal.ofReal ((Section3.total B A (labels hn hc) (side a pair))⁻¹*(n:ℝ)⁻¹)*price := by
  have pp := physical vc.1.phys.first
  have ht : P.t₁ ≤ B.T := (prefix_info vc.1.phys.first).2.2.2
  have ts : t ≤ P.t₁ := by
    by_contra! h
    have s := pp.nn.trans_lt h
    exact nz (by simp [timeCharge,TreeVolume.density,samplePin,TreeVolume.rate,mem_Icc,mem_Ioc,
      not_le.mpr s,not_le.mpr h])
  let z := phaseDiff P (code a pair.1) (code a pair.2) (pin t)
  let price := TreeVolume.rate n B.Tbar (blockLen B.T n) A P.t₁ (t,z)
  have f : timeCharge a B A hn hc pair t =
      (clocks B A hn hc (side a pair) univ)⁻¹ * (ENNReal.ofReal (n:ℝ)⁻¹ * price) := by
    unfold timeCharge TreeVolume.density samplePin
    rw [motion_true pp (ht.trans B.hT_le_one) t ts]
    rfl
  have rt : price ≠ 0 := by intro e; simp [e,f] at nz
  have u := (bd P vc.1.phys _ _ g.ne (pin t) ⟨le_max_right ..,max_le ts pp.nn⟩).phase
  rw [pp.size] at u
  obtain ⟨h,j⟩ := s₀.actual (z:=z) u rt ht
  refine ⟨⟨h.1,ts⟩,price,?_,?_⟩
  · unfold wave actual
    rw [←cast_sub]
    exact j
  rw [f,weight_id s₀.pay vc.1,ENNReal.ofReal_mul (inv_nonneg.mpr (positive_request s₀.pay vc.1 _).le),
      ENNReal.ofReal_inv_of_pos (positive_request s₀.pay vc.1 _),mul_assoc]
  have f₁ := clocks_finite vc.1
  have k₁ : ENNReal.ofReal (weights B A hn hc (side a pair)) = clocks B A hn hc (side a pair) univ :=
    ENNReal.ofReal_toReal (measure_ne_top (clocks B A hn hc (side a pair)) univ)
  rw [k₁]

end Paper

end
end CoulombR3.Section3.TwoChords
