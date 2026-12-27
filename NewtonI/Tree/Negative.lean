import NewtonI.Tree.Phase

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2 ContDiff
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Tree
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 95000
open NewtonI.Particles Physical Physical.Trial
open CoulombR3.Section3.Coordinates
open NewtonI.Coordinates SimpleGraph PinMoment Physical.PinLedger Physical.SyncPin Timing
open CoulombR3.Section3.Coordinates.Range
open Sync Reduction.Blocks Replay TreeVolume
variable {A : Cover.Family} {P Q : Trial A}
  {bg : Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y z : H.verts} {d s C : ℝ} {L : Layout H.verts}
  {v : Times q} {o : Orientation q} {r : TreeVolume.Rows q x} {use : Set (Ed q)}
  {j : Extra q x → Cell} {a₀ : CoulombR3.Section2.Particles.State A.n}
  {z₀ z₁ : Phases H.verts} {w : FixedLabels p}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size
attribute [local instance high] Replay.liveEq

variable {G B : ℝ}
open Restoration (castPin)
variable {e f : Edge A.n} {t : ℝ}
open Weights

variable {F : PriceData} {D : ℝ → ℝ} {a : ℝ} {j₀ : RoughPin}
open PriceData
variable {u₁ : R3} {r₀ : ℝ}
variable {j : RoughPin} {J : Set ℝ} {z₂ : PhasePoint} {k : ℕ}
open MeasureTheory

lemma minus_shear (F : PriceData) (z : PhasePoint) (t : ℝ) :
    F.minus (FreePin.shear (t,z)) =
      if F.window z then (Icc (-band F.N F.a z) 0).indicator
        (fun _ => ENNReal.ofReal (F.kernelV z.2 * start F.N F.a z)) t else 0 := by
  classical
  by_cases h : t ≤ 0
  · have f : pre (FreePin.shear (t,z)) = (t,z) := by
      simp [pre,FreePin.shear,min_eq_left h]
    simp only [PriceData.minus, Set.indicator,Set.mem_ofPred_eq, PriceData.inNeg,f]
    simp only [FreePin.shear]
    by_cases hz : F.window z <;> simp [hz]
  simp [PriceData.minus,Set.indicator,PriceData.inNeg,FreePin.shear,h]

lemma minus_integral (h : F.Sound) {z : PhasePoint} (v₀ : z.2 ≠ 0) :
    (∫⁻ t, F.minus (FreePin.shear (t,z))) ≤ part F 2 z := by
  by_cases g : F.window z
  · simp only [minus_shear, ite_eq_left g,lintegral_indicator measurableSet_Icc,setLIntegral_const,
      Real.volume_Icc,zero_sub,neg_neg]
    have hr := window_pos h g
    have hq := (FreePin.q_bounds (N:=F.N) hr (norm_nonneg z.2)
      (le_max_left 1 ‖z.2‖) (le_max_right _ _)).1
    have hb : 0 < FreePin.b F.a F.N ‖z.1‖ ‖z.2‖ := lt_min h.back (div_pos hr hq)
    have hk := kernel_nonneg h z.2
    have hs : 0 ≤ start F.N F.a z := by unfold TreeVolume.start FreePin.initial; positivity
    rw [← ENNReal.ofReal_mul (mul_nonneg hk hs),part_value _ z g]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (kernel_sq h hr v₀) (by positivity))
    unfold TreeVolume.start band FreePin.initial
    exact le_of_eq (by field_simp)
  simp [minus_shear,g]

def radialFee (F : PriceData) (k : ℕ) :=
  FreePin.S F.floorR F.R k * ENNReal.ofReal velocityInt

lemma minus_mass (h : F.Sound) : (∫⁻ j, F.minus j) ≤ radialFee F 2 := by
  rw [← FreePin.shear_mp.lintegral_comp F.minus_meas,Measure.volume_eq_prod ℝ PhasePoint,
    lintegral_prod_symm (fun j : RoughPin => F.minus (FreePin.shear j))
      (F.minus_meas.comp FreePin.shear_mp.measurable).aemeasurable,
    radialFee,←part_integral]
  apply lintegral_mono_ae
  filter_upwards [phase0] with z hu
  exact minus_integral h hu
end
end NewtonI.Tree


