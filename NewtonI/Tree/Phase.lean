import NewtonI.Tree.Moments
import CoulombR3.Section3.VolumeReference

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

def part (F : PriceData) (k : ℕ) (z : PhasePoint) :=
  (FreePin.ann F.floorR F.R).indicator (fun x => ENNReal.ofReal ((‖x‖^k)⁻¹)) z.1 *
    ENNReal.ofReal (velocityMajor z.2)

lemma part_meas (F : PriceData) (k : ℕ) : Measurable (part F k) :=
  (((show Measurable (fun x : R3 => ENNReal.ofReal ((‖x‖^k)⁻¹)) by fun_prop).indicator
    (show MeasurableSet (FreePin.ann F.floorR F.R) by unfold FreePin.ann; measurability)).comp
      measurable_fst).mul (velocityMajor_meas.ennreal_ofReal.comp measurable_snd)

lemma part_integral (F : PriceData) (k : ℕ) :
    ∫⁻ z, part F k z = FreePin.S F.floorR F.R k * ENNReal.ofReal velocityInt := by
  rw [Measure.volume_eq_prod R3 R3,lintegral_prod _ (part_meas F k).aemeasurable,velocityInt_eq]
  have h : MeasurableSet (FreePin.ann F.floorR F.R) := by unfold FreePin.ann; measurability
  have m : Measurable ((FreePin.ann F.floorR F.R).indicator
      (fun x => ENNReal.ofReal ((‖x‖^k)⁻¹))) := Measurable.indicator (by fun_prop) h
  rw [FreePin.S,← lintegral_indicator h,← lintegral_mul_const _ m]
  apply lintegral_congr
  intro x
  simp only [part,lintegral_const_mul _ velocityMajor_meas.ennreal_ofReal]

lemma part_value (k : ℕ) (z : PhasePoint) (g : F.window z) :
    part F k z = ENNReal.ofReal ((‖z.1‖^k)⁻¹ * velocityMajor z.2) := by
  rw [part, indicator_of_mem (show z.1 ∈ FreePin.ann F.floorR F.R from ⟨g.1,g.2.1⟩),
    ENNReal.ofReal_mul (by positivity)]

lemma window_pos (h : F.Sound) (g : F.window z₂) : 0 < ‖z₂.1‖ :=
  (lowerR_pos (SoundNp h)).trans_le g.1

lemma phase0 : ∀ᵐ z : PhasePoint ∂volume, z.2 ≠ 0 := by
  rw [Measure.volume_eq_prod R3 R3]
  apply (Measure.ae_prod_iff_ae_ae (by measurability)).mpr
  filter_upwards with x
  simp [ae_iff]

lemma phase_W (h : F.Sound) (a : F.window z₂) (b : z₂.2 ≠ 0) :
    F.kernelV z₂.2 * FreePin.W F.N ‖z₂.1‖ ‖z₂.2‖ ≤
      4*((‖z₂.1‖^3)⁻¹ * velocityMajor z₂.2) := by
  have hr := window_pos h a
  obtain ⟨hq,h1,_⟩ := FreePin.q_bounds (N:=F.N) hr (norm_nonneg z₂.2)
    (le_max_left 1 ‖z₂.2‖) (le_max_right _ _)
  unfold FreePin.W
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (FreePin.log_cost hq h1) (by positivity)) (kernel_nonneg h _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (kernel_sq h hr b) (by positivity)) (by norm_num))
  exact le_of_eq (by field_simp)

lemma len_pos (h : F.Sound) : 0 < F.len :=
  blockLen_pos h.short h.n

lemma debit_cost (h : F.Sound) (a : F.window j.2) (b : j.2.2 ≠ 0) (g : 0 ≤ D j.1) :
    ENNReal.ofReal (F.kernelV j.2.2 * F.debit D j) ≤
      ENNReal.ofReal F.len⁻¹ * part F 2 j.2 +
      ENNReal.ofReal (4*(1+D j.1)) * part F 3 j.2 := by
  rw [part_value _ _ a,part_value _ _ a, ← ENNReal.ofReal_mul (inv_nonneg.2 (len_pos h).le),
    ← ENNReal.ofReal_mul (by positivity)]
  have hv := (kernel_nonneg h _).trans (kernel_le h b)
  rw [← ENNReal.ofReal_add (mul_nonneg (inv_nonneg.mpr (len_pos h).le) (by positivity))
    (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [PriceData.debit,mul_add]
  apply add_le_add
  · rw [mul_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (kernel_le h b) (by positivity))
      (inv_nonneg.mpr (len_pos h).le)
  rw [mul_left_comm,mul_comm (4:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (phase_W h a b) (by positivity)

end
end NewtonI.Tree

