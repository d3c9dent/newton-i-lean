import NewtonI.Tree.Negative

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

lemma slice_bound (h : F.Sound) (D : ℝ → ℝ) (nn : ∀ t ∈ Ioc 0 F.T, 0 ≤ D t) (t : ℝ) :
    (∫⁻ z : PhasePoint, F.plus D (t,z)) ≤
      ENNReal.ofReal F.len⁻¹ * radialFee F 2 +
      ENNReal.ofReal (4*(1+D t)) * radialFee F 3 := by
  rw [radialFee,radialFee,← part_integral,← part_integral,
    ←lintegral_const_mul _ (part_meas F 2), ←lintegral_const_mul _ (part_meas F 3),
    ←lintegral_add_left (show Measurable (fun z => ENNReal.ofReal F.len⁻¹ * part F 2 z) from measurable_const.mul (part_meas F 2))]
  apply lintegral_mono_ae
  filter_upwards [phase0] with z hu
  by_cases q : F.inPos (t,z)
  · rw [PriceData.plus,indicator_of_mem (show (t,z) ∈ Set.ofPred F.inPos from q)]
    exact debit_cost (j:=(t,z)) h q.1 hu (nn _ q.2)
  rw [PriceData.plus,indicator_of_notMem (show (t,z) ∉ Set.ofPred F.inPos from q)]
  exact bot_le

def profileCharge (D : ℝ → ℝ) (J : Set ℝ) := ∫⁻ t in J, ENNReal.ofReal (4*(1+D t))

lemma positive_mass (h : F.Sound) (m : Measurable D) (nn : ∀ t ∈ Ioc 0 F.T, 0 ≤ D t)
    {U : Set RoughPin} (hU : MeasurableSet U) (hJ : MeasurableSet J)
    (i : ∀ j ∈ U, j.1 ∈ Ioc 0 F.T → j.1 ∈ J) :
    (∫⁻ j in U, F.plus D j) ≤
      ENNReal.ofReal F.len⁻¹ * radialFee F 2 * volume J +
      profileCharge D J * radialFee F 3 := by
  have m₀ := (F.plus_meas m).indicator hU
  have m₁ : Measurable (fun t => ENNReal.ofReal (4*(1+D t))) := by fun_prop
  rw [← lintegral_indicator hU,Measure.volume_eq_prod ℝ PhasePoint,
    lintegral_prod _ m₀.aemeasurable,profileCharge,←lintegral_mul_const _ m₁,
    ←setLIntegral_const,←lintegral_add_left measurable_const,←lintegral_indicator hJ]
  apply lintegral_mono
  intro t
  by_cases hj : t ∈ J
  · rw [indicator_of_mem hj]
    apply le_trans _ (slice_bound h D nn t)
    apply lintegral_mono
    intro z
    dsimp only
    by_cases hz : (t,z) ∈ U
    · rw [indicator_of_mem hz]
    rw [indicator_of_notMem hz]
    exact bot_le
  rw [indicator_of_notMem hj]
  apply nonpos_iff_eq_zero.mpr
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards with z
  by_cases hz : (t,z) ∈ U
  · rw [indicator_of_mem hz,PriceData.plus]
    exact indicator_of_notMem (show (t,z) ∉ Set.ofPred F.inPos from fun hs => hj (i _ hz hs.2)) _
  exact indicator_of_notMem hz _

lemma ordinary_mass_core (h : F.Sound) (m : Measurable D) (nn : ∀ t ∈ Ioc 0 F.T, 0 ≤ D t)
    {U : Set RoughPin} (hU : MeasurableSet U) (hJ : MeasurableSet J)
    (i : ∀ j ∈ U, j.1 ∈ Ioc 0 F.T → j.1 ∈ J) :
    volume.withDensity (F.ordinary D) U ≤
      ENNReal.ofReal F.Z⁻¹ * (radialFee F 2 +
        (ENNReal.ofReal F.len⁻¹ * radialFee F 2 * volume J +
          profileCharge D J * radialFee F 3)) := by
  rw [withDensity_apply _ hU]
  unfold PriceData.ordinary
  rw [lintegral_const_mul _ (show Measurable (fun j => F.minus j + F.plus D j) from F.minus_meas.add (F.plus_meas m)),
    lintegral_add_left F.minus_meas]
  exact mul_le_mul_right (add_le_add ((setLIntegral_le_lintegral U _).trans
    (minus_mass h)) (positive_mass h m nn hU hJ i)) _

end
end NewtonI.Tree


