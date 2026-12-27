import NewtonI.Tree.DepthBox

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
open scoped NewtonI.Descent
variable {R : Set (CoulombR3.Section2.Particles.State A.n × Times q)}
  {f : CoulombR3.Section2.Particles.State A.n × Times q → ℝ≥0∞}
  {g : TreeVolume.Config (Ed q) → ℝ≥0∞}
  {anchors : Times q → H.verts → ℝ} {K : ℝ≥0∞}
  {ρ : Ed q → RoughPin → ℝ≥0∞}
variable {σ : Ed q → RoughPin → ℝ≥0∞}
  {U : Sample A.n → Ed q → Signal} {Z : ℝ≥0∞}
open PriceData
variable {tag : Set (Ed q)} {a : ℝ} {F : PriceData} {i : Ed q}
  {π : Ed q → Price} {z' : Phases (Ed q) × PhasePoint}
variable {e : Edge A.n} {t : ℝ} {u₀ : Signal} {ν : Price}
  {k j₀ z : ℝ} {b : ℝ}
open NewtonI.Descent
variable {q₀ p₀ δ N m M : ℝ}

def depthCoeff (bg : Background) := 2*arcConst bg * bg.T * phaseFee (2*bg.M)

lemma depth_calc (bg : Background) (hn : 0 < N) (hq : 0 < q₀)
    (r : p₀ = depthRadius N q₀ δ) :
    N * freq bg N⁻¹ p₀ * (bg.T*(phaseFee (2*bg.M) * p₀^3 * q₀^2 * fall N⁻¹ p₀)) =
      depthCoeff bg * N^(-1-δ) := by
  have hp : 0 < p₀ := by rw [r]; exact distance_pos (by positivity) hq (by positivity)
  have hj : p₀*q₀^2 = N⁻¹ / N^δ := by rw [r,depthRadius,Descent.distance];field_simp
  unfold freq depthCoeff
  rw [Real.rpow_sub hn,Real.rpow_neg_one]
  calc
    _ = (2*arcConst bg * bg.T * phaseFee (2*bg.M)) * N * p₀ * (p₀*q₀^2) * (fall N⁻¹ p₀)^2 := by
      field_simp
    _ = _ := by rw [fall_sq (by positivity) hp,hj];field_simp

lemma depth_box_mass (bg : Background) (hn : 1 ≤ N) (hq : 0 < q₀) (hd : 0 ≤ δ) :
    volume (depthBox bg.T N q₀ δ (2*bg.M)) ≤
      ENNReal.ofReal (bg.T*(phaseFee (2*bg.M)*(depthRadius N q₀ δ)^3*q₀^2*
        fall N⁻¹ (depthRadius N q₀ δ))) := by
  have h := zero_lt_one.trans_le hn
  have hp : 0 < depthRadius N q₀ δ := distance_pos (by positivity) hq (by positivity)
  have b := speed_cap (inv_pos.mpr h) hq (Real.one_le_rpow hn hd)
  have w := Descent.window_volume (inv_pos.mpr h).le hp
    (by linarith [bg.hM] : 0 ≤ 2 * bg.M) hq.le b
  rw [depthBox,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,sub_zero]
  rw [ENNReal.ofReal_mul bg.hT.le]
  exact mul_le_mul_right ((measure_mono inter_subset_left).trans w) _

lemma depth_mass (bg : Background) (hn : 1 ≤ N) (hq : 0 < q₀) (hd : 0 ≤ δ) :
    volume.withDensity (depthPrice bg N q₀ δ).bill univ ≤
      ENNReal.ofReal (depthCoeff bg * N^(-1-δ)) := by
  have h := zero_lt_one.trans_le hn
  have p : 0 < depthRadius N q₀ δ := distance_pos (by positivity) hq (by positivity)
  have k := freq_pos bg (inv_pos.mpr h) p
  simp only [depthPrice,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    lintegral_indicator (depthBox_meas ..),setLIntegral_const]
  apply (mul_le_mul_right (depth_box_mass bg hn hq hd) _).trans_eq
  rw [← ENNReal.ofReal_mul (mul_pos h k).le,depth_calc bg h hq rfl]

end
end NewtonI.Tree
