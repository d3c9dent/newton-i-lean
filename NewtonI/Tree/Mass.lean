import CoulombR3.Section3.VolumeStamp
import NewtonI.Tree.Positive
import NewtonI.Tree.Radial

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

structure PaidProfile (T W : ℝ) (D : ℝ → ℝ) : Prop where
  meas : Measurable D
  nn : ∀ t ∈ Ioc 0 T, 0 ≤ D t
  int : IntegrableOn D (Ioc 0 T)
  fee : (∫ t in Ioc 0 T, D t) ≤ W

lemma profile_total {T W : ℝ} (t : 0 < T) (h : PaidProfile T W D) :
    profileCharge D (Ioc 0 T) ≤ ENNReal.ofReal (4*(T+W)) := by
  have hi : IntegrableOn (fun u => (1:ℝ) + D u) (Ioc 0 T) volume :=
    (integrableOn_const measure_Ioc_lt_top.ne).add h.int
  unfold profileCharge
  rw [←ofReal_integral_eq_lintegral_ofReal (hi.const_mul 4),integral_const_mul,
    integral_add (integrableOn_const measure_Ioc_lt_top.ne) h.int,
    setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Ioc,sub_zero,max_eq_left t.le]
  · exact ENNReal.ofReal_le_ofReal (by linarith [h.fee])
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have := h.nn u hu
  positivity

lemma zero_profile {d : ℝ} (a : volume J ≤ ENNReal.ofReal d) :
    profileCharge (fun _ => 0) J ≤ ENNReal.ofReal (4*d) := by
  simp only [profileCharge,add_zero,mul_one,setLIntegral_const]
  rw [ENNReal.ofReal_mul (by norm_num)]
  exact mul_le_mul_right a _

lemma ordinary_fee (h : F.Sound) (m : Measurable D) (nn : ∀ t ∈ Ioc 0 F.T, 0 ≤ D t)
    {U : Set RoughPin} (hU : MeasurableSet U) (hJ : MeasurableSet J)
    (i : ∀ j ∈ U, j.1 ∈ Ioc 0 F.T → j.1 ∈ J)
    {L W : ℝ} (l : 0 ≤ L) (w : 0 ≤ W) (span : volume J ≤ ENNReal.ofReal L)
    (prof : profileCharge D J ≤ ENNReal.ofReal W) :
    volume.withDensity (F.ordinary D) U ≤
      ENNReal.ofReal (F.Z⁻¹ * (twoCost F.R + (F.len⁻¹ * twoCost F.R * L +
        W * (threeCost F.R * Real.log F.N)))) := by
  refine (ordinary_mass_core h m nn hU hJ i).trans ?_
  have ha := h.a0
  have hl := log_pos_of_three_le h.n
  have hk := three_nn F.R
  have hv := two_nn h
  have ht := len_pos h
  rw [ENNReal.ofReal_mul (by unfold PriceData.Z; positivity),
    ENNReal.ofReal_add hv (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul w]
  exact mul_le_mul_right (add_le_add (two_fee h) (add_le_add
    (mul_le_mul' (mul_le_mul_right (two_fee h) _) span) (mul_le_mul' prof (three_fee h)))) _

theorem ordinary_total (h : F.Sound) {W : ℝ} (hw : 0 ≤ W) (p : PaidProfile F.T W D) :
    volume.withDensity (F.ordinary D) univ ≤ ENNReal.ofReal (constantFee F.R F.T W / F.A₀) := by
  have t := h.short
  refine (ordinary_fee h p.meas p.nn MeasurableSet.univ measurableSet_Ioc
    (fun _ _ h => h) t.le (by positivity : 0 ≤ 4*(F.T+W)) ?_ (profile_total t p)).trans
      (ENNReal.ofReal_le_ofReal (summed_fee h hw))
  rw [Real.volume_Ioc,sub_zero]

theorem ordinary_stamp (h : F.Sound) (i : Fin (blockCount F.N)) :
    volume.withDensity (F.ordinary (fun _ => 0)) (stamp F.T h.n i) ≤
      ENNReal.ofReal (constantFee F.R F.T 0 / ((blockCount F.N:ℝ)*F.A₀)) := by
  have t := len_pos h
  have b := FreePin.trunc_vol h.n h.short F.T i.val
  apply le_trans _ (ENNReal.ofReal_le_ofReal (stamped_fee h))
  apply ordinary_fee h measurable_const (fun _ _ => le_rfl)
    (stamp_meas h.short h.n i) (blockTrunc_measurableSet ..) _ t.le
      (by positivity) b (zero_profile b)
  intro j a f
  exact (bin_law h.short h.n).2.2 F.T le_rfl i ⟨Ioc_subset_Icc_self f,a⟩

end
end NewtonI.Tree

