import CoulombR3.Section3.VolumeRotation
import CoulombR3.Section3.VolumeSlowLaw
import CoulombR3.Section3.VolumeBridgeLaw
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}


variable {N T R c a A r u q t y s p d : ℝ} {z z' : PhasePoint}


variable {U : Pins.Calibration} {ν : ℝ}

variable {M K D X : ℝ} {μ : Measure RoughPin}

structure Control (a T R M D : ℝ) (μ : Measure RoughPin) : Prop where
  mass : μ univ ≤ ENNReal.ofReal M
  dom : ∃ m : Measure R3, IsProbabilityMeasure m ∧ μ ≤ ENNReal.ofReal D • FreePin.ref a T R m
  symm : Invariant μ

lemma velocity_grow {r R : ℝ} (h : r ≤ R) :
    roughPinVelocityLaw r ≤ roughPinVelocityLaw R := by
  apply Measure.le_iff.mpr
  intro U m
  rw [roughPinVelocityLaw,roughPinVelocityLaw,withDensity_apply _ m,withDensity_apply _ m]
  exact lintegral_mono' (Measure.restrict_mono le_rfl
    (Measure.restrict_mono (Metric.closedBall_subset_closedBall h) le_rfl)) le_rfl

lemma Control.fin (b : Control a T R M D μ) : IsFiniteMeasure μ :=
  ⟨b.mass.trans_lt ENNReal.ofReal_lt_top⟩

lemma Control.weaken {r C L : ℝ} (b : Control a T r C L μ)
    (rp : 0 < R) (h : r ≤ R) (m : C ≤ M) (p : L ≤ D) :
    Control a T R M D μ := by
  refine ⟨b.mass.trans (ENNReal.ofReal_le_ofReal m),?_,b.symm⟩
  obtain ⟨z,hz,t⟩ := b.dom
  let : IsFiniteMeasure (roughPinVelocityLaw R) :=
    ⟨(roughPinVelocityLaw_total rp).trans_lt ENNReal.ofReal_lt_top⟩
  have q : FreePin.ref a T r z ≤ FreePin.ref a T R z :=
    Measure.prod_mono le_rfl (Measure.prod_mono le_rfl (velocity_grow h))
  refine ⟨z,hz,t.trans ?_⟩
  intro E
  rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal p) (q E)

lemma control_free (hn : 3 ≤ N) (hc : 0 < c) (hr : 1 ≤ R)
    (hs : c/N ≤ 1) (ha : 0 < a) (ht : 0 < T) (hA : 0 < A) :
    Control a T R (FreePin.cost c R T / A)
      (FreePin.Cden c R a T A * Real.log N ^ 3) (volume.withDensity (free N c R a T A)) :=
  ⟨total_free hn hc hr (hs.trans hr) ha ht hA,free_rough hn hc hr hs ha ht hA,
    invariant (free_meas ..) (free_turn N c R a T A)⟩

lemma control_bridge (hn : 3 ≤ N) (r : 1 ≤ R) (p : N⁻¹ ≤ boxScaleP0 N d)
    (ap : 0 < a) (tp : 0 < T) :
    Control a T (R+4) (FreePin.Z 1 (R+4) * refCost a T (R+4)) (FreePin.Z 1 (R+4))
      (volume.withDensity (bridge N d R a T)) :=
  ⟨bridge_mass hn r p ap tp,bridge_rough hn r p a T,
    invariant (bridge_meas ..) (bridge_turn N d R a T)⟩

def slowTax (N ν : ℝ) := ENNReal.ofReal (N^(13*ν))

lemma control_slow (tp : 0 < T) (ap : 0 < a) (xp : 0 < X) (rp : 0 < R)
    (v : 0 < ν) (l : 15*ν ≤ 2/3) : ∀ᶠ N in atTop,
    Control a T R 1 1 ((slowTax N ν)⁻¹ • volume.withDensity (slowPin a T N ν X)) := by
  filter_upwards [slow_laws tp ap xp rp v (by linarith),eventually_ge_atTop (1:ℝ)] with N h n
  have p : 1 ≤ slowTax N ν := by
    simpa [slowTax] using ENNReal.ofReal_le_ofReal (Real.one_le_rpow n (by positivity : 0 ≤ 13*ν))
  have k : slowTax N ν ≠ 0 := ne_of_gt (zero_lt_one.trans_le p)
  have j := invariant (slow_meas ..) (slow_turn a T N ν X)
  refine ⟨?_,?_,fun g => (j g).smul_measure _⟩
  · rw [smul_apply,smul_eq_mul,ENNReal.ofReal_one]
    have z : N^(-(2/3:ℝ)+15*ν) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos n (by linarith)
    exact (mul_le_mul' (ENNReal.inv_le_one.mpr p) (h.1.trans (ENNReal.ofReal_le_ofReal z))).trans_eq (by simp)
  obtain ⟨m,g,c⟩ := h.2
  refine ⟨m,g,?_⟩
  rw [ENNReal.ofReal_one,one_smul]
  intro E
  rw [smul_apply,smul_eq_mul]
  calc
    _ ≤ (slowTax N ν)⁻¹ * (slowTax N ν * FreePin.ref a T R m E) := by
      apply mul_le_mul_right; exact c E
    _ = _ := by rw [←mul_assoc,ENNReal.inv_mul_cancel k ENNReal.ofReal_ne_top,one_mul]

end
end CoulombR3.Section3.TreeVolume
