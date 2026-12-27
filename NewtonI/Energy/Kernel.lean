import NewtonI.Energy.Slice

/-! Absolute integrability of the attractive field. The bound comes
from the spatial unit-ball singularity and compact velocity support. -/
open Set Function MeasureTheory
open scoped ENNReal Classical RealInnerProductSpace
open CoulombR3.Section1 CoulombR3.Section2.Background
namespace NewtonI
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 8192

lemma gravity_meas : Measurable gravity := measurable_coulombK.neg
namespace NewtonBackground
variable (B : NewtonBackground) {t : ℝ}

def kernelC := 1+B.Cf * (4*Real.pi * VP.ballVol B.C0)
lemma kernelC_pos : 0 < B.kernelC := by
  have := B.hCf
  have : 0 < B.C0 := by linarith [B.hC0]
  unfold kernelC VP.ballVol; positivity

lemma gravity_int (ht : t ∈ Icc 0 B.T) (x : R3) :
    Integrable (fun z => gravity (x-z.1)) (B.law t) :=
  (B.int_iff ht _).mpr (B.hE_self t ht x).1

lemma gravity_mean (ht : t ∈ Icc 0 B.T) (x : R3) :
    (∫ z, gravity (x-z.1) ∂B.law t) = B.E t x := by
  rw [B.integrate ht]
  exact (B.hE_self t ht x).2.symm

lemma major (ht : t ∈ Icc 0 B.T) (x : R3) (z : PhasePoint) :
    B.f t z * ‖gravity (x-z.1)‖ ≤ B.f t z + B.Cf * nearK B.C0 (flipAt x z) := by
  have hh := B.hf_nonneg t ht z
  have hu : B.f t z ≠ 0 → ‖(flipAt x z).2‖ ≤ B.C0 :=
    fun hz => (le_add_of_nonneg_left (norm_nonneg _)).trans (B.hf_support _ ht z hz)
  have h := VP.residual_major B.C0 (flipAt x z) B.hCf.le
    ((Real.norm_of_nonneg hh).le.trans (B.hf_bound _ ht z)) hu
  rw [norm_smul,Real.norm_of_nonneg hh] at h
  have ho := mul_le_mul_of_nonneg_left (VP.outer_bound (x-z.1)) hh
  have he : gravity (x-z.1) = VP.outer (x-z.1) + VP.residual (flipAt x z).1 := by
    change gravity (x-z.1) = _ + VP.residual (x-z.1)
    rw [VP.residual,add_sub_cancel]
  rw [he]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) hh).trans
  rw [mul_add]
  exact add_le_add (by simpa using ho) h

lemma gravity_norm (ht : t ∈ Icc 0 B.T) (x : R3) :
    (∫ z, ‖gravity (x-z.1)‖ ∂B.law t) ≤ B.kernelC := by
  have him := (B.int_iff ht _).mp (B.gravity_int ht x).norm
  have hi : Integrable (fun z => nearK B.C0 (flipAt x z)) :=
    ((flip_vol x).integrable_comp (near_int B.C0).1).mpr (near_int B.C0)
  rw [B.integrate ht]
  apply (integral_mono him ((B.density_int ht).add (hi.const_mul B.Cf)) (B.major ht x)).trans_eq
  simp only [Pi.add_apply]
  rw [integral_add (B.density_int ht) (hi.const_mul _),integral_const_mul,B.density_mean ht,
    (flip_vol x).integral_comp (flipAt x).measurableEmbedding (nearK B.C0),
    VP.integral_nearK (zero_le_one.trans B.hC0)]
  rfl

end NewtonBackground
end
end NewtonI
