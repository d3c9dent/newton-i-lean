import NewtonI.Bulk.Near

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Occupation Net
open scoped Classical
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u p d U : ℝ} {i j : Fin A.n}
variable {k : ℕ} {C D G r ρ : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {S : NewtonSample A.D.B A.n Ω} {ω : Ω}

open Bulk

abbrev massAt (i j : Fin A.n) (u t : ℝ) := ∫ v in Icc u t, ‖R.P.force i j v‖
abbrev kick (i j : Fin A.n) (u t : ℝ) := ∫ v in Icc u t, R.P.force i j v
abbrev measAt (i j : Fin A.n) (u t r : ℝ) (ν : ℕ) :=
  R.N⁻¹ * R.sampleA i j r (Icc u t) ν
abbrev offset (i j : Fin A.n) (u t r : ℝ) :=
  R.kick i j u t - R.N⁻¹ • R.sampleF i j r (Icc u t)
lemma mass_nn (i j : Fin A.n) (u t : ℝ) : 0 ≤ R.massAt i j u t := integral_nonneg
  (fun _ => norm_nonneg _)
lemma kick_norm (i j : Fin A.n) (u t : ℝ) : ‖R.kick i j u t‖ ≤ R.massAt i j u t :=
  norm_integral_le_integral_norm _
lemma force_eq (i j : Fin A.n) (p : ℝ) :
    R.P.force i j p = R.N⁻¹ • gravity (R.P.y i j p) := by
  rw [gravity,smul_neg,Prefix.force,pairForce,neg_smul]; rfl
lemma force_norm (i j : Fin A.n) (p : ℝ) :
    ‖R.P.force i j p‖ = R.N⁻¹*(R.P.r i j p ^ 2)⁻¹ := by
  rw [R.force_eq,norm_smul,Real.norm_of_nonneg (inv_pos.mpr R.nn).le,norm_gravity]

lemma mass_total (i j : Fin A.n) : R.massAt i j 0 R.P.s = R.P.I i j := by
  simp_rw [massAt,R.force_norm,Prefix.I,Passage.total,intervalIntegral.integral_of_le R.P.origin,
    integral_Icc_eq_integral_Ioc]
  rfl
lemma mass_sub (i j : Fin A.n) (h : Icc u t ⊆ R.P.J) : R.massAt i j u t ≤ R.P.I i j := by
  rw [← R.mass_total]
  exact setIntegral_mono_set (R.P.cforce i j).norm.integrableOn_Icc
    (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun _ hp => h hp)

lemma meas_nn (i j : Fin A.n) (u t r : ℝ) (ν : ℕ) : 0 ≤ R.measAt i j u t r ν :=
  mul_nonneg (inv_pos.mpr R.nn).le (integral_nonneg (fun _ =>
    inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)))

lemma gap_cost (h : R.offHeavy i j) (ht : p ∈ R.P.J)
    (hc : R.gap i j p/2 ≤ R.P.r i j p ∧ R.P.r i j p ≤ 2*R.gap i j p) :
    ‖R.P.force i j p‖ ≤ 4*(R.N⁻¹ * (R.gap i j p^2)⁻¹) ∧
    R.N⁻¹ * (R.gap i j p^3)⁻¹ ≤ 8*R.cube i j p := by
  have hp := R.P.rr h.1 ht
  have hq : 0 < R.gap i j p := by linarith [hc.2]
  rw [R.force_norm,cube,← mul_assoc, mul_comm 4,mul_assoc,
    ← mul_assoc 8,mul_comm 8,mul_assoc]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr R.nn).le
    apply (inv_anti₀ (pow_pos (half_pos hq) 2) (pow_le_pow_left₀
      (half_pos hq).le hc.1 2)).trans_eq
    field_simp
    ring
  · apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr R.nn).le
    have h' : R.P.r i j p/2 ≤ R.gap i j p := by linarith [hc.2]
    apply (inv_anti₀ (pow_pos (half_pos hp) 3) (pow_le_pow_left₀
      (half_pos hp).le h' 3)).trans_eq
    field_simp
    ring


end
end NewtonI.Physical.Trial
