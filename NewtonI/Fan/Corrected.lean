import NewtonI.Fan.Close

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Occupation Net Fan
open scoped Classical
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u p d U : ℝ} {i j : Fin A.n}
variable {k : ℕ} {C D G r ρ : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {S : NewtonSample A.D.B A.n Ω} {ω : Ω}

def correctedA (i : Fin A.n) (t : ℝ) :=
  (∑ j ∈ R.retained i, R.maskAt i j • R.P.force i j t) + R.P.E i t
def correctedV (i : Fin A.n) (t : ℝ) :=
  (R.P.x i).2 + ∫ v in (0:ℝ)..t, R.correctedA i v

lemma c_correctedA (i : Fin A.n) : ContinuousOn (R.correctedA i) R.P.J :=
  (continuousOn_finsetSum _ (fun j _ => (R.P.cforce i j).const_smul (R.maskAt i j))).add (R.P.cE i)

lemma correctedV_diff (i : Fin A.n) (ht : t ∈ R.P.J) (hu : u ∈ R.P.J) :
    R.correctedV i u - R.correctedV i t = ∫ v in t..u, R.correctedA i v := by
  have h := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (((R.c_correctedA i).mono (R.sub_I ht)).intervalIntegrable)
    (((R.c_correctedA i).mono (uIcc_subset_Icc ht hu)).intervalIntegrable)
  unfold correctedV
  rw [← h]
  abel

private lemma integrate {ι : Type} (I : Finset ι) (f : ι → ℝ → R3)
    (g : ℝ → R3) (c : ι → ℝ)
    (hf : ∀ j, ContinuousOn (f j) (uIcc 0 t)) (hg : ContinuousOn g (uIcc 0 t)) :
    (∫ v in (0:ℝ)..t, (∑ j ∈ I, c j • f j v) + g v) =
      (∑ j ∈ I, c j • (∫ v in (0:ℝ)..t, f j v)) + ∫ v in (0:ℝ)..t, g v := by
  have hc : ContinuousOn (fun v => ∑ j ∈ I, c j • f j v) (uIcc 0 t) :=
    continuousOn_finsetSum _ (fun j _ => (hf j).const_smul (c j))
  rw [intervalIntegral.integral_add hc.intervalIntegrable hg.intervalIntegrable,
    intervalIntegral.integral_finsetSum (f:=fun j v => c j • f j v)
      (fun j _ => (hf j).intervalIntegrable.smul (c j))]
  simp_rw [intervalIntegral.integral_smul]

lemma corr_integral (i : Fin A.n) (ht : t ∈ R.P.J) :
    (∫ v in (0:ℝ)..t, R.correctedA i v) = R.retainedForce i t + ∫ v in (0:ℝ)..t, R.P.E i v :=
  integrate (R.retained i) (R.P.force i) (R.P.E i) (R.maskAt i)
    (fun j => (R.P.cforce i j).mono (R.sub_I ht)) ((R.P.cE i).mono (R.sub_I ht))

lemma correctedV_eq (i : Fin A.n) (ht : t ∈ R.P.J) :
    R.P.V i t = R.correctedV i t + R.P.smooth i (R.maskAt i) t := by
  have h := R.deviation_eq i ht
  rw [deviation] at h
  rw [correctedV,R.corr_integral i ht,sub_eq_iff_eq_add.mp h]
  abel

lemma correctedA_le (s : R.Stopped) (a : R.traceSize) (i : Fin A.n) (hu : u ∈ R.P.J) :
    (∫ v in (0:ℝ)..u, ‖R.correctedA i v‖) ≤ 28802*R.q.K*R.powerMass + A.D.B.Emax := by
  have hm : Icc 0 u ⊆ R.P.J := Icc_subset_Icc_right hu.2
  have h₁ (j : Fin A.n) : IntegrableOn (fun v => ‖R.P.force i j v‖) (Icc 0 u) volume :=
    ((R.P.cforce i j).norm.mono hm).integrableOn_Icc
  have h₂ := integrable_finsetSum (μ:=volume.restrict (Icc 0 u)) (R.retained i)
    (f:=fun j v => ‖R.P.force i j v‖) (fun j _ => h₁ j)
  have he : IntegrableOn (fun _ => A.D.B.Emax) (Icc 0 u) volume :=
    continuousOn_const.integrableOn_Icc
  rw [intervalIntegral.integral_of_le hu.1,← integral_Icc_eq_integral_Ioc]
  apply (setIntegral_mono_on ((R.c_correctedA i).norm.mono hm).integrableOn_Icc
    (h₂.add he) measurableSet_Icc ?_).trans
  · simp only [Pi.add_apply]
    rw [integral_add h₂ he,integral_finsetSum _ (fun j _ => h₁ j),setIntegral_const,
      Real.volume_real_Icc,sub_zero,max_eq_left hu.1,smul_eq_mul]
    apply add_le_add _ (mul_le_of_le_one_left A.D.B.hEmax (R.time_one hu))
    apply le_trans (b:=∑ _ ∈ R.retained i, 28802*R.powerMass)
    · apply Finset.sum_le_sum
      intro j hj
      apply (R.mass_sub i j hm).trans
      rw [← R.P.in_order ((Mask.mem_kept _).mp hj).1]
      exact R.incident_mass s a _
    rw [Finset.sum_const,nsmul_eq_mul,mul_comm 28802 (R.q.K:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (R.degree s i))
      (mul_nonneg (by norm_num) (zero_le_one.trans R.powerMass_one))
  · intro v _
    apply (norm_add_le _ _).trans
    apply add_le_add _ (A.D.B.hE_bound_global _ _)
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j _
    rw [norm_smul,Real.norm_of_nonneg (Mask.nn R.G.w R.F i j)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Mask.one R.G.w R.F i j)

end
end NewtonI.Physical.Trial
