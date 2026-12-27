import NewtonI.Energy.Conservation

/-! Fluctuations of the independent kinetic observable and its
derivative. The time integral is formed before estimating its size. -/
open Set Function MeasureTheory
open scoped Classical RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.NewtonBackground
open Energy Concentration Particles
noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8192
variable (B : NewtonBackground) {t : ℝ} {n : ℕ}

def drift (u : ℝ) := ∫ z, B.work u z ∂B.seedLaw
def fluct (u : ℝ) (x : State n) := avg (B.work u) x - B.drift u
def displacement (u : ℝ) (x : State n) := avg (B.halfSpeed u) x - B.kin u

lemma drift_meas : Measurable B.drift :=
  B.work_joint.stronglyMeasurable.integral_prod_right'.measurable
lemma drift_bound (ht : t ∈ Icc 0 B.T) : |B.drift t| ≤ B.powerC := by
  apply abs_integral_le_integral_abs.trans
  simpa using integral_mono_ae (B.work_l1 ht).abs (integrable_const B.powerC) (B.work_bound ht)
lemma drift_int (ht : t ∈ Icc 0 B.T) : IntegrableOn B.drift (Icc 0 t) := by
  apply Integrable.of_bound B.drift_meas.aestronglyMeasurable B.powerC
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact B.drift_bound (Icc_subset_Icc_right ht.2 hs)

lemma fluct_meas (n : ℕ) : Measurable (uncurry (B.fluct (n:=n))) := by
  have h (i : Fin n) : Measurable (fun z : ℝ × State n => B.work z.1 (z.2 i)) :=
    B.work_joint.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  exact ((Finset.measurable_fun_sum _ (fun i _ => h i)).div_const _).sub
    (B.drift_meas.comp measurable_fst)

lemma displacement_meas (n : ℕ) (t : ℝ) : Measurable (B.displacement (n:=n) t) :=
  (avg_meas n (B.half_meas t)).sub measurable_const

lemma fluct_int_sq (x : State n) :
    IntegrableOn (fun u => (B.fluct u x)^2) (Icc 0 B.T) := by
  have hc : ContinuousOn (fun u => avg (B.work u) x) (Icc 0 B.T) :=
    (continuousOn_finsetSum _ fun i _ => B.work_time (x i)).div_const _
  let f (u : ℝ) := avg (B.work u) x
  have hm : Measurable f := by
    have h (i : Fin n) : Measurable (fun u => B.work u (x i)) :=
      B.work_joint.comp (measurable_id.prodMk (measurable_const (a:=x i)))
    exact (Finset.measurable_fun_sum _ (fun i _ => h i)).div_const _
  have hF : MemLp f 2 (volume.restrict (Icc 0 B.T)) :=
    (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ((hc.pow 2).integrableOn_Icc)
  have hG : MemLp B.drift 2 (volume.restrict (Icc 0 B.T)) := by
    apply MemLp.of_bound B.drift_meas.aestronglyMeasurable B.powerC
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu using B.drift_bound hu
  exact (hF.sub hG).integrable_sq

lemma displacement_change (ht : t ∈ Icc 0 B.T) (x : State n) :
    B.displacement t x - B.displacement 0 x = ∫ u in Icc 0 t, B.fluct u x := by
  have hi (i : Fin n) : IntegrableOn (fun u => B.work u (x i)) (Icc 0 t) :=
    ((B.work_time _).mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc
  have hi' : IntegrableOn (fun u => avg (B.work u) x) (Icc 0 t) :=
    (integrable_finsetSum _ (fun i _ => hi i)).div_const _
  have he : avg (B.halfSpeed t) x - avg (B.halfSpeed 0) x =
      ∫ u in Icc 0 t, avg (B.work u) x := by
    rw [avg,avg,← sub_div,← Finset.sum_sub_distrib]
    simp_rw [B.single_change ht]
    rw [← integral_finsetSum _ (fun i _ => hi i),← integral_div]
    rfl
  rw [displacement,displacement,sub_sub_sub_comm,he,B.kinetic_change ht]
  exact (integral_sub hi' (B.drift_int ht)).symm

lemma displacement_symm (t : ℝ) (σ : Perm n) (x : State n) :
    B.displacement t (permute σ x) = B.displacement t x :=
  congrArg (fun z => z - B.kin t) (avg_symm σ x)

lemma fluct_symm (t : ℝ) (σ : Perm n) (x : State n) :
    B.fluct t (permute σ x) = B.fluct t x :=
  congrArg (fun z => z - B.drift t) (avg_symm σ x)

end
end NewtonI.NewtonBackground
