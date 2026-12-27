import NewtonI.Energy.Kernel

/-! Single-particle and pair observables. The potential is a positive
magnitude. We use the double integral against the two phase laws. -/
open Set Function MeasureTheory
open scoped Classical RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI
noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8192
namespace Energy
abbrev PairPoint := PhasePoint × PhasePoint
def field (z : PairPoint) := gravity (z.1.1-z.2.1)
def invDist (z : PairPoint) := ‖z.1.1-z.2.1‖⁻¹
def speed (z : PhasePoint) := (1/2:ℝ)*‖z.2‖^2
def part (z : PairPoint) := ⟪z.1.2,field z⟫
def rate (z : PairPoint) := ⟪z.1.2-z.2.2,field z⟫

lemma field_meas : Measurable field := gravity_meas.comp (measurable_fst.fst.sub measurable_snd.fst)
lemma invDist_meas : Measurable invDist := (measurable_fst.fst.sub measurable_snd.fst).norm.inv
lemma speed_meas : Measurable speed := by unfold speed; fun_prop
lemma part_meas : Measurable part := measurable_fst.snd.inner field_meas
lemma rate_meas : Measurable rate := (measurable_fst.snd.sub measurable_snd.snd).inner field_meas

lemma invDist_sq (z : PairPoint) : invDist z ^ 2 = ‖field z‖ := by
  rw [invDist,field,norm_gravity,inv_pow]
lemma rate_parts (z : PairPoint) : rate z = part z + part z.swap := by
  have he : field z.swap = -field z := by
    change gravity (z.2.1-z.1.1) = -gravity (z.1.1-z.2.1)
    rw [← neg_sub,gravity_neg]
  rw [rate,part,part,he,inner_neg_right,inner_sub_left,sub_eq_add_neg]; rfl

end Energy
open Energy
namespace NewtonBackground
variable (B : NewtonBackground) {t : ℝ}

def kin (t : ℝ) := ∫ z, speed z ∂B.law t
def pot (t : ℝ) := (1/2:ℝ)*(∫ z, invDist z ∂B.square t)
def power (t : ℝ) (z : PhasePoint) := ⟪z.2,B.E t z.1⟫

lemma field_int (ht : t ∈ Icc 0 B.T) : Integrable field (B.square t) := by
  rw [square,integrable_prod_iff field_meas.aestronglyMeasurable]
  refine ⟨ae_of_all _ (fun z => B.gravity_int ht z.1),?_⟩
  apply Integrable.of_bound (field_meas.stronglyMeasurable.norm.integral_prod_right').aestronglyMeasurable
    B.kernelC
  apply ae_of_all
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact B.gravity_norm ht x.1

lemma field_bound (ht : t ∈ Icc 0 B.T) :
    (∫ z, ‖field z‖ ∂B.square t) ≤ B.kernelC := by
  have hi := (B.field_int ht).norm
  rw [square,integral_prod _ hi]
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono_of_nonneg (μ:=B.law t)
      (ae_of_all _ fun x => integral_nonneg (μ:=B.law t)
        (f:=fun y => ‖field (x,y)‖) (fun _ => norm_nonneg _))
      (integrable_const B.kernelC) (ae_of_all _ fun x => B.gravity_norm ht x.1)

lemma invDist_int (ht : t ∈ Icc 0 B.T) : MemLp invDist 2 (B.square t) := by
  rw [memLp_two_iff_integrable_sq invDist_meas.aestronglyMeasurable]
  simp_rw [invDist_sq]
  exact (B.field_int ht).norm

lemma invDist_bound (ht : t ∈ Icc 0 B.T) :
    (∫ z, invDist z^2 ∂B.square t) ≤ B.kernelC := by
  simp_rw [invDist_sq]
  exact B.field_bound ht

lemma kin_phase (ht : t ∈ Icc 0 B.T) :
    B.kin t = ∫ z, B.f t z*((1/2:ℝ)*‖z.2‖^2) := B.integrate ht speed
lemma pot_phase (ht : t ∈ Icc 0 B.T) :
    B.pot t = (1/2:ℝ)*(∫ z, B.f t z*(∫ w, B.f t w*‖z.1-w.1‖⁻¹)) := by
  rw [pot,square,integral_prod _ ((B.invDist_int ht).integrable (by norm_num)),B.integrate ht]
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro z
  dsimp only
  rw [B.integrate ht]
  rfl

end NewtonBackground
end
end NewtonI
