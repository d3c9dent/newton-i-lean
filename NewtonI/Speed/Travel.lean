import NewtonI.Speed.Peak

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2
open scoped Classical
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u : ℝ} {i j : Fin A.n}

def surplus (i : Fin A.n) (t : ℝ) := max 0 (‖R.P.V i t‖-R.Cvel)
lemma over_nn (i : Fin A.n) (t : ℝ) : 0 ≤ R.surplus i t := le_max_left _ _
lemma c_over (i : Fin A.n) : ContinuousOn (R.surplus i) R.P.J :=
  continuousOn_const.sup ((R.P.cV i).norm.sub continuousOn_const)
lemma speed_over (i : Fin A.n) (t : ℝ) : ‖R.P.V i t‖ ≤ R.Cvel+R.surplus i t :=
  sub_le_iff_le_add'.mp (le_max_right _ _)

lemma total_over (s : R.Stopped) (l : R.light) (i : Fin A.n) :
    (∫ t in R.P.J, R.surplus i t) ≤ 12*R.N⁻¹ := by
  by_cases h : R.calm i
  · have he : R.surplus i =ᵐ[volume.restrict R.P.J] fun _ => 0 := by
      filter_upwards [ae_restrict_mem (s:=R.P.J) measurableSet_Icc] with t ht
      exact max_eq_left (sub_nonpos.mpr (R.calm_speed s l h ht))
    rw [integral_congr_ae he,integral_zero]
    exact mul_nonneg (by norm_num) (inv_nonneg.mpr R.nn.le)
  unfold calm at h
  push Not at h
  obtain ⟨e,hi,h⟩ := h
  apply le_trans _ (R.arc s h.1).travel_integral
  apply setIntegral_mono_on (R.c_over i).integrableOn_Icc
    (R.arc s h.1).cexcess.integrableOn_Icc measurableSet_Icc
  intro t ht
  exact max_le_max le_rfl (by linarith only [R.by_fall s h hi ht])

lemma part_over (s : R.Stopped) (l : R.light) (i : Fin A.n) {B : Set ℝ} (hb : B ⊆ R.P.J) :
    (∫ t in B, R.surplus i t) ≤ 12*R.N⁻¹ :=
  (setIntegral_mono_set (R.c_over i).integrableOn_Icc (Eventually.of_forall (R.over_nn i))
    (Eventually.of_forall fun _ h => hb h)).trans (R.total_over s l i)

theorem travel (s : R.Stopped) (l : R.light) (i : Fin A.n) {B : Set ℝ} (hm : MeasurableSet B)
    (hb : B ⊆ R.P.J) :
    (∫ t in B, ‖R.P.V i t‖) ≤ volume.real B*R.Cvel + 12*R.N⁻¹ := by
  have hf : IntegrableOn (fun _ => R.Cvel) B volume :=
    integrableOn_const ((measure_mono hb).trans_lt measure_Icc_lt_top).ne
  have hi : IntegrableOn (R.surplus i) B volume := (R.c_over i).integrableOn_Icc.mono_set hb
  apply (setIntegral_mono_on ((R.P.cV i).norm.integrableOn_Icc.mono_set hb)
    (hf.add hi) hm (fun _ _ => R.speed_over i _)).trans
  simp only [Pi.add_apply]
  rw [integral_add hf hi,setIntegral_const,smul_eq_mul]
  exact add_le_add le_rfl (R.part_over s l i hb)

theorem position (s : R.Stopped) (l : R.light) (i : Fin A.n) (ht : t ∈ R.P.J) :
    ‖R.P.X i t‖ ≤ A.M+R.Cvel+12 := by
  have hd : (∫ u in (0:ℝ)..t, R.P.V i u) = R.P.X i t - R.P.X i 0 :=
    increment (fun _ hu => (R.P.regular.dx hu i).hasDerivWithinAt) (R.P.cV i) ht
  have he := R.travel s l i measurableSet_Icc (Icc_subset_Icc_right ht.2)
  rw [Real.volume_real_Icc,sub_zero,max_eq_left ht.1] at he
  have hh := (norm_bound (f:=R.P.V i) 0 t)
  rw [hd,uIcc_of_le ht.1] at hh
  have h₀ : ‖R.P.X i 0‖ ≤ A.M := by
    rw [X,R.P.regular.initial]
    exact (norm_fst_le (R.P.x i)).trans (R.init.compact i)
  linarith only [norm_le_norm_sub_add (R.P.X i t) (R.P.X i 0),hh,he,h₀,
    mul_le_of_le_one_left R.vel_pos.le ((R.P.full ht).2.trans A.D.B.hT_le_one),
    inv_le_one_of_one_le₀ R.one]

end
end NewtonI.Physical.Trial
