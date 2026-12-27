import NewtonI.Mild.Fubini

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Linear
noncomputable section
set_option maxHeartbeats 950000

set_option synthInstance.maxSize 8192
set_option maxRecDepth 3600
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable {T t s : ℝ} {A : ℝ → Endo E} {x y f : ℝ → E}

omit [CompleteSpace E] in
lemma icc_interval (h : s ≤ t) (f : ℝ → E) :
    (∫ u in Icc s t, f u) = ∫ u in s..t, f u := by
  rw [intervalIntegral.integral_of_le h,integral_Icc_eq_integral_Ioc]

omit [CompleteSpace E] in
lemma primitive_cont (hT : 0 ≤ T) (hf : IntegrableOn f (Icc 0 T)) :
    ContinuousOn (fun u => ∫ v in Icc (0:ℝ) u, f v) (Icc 0 T) := by
  have hi := intervalIntegral.continuousOn_primitive_interval
    (show IntegrableOn f (uIcc 0 T) volume by rwa [uIcc_of_le hT])
  rw [uIcc_of_le hT] at hi
  exact hi.congr fun u hu => icc_interval hu.1 f

lemma primitive_deriv (hc : ContinuousOn f (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun u => ∫ v in Icc (0:ℝ) u, f v) (f t) (Icc 0 T) t := by
  have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) T := ⟨le_rfl,ht.1.trans ht.2⟩
  have hd := intervalIntegral.integral_hasDerivWithinAt_right (a:=0) (s:=Icc 0 T)
    ((hc.mono (uIcc_subset_Icc h₀ ht)).intervalIntegrable)
    (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hc t ht)
  exact hd.congr (fun u hu => icc_interval hu.1 f) (icc_interval ht.1 f)

lemma first_ftc (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (h : s ≤ t)
    (hf : ContinuousOn f (Icc 0 T)) (dx : ∀ u ∈ Icc 0 T, HasDerivWithinAt x (f u) (Icc 0 T) u) :
    (∫ u in Icc s t, f u) = x t - x s := by
  rw [icc_interval h]
  have hi := uIcc_subset_Icc hs ht
  exact segment_ftc (fun u hu => (dx u (hi hu)).mono hi) (hf.mono hi)

lemma twice (hf : IntegrableOn f (Icc 0 t)) :
    (∫ u in Icc (0:ℝ) t, ∫ v in Icc (0:ℝ) u, f v) =
      ∫ v in Icc (0:ℝ) t, (t-v) • f v := by
  have he := triangle (continuousOn_const (c:=ContinuousLinearMap.id ℝ E)) hf
  simp only [ContinuousLinearMap.id_apply] at he
  rw [he]
  apply setIntegral_congr_fun measurableSet_Icc
  intro v hv
  dsimp only
  rw [icc_interval hv.2,intervalIntegral.integral_const]

end
end NewtonI.Linear
