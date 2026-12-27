import NewtonI.Linear.Second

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

omit [CompleteSpace E] [CompleteSpace F] in
lemma apply_int {B : ℝ → E →L[ℝ] F} (hb : ContinuousOn B (Icc s t))
    (hf : IntegrableOn f (Icc s t)) : IntegrableOn (fun u => B u (f u)) (Icc s t) := by
  obtain ⟨C,hc⟩ := isCompact_Icc.exists_bound_of_continuousOn hb
  have hi : Integrable B (volume.restrict (Icc s t)) := hb.integrableOn_Icc
  have h : Continuous (fun p : (E →L[ℝ] F) × E => p.1 p.2) := continuous_fst.clm_apply continuous_snd
  refine (hf.norm.const_mul C).mono'
    (h.comp_aestronglyMeasurable (hi.aestronglyMeasurable.prodMk hf.aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  exact ((B u).le_opNorm (f u)).trans (mul_le_mul_of_nonneg_right (hc u hu) (norm_nonneg _))

omit [CompleteSpace E] [CompleteSpace F] in
lemma triangle_int {B : ℝ → E →L[ℝ] F} (hb : ContinuousOn B (Icc s t))
    (hf : IntegrableOn f (Icc s t)) :
    let μ := volume.restrict (Icc s t)
    Integrable (uncurry fun u v => if v ≤ u then B u (f v) else 0) (μ.prod μ) := by
  intro μ
  have hA : Integrable B μ := hb.integrableOn_Icc
  have hF : Integrable f μ := hf
  have hi : Integrable (fun z : ℝ × ℝ => B z.1 (f z.2)) (μ.prod μ) := by
    have h : Continuous (fun p : (E →L[ℝ] F) × E => p.1 p.2) := continuous_fst.clm_apply continuous_snd
    exact (hA.norm.mul_prod hF.norm).mono'
      (h.comp_aestronglyMeasurable (hA.aestronglyMeasurable.comp_fst.prodMk
        hF.aestronglyMeasurable.comp_snd))
      (Eventually.of_forall fun z => (B z.1).le_opNorm (f z.2))
  exact hi.indicator (measurableSet_le measurable_snd measurable_fst)

theorem triangle {B : ℝ → E →L[ℝ] F} (hb : ContinuousOn B (Icc s t))
    (hf : IntegrableOn f (Icc s t)) :
    (∫ u in Icc s t, B u (∫ v in Icc s u, f v)) =
      ∫ v in Icc s t, ∫ u in Icc v t, B u (f v) := by
  let G := fun u v : ℝ => if v ≤ u then B u (f v) else 0
  have hi := triangle_int hb hf
  change Integrable (uncurry G) _ at hi
  refine Eq.trans ?_ ((integral_integral_swap hi).trans ?_)
  · apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    have he : G u = (Iic u).indicator (fun v => B u (f v)) := by
      funext v; simp [G,Set.indicator]
    have he' : Icc s t ∩ Iic u = Icc s u := by
      ext v; simp only [mem_inter_iff,mem_Icc,mem_Iic]; grind
    dsimp only
    rw [he,setIntegral_indicator measurableSet_Iic,he',
      (B u).integral_comp_comm (hf.mono_set (Icc_subset_Icc_right hu.2))]
  apply setIntegral_congr_fun measurableSet_Icc
  intro v hv
  have he : (fun u => G u v) = (Ici v).indicator (fun u => B u (f v)) := by
    funext u; simp [G,Set.indicator]
  have he' : Icc s t ∩ Ici v = Icc v t := by
    ext u; simp only [mem_inter_iff,mem_Icc,mem_Ici]; grind
  dsimp only
  rw [he,setIntegral_indicator measurableSet_Ici,he']

end
end NewtonI.Linear
