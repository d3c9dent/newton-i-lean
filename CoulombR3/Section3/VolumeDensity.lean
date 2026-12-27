import CoulombR3.Section3.VolumePoint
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


def before (N c R a : ℝ) (j : RoughPin) :=
  if (pre j).2 ∈ FreePin.phase N c R ∧ j.1 ∈ Icc (-band N a (pre j).2) 0 then
    ENNReal.ofReal (start N a (pre j).2) else 0

def after (N c R l T : ℝ) (j : RoughPin) :=
  if j.2 ∈ FreePin.phase N c R ∧ j.1 ∈ Ioc 0 T then ENNReal.ofReal (out N l j.2) else 0

lemma before_meas (N c R a : ℝ) : Measurable (before N c R a) := by
  have m := pre_cont.measurable.snd
  have h : MeasurableSet {j : RoughPin | j.1 ∈ Icc (-band N a (pre j).2) 0} :=
    (measurableSet_le ((band_meas N a).comp m).neg measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)
  exact Measurable.ite ((m (phase_meas ..)).inter h)
    ((start_meas N a).comp m).ennreal_ofReal measurable_const

lemma after_meas (N c R l T : ℝ) : Measurable (after N c R l T) :=
  Measurable.ite ((measurable_snd (phase_meas ..)).inter (measurable_fst measurableSet_Ioc))
    ((out_meas N l).comp measurable_snd).ennreal_ofReal measurable_const

lemma free_split (N c R a T A : ℝ) :
    free N c R a T A = factor N A •
      (after N c R (blockLen T N) T + before N c R a) := by
  funext j
  by_cases u : j.1 ∈ Ioc 0 T
  · have e : pre j = j := by simp [pre,min_eq_right u.1.le]
    simp [free,rate,e,u,before,after,not_le.mpr u.1]
  have p : (pre j).1 = j.1 := rfl
  by_cases m : (pre j).2 ∈ FreePin.phase N c R
  · simp [free,rate,p,m,u,before,after]
  simp [free,m,u,before,after]

lemma base_eq (N c R : ℝ) :
    FreePin.base N c R = volume.restrict (Prod.snd ⁻¹' FreePin.phase N c R) := by
  unfold FreePin.base
  rw [Measure.volume_eq_prod ℝ (R3 × R3),Measure.volume_eq_prod R3 R3]
  have b : (Prod.snd ⁻¹' FreePin.phase N c R : Set RoughPin) = univ ×ˢ FreePin.phase N c R := by ext; simp
  rw [b]
  simpa using (Measure.prod_restrict (μ:=(volume:Measure ℝ))
    (ν:=((volume:Measure R3).prod volume)) (s:=univ) (t:=FreePin.phase N c R))

lemma after_eq (N c R l T : ℝ) : volume.withDensity (after N c R l T) =
    FreePin.pos N c R l (Ioc 0 T) := by
  have m : MeasurableSet (Prod.fst ⁻¹' Ioc 0 T : Set RoughPin) := measurable_fst measurableSet_Ioc
  have h : MeasurableSet (Prod.snd ⁻¹' FreePin.phase N c R : Set RoughPin) :=
    measurable_snd (phase_meas ..)
  rw [FreePin.pos,base_eq,Measure.restrict_restrict m,inter_comm,←withDensity_indicator (h.inter m)]
  congr 1
  funext p
  simp [after,indicator,out]

lemma before_eq (N c R a : ℝ) : volume.withDensity (before N c R a) =
    FreePin.neg N c R a := by
  ext E h
  have m : MeasurableSet (Prod.snd ⁻¹' FreePin.phase N c R : Set RoughPin) :=
    measurable_snd (phase_meas ..)
  have g := FreePin.shear_mp
  rw [withDensity_apply _ h,←g.setLIntegral_comp_preimage h (before_meas ..),
    FreePin.neg,base_eq,Measure.map_apply g.measurable h,withDensity_apply _ (g.measurable h),
    Measure.restrict_restrict (g.measurable h),←lintegral_indicator (g.measurable h),
    ←lintegral_indicator ((g.measurable h).inter m)]
  apply lintegral_congr
  intro j
  by_cases f : j.1 ≤ 0
  · have e : pre (FreePin.shear j) = j := by simp [pre,FreePin.shear,min_eq_left f]
    have p : (FreePin.shear j).1 = j.1 := rfl
    simp only [before,indicator,e,p,mem_inter_iff,mem_preimage,band,start]
    split_ifs <;> simp_all only <;> tauto
  simp [before,indicator,FreePin.shear,f]

end
end CoulombR3.Section3.TreeVolume
