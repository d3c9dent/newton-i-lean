import CoulombR3.Section3.CoordinatesParam
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


variable [CompleteSpace E] [FiniteDimensional ℝ E]

lemma evo_cont (ha : 0 ≤ a) (A : Path a (Op E)) : Continuous (evolution ha A) := by
  rw [continuous_clm_apply]
  exact fun x => cont_curve ha (solve ha A x)

lemma evt_deriv (ha : 0 ≤ a) (A : Path a (Op E)) {t : ℝ} (h : t ∈ Ioo 0 a) :
    HasDerivAt (evolution ha A) ((curve ha A t).comp (evolution ha A t)) t := by
  let g := fun s => (curve ha A s).comp (evolution ha A s)
  have c : Continuous g := (cont_curve ha A).clm_comp (evo_cont ha A)
  have d := intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable (0:ℝ) t)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt
  apply (d.add_const (evolution ha A 0)).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds h.1 h.2] with s hs
  exact sub_eq_iff_eq_add.mp ((fundamental ha A).2.eq s hs)

omit [FiniteDimensional ℝ E] in
theorem evo_at (ha : 0 ≤ a) (A : Path a (Op E)) (t : ℝ) :
    Injective (evolution ha A t) := by
  suffices hi : ∀ x : E, evolution ha A t x = 0 → x = 0 by
    intro x y h
    exact sub_eq_zero.mp (hi (x-y) (by rw [map_sub,h,sub_self]))
  intro x eq
  let s := projIcc 0 a ha t
  let f := fun r => evolution ha A r x
  have hs : f s = 0 := by
    change evolution ha A s x = 0
    rw [evolution,projIcc_of_mem ha s.property]
    exact eq
  have c : Continuous f := cont_curve ha (solve ha A x)
  let g := fun r => curve ha A r (f r)
  have ci : Continuous g := (cont_curve ha A).clm_apply c
  have p := (fundamental ha A).solution x
  have b (u) (hu : u ∈ Icc 0 a) : ‖f u‖ ≤ 0 + ∫ r in uIoc s.val u, ‖A‖ * ‖f r‖ := by
    have sub : f u - f s = ∫ r in s.val..u, g r := by
      rw [← intervalIntegral.integral_interval_sub_left (p.subint hu) (p.subint s.property),
        ← p.eq _ hu, ← p.eq _ s.property,sub_sub_sub_cancel_right]
    rw [hs,sub_zero] at sub
    rw [zero_add,sub]
    apply intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    apply setIntegral_mono_on (ci.norm.integrableOn_Icc.mono_set uIoc_subset_uIcc)
      ((continuous_const.mul c.norm).integrableOn_Icc.mono_set uIoc_subset_uIcc)
      measurableSet_uIoc
    exact fun r _ => (curve ha A r).le_of_opNorm_le (A.norm_coe_le_norm _) (f r)
  have w := rough_gronwall_unordered s.property (norm_nonneg A) le_rfl c.norm.continuousOn b
    0 ⟨le_rfl,ha⟩
  simpa [f,start] using w

def iso (ha : 0 ≤ a) (A : Path a (Op E)) (t : ℝ) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofBijective (evolution ha A t)
    (LinearMap.ker_eq_bot.mpr (evo_at ha A t)) (LinearMap.range_eq_top.mpr
      (LinearMap.surjective_of_injective (f:=(evolution ha A t).toLinearMap) (evo_at ha A t)))

def back (ha : 0 ≤ a) (A : Path a (Op E)) (t : ℝ) := (iso ha A t).symm.toContinuousLinearMap

@[simp] lemma evo_back (ha : 0 ≤ a) (A : Path a (Op E)) (t : ℝ) (x : E) :
    evolution ha A t (back ha A t x) = x := (iso ha A t).apply_symm_apply _

@[simp] lemma back_evo (ha : 0 ≤ a) (A : Path a (Op E)) (t : ℝ) (x : E) :
    back ha A t (evolution ha A t x) = x := (iso ha A t).symm_apply_apply _

theorem back_cont (ha : 0 ≤ a) (A : Path a (Op E)) : Continuous (back ha A) := by
  have e : back ha A = Ring.inverse ∘ evolution ha A :=
    funext fun t => (Ring.inverse_unit (iso ha A t).toUnit).symm
  rw [e,continuous_iff_continuousAt]
  intro t
  exact (hasFDerivAt_ringInverse (𝕜:=ℝ) (iso ha A t).toUnit).continuousAt.comp
    (f:=evolution ha A) (evo_cont ha A).continuousAt

end
end CoulombR3.Section3.Coordinates
