import CoulombR3.Section3.CoordinatesProduct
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


open scoped Interval
lemma on_apply {A : ℝ → E →L[ℝ] F} {x : ℝ → E} (h : ContinuousOn A (Icc 0 a))
    (i : IntegrableOn x (Icc 0 a)) :
    IntegrableOn (fun t => A t (x t)) (Icc 0 a) := by
  obtain ⟨K,hK⟩ := (isCompact_Icc.image_of_continuousOn h.norm).bddAbove
  have m : Continuous (fun v : (E →L[ℝ] F) × E => v.1 v.2) := by fun_prop
  have hm := m.comp_aestronglyMeasurable ((h.aestronglyMeasurable measurableSet_Icc).prodMk
    i.aestronglyMeasurable)
  apply (i.norm.const_mul K).mono' hm
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (A t).le_of_opNorm_le (hK ⟨t,ht,rfl⟩) _

lemma int_apply {A : ℝ → E →L[ℝ] F} {x : ℝ → E} (ha : 0 ≤ a)
    (h : ContinuousOn A (Icc 0 a)) (i : IntervalIntegrable x volume 0 a) :
    IntervalIntegrable (fun t => A t (x t)) volume 0 a := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ha] at i ⊢
  exact on_apply h i

lemma primitive_integral {x : ℝ → E} (i : IntervalIntegrable x volume 0 a) :
    Prim a (fun t => ∫ u in (0:ℝ)..t, x u) x := by
  refine ⟨i,?_⟩
  intro t _
  rw [intervalIntegral.integral_same,sub_zero]

variable [CompleteSpace E] [FiniteDimensional ℝ E]

def driven (ha : 0 ≤ a) (A : Path a (Op E)) (f : ℝ → E) (t : ℝ) :=
  evolution ha A t (∫ r in (0:ℝ)..t, back ha A r (f r))

lemma driven_init (ha : 0 ≤ a) (A : Path a (Op E)) (f : ℝ → E) : driven ha A f 0 = 0 := by
  rw [driven,intervalIntegral.integral_same,map_zero]

theorem driven_eq (ha : 0 ≤ a) (A : Path a (Op E)) {f : ℝ → E}
    (i : IntervalIntegrable f volume 0 a) :
    Prim a (driven ha A f) (fun r => curve ha A r (driven ha A f r) + f r) := by
  have b := primitive_integral (int_apply ha (back_cont ha A).continuousOn i)
  have w := primitive_apply ha (fundamental ha A).2 b
  simp only [evo_back,ContinuousLinearMap.comp_apply] at w
  simpa only [driven,add_comm] using! w

theorem driven_unique (ha : 0 ≤ a) (A : Path a (Op E)) {f g : ℝ → E}
    (i : IntervalIntegrable f volume 0 a) (z : g 0 = 0)
    (q : Prim a g (fun r => curve ha A r (g r) + f r)) :
    EqOn g (driven ha A f) (Icc 0 a) := by
  have p := driven_eq ha A i
  have diff : Prim a (fun t => g t - driven ha A f t)
      (fun t => curve ha A t (g t - driven ha A f t)) := by
    have e : (fun t => curve ha A t (g t - driven ha A f t)) =
        (fun t => (curve ha A t (g t) + f t) - (curve ha A t (driven ha A f t) + f t)) :=
      funext fun _ => by rw [map_sub,add_sub_add_right_eq_sub]
    rw [e]
    refine ⟨q.int.sub p.int,fun t ht => ?_⟩
    rw [intervalIntegral.integral_sub (q.subint ht) (p.subint ht),
      ← q.eq _ ht,← p.eq _ ht,sub_sub_sub_comm]
  have zero : Prim a (fun _ => (0:E)) (fun r => curve ha A r 0) := by
    simp only [map_zero]
    exact ⟨intervalIntegrable_const,by simp⟩
  intro t ht
  exact sub_eq_zero.mp ((adapt ha A).unique diff zero (by rw [z,driven_init,sub_zero]) ht)

theorem response_deriv (ha : 0 ≤ a) (A B : Path a (Op E)) (z : Path a E) :
    EqOn (curve ha (variation ha A B z))
      (driven ha A (curve ha (app B z))) (Icc 0 a) := by
  let w := variation ha A B z
  let f := app A w + app B z
  have e : w = volumePrim ha f := by
    unfold f; rw [map_add]
    exact variation_eq ha A B z
  have d (t : ℝ) (ht : t ∈ Icc 0 a) :
      curve ha w t = ∫ r in (0:ℝ)..t, curve ha f r := by
    rw [at_curve _ _ ht,e]
    rfl
  have start : curve ha w 0 = 0 := by rw [d _ ⟨le_rfl,ha⟩,intervalIntegral.integral_same]
  apply driven_unique ha A ((cont_curve ha _).intervalIntegrable _ _) start
  exact ⟨(cont_curve ha f).intervalIntegrable _ _,fun t ht => by
    rw [start,sub_zero]; exact d t ht⟩

end
end CoulombR3.Section3.Coordinates
