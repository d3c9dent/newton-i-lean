import CoulombR3.Section3.CoordinatesTrace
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

variable {u t : ℝ}
/-- Right-continuous convention for impulses. On position rows a pure
velocity impulse is invisible at its time of application. -/
def impulse (x : E) (t u : ℝ) := if u ≤ t then x else 0

lemma kick_time_int (ha : 0 ≤ a) (A : Path a (Op E)) (u : ℝ) (x : E) :
    IntegrableOn (fun t => kick ha A t u x) (Icc 0 a) := by
  have c := (evo_cont ha A).clm_apply (continuous_const (y:=back ha A u x))
  refine ((c.integrableOn_Icc (μ:=volume) (a:=0) (b:=a)).indicator
    (measurableSet_Ici (a:=u))).congr ?_
  filter_upwards with s
  by_cases h : u ≤ s <;> simp [kick,step,h,Set.indicator]

lemma kick_eq (ha : 0 ≤ a) (A : Path a (Op E)) (x : E) (ht : t ∈ Icc 0 a)
    (hu : u ∈ Icc 0 a) :
    kick ha A t u x = impulse x t u +
      ∫ v in (0:ℝ)..t, curve ha A v (kick ha A v u x) := by
  by_cases h : u ≤ t
  · let y := back ha A u x
    let g := fun v => curve ha A v (evolution ha A v y)
    have e : (fun v => curve ha A v (kick ha A v u x)) = (Ici u).indicator g := by
      funext v
      by_cases z : u ≤ v <;> simp [kick,step,g,y,Set.indicator,z]
    have m : Icc 0 t ∩ Ici u = Icc u t :=
      Subset.antisymm (fun _ p => ⟨p.2,p.1.2⟩) fun _ p => ⟨⟨hu.1.trans p.1,p.2⟩,p.1⟩
    have q := (fundamental ha A).solution y
    have z : (∫ v in u..t, g v) = evolution ha A t y - x := by
      rw [← intervalIntegral.integral_interval_sub_left (q.subint ht) (q.subint hu),
        ← q.eq _ ht,← q.eq _ hu,sub_sub_sub_cancel_right]
      rw [show evolution ha A u y = x from evo_back ha A u x]
    rw [e,intervalIntegral.integral_of_le ht.1,← integral_Icc_eq_integral_Ioc,
        setIntegral_indicator measurableSet_Ici,m,integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le h,z,impulse,ite_eq_left h,kick,ite_eq_left h,
        add_sub_cancel]
    rfl
  have q : (∫ v in (0:ℝ)..t, curve ha A v (kick ha A v u x)) =
      ∫ _v in (0:ℝ)..t, (0:E) := by
    apply intervalIntegral.integral_congr_Ioo_of_le ht.1
    intro v hv
    simp [kick,not_le.mpr (hv.2.trans (lt_of_not_ge h))]
  rw [q]
  simp [kick,h,impulse]


variable {V : Set (Fin n)}

namespace Layout
variable (L : Layout V)

theorem green_int_time (ha : 0 ≤ a) (A : Path a (Op (State n))) (u : ℝ) (x : State n) :
    IntegrableOn (fun t => L.green ha A t u x) (Icc 0 a) :=
  (kick_time_int ha A u x).sub ((evo_cont ha A).clm_apply
    (continuous_const (y:=put V (L.adjust ha A u x)))).integrableOn_Icc

theorem green_eq (ha : 0 ≤ a) (A : Path a (Op (State n))) (x : State n) (ht : t ∈ Icc 0 a)
    (hu : u ∈ Icc 0 a) :
    L.green ha A t u x = put V (-(L.adjust ha A u x)) + impulse x t u +
      ∫ v in (0:ℝ)..t, curve ha A v (L.green ha A v u x) := by
  let y := put V (L.adjust ha A u x)
  have sub : Icc 0 t ⊆ Icc 0 a := Icc_subset_Icc_right ht.2
  have i := (on_apply (cont_curve ha A).continuousOn (kick_time_int ha A u x)).mono_set sub
  have j := (fundamental ha A).solution y
  have e : ∀ s, curve ha A s (L.green ha A s u x) = curve ha A s (kick ha A s u x) -
      curve ha A s (evolution ha A s y) := fun s => map_sub _ _ _
  simp_rw [e]
  rw [intervalIntegral.integral_sub ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr i)
    (j.subint ht),green,sub_apply,ContinuousLinearMap.comp_apply,forward,ContinuousLinearMap.comp_apply,
    kick_eq ha A x ht hu,evolves ha A _ ht,map_neg]
  unfold y
  abel
end Layout

end
end CoulombR3.Section3.Coordinates
