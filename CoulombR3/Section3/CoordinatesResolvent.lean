import CoulombR3.Section3.CoordinatesCorrect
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


variable {V : Set (Fin n)}

namespace Layout
variable (L : Layout V)

/-- Resolvent identity, valid for all columns, including right limits at
measurement times. Off-diagonal estimates will only need the open gaps. -/
theorem resolvent_formula (ha : 0 ≤ a) (A B : Path a (Op (State n))) (fit : L.Fits a)
    (reg : (L.matrix ha A).det ≠ 0) (r : ℝ) (ok : (L.matrix ha (stage A B r)).det ≠ 0)
    (x : State n) {t u : ℝ} (ht : t ∈ Icc 0 a) (hu : u ∈ Icc 0 a) :
    L.green ha (stage A B r) t u x - L.green ha A t u x =
      ∫ v in Icc 0 a, L.green ha A t v
        (r • curve ha B v (L.green ha (stage A B r) v u x)) := by
  let C := stage A B r
  let z := fun v => L.green ha C v u x
  let w := fun v => L.green ha A v u x
  let f := fun v => r • curve ha B v (z v)
  let y := -(L.adjust ha C u x) - -(L.adjust ha A u x)
  have iz : IntegrableOn z (Icc 0 a) := L.green_int_time ha C u x
  have iw : IntegrableOn w (Icc 0 a) := L.green_int_time ha A u x
  have hi : IntegrableOn f (Icc 0 a) :=
    (on_apply (cont_curve ha B).continuousOn iz).smul r
  have h (s : ℝ) (hs : s ∈ Icc 0 a) :
      z s - w s = put V y + ∫ v in (0:ℝ)..s, curve ha A v (z v - w v) + f v := by
    have h1 : IntervalIntegrable (fun v => curve ha C v (z v)) volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
        ((on_apply (cont_curve ha C).continuousOn iz).mono_set (Icc_subset_Icc_right hs.2))
    have h2 : IntervalIntegrable (fun v => curve ha A v (w v)) volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
        ((on_apply (cont_curve ha A).continuousOn iw).mono_set (Icc_subset_Icc_right hs.2))
    have diff : (fun v => curve ha A v (z v - w v) + f v) =
        fun v => curve ha C v (z v) - curve ha A v (w v) := by
      funext v
      have eq : curve ha C v = curve ha A v + r • curve ha B v := rfl
      rw [eq,map_sub,add_apply,smul_apply]
      unfold f
      abel
    rw [diff,intervalIntegral.integral_sub h1 h2]
    unfold y z w
    rw [L.green_eq ha C x hs hu,L.green_eq ha A x hs hu,map_sub]
    abel
  apply L.superpose ha A fit reg hi (show IntegrableOn (fun v => z v - w v) (Icc 0 a) from iz.sub iw)
    h _ t ht
  intro i
  rw [map_sub,L.measurements ha C fit ok,L.measurements ha A fit reg,sub_zero]
end Layout

end
end CoulombR3.Section3.Coordinates
