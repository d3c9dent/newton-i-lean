import CoulombR3.Section3.CoordinatesJump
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

theorem duhamel (ha : 0 ≤ a) (A : Path a (Op E)) {f z : ℝ → E} {y : E}
    (i : IntegrableOn f (Icc 0 a)) (j : IntegrableOn z (Icc 0 a))
    (h : ∀ t ∈ Icc 0 a, z t = y + ∫ r in (0:ℝ)..t, curve ha A r (z r) + f r) :
    ∀ t ∈ Icc 0 a, z t = evolution ha A t y + driven ha A f t := by
  let g := fun r => z r - evolution ha A r y
  have q := (fundamental ha A).solution y
  have k : IntervalIntegrable (fun r => curve ha A r (z r) + f r) volume 0 a := (intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr
    ((on_apply (cont_curve ha A).continuousOn j).add i)
  have zero : g 0 = 0 := by
    unfold g; rw [h 0 ⟨le_rfl,ha⟩,start]; simp
  have p : Prim a g (fun r => curve ha A r (g r) + f r) := by
    have e : (fun r => curve ha A r (g r) + f r) =
        (fun r => curve ha A r (z r) + f r - curve ha A r (evolution ha A r y)) := by
      funext r
      unfold g
      rw [map_sub]; abel
    rw [e]
    refine ⟨k.sub q.int,?_⟩
    intro t ht
    have sub : uIcc 0 t ⊆ uIcc 0 a := by
      rw [uIcc_of_le ht.1,uIcc_of_le ha]
      exact Icc_subset_Icc_right ht.2
    rw [zero,sub_zero,intervalIntegral.integral_sub (k.mono_set sub) (q.subint ht),← q.eq _ ht,
      start,ContinuousLinearMap.id_apply]
    unfold g
    rw [h _ ht]; abel
  intro t ht
  exact sub_eq_iff_eq_add'.mp (driven_unique ha A
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr i) zero p ht)

variable {V : Set (Fin n)}

namespace Layout
variable (L : Layout V)

theorem green_int (ha : 0 ≤ a) (A : Path a (Op (State n))) {f : ℝ → State n}
    (i : IntegrableOn f (Icc 0 a)) (t : ℝ) :
    IntegrableOn (fun r => L.green ha A t r (f r)) (Icc 0 a) :=
  (kick_int ha A i t).sub ((forward ha A t).comp (undo (L.matrix ha A)) |>.integrable_comp
    (L.source_int ha A i))

theorem superpose (ha : 0 ≤ a) (A : Path a (Op (State n))) (fit : L.Fits a)
    (reg : (L.matrix ha A).det ≠ 0) {f z : ℝ → State n} {y : Phases V}
    (i : IntegrableOn f (Icc 0 a)) (j : IntegrableOn z (Icc 0 a))
    (h : ∀ t ∈ Icc 0 a, z t = put V y + ∫ r in (0:ℝ)..t, curve ha A r (z r) + f r)
    (obs : ∀ i, L.row i (z (L.anchor i)) = 0) :
    ∀ t ∈ Icc 0 a, z t = ∫ r in Icc 0 a, L.green ha A t r (f r) := by
  let J := fun r => L.source ha A r (f r)
  have e := duhamel ha A i j h
  have q : L.matrix ha A y + (∫ r in Icc 0 a, J r) = 0 := by
    funext v
    have ht : L.anchor v ∈ Icc 0 a := ⟨le_max_right _ _,fit v⟩
    have ht' := obs v
    rw [e _ ht,map_add] at ht'
    rw [Pi.add_apply,L.source_integral ha A i fit]
    exact ht'
  have a₀ : undo (L.matrix ha A) (∫ r in Icc 0 a, J r) = -y := by
    rw [← neg_eq_of_add_eq_zero_right q,map_neg,left_inv reg]
  intro t ht
  let R := (forward ha A t).comp (undo (L.matrix ha A))
  have b := L.source_int ha A i
  have r : (∫ v in Icc 0 a, R (J v)) = -evolution ha A t (put V y) := by
    rw [R.integral_comp_comm b]
    change evolution ha A t (put V (undo (L.matrix ha A) (∫ v in Icc 0 a, J v))) = _
    rw [a₀,map_neg,map_neg]
  change z t = ∫ v in Icc 0 a, kick ha A t v (f v) - R (J v)
  rw [integral_sub (kick_int ha A i t) (R.integrable_comp b),kick_integral ha A i ht,r,e _ ht]
  abel
end Layout

end
end CoulombR3.Section3.Coordinates
