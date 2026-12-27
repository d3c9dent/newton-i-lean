import CoulombR3.Section3.CoordinatesReturn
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


open Sync Exterior PinMoment
variable {P Q : GroupSystem n} {T : Twin P Q} {R : Rules (Fin n)}
    {D : Path (duration P Q) (Op (State n))} {L : Layout R.H.verts}
    {i : R.H.verts} {j : Fin n} {x : R3} {u t r Y α σ : ℝ} 

variable {ρ : ℝ}

variable (c : Control R T ρ)
include c

lemma Control.fb_point (Z : R.H.verts → State n) (ht : t ∈ common P Q)
    (h : ∀ l j, ‖pos j (Z l)‖ ≤ Y * (unitFlow R T j t).toReal) :
    (∑ l : R.H.verts, ‖curve T.ha (T.feedback R.H.verts l) t (Z l)‖) ≤
    (influx R T t).toReal * Y := by
  have f (l : R.H.verts) (j : Fin n) := c.flux (t:=t) (i:=l.val) (j:=j) ht
  rw [influx,ENNReal.toReal_sum (fun l _ => ENNReal.sum_ne_top.mpr (fun j _ => f l j)),Finset.sum_mul]
  apply Finset.sum_le_sum
  intro l _
  rw [at_curve T.ha _ ht,T.feedback_val,ENNReal.toReal_sum (fun j _ => f l j), Finset.sum_mul]
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro j _
  rw [norm_neg,ENNReal.toReal_mul]
  have e := (T.raw {s(l.val,j)} _ (Finset.mem_singleton_self _)).2 _ ht
  rw [T.field_val,at_curve T.ha _ ht,← ofReal_norm] at e
  obtain ⟨_,_,b⟩ := T.limited
  have eq := e.trans_eq (ENNReal.ofReal_toReal
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (b _ t ht))).symm
  apply ((T.block l j ⟨t,ht⟩).le_of_opNorm_le
    ((ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp eq) _).trans
  exact (mul_le_mul_of_nonneg_left (h l j) ENNReal.toReal_nonneg).trans_eq (by ring)

theorem Control.bill (h : ExternalRows T R.H.verts D) (y : L.Bound T.ha D Y) :
    L.Cost T.ha D (T.feedback R.H.verts) 0 ρ Y := by
  let e := fun t => (influx R T t).toReal * Y
  have ie : IntegrableOn e (common P Q) := c.influx_int.mul_const _
  have le : (∫ t in common P Q, e t) ≤ ρ*Y := by
    unfold e; rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right c.influx_le y.1
  refine ⟨?_,e,ie,le,?_⟩
  · intro u hu i x hx
    rw [zero_add]
    apply le_trans _ le
    apply integral_mono_ae (mass_int _ _ (L.green_int_time T.ha D u (fire i x))) ie
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact c.fb_point (fun _ => L.column T.ha D u i x t) ht
      (fun _ j => c.norm h y hu i hx j ht)
  intro t ht x hx
  have m := Ioo_subset_Icc_self ht.1
  exact c.fb_point (fun i => L.column T.ha D t i (x i) t) m (fun i j => c.norm h y ht i (hx i) j m)

end
end CoulombR3.Section3.Coordinates
