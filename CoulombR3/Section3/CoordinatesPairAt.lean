import CoulombR3.Section3.CoordinatesCostAt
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

variable {L : Layout V} {ha : 0 ≤ a} {A : Path a (Op (State n))}
    {g h : Force a V} {P P' η η' X Y : ℝ}

theorem pairAt (p q : V) (F : Path a (Op R3)) (b : L.Bound ha A Y)
    {d : ℝ → ℝ} (id : IntegrableOn d (Icc 0 a)) (wd : (∫ t in Icc 0 a, d t) ≤ η)
    {c : V → ℝ → ℝ} (ic : ∀ i, IntegrableOn (c i) (Icc 0 a))
    {B : V → ℝ} (wc : ∀ i, (∫ t in Icc 0 a, c i t) ≤ B i)
    (col : ∀ u, L.off a u → ∀ j x, ‖x‖ ≤ 1 → ∀ t ∈ Icc 0 a,
      ‖curve ha F t (diff (L.column ha A u j x t) p q)‖ ≤ c j t + d t * Y)
    (diag : ∀ t, L.off a t → ∀ j x, ‖x‖ ≤ 1 →
      ‖curve ha F t (diff (L.column ha A t j x t) p q)‖ ≤ d t * Y) :
    L.CostAt ha A (pair p q F) (fun j => 2*B j) (2*η) Y := by
  let e := fun t => 2 * (d t * Y)
  have ie : IntegrableOn e (Icc 0 a) := (id.mul_const Y).const_mul 2
  have e0 : (∫ t in Icc 0 a, e t) ≤ 2*η*Y := by
    unfold e
    rw [integral_const_mul,integral_mul_const,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by gcongr) b.1
  refine ⟨?_,e,ie,e0,?_⟩
  · intro u hu j x hx
    have iz := L.green_int_time ha A u (fire j x)
    apply le_trans (b:=(∫ t in Icc 0 a, 2 * (c j t + d t * Y)))
    · apply integral_mono_ae (mass_int ha (pair p q F) iz)
        (((ic j).add (id.mul_const Y)).const_mul 2)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact pair_sum_le p q F (projIcc 0 a ha t) (fun _ => L.column ha A u j x t)
        (fun _ => col u hu j x hx t ht)
    rw [integral_const_mul, integral_add (ic j) (id.mul_const Y), mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_left (wc j) (by norm_num)) (by
      rwa [← integral_const_mul])
  intro t ht x hx
  exact pair_sum_le p q F (projIcc 0 a ha t) (fun j => L.column ha A t j (x j) t)
    (fun j => diag t ht j (x j) (hx j))

end
end CoulombR3.Section3.Coordinates
