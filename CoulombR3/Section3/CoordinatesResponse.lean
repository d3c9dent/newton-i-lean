import CoulombR3.Section3.CoordinatesOrdinary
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

variable {p q : V} {F : Path a (Op R3)} {k w : ℝ → ℝ} {s : ℝ}

variable {t u r K m c : ℝ}
namespace Layout

variable (quiet : L.Silent ha A p q) (d : Dynamic A) (b : L.Bound ha A X)
    (fit : L.Fits a) (reg : (L.matrix ha A).det ≠ 0)
    (hr : |r| ≤ 1) (ok : (L.matrix ha (stage A (boost (pair p q F)) r)).det ≠ 0)
    (y : L.Bound ha (stage A (boost (pair p q F)) r) Y)
    (M : Dominates F k) (k₀ : (∫ v in Icc 0 a, k v) ≤ K)
    (m₀ : (∫ v in Icc 0 a, |v-c| * k v) ≤ m)
include quiet d b fit reg hr ok y M k₀ m₀

theorem ordinary_response (hu : L.off a u) (ht : t ∈ Icc 0 a)
    (i : V) {x : R3} (hx : ‖x‖ ≤ 1) :
    ‖sep p q (L.column ha (stage A (boost (pair p q F)) r) u i x t) -
      sep p q (L.column ha A u i x t)‖ ≤ 8*X*Y*(|t-c| * K+m) := by
  let g := pair p q F
  let z := L.column ha (stage A (boost g) r) u i x
  have iz : IntegrableOn z (Icc 0 a) := L.green_int_time ha _ u (fire i x)
  have ig := L.green_int ha A ((on_apply (cont_curve ha (boost g)).continuousOn iz).smul r) t
  rw [← map_sub,column,column,L.resolvent_formula ha _ _ fit reg r ok _ ht (Ioo_subset_Icc_self hu.1)]
  apply (le_of_eq (congrArg norm ((sep p q).integral_comp_comm ig).symm)).trans
  apply (norm_integral_le_integral_norm _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (moment_shift M k₀ m₀ t) (by positivity [b.1,y.1]))
  rw [← integral_const_mul]
  apply integral_mono_ae ((sep p q).integrable_comp ig).norm ((moment_int M t).const_mul _)
  filter_upwards [L.off_ae] with v hv
  apply (quiet.point d b hv ht z F hr).trans
  apply le_trans (mul_le_mul_of_nonneg_left (y.pair_mass i hx hu (Ioo_subset_Icc_self hv.1) p q M)
    (by positivity [b.1]))
  rw [abs_sub_comm t]
  exact le_of_eq (by ring)

theorem ordinary_point (hu : L.off a u) (ht : t ∈ Icc 0 a)
    (i : V) {x : R3} (hx : ‖x‖ ≤ 1) {Z : ℝ}
    (old : ‖sep p q (L.column ha A u i x t)‖ ≤ Z) :
    ‖curve ha F t (diff (L.column ha (stage A (boost (pair p q F)) r) u i x t) p q)‖ ≤
      k t * (Z + 8*X*Y*(|t-c| * K+m)) := by
  have v : ‖curve ha F t‖ ≤ k t := by rw [at_curve ha F ht]; exact M.2 _
  apply ((curve ha F t).le_of_opNorm_le v _).trans
  apply mul_le_mul_of_nonneg_left _ (M.nonneg ht)
  rw [add_comm]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add
    (ordinary_response quiet d b fit reg hr ok y M k₀ m₀ hu ht i hx) old)

end Layout

end
end CoulombR3.Section3.Coordinates
