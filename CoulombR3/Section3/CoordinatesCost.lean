import CoulombR3.Section3.CoordinatesNoZero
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

/-- The diagonal uses a separate impulse at the corresponding output
label in every row. There is no factor depending on the number of rows. -/
def focus (ha : 0 ≤ a) (A : Path a (Op (State n))) (g : Force a V) (t : ℝ) (x : Signals V) :=
  ∑ i, ‖curve ha (g i) t (L.column ha A t i (x i) t)‖

structure Cost (ha : 0 ≤ a) (A : Path a (Op (State n))) (g : Force a V) (P η Y : ℝ) : Prop where
  column : ∀ u, L.off a u → ∀ i x, ‖x‖ ≤ 1 →
    (∫ t in Icc 0 a, mass ha g (L.column ha A u i x) t) ≤ P + η*Y
  diagonal : ∃ e : ℝ → ℝ, IntegrableOn e (Icc 0 a) ∧ (∫ t in Icc 0 a, e t) ≤ η*Y ∧
    ∀ t, L.off a t → ∀ x : Signals V, (∀ i, ‖x i‖ ≤ 1) → L.focus ha A g t x ≤ e t

theorem trace_focus (ha : 0 ≤ a) (A : Path a (Op (State n))) (g : Force a V) (t : ℝ) {c : ℝ}
    (b : ∀ x : Signals V, (∀ i, ‖x i‖ ≤ 1) → L.focus ha A g t x ≤ c) :
    |L.diagonal ha A (boost g) t| ≤ 3*c := by
  let w := EuclideanSpace.basisFun (Fin 3) ℝ
  let D := fun i => ((curve ha (g i) t).comp (L.green ha A t t)).comp (fire i)
  have e : L.diagonal ha A (boost g) t = ∑ i, tr (D i) :=
    tr_rows g (projIcc 0 a ha t) (L.green ha A t t)
  rw [e]
  simp_rw [tr,LinearMap.trace_eq_sum_inner _ w]
  rw [Finset.sum_comm]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply le_trans (b:=∑ _j : Fin 3, c)
  · apply Finset.sum_le_sum
    intro j _
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply le_trans _ (b (fun _ => w j) (fun _ => (w.orthonormal.1 j).le))
    apply Finset.sum_le_sum
    intro i _
    exact (abs_real_inner_le_norm (w j) (D i (w j))).trans (by
      rw [w.orthonormal.1 j,one_mul]; exact le_rfl)
  simp

variable {L} {ha : 0 ≤ a} {A : Path a (Op (State n))} {g : Force a V}
    {P η Y : ℝ}

lemma Cost.trace_le (h : L.Cost ha A g P η Y)
    (hi : IntegrableOn (L.diagonal ha A (boost g)) (Icc 0 a)) :
    |∫ t in Icc 0 a, L.diagonal ha A (boost g) t| ≤ 3*(η*Y) := by
  obtain ⟨e,ie,s,q⟩ := h.diagonal
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left s (by norm_num : (0:ℝ) ≤ 3))
  rw [← integral_const_mul]
  apply integral_mono_ae hi.norm (ie.const_mul _)
  filter_upwards [L.off_ae] with t ht
  rw [Real.norm_eq_abs]
  exact L.trace_focus ha A g t (q t ht)
end Layout

end
end CoulombR3.Section3.Coordinates
