import NewtonI.Bulk.Trace

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Occupation Net
open scoped Classical
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u p d U : ℝ} {i j : Fin A.n}
variable {k : ℕ} {C D G r ρ : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {S : NewtonSample A.D.B A.n Ω} {ω : Ω}

abbrev refX (i : Fin A.n) (t : ℝ) := (A.D.B.Φ t (R.P.x i)).1
abbrev refV (i : Fin A.n) (t : ℝ) := (A.D.B.Φ t (R.P.x i)).2
abbrev shift (i : Fin A.n) (t : ℝ) := ‖R.P.X i t - R.refX i t‖
abbrev vs (i : Fin A.n) (t : ℝ) := ‖R.P.V i t - R.refV i t‖
abbrev coef := R.q.C₁*R.logN*Real.sqrt R.step
def smallCharge := (R.q.K:ℝ)*charge A.n A.b R.F
def rare (i : Fin A.n) := if R.F < R.topW i then (R.q.K:ℝ)*charge A.n A.b (R.topW i) else 0
def drive (i : Fin A.n) := R.smallCharge + R.rare i

lemma sub_J : R.P.J ⊆ Icc 0 A.D.B.T := fun _ ht => R.P.full ht
lemma sub_I (ht : t ∈ R.P.J) : uIcc 0 t ⊆ R.P.J := uIcc_subset_Icc R.P.zero ht
lemma c_refX (i : Fin A.n) : ContinuousOn (R.refX i) R.P.J :=
  (A.D.B.hΦ_cont_pos _).mono R.sub_J
lemma c_refV (i : Fin A.n) : ContinuousOn (R.refV i) R.P.J :=
  (A.D.B.hΦ_cont_vel _).mono R.sub_J
lemma cshift (i : Fin A.n) : ContinuousOn (R.shift i) R.P.J :=
  ((R.P.cX i).sub (R.c_refX i)).norm
lemma cvs (i : Fin A.n) : ContinuousOn (R.vs i) R.P.J :=
  ((R.P.cV i).sub (R.c_refV i)).norm
lemma coef_nn : 0 ≤ R.coef :=
  mul_nonneg (mul_pos R.q.cost R.log_pos).le (Real.sqrt_nonneg _)
lemma rho_pos (t : ℝ) : 0 < R.rho t :=
  mul_pos (Real.rpow_pos_of_pos R.P.nn _) (Real.exp_pos _)
lemma initial_X (i : Fin A.n) : R.P.X i 0 = (R.P.x i).1 := by
  rw [Prefix.X,R.P.regular.initial]

lemma shift_le (i : Fin A.n) (ht : t ∈ R.P.J) :
    R.shift i t ≤ ∫ v in (0:ℝ)..t, R.vs i v := by
  have hx : (∫ v in (0:ℝ)..t, R.P.V i v) = R.P.X i t - R.P.X i 0 :=
    Pair.increment (fun _ h => (R.P.regular.dx h i).hasDerivWithinAt) (R.P.cV i) ht
  have hy : (∫ v in (0:ℝ)..t, R.refV i v) = R.refX i t - (R.P.x i).1 :=
    (A.D.B.hΦ_ode_pos t (R.P.full ht) _).symm
  rw [R.initial_X] at hx
  have h := intervalIntegral.norm_integral_le_integral_norm (μ:=volume)
    (f:=fun v => R.P.V i v - R.refV i v) ht.1
  rw [intervalIntegral.integral_sub ((R.P.cV i).mono (R.sub_I ht)).intervalIntegrable
    ((R.c_refV i).mono (R.sub_I ht)).intervalIntegrable,hx,hy,sub_sub_sub_cancel_right] at h
  exact h

lemma rare_nn (i : Fin A.n) : 0 ≤ R.rare i := by
  unfold rare
  split
  · exact mul_nonneg (Nat.cast_nonneg _) (charge_nn A _)
  · exact le_rfl
lemma smallCharge_nn : 0 ≤ R.smallCharge := mul_nonneg (Nat.cast_nonneg _) (charge_nn A _)
lemma drive_nn (i : Fin A.n) : 0 ≤ R.drive i := add_nonneg R.smallCharge_nn (R.rare_nn i)

lemma kept_cost (s : R.Stopped) (i : Fin A.n) (ht : t ∈ R.P.J) (hu : 0 ≤ U)
    (hw : R.topW i ≤ U) : ‖R.retainedForce i t‖ ≤ R.q.K*charge A.n A.b U := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ R.retained i, charge A.n A.b U := by
      apply Finset.sum_le_sum
      intro j hj
      have hij := ((Mask.mem_kept _).mp hj).1
      rw [norm_smul,Real.norm_of_nonneg (Mask.nn R.G.w R.F i j)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Mask.one R.G.w R.F i j)).trans
        (R.P.one_push (R.mask s) hij ht hu ((R.max_le hij).trans hw))
    _ = ((R.retained i).card:ℝ)*charge A.n A.b U := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (R.degree s i)) (charge_nn A _)

lemma retained_drive (s : R.Stopped) (i : Fin A.n) (ht : t ∈ R.P.J) :
    ‖R.retainedForce i t‖ ≤ R.drive i := by
  unfold drive rare
  split
  · exact le_add_of_nonneg_of_le R.smallCharge_nn (R.kept_cost s i ht (R.Wp i).le le_rfl)
  · rename_i h
    rw [add_zero]
    exact R.kept_cost s i ht (R.mask s).threshold.le (le_of_not_gt h)


end
end NewtonI.Physical.Trial
