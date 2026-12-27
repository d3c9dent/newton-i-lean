import NewtonI.Energy.Fluctuation

/-! Kinetic replacement using the labelled error. The finite-particle
velocities need not have an a priori supremum bound. -/
open Set Function MeasureTheory
open scoped Classical RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI
open Energy Concentration Particles
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8192
variable {n : ℕ} {η t : ℝ}
namespace Energy
lemma mean_le_rms {e : Fin n → ℝ} (hp : 0 < η) (hs : ∑ i, e i^2 ≤ (n:ℝ)*η^2) :
    ∑ i, e i ≤ n*η := by
  have h := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => show 2*η*e i ≤ e i^2+η^2 by nlinarith [sq_nonneg (e i-η)])
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*η)
  linarith only [hs,h]

lemma pointwise {v u : R3} {e R : ℝ} (he : ‖v-u‖ ≤ e) (h : ‖u‖ ≤ R) :
    |(1/2:ℝ)*‖v‖^2-(1/2:ℝ)*‖u‖^2| ≤ R*e + (1/2:ℝ)*e^2 := by
  have h₁ := (abs_norm_sub_norm_le v u).trans he
  have h₂ : ‖v‖+‖u‖ ≤ 2*R+e := by linarith [(abs_le.mp h₁).2]
  have h₃ := mul_le_mul h₁ h₂ (by positivity) ((norm_nonneg _).trans he)
  rw [← mul_sub,sq_sub_sq,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  linarith only [h₃]

end Energy
namespace NewtonBackground
variable (B : NewtonBackground) (hn : 0 < n) {x : State n}

def speedBound := B.C0 + B.Emax
lemma speedBound_pos : 0 < B.speedBound := by unfold speedBound; linarith [B.hC0,B.hEmax]

lemma characteristic_speed (ht : t ∈ Icc 0 B.T) {z : PhasePoint} (hz : ‖z.2‖ ≤ B.C0) :
    ‖(B.Φ t z).2‖ ≤ B.speedBound := by
  have h : ‖(B.Φ t z).2 - z.2‖ ≤ B.Emax * |t-0| := by
    rw [B.hΦ_ode_vel t ht z]
    exact intervalIntegral.norm_integral_le_of_norm_le_const (fun u _ => B.hE_bound_global u _)
  rw [sub_zero,abs_of_nonneg ht.1] at h
  have h' := h.trans (mul_le_of_le_one_right B.hEmax (ht.2.trans B.hT_le_one))
  unfold speedBound
  linarith [norm_le_norm_sub_add (B.Φ t z).2 z.2]

lemma velocity_error (hx : x ∈ domain B.T) (ht : t ∈ Icc 0 B.T) (i : Fin n) :
    ‖(evolve t x i).2 - (B.Φ t (x i)).2‖ ≤ B.err hn x i := by
  have h := B.time_error hn hx i ht
  have hh := Transport.inv_dist (euclidean (evolve t x i)) (euclidean (B.Φ t (x i)))
  rw [ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply,
    dist_eq_norm] at hh
  exact (norm_snd_le (evolve t x i - B.Φ t (x i))).trans (hh.trans h)

theorem replace_kinetic (hx : x ∈ B.good hn (η^2)) (ht : t ∈ Icc 0 B.T)
    (hv : ∀ i, ‖(x i).2‖ ≤ B.C0) (hp : 0 < η) (hη : η ≤ 1) :
    |kinetic (evolve t x)-avg (B.halfSpeed t) x| ≤ (B.speedBound+1)*η := by
  have hs := B.sum_err_le hn hx
  rw [kinetic,avg,← sub_div,← Finset.sum_sub_distrib,abs_div,
    abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  apply (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    pointwise (B.velocity_error hn hx.1 ht i) (B.characteristic_speed ht (hv i)))).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have h₀ := mul_le_mul_of_nonneg_left (mean_le_rms hp hs) B.speedBound_pos.le
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_of_le_one hp.le hη (by decide : (2:ℕ) ≠ 0))
    (Nat.cast_nonneg n)
  linarith only [h₀,h₁,hs,show 0 ≤ (n:ℝ)*η by positivity]

end NewtonBackground
end
end NewtonI
