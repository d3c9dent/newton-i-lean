import NewtonI.Restore.Relative

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Restore
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
open Particles Physical Physical.Trial
variable {A : Cover.Family} {P Q : Trial A}
  {s t r y z Z Y d u₀ : ℝ} {i j k : Fin A.n}


open Timing
variable {e : Edge A.n} {C : ℝ} {T : Set ℝ}

def kick (P Q : Trial A) (e : Edge A.n) (t : ℝ) := P.P.force e.l e.r t - Q.P.force e.l e.r t
lemma kick_cont (P Q : Trial A) (e : Edge A.n) : ContinuousOn (kick P Q e) (P.commonSet Q) :=
  ((P.P.cforce _ _).mono (P.common_left Q)).sub ((Q.P.cforce _ _).mono (P.common_right Q))
lemma kick_cost (P Q : Trial A) (e : Edge A.n) (ht : t ∈ P.commonSet Q) :
    ‖kick P Q e t‖ ≤ P.kernel Q e e t * ‖Slow.x P Q e t‖ := by
  have h : kick P Q e t = P.signed Q e t (Slow.x P Q e t) := by
    rw [kick,P.force_eq,Q.force_eq,show Q.N = P.N by rfl,← smul_sub]
    exact Secant.difference P.nn (P.P.rr e.ne (P.common_left Q ht)) (Q.P.rr e.ne (P.common_right Q ht))
  rw [h]
  exact ((P.signed Q e t).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (P.signed_bound Q e ht) (norm_nonneg _))

lemma kick_integral (P Q : Trial A) (e : Edge A.n) (ht : t ∈ P.commonSet Q) :
    impact P Q e.l e.r t = ∫ u in (0:ℝ)..t, kick P Q e u := by
  unfold impact Prefix.push kick
  have i := P.common_left Q ht
  have j := P.common_right Q ht
  rw [intervalIntegral.integral_sub ((P.P.cforce _ _).mono (P.sub_I i)).intervalIntegrable
    ((Q.P.cforce _ _).mono (Q.sub_I j)).intervalIntegrable]

lemma cost_from_integral (h : (∫ u in P.commonSet Q, ‖kick P Q e u‖) ≤ C) :
    Small P Q e.l e.r C := by
  intro t ht
  have a : Icc 0 t ⊆ P.commonSet Q := Icc_subset_Icc_right ht.2
  rw [kick_integral P Q e ht,intervalIntegral.integral_of_le ht.1,← integral_Icc_eq_integral_Ioc]
  exact (norm_integral_le_integral_norm _).trans ((setIntegral_mono_set
    (kick_cont P Q e).norm.integrableOn_Icc (Eventually.of_forall (fun _ => norm_nonneg _))
    (Eventually.of_forall a)).trans h)

lemma from_edge (h : i ≠ j)
    (m : Small P Q (P.label s(i,j)).l (P.label s(i,j)).r C) : Small P Q i j C := by
  rcases located P h with a|a
  · rwa [a.1,a.2] at m
  rw [a.1,a.2] at m
  exact smallFlip m

lemma integrate_impact (h : MeasurableSet T) (sub : T ⊆ P.commonSet Q)
    (w : ∀ u ∈ T, ‖Slow.x P Q e u‖ ≤ C * |u-s|) :
    (∫ u in T, ‖kick P Q e u‖) ≤ C * ∫ u in T, |u-s| * P.kernel Q e e u := by
  have j := (P.pin_kernel_integrable Q e s).mono_set sub
  rw [← integral_const_mul]
  apply setIntegral_mono_on ((kick_cont P Q e).norm.integrableOn_Icc.mono_set sub)
    (j.const_mul _) h
  intro u hu
  exact (kick_cost P Q e (sub hu)).trans ((mul_le_mul_of_nonneg_left (w _ hu)
    (P.kernel_nonneg Q e e u)).trans_eq (by ring))

lemma ordinary (hs : s ∈ P.commonSet Q) (h : Bounded P Q e Y)
    (zero : Slow.phase P Q e s = 0)
    (m : (∫ t in P.commonSet Q, |t-s| * P.kernel Q e e t) ≤ C) :
    Small P Q e.l e.r (2*Y*C) :=
  cost_from_integral ((integrate_impact measurableSet_Icc Subset.rfl
    (fun _ ht => h.pull hs ht (rel_zero zero).1)).trans
    (mul_le_mul_of_nonneg_left m (mul_nonneg (by norm_num) h.nn)))

end
end NewtonI.Restore
