import NewtonI.Probe.Member

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI
noncomputable section
set_option maxHeartbeats 950000

open Net
open scoped Classical
set_option maxRecDepth 3900

open Pair Physical Physical.Prefix Occupation Particles
namespace Net.Selection
variable {A : Cover.Family} {k K : ℕ} (D : Selection A k) {u t R : ℝ} {i j : Fin k}

lemma impulse (s : D.R.Stopped) (e : Edge A.n) : D.P.I e.l e.r ≤ A.b^100 := by
  by_cases h : D.P.tiny e
  · have hS : A.S ≤ 1 := (le_mul_of_one_le_right A.D.hs.le A.b1).trans A.small.le
    exact (D.R.tracked s h).2.1.trans ((mul_le_of_le_one_left (by positivity) hS).trans
      (pow_le_pow_right₀ A.b1 (by decide)))
  · exact (s.incident e h).trans (mul_le_of_le_one_right (by have := A.bp; positivity)
      ((D.R.G.path e).scale_upper _ (D.R.G.path e).zero))

lemma integrated_force (s : D.R.Stopped) (hu : u ∈ D.P.J) (h : j ∈ D.links i) :
    (∫ v in (0:ℝ)..u, ‖D.P.force (D.label i) (D.label j) v‖) ≤ A.b^100 := by
  have hij := D.label.injective.ne (Finset.mem_filter.mp h).2.2
  have he : (fun v => ‖D.P.force (D.label i) (D.label j) v‖) =
      impulseDensity (A.n:ℝ)⁻¹ (D.P.y (D.label i) (D.label j)) := by
    funext v
    rw [force,pairForce,norm_smul,norm_neg,Real.norm_of_nonneg (by positivity : 0 ≤ (A.n:ℝ)⁻¹),
      norm_coulombK]; rfl
  rw [he]
  apply le_trans _ (D.impulse s (Edge.make hij))
  rw [D.P.in_order hij]
  exact intervalIntegral.integral_mono_interval le_rfl hu.1 hu.2
    (Eventually.of_forall fun _ => mul_nonneg (by positivity) (by positivity))
    ((D.P.orbit hij).ci.intervalIntegrable_of_Icc D.P.origin)

lemma uDeriv_eq (hu : u ∈ D.P.J) (i : Fin k) : (D.group hu).uDeriv i = D.rhs i := by
  funext t
  simp only [GroupSystem.uDeriv,group, Real.sqrt_sq (Nat.cast_nonneg (α:=ℝ) A.n),
    Finset.smul_sum, add_zero]
  rfl

theorem variation (s : D.R.Stopped) (hu : u ∈ D.P.J) (i : Fin k) :
    (∫ t in (0:ℝ)..u, ‖(D.group hu).uDeriv i t‖) ≤ k*A.b^100 + A.D.B.Emax := by
  rw [D.uDeriv_eq hu i]
  let f := fun j t => ‖D.P.force (D.label i) (D.label j) t‖
  have hf : ∀ j, ContinuousOn (f j) (Icc 0 u) := fun j =>
    ((D.P.cforce _ _).norm.mono (D.sub hu))
  have hsum : ContinuousOn (fun t => ∑ j ∈ D.links i, f j t) (Icc 0 u) :=
    continuousOn_finsetSum _ (fun j _ => hf j)
  have hs := hsum.intervalIntegrable_of_Icc (μ:=volume) hu.1
  have hi := ((D.rhs_cont i).norm.mono (D.sub hu)).intervalIntegrable_of_Icc (μ:=volume) hu.1
  calc
    _ ≤ ∫ v in (0:ℝ)..u, (∑ j ∈ D.links i, f j v) + A.D.B.Emax := by
      apply intervalIntegral.integral_mono_on hu.1 hi (hs.add intervalIntegrable_const)
      intro v _
      exact (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (A.D.B.hE_bound_global v _))
    _ ≤ _ := by
      rw [intervalIntegral.integral_add hs intervalIntegrable_const,
        intervalIntegral.integral_finsetSum (fun j _ => (hf j).intervalIntegrable_of_Icc hu.1),
        intervalIntegral.integral_const,sub_zero,smul_eq_mul]
      apply add_le_add _ (mul_le_of_le_one_left A.D.B.hEmax
        ((D.P.full hu).2.trans A.D.B.hT_le_one))
      apply (Finset.sum_le_sum (fun j hj => D.integrated_force s hu hj)).trans
      rw [Finset.sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by have := A.bp; positivity)
      exact_mod_cast (D.links i).card_le_univ.trans (Fintype.card_fin k).le

theorem flight (s : D.R.Stopped) (l : D.R.light) (i : Fin k)
    {a b : ℝ} (ha : a ∈ D.P.J) (hb : b ∈ D.P.J) (hab : a ≤ b) :
    ‖D.X i b-D.X i a‖ ≤ (b-a)*D.R.Cvel + 12*D.R.N⁻¹ := by
  rw [D.X_diff i ha hb]
  have ht := D.R.travel s l (D.label i) measurableSet_Icc (Icc_subset_Icc ha.1 hb.2)
  rw [Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hab)] at ht
  have h := Trial.norm_bound (f:=D.V i) a b
  rw [uIcc_of_le hab] at h
  exact h.trans ht

end Net.Selection

end
end NewtonI
