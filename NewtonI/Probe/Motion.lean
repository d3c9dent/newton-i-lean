import NewtonI.Probe.Realization

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI
noncomputable section
set_option maxHeartbeats 950000


open Pair Physical Physical.Prefix Particles
namespace Probe
lemma step_norm {s t u L : ℝ} {x v : ℝ → R3}
    (ht : t ∈ Icc 0 s) (hu : u ∈ Icc 0 s)
    (h : ∀ t ∈ Icc 0 s, HasDerivWithinAt x (v t) (Icc 0 s) t)
    (hv : ContinuousOn v (Icc 0 s)) (hb : ∀ t ∈ Icc 0 s, ‖v t‖ ≤ L) :
    ‖x u-x t‖ ≤ L*|u-t| := by
  have he := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    ((hv.mono (uIcc_subset_Icc (show (0:ℝ) ∈ Icc 0 s from ⟨le_rfl,ht.1.trans ht.2⟩) ht)).intervalIntegrable)
    ((hv.mono (uIcc_subset_Icc ht hu)).intervalIntegrable)
  rw [increment h hv ht,increment h hv hu] at he
  have h₁ : x u-x t = ∫ v' in t..u, v v' := by rw [← sub_eq_iff_eq_add'.mpr he.symm]; abel
  rw [h₁]
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    (fun y hy => hb y (uIcc_subset_Icc ht hu (uIoc_subset_uIcc hy)))
end Probe
namespace Physical.Trial
variable {A : Cover.Family} (T : Trial A) {t u : ℝ} {i j : Fin A.n}
lemma short_power : A.b^2 ≤ T.N := (T.b_lam (by decide)).trans (Real.rpow_le_self_of_one_le
    T.one (by have h := T.L.hlam_lt; norm_num at h; linarith))
lemma short_speed (s : T.Stopped) (a : T.traceSize) (i : Fin A.n) (ht : t ∈ T.P.J) :
    ‖T.P.V i t‖ ≤ 2*T.N^3 := by
  have hh : A.b ≤ T.N^3 :=
    ((le_self_pow₀ A.b1 (by decide : (2:ℕ) ≠ 0)).trans T.short_power).trans
      (le_self_pow₀ T.one (by decide))
  exact (T.speed_b s a.1.1 i ht).trans (by linarith [T.vel_b a])

lemma inverse_sq (s : T.Stopped) (a : T.traceSize) (i j : Fin A.n) (ht : t ∈ T.P.J) :
    (T.P.r i j t ^2)⁻¹ ≤ T.N^3 := by
  by_cases hij : i = j
  · subst j
    simp [r,y,CoulombR3.Section2.Particles.diff,show 0 ≤ T.N^3 by have := T.nn; positivity]
  let e := Edge.make hij
  have he : T.invR e t = (T.P.r i j t)⁻¹ := by
    change (T.P.r e.l e.r t)⁻¹ = _
    rcases Edge.orientation hij with ha|ha <;> dsimp [e]
    · rw [ha.1,ha.2]
    · rw [ha.1,ha.2]
      change ‖T.P.X j t - T.P.X i t‖⁻¹ = ‖T.P.X i t - T.P.X j t‖⁻¹
      rw [norm_sub_rev]
  have hh := (T.inverse_bound s a e ht).trans (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le T.one T.q.shallow).trans T.scale.ge) T.nn.le)
  rw [he] at hh
  rw [← inv_pow]
  apply (pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) hh _).trans
  rw [mul_pow,pow_succ T.N 2]
  exact mul_le_mul_of_nonneg_left T.short_power (sq_nonneg _)

lemma short_acc (s : T.Stopped) (a : T.traceSize) (i : Fin A.n) (ht : t ∈ T.P.J) :
    ‖acc (T.P.z t) i‖ ≤ 2*T.N^3 := by
  have hn := T.nn
  rw [acc,norm_neg,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (A.n:ℝ)⁻¹)]
  have hh : ‖∑ j, coulombK (diff (T.P.z t) i j)‖ ≤ T.N*T.N^3 := by
    apply (norm_sum_le _ _).trans
    apply le_trans (b:= ∑ _ : Fin A.n, T.N^3)
    · exact Finset.sum_le_sum fun j _ => (norm_coulombK _).le.trans (T.inverse_sq s a i j ht)
    · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; exact le_rfl
  change T.N⁻¹ * _ ≤ _
  apply (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hn.le)).trans
  rw [inv_mul_cancel_left₀ hn.ne']
  linarith [pow_pos hn 3]

theorem short_move (s : T.Stopped) (a : T.traceSize) (i : Fin A.n)
    (ht : t ∈ T.P.J) (hu : u ∈ T.P.J) :
    ‖T.P.X i u-T.P.X i t‖ ≤ 2*T.N^3*|u-t| ∧
    ‖T.P.V i u-T.P.V i t‖ ≤ 2*T.N^3*|u-t| := by
  have hc : ContinuousOn (fun z => acc (T.P.z z) i) T.P.J := by
    simp_rw [acc_eq_sum]
    exact continuousOn_finsetSum _ (fun j _ => T.P.cforce i j)
  exact ⟨Probe.step_norm ht hu (fun _ h => (T.P.regular.dx h i).hasDerivWithinAt)
    (T.P.cV i) (fun _ h => T.short_speed s a i h),
    Probe.step_norm ht hu (fun _ h => (T.P.regular.dv h i).hasDerivWithinAt)
    hc (fun _ h => T.short_acc s a i h)⟩
end Physical.Trial

end
end NewtonI
