import NewtonI.Occupation.Small

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix CoulombR3.Section2 NewtonI.Occupation
open scoped Classical
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e : Edge A.n} {t u U : ℝ} {i j : Fin A.n}

lemma interval_push (i j : Fin A.n) (ht : t ∈ R.P.J) (hu : u ∈ R.P.J) :
    R.P.push i j u - R.P.push i j t = ∫ v in t..u, R.P.force i j v :=
  intervalIntegral.integral_interval_sub_left
    (((R.P.cforce i j).mono (uIcc_subset_Icc R.P.zero hu)).intervalIntegrable)
    (((R.P.cforce i j).mono (uIcc_subset_Icc R.P.zero ht)).intervalIntegrable)

lemma norm_bound {f : ℝ → R3} (t u : ℝ) :
    ‖∫ v in t..u, f v‖ ≤ ∫ v in uIcc t u, ‖f v‖ := by
  rcases le_total t u with h|h
  · rw [uIcc_of_le h,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h]
    exact intervalIntegral.norm_integral_le_integral_norm h
  · rw [intervalIntegral.integral_symm,uIcc_of_ge h,norm_neg,
      integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h]
    exact intervalIntegral.norm_integral_le_integral_norm h

lemma push_oriented (h : i ≠ j) (t u : ℝ) :
    ‖R.P.push i j u - R.P.push i j t‖ =
      ‖R.P.push (Edge.make h).l (Edge.make h).r u -
        R.P.push (Edge.make h).l (Edge.make h).r t‖ := by
  have he (v : ℝ) : R.P.push j i v = -R.P.push i j v := by
    unfold push
    simp_rw [show R.P.force j i = fun r => -R.P.force i j r from
      funext fun r => pairForce_antisymmetric _ i j,intervalIntegral.integral_neg]
  rcases Edge.orientation h with ha|ha
  · rw [ha.1,ha.2]
  · rw [ha.1,ha.2,he,he,neg_sub_neg,norm_sub_rev]

lemma passage_tail (s : R.Stopped) (hp : R.passing e) (hU : R.Umin ≤ U)
    (ht : t ∈ R.P.J) (hu : u ∈ R.P.J)
    (ha : ∀ v ∈ uIcc t u, R.W U ≤ |v-R.G.τ e|) :
    ‖R.P.push e.l e.r u-R.P.push e.l e.r t‖ ≤ R.unitError U := by
  let X := R.P.passage (R.incident s hp.1 hp.2)
  have sub : uIcc t u ⊆ X.tail (R.W U) := fun v hv =>
    ⟨uIcc_subset_Icc ht hu hv,ha v hv⟩
  have hi : IntegrableOn X.i (X.tail (R.W U)) := X.ci.integrableOn_Icc.mono_set
    (show X.tail (R.W U) ⊆ X.J₀ from inter_subset_left)
  have he : (fun v => ‖R.P.force e.l e.r v‖) = X.i := by
    funext v
    rw [force,pairForce,norm_smul,norm_neg,Real.norm_of_nonneg (by positivity : 0 ≤ (A.n:ℝ)⁻¹),
      norm_coulombK]; rfl
  rw [R.interval_push _ _ ht hu]
  apply (norm_bound t u).trans
  rw [he]
  apply (setIntegral_mono_set hi (Eventually.of_forall X.i_nonneg)
    (Eventually.of_forall fun _ h => sub h)).trans
  apply (X.impulsetail (R.W_pos hU)).trans
  apply (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num : (0:ℝ) ≤ 28800)).trans_eq
  exact tail_identity R.nn (R.U_pos.trans_le hU) R.q.K

lemma push_oscillation (s : R.Stopped) (l : R.light) (hU : R.Umin ≤ U)
    (ht : t ∈ R.P.J) (hu : u ∈ R.P.J)
    (ha : R.passing e → ∀ v ∈ uIcc t u, R.W U ≤ |v-R.G.τ e|) :
    ‖R.P.push e.l e.r u-R.P.push e.l e.r t‖ ≤ 2*R.unitError U := by
  rw [two_mul]
  by_cases h : R.passing e
  · exact (R.passage_tail s h hU ht hu (ha h)).trans (le_add_of_nonneg_right
      (div_nonneg (R.U_pos.trans_le hU).le (D_pos _).le))
  · have hi := R.other_I s l hU h
    exact (norm_sub_le _ _).trans (add_le_add ((R.P.push_bound e.ne hu).trans hi)
      ((R.P.push_bound e.ne ht).trans hi))

end
end NewtonI.Physical.Trial
