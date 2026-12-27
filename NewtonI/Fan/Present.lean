import NewtonI.Fan.Close
import NewtonI.Fan.Family

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Occupation Net Fan
open scoped Classical
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u p d U : ℝ} {i j : Fin A.n}
variable {k : ℕ} {C D G r ρ : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {S : NewtonSample A.D.B A.n Ω} {ω : Ω}

lemma fan_tree (h : FanExtendedTree R.w R.ws (R.N^(2:ℝ))) : R.trees beta0 := by
  have h₁ : bulkK0 beta0 ≤ m0 := by
    rw [m0_eq_ceil,bulkK0]
    exact Nat.ceil_mono (div_le_div_of_nonneg_right (by norm_num) bpos.le)
  intro T φ hi ht _
  exact h _ (by omega) T φ hi ht

lemma radius_trigger (s : R.Stopped) (a : R.traceSize) (he : R.N^(-alpha0) ≤ R.G.w e) :
    ∃ t ∈ R.P.J, (R.G.path e).r t * (R.G.path e).q t ≤ fanInner R.N := by
  by_contra! hn
  let b := fanInner R.N
  let P := R.G.path e
  have heq : P.out b = univ := eq_univ_of_forall fun x => hn _ (P.clip_mem x)
  have h := R.outreach s a.1 e (fanInner_pos R.nn)
  change (R.G.extra e).ω.μ.real (P.out b) ≤ _ at h
  rw [heq,fanInner_sq_mul _ R.nn] at h
  have hh := (le_div_iff₀ (Real.rpow_pos_of_pos R.nn _)).mp ((he.trans h).trans
    (div_le_div_of_nonneg_right R.K_width (Real.rpow_pos_of_pos R.nn _).le))
  rw [← Real.rpow_add R.nn] at hh
  exact (Real.rpow_lt_rpow_of_exponent_lt R.G.N_one
    (show gamma0 < -alpha0+4*gamma0 by linarith [alpha0_lt_gamma0,gpos])).not_ge hh

lemma present (s : R.Stopped) (a : R.traceSize) (hij : R.N^(-alpha0) ≤ R.w i j) :
    ∃ t ∈ R.P.J, ‖R.P.X i t-R.P.X j t‖ *
      min 1 (‖R.P.X i t-R.P.X j t‖ + ‖R.P.V i t-R.P.V j t‖ +
        (Real.sqrt (R.N * ‖R.P.X i t-R.P.X j t‖))⁻¹) ≤ fanInner R.N := by
  have h : i ≠ j := by
    rintro rfl
    have hh := (Real.rpow_pos_of_pos R.nn _).trans_le hij
    simp [w,Mask.weight] at hh
  rw [w,Mask.value _ h] at hij
  obtain ⟨t,ht,hh⟩ := R.radius_trigger s a hij
  refine ⟨t,ht,?_⟩
  let e := Edge.make h
  change ‖R.P.X e.l t-R.P.X e.r t‖ * min 1 (‖R.P.X e.l t-R.P.X e.r t‖ +
    ‖R.P.V e.l t-R.P.V e.r t‖ + Real.sqrt ((R.N*‖R.P.X e.l t-R.P.X e.r t‖)⁻¹)) ≤ _ at hh
  rw [Real.sqrt_inv] at hh
  rcases Edge.orientation h with ho|ho
  · unfold e at hh; rwa [ho.1,ho.2] at hh
  · unfold e at hh
    rwa [ho.1,ho.2,norm_sub_rev (R.P.X j t),norm_sub_rev (R.P.V j t)] at hh

end
end NewtonI.Physical.Trial
