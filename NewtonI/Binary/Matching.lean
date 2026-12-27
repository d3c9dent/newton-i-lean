import NewtonI.Binary.Proposition

/-! The matching exclusion at the start of Newton-I §2. Conditional
on the shared phase, both other phases must be in small 6D balls. -/
open MeasureTheory Set Metric Function Filter
open scoped Topology ENNReal Classical
open CoulombR3.Section1
namespace NewtonI
open Particles Binary
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 8192
variable {n : ℕ} {b M T : ℝ}

namespace Particles
lemma binary_symm {x : State n} {i j : Fin n} (h : binary b x i j) : binary b x j i := by
  unfold binary speedScale Pair.q relV diff CoulombR3.Section2.Particles.diff at *
  rwa [norm_sub_rev,norm_sub_rev (x j).2]

lemma dist_binary {x : State n} {i j : Fin n} (hs : Pair.scale n*b < 1)
    (h : binary b x i j) : dist (x j) (x i) ≤ Pair.scale n*b := by
  have he := Pair.q_eq hs (show Pair.q n (diff x i j) (relV x i j) ≤ Pair.scale n*b from h)
  have hh := (le_of_eq he.symm).trans h
  rw [dist_comm,dist_eq_norm_sub,Prod.norm_def]
  change max ‖diff x i j‖ ‖relV x i j‖ ≤ _
  exact (max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))).trans
    ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hh)

def matching (n : ℕ) (b : ℝ) := {x : State n |
  ∀ i j k, i ≠ j → i ≠ k → binary b x i j → binary b x i k → j = k}

lemma matching_symm (n : ℕ) (b : ℝ) : SymmetricEvent (matching n b) := by
  have hp (x : State n) (σ : Perm n) (hx : x ∈ matching n b) :
      permute σ x ∈ matching n b :=
    fun i j k hij hik h g => σ.injective
      (hx _ _ _ (σ.injective.ne hij) (σ.injective.ne hik) h g)
  intro σ x
  exact ⟨fun h => permute_inv σ x ▸ hp _ σ.symm h,hp _ σ⟩

lemma binary_meas (b : ℝ) (i j : Fin n) : MeasurableSet {x : State n | binary b x i j} := by
  apply measurableSet_le _ measurable_const
  unfold speedScale Pair.q diff CoulombR3.Section2.Particles.diff relV
  fun_prop

lemma matching_meas (n : ℕ) (b : ℝ) : MeasurableSet (matching n b) := by
  have he : (matching n b)ᶜ = ⋃ i, ⋃ j, ⋃ k, ⋃ (_ : i ≠ j), ⋃ (_ : i ≠ k), ⋃ (_ : j ≠ k),
      {x : State n | binary b x i j} ∩ {x : State n | binary b x i k} := by
    ext x
    simp only [mem_compl_iff,matching,mem_ofPred_eq,mem_iUnion,mem_inter_iff,not_forall]
    constructor
    · rintro ⟨i,j,k,a,c,g,h,d⟩
      exact ⟨i,j,k,a,c,d,g,h⟩
    · rintro ⟨i,j,k,a,c,d,g,h⟩
      exact ⟨i,j,k,a,c,g,h,d⟩
  rw [← compl_compl (matching n b),he]
  apply MeasurableSet.compl
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun _ => (binary_meas b i j).inter (binary_meas b i k)
end Particles

namespace VP.Picard.Initial
variable (I : Initial)
theorem triple_law {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    MeasurePreserving (fun z => (z i,z j,z k)) (I.iid n) (I.μ.prod (I.μ.prod I.μ)) := by
  let f : Fin 3 → Fin n := ![i,j,k]
  have h : Injective f := by
    intro a c ha
    fin_cases a <;> fin_cases c
    · rfl
    · exact (hij ha).elim
    · exact (hik ha).elim
    · exact (hij ha.symm).elim
    · rfl
    · exact (hjk ha).elim
    · exact (hik ha.symm).elim
    · exact (hjk ha.symm).elim
    · rfl
  have hp : MeasurePreserving (fun x : State 3 => (x 0,x 1,x 2)) (I.iid 3)
      (I.μ.prod (I.μ.prod I.μ)) :=
    ((MeasurePreserving.id I.μ).prod (measurePreserving_piFinTwo (fun _ : Fin 2 => I.μ))).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => I.μ) 0)
  exact hp.comp (product_project I.μ h)

lemma phase_ball_bound (z : PhasePoint) (hM : 0 ≤ M) :
    I.μ (closedBall z M) ≤ ENNReal.ofReal (I.F * (Pair.ballC*M^3)^2) := by
  have hp : MeasurePreserving (fun x => x - z) (volume : Measure PhasePoint) volume :=
    (measurePreserving_sub_right volume z.1).prod (measurePreserving_sub_right volume z.2)
  have he : closedBall z M = (fun x => x-z) ⁻¹' closedBall 0 M := by
    ext; simp [dist_eq_norm_sub]
  apply (I.μ_le_volume measurableSet_closedBall).trans_eq
  rw [he,hp.measure_preimage measurableSet_closedBall.nullMeasurableSet,
    phase_ball hM,ENNReal.ofReal_mul I.F_pos.le]

theorem two_neighbours {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hM : 0 ≤ M) :
    I.iid n {x | dist (x j) (x i) ≤ M ∧ dist (x k) (x i) ≤ M} ≤
      ENNReal.ofReal ((I.F * (Pair.ballC*M^3)^2)^2) := by
  let A := {p : PhasePoint × PhasePoint × PhasePoint |
    dist p.2.1 p.1 ≤ M ∧ dist p.2.2 p.1 ≤ M}
  have hm : MeasurableSet A :=
    (measurableSet_le (measurable_snd.fst.dist measurable_fst) measurable_const).inter
      (measurableSet_le (measurable_snd.snd.dist measurable_fst) measurable_const)
  change I.iid n ((fun z => (z i,z j,z k)) ⁻¹' A) ≤ _
  rw [(I.triple_law hij hik hjk).measure_preimage hm.nullMeasurableSet,Measure.prod_apply hm]
  refine (lintegral_mono (g:=fun _ => ENNReal.ofReal ((I.F * (Pair.ballC*M^3)^2)^2))
    (fun z => ?_)).trans (by rw [lintegral_const,measure_univ,mul_one])
  change I.μ.prod I.μ (closedBall z M ×ˢ closedBall z M) ≤ _
  rw [Measure.prod_prod,ENNReal.ofReal_pow (mul_nonneg I.F_pos.le (sq_nonneg _)),pow_two]
  exact mul_le_mul' (I.phase_ball_bound z hM) (I.phase_ball_bound z hM)

def matchingCost := (I.F * Pair.ballC^2)^2

theorem matching_probability (hn : 0 < n) (hb : 0 < b) (hs : Pair.scale n*b < 1) :
    (I.iid n).real (matching n b)ᶜ ≤ I.matchingCost * b^12 / n := by
  let U := Pair.scale n*b
  have hu : 0 ≤ U := (mul_pos (Pair.scale_pos hn) hb).le
  let c := (I.F * (Pair.ballC*U^3)^2)^2
  have hc : 0 ≤ c := sq_nonneg _
  let A (i j k : Fin n) := {x : State n | i ≠ k ∧ j ≠ k ∧ binary b x i j ∧ binary b x i k}
  have he : (matching n b)ᶜ = {x : State n | ∃ i j, i ≠ j ∧ x ∈ ⋃ k, A i j k} := by
    ext x
    simp only [mem_compl_iff,matching,mem_ofPred_eq,A,mem_iUnion,not_forall]
    constructor
    · rintro ⟨i,j,k,a,d,g,h,l⟩; exact ⟨i,j,a,k,d,l,g,h⟩
    · rintro ⟨i,j,a,k,d,l,g,h⟩; exact ⟨i,j,k,a,d,g,h,l⟩
  have hah (i j k : Fin n) (hij : i ≠ j) : (I.iid n).real (A i j k) ≤ c := by
    by_cases hik : i = k
    · simpa [A,hik] using hc
    by_cases hjk : j = k
    · simpa [A,hjk] using hc
    apply ENNReal.toReal_le_of_le_ofReal hc
    apply le_trans _ (I.two_neighbours hij hik hjk hu)
    exact measure_mono fun x hx => ⟨dist_binary hs hx.2.2.1,dist_binary hs hx.2.2.2⟩
  have ha (i j : Fin n) (hij : i ≠ j) :
      (I.iid n).real (⋃ k, A i j k) ≤ n*c :=
    (measureReal_iUnion_fintype_le _).trans
      ((Finset.sum_le_sum (fun k _ => hah i j k hij)).trans_eq (by simp))
  rw [he]
  apply (I.union_pairs (by positivity) ha).trans_eq
  unfold c U matchingCost
  rw [mul_pow (Pair.scale n) b,Pair.scale_cube]
  field_simp

end VP.Picard.Initial
end
end NewtonI
