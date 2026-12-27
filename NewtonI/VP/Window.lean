import NewtonI.VP.Bootstrap
/-!
# Newton-I, Proposition 1.1 and Lemma 1.2

A uniform local restart is iterated up to the explicit time (C). The
resulting background contains the attractive Poisson equation, negative-time
extension and the phase transport law used in §§3 and 7.
-/
open MeasureTheory Set Filter Function
open CoulombR3.Section1
namespace NewtonI.VP.Picard.Initial
open Tower
noncomputable section
set_option maxHeartbeats 1000000

variable (I : Initial)

theorem existence_T₀ : ∃ P : ClassicalDensity I.T₀, P.f 0 = I.p := by
  obtain ⟨R,hR⟩ := I.compact.exists_bound_of_continuousOn (continuousOn_id (s:=tsupport I.p))
  have hs (z) (hz : I.p z ≠ 0) : ‖z‖ ≤ max R 0 :=
    (hR z (subset_tsupport _ hz)).trans (le_max_left ..)
  obtain ⟨δ,hδ,extend⟩ := Scaled.uniform_classical_restart I.compact I.smooth
    (max R 0+(I.V₀+1)) (I.H*I.T₀) I.T₀
  have step (n : ℕ) : ∃ P : ClassicalDensity (min (n*δ) I.T₀), P.f 0 = I.p := by
    induction n with
    | zero =>
      exact ⟨I.solution.shorten ((min_le_left ..).trans (by simpa using I.positive.le)),I.solution_initial⟩
    | succ n ih =>
      obtain ⟨P,hP⟩ := ih
      have ht : 0 ≤ min ((n:ℝ)*δ) I.T₀ :=
        le_min (by positivity) I.T_pos.le
      have hu : min ((n:ℝ)*δ) I.T₀ ≤ I.T₀ := min_le_right ..
      obtain ⟨Q,hQ⟩ := extend P ht hu hP
        (P.endpoint_support I (le_max_right ..) hs hP ht hu)
        (P.bootstrap I hP hu _ ⟨ht,le_rfl⟩).2.le
      have hle : min (((n+1 : ℕ):ℝ)*δ) I.T₀ ≤ min ((n:ℝ)*δ) I.T₀ + δ := by
        rw [Nat.cast_succ, ← min_add_add_right]
        exact le_min (by linarith [min_le_left (((n:ℝ)+1)*δ) I.T₀])
          ((min_le_right ..).trans (le_add_of_nonneg_right hδ.le))
      exact ⟨Q.shorten hle,(hQ 0 ⟨le_rfl,ht⟩).trans hP⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (I.T₀/δ)
  obtain ⟨P,hP⟩ := step n
  exact ⟨P.shorten (le_min ((div_lt_iff₀ hδ).mp hn).le le_rfl),hP⟩

/-- l:window with the quantitative derivative and integral bounds.
No solution, support bound, or time-scale hypothesis is an input. -/
theorem lemma_window : ∃ P : ClassicalDensity I.T₀, P.f 0 = I.p ∧
    smoothSolution P ∧
    (∀ Q : First I.T₀, Q.f 0 = I.p → ∀ t ∈ Icc 0 I.T₀, P.f t = Q.f t) ∧
    (∀ t ∈ Icc 0 I.T₀, P.E₀ t ≤ I.M ∧ P.D₀ t ≤ I.H ∧
      (∀ z, P.f t z ≠ 0 → ‖z.2‖ ≤ I.V₀ + 1) ∧
      ∀ z w, ‖P.f t z-P.f t w‖ ≤ 2*I.D*‖z-w‖) ∧
    (∫ r in Icc 0 I.T₀, r*P.D₀ r) ≤ 1/128 ∧
    (∫ r in Icc 0 I.T₀, (r+I.T₀)*P.D₀ r) ≤ 1/16 := by
  obtain ⟨P,hP⟩ := I.existence_T₀
  exact ⟨P,hP,from_data I P I.T_pos hP,unique I P I.T_pos hP,
    P.uniform_bounds I hP le_rfl,P.weighted I hP I.T_pos.le le_rfl⟩

def full : ClassicalDensity I.T₀ := I.existence_T₀.choose
theorem full_initial : I.full.f 0 = I.p := I.existence_T₀.choose_spec
def onTime {T : ℝ} (hT : T ≤ I.T₀) : ClassicalDensity T := I.full.shorten hT
def positiveData {T : ℝ} (ht : 0 < T) (hT : T ≤ I.T₀) : NewtonData T T :=
  (I.onTime hT).positive ht le_rfl (hT.trans I.T_one)
    ((I.onTime hT).weighted I I.full_initial ht.le hT).2
def background {T : ℝ} (ht : 0 < T) (hT : T ≤ I.T₀) := (I.positiveData ht hT).extended

variable {T : ℝ} (ht : 0 < T) (hT : T ≤ I.T₀)
theorem background_eq (t) (h : t ∈ Icc 0 T) :
    (I.background ht hT).f t = I.full.f t := (I.positiveData ht hT).solution.f_eq h
theorem background_zero : (I.background ht hT).f 0 = I.p :=
  (I.background_eq ht hT 0 ⟨le_rfl,ht.le⟩).trans I.full_initial
theorem field_eq (t) (h : t ∈ Icc 0 T) (x) :
    (I.background ht hT).E t x = selfField I.full.f t x :=
  (I.positiveData ht hT).solution.e_eq h x
theorem reference_law (t) (h : t ∈ Icc 0 T) :
    Measure.map ((I.background ht hT).Φ t) (phaseDensity I.p) =
      phaseDensity (I.full.f t) := by
  rw [← I.background_zero ht hT, ← I.background_eq ht hT t h]
  exact (I.background ht hT).hΦ_transport t h

theorem reference_gradient (t) (h : t ∈ Icc 0 T) (x y : R3) :
    ‖(I.background ht hT).E t x-(I.background ht hT).E t y‖ ≤ I.H*‖x-y‖ := by
  refine ((I.background ht hT).hE_lip_D0 t h x y).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  change (Icc 0 T).indicator ((I.positiveData ht hT).solution.D) t ≤ I.H
  rw [indicator_of_mem h]
  change (Icc 0 T).indicator I.full.D₀ t ≤ I.H
  rw [indicator_of_mem h]
  exact (I.full.uniform_bounds I I.full_initial le_rfl t (Icc_subset_Icc_right hT h)).2.1

end
end NewtonI.VP.Picard.Initial
