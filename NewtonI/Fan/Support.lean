import NewtonI.Fan.Word

/-! Newton-I §3.5. Adapted from the Fan proofs in CoulombR3.Section2.
The new tests use Newtonian characteristics, with the shared FanWalk and FanCandidate. -/
open Set MeasureTheory ProbabilityTheory NewtonI
open scoped BigOperators Classical ENNReal
namespace CoulombR3.Section2
open CoulombR3.Section1
set_option maxHeartbeats 3600000
set_option maxRecDepth 4200

private theorem fanPhi_integral (B : NewtonBackground) {s : ℝ}
    (hs : s ≤ B.T)
    {U : ℝ → R3} (hU : ContinuousOn U (Icc 0 B.T)) (f : ℝ → R3) (z0 : R3)
    (heq : ∀ t ∈ Icc 0 B.T, f t - z0 = ∫ u in (0 : ℝ)..t, U u)
    (t : ℝ) (ht : t ∈ Icc 0 s) (u : ℝ) (hu : u ∈ Icc 0 s) :
    f u - f t = ∫ v in t..u, U v := by
  have hsub : Icc (0 : ℝ) s ⊆ Icc 0 B.T := Icc_subset_Icc le_rfl hs
  have ht' := hsub ht
  have hu' := hsub hu
  have h0 : (0 : ℝ) ∈ Icc 0 B.T := ⟨le_rfl, B.hT.le⟩
  have hi := intervalIntegral.integral_add_adjacent_intervals
    ((hU.mono (uIcc_subset_Icc h0 ht')).intervalIntegrable (μ := volume))
    ((hU.mono (uIcc_subset_Icc ht' hu')).intervalIntegrable (μ := volume))
  rw [← heq t ht', ← heq u hu'] at hi
  rw [eq_sub_of_add_eq' hi]
  abel

/-- A characteristic has the same time-cell control as a representative,
with zero velocity correction. -/
theorem pull_fan_characteristic_time_cells (B : NewtonBackground) (z : PhasePoint)
    {s Q : ℝ} (hs : s ∈ Icc 0 B.T) (hQ : 0 < Q) (hQ1 : Q ≤ 1) :
    ∃ (n : ℕ) (l r : Fin n → ℝ), (n : ℝ) ≤ (2 + B.Emax) / Q ∧
      (∀ a, Icc (l a) (r a) ⊆ Icc 0 s ∧ l a ≤ r a ∧ r a - l a ≤ Q ∧
        ∀ t ∈ Icc (l a) (r a), ∀ u ∈ Icc (l a) (r a),
          ‖(B.Φ u z).2 - (B.Φ t z).2‖ ≤ 3 * Q) ∧
      ∀ t ∈ Icc 0 s, ∃ a, t ∈ Icc (l a) (r a) := by
  let F := fun t => B.E t (B.Φ t z).1
  have hFc : ContinuousOn F (Icc 0 B.T) :=
    B.hE_cont.comp (continuousOn_id.prodMk (B.hΦ_cont_pos z)) (fun t ht => ⟨ht, trivial⟩)
  have hsub : Icc (0 : ℝ) s ⊆ Icc 0 B.T := Icc_subset_Icc le_rfl hs.2
  have hFi := (hFc.mono hsub).intervalIntegrable_of_Icc (μ := volume) hs.1
  have hM : (∫ t in (0 : ℝ)..s, ‖F t‖) ≤ B.Emax := by
    have hi := intervalIntegral.integral_mono_on hs.1 hFi.norm
      (continuous_const.intervalIntegrable _ _ (μ := volume))
      (fun t ht => B.hE_bound t (hsub ht) (B.Φ t z).1)
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
    exact hi.trans (by nlinarith [hs.2.trans B.hT_le_one, B.hEmax])
  obtain ⟨n, l, r, hn, hcell, hcover⟩ := fan_corrected_velocity_partition
    (v := fun t => (B.Φ t z).2) (u := fun t => (B.Φ t z).2) (g := fun _ => 0)
    hs.1 hQ hQ1 hFi (fanPhi_integral B hs.2 hFc _ _ (B.hΦ_ode_vel · · z))
    (fun t _ => by simp) (fun t _ => by simp [hQ.le]) hM
  exact ⟨n, l, r, hn.trans (div_le_div_of_nonneg_right (by linarith [hs.2.trans B.hT_le_one]) hQ.le),
    hcell, hcover⟩

theorem pull_fan_characteristic_position_eq (B : NewtonBackground) (z : PhasePoint)
    {s : ℝ} (hs : s ≤ B.T) (t : ℝ) (ht : t ∈ Icc 0 s) (u : ℝ) (hu : u ∈ Icc 0 s) :
    (B.Φ u z).1 - (B.Φ t z).1 = ∫ v in t..u, (B.Φ v z).2 :=
  fanPhi_integral B hs (B.hΦ_cont_vel z) _ _ (B.hΦ_ode_pos · · z) t ht u hu

/-- A speed bound for every characteristic in the support of the initial
phase density. -/
theorem pull_fan_characteristic_speed_bound (B : NewtonBackground) (z : PhasePoint)
    (hz : ‖z.1‖ + ‖z.2‖ ≤ B.C0) {t : ℝ} (ht : t ∈ Icc 0 B.T) :
    ‖(B.Φ t z).2‖ ≤ B.C0 + B.Emax := by
  have h := B.hΦ_ode_vel t ht z
  have hi : ‖(B.Φ t z).2 - z.2‖ ≤ B.Emax * t := by
    rw [h]
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (C := B.Emax) (f := fun u => B.E u (B.Φ u z).1) fun u hu =>
        B.hE_bound u (by
          rw [uIoc_of_le ht.1] at hu
          exact ⟨hu.1.le, hu.2.trans ht.2⟩) _
    simpa only [sub_zero, abs_of_nonneg ht.1] using hbound
  calc
    _ = ‖((B.Φ t z).2 - z.2) + z.2‖ := by rw [sub_add_cancel]
    _ ≤ ‖(B.Φ t z).2 - z.2‖ + ‖z.2‖ := norm_add_le ..
    _ ≤ B.C0 + B.Emax := by
      have ht1 := ht.2.trans B.hT_le_one
      nlinarith [norm_nonneg z.1, B.hEmax, mul_nonneg (sub_nonneg.mpr ht1) B.hEmax]

/-- Excluding any initial phase outside the support costs zero product
measure, even for a word of variable length. -/
theorem pull_fan_word_bad_support (B : NewtonBackground) (n : ℕ) :
    (Measure.pi (fun _ : Fin n => phaseDensity (B.f 0)))
      {z | ¬ ∀ i : Fin n, ‖(z i).1‖ + ‖(z i).2‖ ≤ B.C0} = 0 := by
  let μ := phaseDensity (B.f 0)
  have : IsProbabilityMeasure μ := B.hf_prob 0 ⟨le_rfl, B.hT.le⟩
  let A : Set PhasePoint := {x | ‖x.1‖ + ‖x.2‖ ≤ B.C0}
  have hA : MeasurableSet A := measurableSet_le (measurable_fst.norm.add measurable_snd.norm) measurable_const
  have hμ : μ Aᶜ = 0 := by
    have he : Aᶜ = {x : PhasePoint | B.C0 < ‖x.1‖ + ‖x.2‖} := by
      ext x; simp [A, not_le]
    rw [he]
    simpa [ae_iff] using pull_ae_mem_support_phaseDensity B (t := 0) ⟨le_rfl, B.hT.le⟩
  have heq : {z : Fin n → PhasePoint | ¬ ∀ i : Fin n, ‖(z i).1‖ + ‖(z i).2‖ ≤ B.C0} =
      ⋃ i : Fin n, (fun z : Fin n → PhasePoint => z i) ⁻¹' Aᶜ := by
    ext z
    simp [A]
  rw [heq, measure_iUnion_null_iff]
  intro i
  rw [← Measure.map_apply (measurable_pi_apply i) hA.compl]
  rw [(measurePreserving_eval (μ := fun _ : Fin n => μ) i).map_eq]
  exact hμ

theorem FanWalk.pull_orderedHitTest_congr {N : ℕ} (W : FanWalk N) (B : NewtonBackground)
    {s b : ℝ} {X X' Y Y' : ℝ → PhasePoint}
    (hx : EqOn X X' (Icc 0 s)) (hy : EqOn Y Y' (Icc 0 s)) :
    W.pull_orderedHitTest B s b X Y = W.pull_orderedHitTest B s b X' Y' := by
  have hphase (z : W.sampleLabels → PhasePoint) i t (ht : t ∈ Icc 0 s) :
      W.pull_substitute B X Y z i t = W.pull_substitute B X' Y' z i t := by
    simp only [FanWalk.pull_substitute]
    split
    · rfl
    · split
      · exact hx ht
      · exact hy ht
  ext z
  change (∀ j : Fin W.nEdge, ∃ t ∈ Icc 0 s, fanHitScore b
    (W.pull_substitute B X Y _ j.castSucc t) (W.pull_substitute B X Y _ j.succ t) < 5 * b) ↔
    (∀ j : Fin W.nEdge, ∃ t ∈ Icc 0 s, fanHitScore b
    (W.pull_substitute B X' Y' _ j.castSucc t) (W.pull_substitute B X' Y' _ j.succ t) < 5 * b)
  exact ⟨fun h j => by
    obtain ⟨t, ht, hh⟩ := h j
    exact ⟨t, ht, by rw [← hphase _ _ _ ht, ← hphase _ _ _ ht]; exact hh⟩,
    fun h j => by
      obtain ⟨t, ht, hh⟩ := h j
      exact ⟨t, ht, by rwa [hphase _ _ _ ht, hphase _ _ _ ht]⟩⟩
theorem pull_fanWord_speed_on_support (B : NewtonBackground) {s R : ℝ} (hs : s ≤ B.T)
    (hR : B.C0 + B.Emax ≤ R) {n : ℕ} (left right : ℝ → PhasePoint)
    (hL : ∀ t ∈ Icc 0 s, ‖(left t).2‖ ≤ R)
    (hY : ∀ t ∈ Icc 0 s, ‖(right t).2‖ ≤ R)
    (z : Fin n → PhasePoint) (hz : ∀ i, ‖(z i).1‖ + ‖(z i).2‖ ≤ B.C0)
    (j : Fin (n + 1)) (t : ℝ) (ht : t ∈ Icc 0 s) :
    ‖(pull_fanWordPhase B left right z j.castSucc t).2 -
      (pull_fanWordPhase B left right z j.succ t).2‖ ≤ 2 * R := by
  have hbound (i : Fin (n + 2)) : ‖(pull_fanWordPhase B left right z i t).2‖ ≤ R := by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa [pull_fanWordPhase] using hY t ht
    · refine Fin.cases ?_ (fun a => ?_) i
      · simpa only [pull_fanWordPhase, Fin.snoc_castSucc, Fin.cons_zero] using hL t ht
      · simpa only [pull_fanWordPhase, Fin.snoc_castSucc, Fin.cons_succ] using
          (pull_fan_characteristic_speed_bound B (z a) (hz a) ⟨ht.1, ht.2.trans hs⟩).trans hR
  exact (norm_sub_le _ _).trans (by linarith [hbound j.castSucc, hbound j.succ])

end CoulombR3.Section2
