import CoulombR3.Section2.FanWordBounds
import CoulombR3.Section1.ProbeConcentration

/-! The regularity and moment inputs for actual directory representatives. -/

open Set MeasureTheory
open scoped BigOperators Classical ENNReal

namespace CoulombR3.Section2
open CoulombR3.Section1

/-- Extend a trajectory from its compact prefix by clamping time. -/
def fanClamp (s t : ℝ) : ℝ := max 0 (min t s)

theorem fanClamp_mem {s : ℝ} (hs : 0 ≤ s) (t : ℝ) : fanClamp s t ∈ Icc 0 s :=
  ⟨le_max_left _ _, max_le hs (min_le_right _ _)⟩

@[simp] theorem fanClamp_eq {s t : ℝ} (ht : t ∈ Icc 0 s) : fanClamp s t = t := by
  simp [fanClamp, min_eq_left ht.2, max_eq_right ht.1]

theorem fanClamp_continuous {β : Type*} [TopologicalSpace β] {s : ℝ} (hs : 0 ≤ s)
    {f : ℝ → β} (hf : ContinuousOn f (Icc 0 s)) : Continuous (fun t => f (fanClamp s t)) := by
  apply continuousOn_univ.mp
  exact hf.comp (continuous_const.max (continuous_id.min continuous_const)).continuousOn
    (fun t _ => fanClamp_mem hs t)

private theorem fanPhi_integral (B : VlasovBackground) {s : ℝ}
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
theorem fan_characteristic_time_cells (B : VlasovBackground) (z : PhasePoint)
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

theorem fan_characteristic_position_eq (B : VlasovBackground) (z : PhasePoint)
    {s : ℝ} (hs : s ≤ B.T) (t : ℝ) (ht : t ∈ Icc 0 s) (u : ℝ) (hu : u ∈ Icc 0 s) :
    (B.Φ u z).1 - (B.Φ t z).1 = ∫ v in t..u, (B.Φ v z).2 :=
  fanPhi_integral B hs (B.hΦ_cont_vel z) _ _ (B.hΦ_ode_pos · · z) t ht u hu

/-- A speed bound for every characteristic in the support of the initial
phase density. -/
theorem fan_characteristic_speed_bound (B : VlasovBackground) (z : PhasePoint)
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
theorem fan_word_bad_support (B : VlasovBackground) (n : ℕ) :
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
    simpa [ae_iff] using ae_mem_support_phaseDensity B (t := 0) ⟨le_rfl, B.hT.le⟩
  have heq : {z : Fin n → PhasePoint | ¬ ∀ i : Fin n, ‖(z i).1‖ + ‖(z i).2‖ ≤ B.C0} =
      ⋃ i : Fin n, (fun z : Fin n → PhasePoint => z i) ⁻¹' Aᶜ := by
    ext z
    simp [A]
  rw [heq, measure_iUnion_null_iff]
  intro i
  rw [← Measure.map_apply (measurable_pi_apply i) hA.compl]
  rw [(measurePreserving_eval (μ := fun _ : Fin n => μ) i).map_eq]
  exact hμ


/-- Both coordinates of the clamped directory trajectory. -/
def FanEndpointPair.clampedPhase (e : FanEndpointPair) (i : Fin e.size) (t : ℝ) : PhasePoint :=
  (e.group.x i (fanClamp e.time t), e.group.v i (fanClamp e.time t))

theorem FanEndpointPair.clampedPhase_continuous (e : FanEndpointPair) (i : Fin e.size) {s : ℝ}
    (hs : 0 ≤ s) (ht : e.group.t₁ = s) (he : e.time = s) :
    Continuous (e.clampedPhase i) := by
  have hx : ContinuousOn (e.group.x i) (Icc 0 e.time) := by
    simpa only [e.group.ht₀, ht, he] using e.group.hx_cont i
  have hv : ContinuousOn (e.group.v i) (Icc 0 e.time) := by
    simpa only [e.group.ht₀, ht, he] using e.group.hv_cont i
  exact (fanClamp_continuous (he.symm ▸ hs) hx).prodMk (fanClamp_continuous (he.symm ▸ hs) hv)

theorem FanWalk.orderedHitTest_congr {N : ℕ} (W : FanWalk N) (B : VlasovBackground)
    {s b : ℝ} {X X' Y Y' : ℝ → PhasePoint}
    (hx : EqOn X X' (Icc 0 s)) (hy : EqOn Y Y' (Icc 0 s)) :
    W.orderedHitTest B s b X Y = W.orderedHitTest B s b X' Y' := by
  have hphase (z : W.sampleLabels → PhasePoint) i t (ht : t ∈ Icc 0 s) :
      W.substitute B X Y z i t = W.substitute B X' Y' z i t := by
    simp only [FanWalk.substitute]
    split
    · rfl
    · split
      · exact hx ht
      · exact hy ht
  ext z
  change (∀ j : Fin W.nEdge, ∃ t ∈ Icc 0 s, fanHitScore b
    (W.substitute B X Y _ j.castSucc t) (W.substitute B X Y _ j.succ t) < 5 * b) ↔
    (∀ j : Fin W.nEdge, ∃ t ∈ Icc 0 s, fanHitScore b
    (W.substitute B X' Y' _ j.castSucc t) (W.substitute B X' Y' _ j.succ t) < 5 * b)
  exact ⟨fun h j => by
    obtain ⟨t, ht, hh⟩ := h j
    exact ⟨t, ht, by rw [← hphase _ _ _ ht, ← hphase _ _ _ ht]; exact hh⟩,
    fun h j => by
      obtain ⟨t, ht, hh⟩ := h j
      exact ⟨t, ht, by rwa [hphase _ _ _ ht, hphase _ _ _ ht]⟩⟩

/-- Uniform geometric bounds for a directory representative on its prefix. -/
theorem FanEndpointPair.clampedPhase_bounds (B : VlasovBackground) (e : FanEndpointPair)
    {N b₀ : ℝ} (he : IsNetGroup B.E B.L0 B.C0 B.Emax b₀ N e.time e.group.cls e.group)
    {kmax : ℕ} (hk : e.size ≤ kmax) {R : ℝ} (hR : TestGroup.gmConst kmax 1 B.C0 B.Emax ≤ R)
    (i : Fin e.size) :
    (∀ t ∈ Icc 0 e.time, ‖(e.clampedPhase i t).1‖ ≤ R ∧ ‖(e.clampedPhase i t).2‖ ≤ R) ∧
    (∀ t ∈ Icc 0 e.time, ∀ u ∈ Icc 0 e.time,
      (e.clampedPhase i u).1 - (e.clampedPhase i t).1 = ∫ v in t..u, (e.clampedPhase i v).2) ∧
    (∀ t ∈ Icc 0 e.time, ∀ u ∈ Icc 0 e.time,
      ‖(e.clampedPhase i u).1 - (e.clampedPhase i t).1‖ ≤ R * |u - t|) := by
  obtain ⟨_, ht, _, hC, hE, hG, _, _, _⟩ := he
  have hJ : e.group.J = Icc 0 e.time := by rw [GroupSystem.J, e.group.ht₀, ht]
  have hbnd := (e.group.apriori_bounds hk).1 i
  rw [hJ, hG, hC, hE] at hbnd
  have hnorm (t : ℝ) (ht : t ∈ Icc 0 e.time) :
      ‖(e.clampedPhase i t).1‖ ≤ R ∧ ‖(e.clampedPhase i t).2‖ ≤ R := by
    have hh := (hbnd t ht).trans hR
    simp only [FanEndpointPair.clampedPhase, fanClamp_eq ht]
    exact ⟨by linarith [norm_nonneg (e.group.v i t)],
      by linarith [norm_nonneg (e.group.x i t)]⟩
  have hpos (t : ℝ) (ht' : t ∈ Icc 0 e.time) (u : ℝ) (hu : u ∈ Icc 0 e.time) :
      (e.clampedPhase i u).1 - (e.clampedPhase i t).1 = ∫ v in t..u, (e.clampedPhase i v).2 := by
    have hh := e.group.hx_int i
    rw [e.group.ht₀, ht] at hh
    simp only [FanEndpointPair.clampedPhase, fanClamp_eq ht', fanClamp_eq hu]
    rw [hh t ht' u hu]
    exact intervalIntegral.integral_congr fun v hv => by rw [fanClamp_eq (uIcc_subset_Icc ht' hu hv)]
  exact ⟨hnorm, hpos, fun t ht u hu => by
    rw [hpos t ht u hu]
    exact intervalIntegral.norm_integral_le_of_norm_le_const
      (fun v hv => (hnorm v (uIcc_subset_Icc ht hu (uIoc_subset_uIcc hv))).2)⟩

/-- The initial support and uniform trajectory bounds imply a uniform
relative speed for every retained edge of the ordered word. -/
theorem fanWord_speed_on_support (B : VlasovBackground) {s R : ℝ} (hs : s ≤ B.T)
    (hR : B.C0 + B.Emax ≤ R) {n : ℕ} (left right : ℝ → PhasePoint)
    (hL : ∀ t ∈ Icc 0 s, ‖(left t).2‖ ≤ R)
    (hY : ∀ t ∈ Icc 0 s, ‖(right t).2‖ ≤ R)
    (z : Fin n → PhasePoint) (hz : ∀ i, ‖(z i).1‖ + ‖(z i).2‖ ≤ B.C0)
    (j : Fin (n + 1)) (t : ℝ) (ht : t ∈ Icc 0 s) :
    ‖(fanWordPhase B left right z j.castSucc t).2 -
      (fanWordPhase B left right z j.succ t).2‖ ≤ 2 * R := by
  have hbound (i : Fin (n + 2)) : ‖(fanWordPhase B left right z i t).2‖ ≤ R := by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa [fanWordPhase] using hY t ht
    · refine Fin.cases ?_ (fun a => ?_) i
      · simpa only [fanWordPhase, Fin.snoc_castSucc, Fin.cons_zero] using hL t ht
      · simpa only [fanWordPhase, Fin.snoc_castSucc, Fin.cons_succ] using
          (fan_characteristic_speed_bound B (z a) (hz a) ⟨ht.1, ht.2.trans hs⟩).trans hR
  exact (norm_sub_le _ _).trans (by linarith [hbound j.castSucc, hbound j.succ])

end CoulombR3.Section2
