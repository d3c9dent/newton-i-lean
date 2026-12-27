import NewtonI.Fan.Entry
/-! Newton-I §3.5. Adapted from FanCatalogProbability. The endpoints are a
jointly realized physical pair. Speed, partition and proximity costs may grow. -/
open Set MeasureTheory
open scoped BigOperators Classical ENNReal
namespace NewtonI.Fan
open CoulombR3.Section1 CoulombR3.Section2

set_option maxHeartbeats 4500000
set_option maxRecDepth 4000

theorem word (B : NewtonExtended) {N : ℕ} (hN : 3 ≤ N)
    (hRchar : B.C0 + B.Emax ≤ width N)
    {Ω : Type*} [MeasurableSpace Ω] (S : NewtonSample B.toNewtonBackground N Ω)
    (e : Entry B N) (W : FanWalk N) (hvalid : e.separate ∨ 3 ≤ W.nEdge) :
    let b := fanScale N
    (Measure.pi (fun _ : Fin (W.nEdge - 1) => phaseDensity (B.f 0))).real
      (W.pull_orderedHitTest B.toNewtonBackground e.time b e.left e.right) ≤
      b ^ (2 * (W.nEdge - 1)) *
        (shortPrice B (width N) * Real.sqrt b +
        longPrice B (width N) * ((⌊Real.logb 2 (1 / Real.sqrt b)⌋₊ : ℕ) + 2 : ℝ) ^
          W.nEdge * (b * (N : ℝ) ^ (1 / 3 : ℝ))) := by
  classical
  let R := width N
  let Cclose := closeCost R
  let b := fanScale N
  have hs := e.htime
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hb : 0 < b := Real.rpow_pos_of_pos (zero_lt_one.trans_le hN1) _
  have hb1 : b ≤ 1 := fanScale_le_one hN1
  have hR0 : 0 ≤ R := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hclose : 0 < Cclose := mul_pos (by norm_num)
    (pow_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hN1) _) _)
  let D := max 10 (2 * R)
  let C := 2 * (D + 3 + B.Emax)
  let A := 2 + R
  let A₁ := 3 * A * (B.Cf * ((4 * Real.pi / 3) ^ 2) * C ^ 6)
  let A₂ := 3 * (B.Cf * unitBallVolumeR3 ^ 2 * C ^ 6)
  let U := max 1 (A₁ + A₂)
  have hD : 10 ≤ D := le_max_left ..
  have hC : 0 < C := by dsimp [C]; linarith [B.hEmax]
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hA₁ : 0 ≤ A₁ := by dsimp [A₁]; have := B.hCf; positivity
  have hA₂ : 0 ≤ A₂ := by dsimp [A₂]; have := B.hCf; positivity
  have hU : 1 ≤ U := le_max_left ..
  let K₀ := (2 + Cclose) * ∑ k ∈ Finset.range 300, B.C_path C R R k
  have hcp (k : ℕ) : 0 ≤ B.C_path C R R k := by
    unfold NewtonExtended.C_path
    exact mul_nonneg (B.C_WW_nonneg hC) (pow_nonneg B.C_mixed_nonneg _)
  have hK₀ : 0 ≤ K₀ := mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => hcp k)
  let n := W.nEdge - 1
  have hn : 1 ≤ n := by have := W.hn.1; dsimp [n]; omega
  have hnd : n + 1 = W.nEdge := by have := W.hn.1; dsimp [n]; omega
  have hn299 : n < 300 := by have := W.hn.2; dsimp [n]; omega
  have hNthird : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
    Real.one_le_rpow hN1 (by norm_num)

  let left := e.left
  let right := e.right
  have hleft := e.hl.continuous
  have hright := e.hr.continuous
  have hlb := e.hl.bounded
  have hrb := e.hr.bounded
  have hlx := e.hl.increment
  have hrx := e.hr.increment
  have hrl := e.hr.lip
  obtain ⟨m, Q, hm, hQ, hcover, hsumS, hsumL⟩ := fan_edge_dyadic_scales hb hb1
  have hQpos (a) : 0 < Q a := (Real.sqrt_pos.mpr hb).trans_le (hQ a).1
  have hcnt : (Fintype.card (Option (Fin m)) : ℝ) =
      ((⌊Real.logb 2 (1 / Real.sqrt b)⌋₊ : ℕ) + 2 : ℝ) := by
    rw [Fintype.card_option, Fintype.card_fin, hm]
    push_cast
    ring
  have hMeas : ∀ (F : (ℝ → PhasePoint) → (ℝ → PhasePoint) → Prop),
      (F = fanTrajectoryShort e.time b D C Q ∨ F = fanTrajectoryHit e.time b D Q) →
      (∀ ρ, (ρ = left ∨ ρ = right) →
        MeasurableSet {xy : PhasePoint × PhasePoint | F ρ (fun t => B.Φ t xy.2)}) ∧
      MeasurableSet {xy : PhasePoint × PhasePoint | F (fun t => B.Φ t xy.1) (fun t => B.Φ t xy.2)} := by
    intro F hF
    have hY : Measurable (fun a : (PhasePoint × PhasePoint) × ℝ => B.Φ a.2 a.1.2) :=
      B.hΦ_joint.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    have hX : Measurable (fun a : (PhasePoint × PhasePoint) × ℝ => B.Φ a.2 a.1.1) :=
      B.hΦ_joint.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
    have hc (z : PhasePoint) : ContinuousOn (fun t => B.Φ t z) (Icc 0 e.time) :=
      ((B.hΦ_cont_pos z).prodMk (B.hΦ_cont_vel z)).mono (Icc_subset_Icc le_rfl hs.2)
    have hSS := fanTrajectory_relations_measurable (b := b) (D := D) (C := C) Q hs.1 hX hY
      (fun a : PhasePoint × PhasePoint => hc a.1) (fun a : PhasePoint × PhasePoint => hc a.2)
    have hRR (ρ : ℝ → PhasePoint) (hρ : ρ = left ∨ ρ = right) :
        Continuous ρ := by rcases hρ with rfl | rfl; exact hleft; exact hright
    have hfixed (ρ : ℝ → PhasePoint) (hρ : ρ = left ∨ ρ = right) :=
      fanTrajectory_relations_measurable (s := e.time) (b := b) (D := D) (C := C)
        (α := PhasePoint × PhasePoint) (X := fun _ => ρ) Q hs.1
        ((hRR ρ hρ).measurable.comp measurable_snd) hY
        (fun _ => (hRR ρ hρ).continuousOn) (fun a => hc a.2)
    rcases hF with rfl | rfl
    · exact ⟨fun ρ hρ => (hfixed ρ hρ).1, hSS.1⟩
    · exact ⟨fun ρ hρ => (hfixed ρ hρ).2, hSS.2⟩
  have hSlices (X : ℝ → PhasePoint) (hX : X = left ∨ X = right ∨ ∃ z, X = (fun t => B.Φ t z)) :
      (phaseDensity (B.f 0)).real {y | fanTrajectoryShort e.time b D C Q X (fun t => B.Φ t y)} ≤
          A₁ * b ^ 2 * Real.sqrt b ∧
        (phaseDensity (B.f 0)).real {y | fanTrajectoryHit e.time b D Q X (fun t => B.Φ t y)} ≤
          U * b ^ 2 := by
    have hf (X : ℝ → PhasePoint) (hXm : Measurable X) (hXc : ContinuousOn X (Icc 0 e.time))
        (hXode : ∀ t ∈ Icc 0 e.time, ∀ u ∈ Icc 0 e.time, (X u).1 - (X t).1 =
          ∫ v in t..u, (X v).2)
        (hp : ∀ q ∈ Icc (Real.sqrt b) 1,
          ∃ (n : ℕ) (l r : Fin n → ℝ), (n : ℝ) ≤ A / q ∧
            (∀ a, Icc (l a) (r a) ⊆ Icc 0 e.time ∧ l a ≤ r a ∧ r a - l a ≤ q ∧
              ∀ t ∈ Icc (l a) (r a), ∀ u ∈ Icc (l a) (r a), ‖(X u).2 - (X t).2‖ ≤ 3 * q) ∧
            ∀ t ∈ Icc 0 e.time, ∃ a, t ∈ Icc (l a) (r a)) :
        (phaseDensity (B.f 0)).real {y | fanTrajectoryShort e.time b D C Q X (fun t => B.Φ t y)} ≤
          A₁ * b ^ 2 * Real.sqrt b ∧
        (phaseDensity (B.f 0)).real {y | fanTrajectoryHit e.time b D Q X (fun t => B.Φ t y)} ≤
          U * b ^ 2 := by
      have hh := pull_fanTrajectory_slice_bounds B S (⟨0, by omega⟩ : Fin N) hs.2 hb hb1 hD
        (by norm_num : (0 : ℝ) ≤ 3) hA Q hQ hcover hsumS hsumL X hXm hXc hXode hp
      exact ⟨hh.1, hh.2.trans (mul_le_mul_of_nonneg_right (show A₁ + A₂ ≤ U from le_max_right ..) (sq_nonneg b))⟩

    rcases hX with rfl | rfl | ⟨z, rfl⟩
    · exact hf left hleft.measurable hleft.continuousOn hlx e.hl.cells
    · exact hf right hright.measurable hright.continuousOn hrx e.hr.cells
    · refine hf _ (B.hΦ_joint.comp (measurable_id.prodMk measurable_const))
        (((B.hΦ_cont_pos z).prodMk (B.hΦ_cont_vel z)).mono (Icc_subset_Icc le_rfl hs.2))
        (pull_fan_characteristic_position_eq B.toNewtonBackground z hs.2) ?_
      intro q hq
      have hqp := (Real.sqrt_pos.mpr hb).trans_le hq.1
      obtain ⟨n, l, r, hn, hc, hcov⟩ := pull_fan_characteristic_time_cells B.toNewtonBackground z hs hqp hq.2
      exact ⟨n, l, r, hn.trans (div_le_div_of_nonneg_right (by dsimp [A]; linarith [B.hC0]) hqp.le),
        hc, hcov⟩
  let K := K₀ * (N : ℝ) ^ (1 / 3 : ℝ) / b
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hJ : Icc (0 : ℝ) e.time ⊆ Icc (-B.Tbar) B.T :=
    Icc_subset_Icc (by linarith [B.hTbar]) hs.2
  have hmoment (u : Fin (n + 1) → Option (Fin m)) :
      B.pathExpectation (Icc 0 e.time) C (fun t => (left t).1) (fun t => (left t).2)
        (fun t => (right t).1) (fun t => (right t).2) n
        (fun j => b / Q (u j)) (fun j => Q (u j)) ≤ ENNReal.ofReal K := by
    let p := fun j => b / Q (u j)
    let q := fun j => Q (u j)
    have hp (j) : 0 < p j := div_pos hb (hQpos _)
    have hq (j) : 0 < q j := hQpos _
    have hq1 (j) : q j ≤ 1 := (hQ _).2
    have hpq (j) : b ≤ p j * q j := by dsimp [p, q]; rw [div_mul_cancel₀ _ (hQpos _).ne']
    have hCp : B.C_path C R R n ≤ ∑ k ∈ Finset.range 300, B.C_path C R R k :=
      Finset.single_le_sum (fun k _ => hcp k) (Finset.mem_range.mpr hn299)
    have hXm := hleft.fst.measurable
    have hVm := hleft.snd.measurable
    have hYm := hright.fst.measurable
    have hUm := hright.snd.measurable
    by_cases hn2 : n = 1

    · have hne : e.separate := hvalid.resolve_right (by omega)
      have hB := e.close hne
      have hh := pull_pathExpectation_le_of_BTest_le B measurableSet_Icc hJ hC hb hb1 hR0 hR0
        (by positivity : 0 ≤ Cclose * (N : ℝ) ^ (1 / 3 : ℝ) / b) hXm hVm hYm hUm (fun t ht u hu => by simpa only [abs_sub_comm t u] using hrl t ht u hu)
        (fun t ht => (hlb t ht).1) (fun t ht => (hrb t ht).1) hn hp hq hq1 hpq hB
      refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
      have hmid := mul_le_mul hCp (show Cclose ≤ 2 + Cclose by linarith)
        hclose.le (Finset.sum_nonneg fun k _ => hcp k)
      calc
        _ = (B.C_path C R R n * Cclose * (N : ℝ) ^ (1 / 3 : ℝ)) / b := by ring
        _ ≤ K := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hmid.trans_eq (mul_comm _ _)) (by positivity)) hb.le
    · have hg : ∀ k ≥ 2, ∀ (p q : Fin (k + 1) → ℝ),
          (∀ j, 0 < p j) → (∀ j, 0 < q j) → (∀ j, q j ≤ 1) → (∀ j, b ≤ p j * q j) →
          B.pathExpectation (Icc 0 e.time) C (fun t => (left t).1) (fun t => (left t).2)
            (fun t => (right t).1) (fun t => (right t).2) k p q ≤
            ENNReal.ofReal (2 * B.C_path C R R k / b) := by
        intro k hk
        obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hk
        rw [Nat.add_comm 2 a]
        intro p q hp hq hq1 hpq
        exact B.lemma_2_3_path_ge_three measurableSet_Icc hJ hC hb hb1
          hR0 hR0 hXm hVm hYm hUm (fun t ht => (hlb t ht).1) (fun t ht => (hrb t ht).1)
          (m := a) hp hq hq1 hpq
      have hh := hg n (by omega) p q hp hq hq1 hpq
      refine hh.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hb.le))
      have hmid := mul_le_mul (show (2 : ℝ) ≤ 2 + Cclose by linarith) hCp (hcp n) (by positivity)
      exact hmid.trans (by
        dsimp [K₀]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hNthird hK₀)
  have hout := W.pull_ordered_two_class_bound B hs.2 hb hb1 hD
    (by positivity : 0 ≤ A₁ * b ^ 2 * Real.sqrt b) (by positivity : 0 ≤ U * b ^ 2) hK Q hQ hcover
    left right hleft.fst.measurable hleft.snd.measurable hright.fst.measurable hright.snd.measurable
    {z | ¬ ∀ i : Fin n, ‖(z i).1‖ + ‖(z i).2‖ ≤ B.C0} (pull_fan_word_bad_support B.toNewtonBackground n)
    (fun z hz j t ht => (pull_fanWord_speed_on_support B.toNewtonBackground hs.2 hRchar left right
      (fun t ht => (hlb t ht).2) (fun t ht => (hrb t ht).2) z (by simpa using hz) j t ht).trans
      (le_max_right ..))
    hMeas (fun X hX => (hSlices X hX).1) (fun X hX => (hSlices X hX).2) hmoment
  change _ ≤ b^(2*n)*(300*A₁*U^(298:ℕ)*Real.sqrt b + K₀ * ((⌊Real.logb 2 (1 / Real.sqrt b)⌋₊ : ℕ) + 2 : ℝ)^W.nEdge * (b * (N : ℝ)^(1/3:ℝ)))
  refine hout.trans ?_
  have hpow : (b ^ 2) ^ (n - 1) = b ^ (2 * (n - 1)) := (pow_mul ..).symm
  have hpow' : b ^ 2 * b ^ (2 * (n - 1)) = b ^ (2 * n) := by
    rw [← pow_add]
    congr 1
    omega
  have hsmall : (W.nEdge : ℝ) * (A₁ * b ^ 2 * Real.sqrt b * (U * b ^ 2) ^ (n - 1)) ≤
      b ^ (2 * n) * (300 * A₁ * U ^ (298 : ℕ) * Real.sqrt b) := by
    rw [mul_pow, hpow, ← hpow']
    calc
      _ = ((W.nEdge : ℝ) * A₁ * U ^ (n - 1)) * (b ^ 2 * b ^ (2 * (n - 1)) * Real.sqrt b) := by ring
      _ ≤ (300 * A₁ * U ^ (298 : ℕ)) * (b ^ 2 * b ^ (2 * (n - 1)) * Real.sqrt b) :=
        mul_le_mul_of_nonneg_right (mul_le_mul
          (mul_le_mul_of_nonneg_right (by exact_mod_cast W.hn.2) hA₁)
          (pow_le_pow_right₀ hU (by omega)) (by positivity) (by positivity)) (by positivity)
      _ = _ := by ring
  have hlarge : b ^ (2 * W.nEdge) * K =
      b ^ (2 * n) * (K₀ * (b * (N : ℝ) ^ (1 / 3 : ℝ))) := by
    rw [← hnd, show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
    dsimp [K]
    field_simp
  rw [hcnt, hlarge]
  have := add_le_add hsmall (le_refl (((⌊Real.logb 2 (1 / Real.sqrt b)⌋₊ : ℕ) + 2 : ℝ) ^
    W.nEdge * (b ^ (2 * n) * (K₀ * (b * (N : ℝ) ^ (1 / 3 : ℝ))))))
  exact this.trans_eq (by ring)


end NewtonI.Fan
