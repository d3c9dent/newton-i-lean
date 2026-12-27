import CoulombR3.Section2.FanWord

/-! Combine the two word classes on the actual ordered hit cylinder. -/

open Set MeasureTheory
open scoped BigOperators Classical ENNReal

namespace CoulombR3.Section2
open CoulombR3.Section1

/-- The position and velocity hit window at one speed scale. -/
def fanTrajectoryScaleHit (s b D Q : ℝ) (X Y : ℝ → PhasePoint) : Prop :=
  ∃ t ∈ Icc 0 s, ‖(X t).1 - (Y t).1‖ ≤ D * (b / Q) ∧
    ‖(X t).2 - (Y t).2‖ ≤ D * Q

/-- The encounter test for two phase trajectories. -/
noncomputable def fanTrajectoryTest (s b C Q : ℝ) (X Y : ℝ → PhasePoint) : ℝ≥0∞ :=
  WTest (Icc 0 s) C (b / Q) Q (fun t => (X t).1) (fun t => (X t).2)
    (fun t => (Y t).1) (fun t => (Y t).2)

/-- A hit at one of the allowed scales. -/
def fanTrajectoryHit {ι : Type*} (s b D : ℝ) (Q : ι → ℝ)
    (X Y : ℝ → PhasePoint) : Prop :=
  ∃ a, fanTrajectoryScaleHit s b D (Q a) X Y

/-- A hit for which the associated encounter test is below the threshold. -/
def fanTrajectoryShort {ι : Type*} (s b D C : ℝ) (Q : ι → ℝ)
    (X Y : ℝ → PhasePoint) : Prop :=
  ∃ a, fanTrajectoryScaleHit s b D (Q a) X Y ∧
    fanTrajectoryTest s b C (Q a) X Y < ENNReal.ofReal ((b ^ 2)⁻¹)

private theorem fanTrajectoryScaleHit_symm {s b D Q : ℝ} {X Y : ℝ → PhasePoint}
    (h : fanTrajectoryScaleHit s b D Q X Y) : fanTrajectoryScaleHit s b D Q Y X := by
  obtain ⟨t, ht, hx, hv⟩ := h
  exact ⟨t, ht, by simpa only [norm_sub_rev] using hx, by simpa only [norm_sub_rev] using hv⟩

private theorem fanTrajectoryHit_symm {ι : Type*} {s b D : ℝ} {Q : ι → ℝ}
    {X Y : ℝ → PhasePoint} (h : fanTrajectoryHit s b D Q X Y) :
      fanTrajectoryHit s b D Q Y X :=
  ⟨h.choose, fanTrajectoryScaleHit_symm h.choose_spec⟩

private theorem fanTrajectoryShort_symm {ι : Type*} {s b D C : ℝ} {Q : ι → ℝ}
    {X Y : ℝ → PhasePoint} (h : fanTrajectoryShort s b D C Q X Y) :
      fanTrajectoryShort s b D C Q Y X := by
  obtain ⟨a, hh, htest⟩ := h
  refine ⟨a, fanTrajectoryScaleHit_symm hh, ?_⟩
  rw [fanTrajectoryTest, WTest_comm]
  exact htest

/-- Each actual edge hit belongs to the common scale list. -/
theorem fanTrajectoryHit_of_score {ι : Type*} {s b D : ℝ} {Q : ι → ℝ}
    (hb : 0 < b) (hb1 : b ≤ 1) (hD : 10 ≤ D)
    (hQ : ∀ a, Q a ∈ Icc (Real.sqrt b) 1)
    (hcover : ∀ u ∈ Icc (Real.sqrt b) 1, ∃ a, Q a / 2 < u ∧ u ≤ Q a)
    {X Y : ℝ → PhasePoint} {t : ℝ} (ht : t ∈ Icc 0 s)
    (hvel : ‖(X t).2 - (Y t).2‖ ≤ D) (hh : fanHitScore b (X t) (Y t) < 5 * b) :
    fanTrajectoryHit s b D Q X Y := by
  let u := min 1 (max (Real.sqrt b) ‖(X t).2 - (Y t).2‖)
  have hu : u ∈ Icc (Real.sqrt b) 1 :=
    ⟨le_min (by simpa using Real.sqrt_le_sqrt hb1) (le_max_left ..), min_le_left ..⟩
  obtain ⟨a, hlo, hhi⟩ := hcover u hu
  exact ⟨a, t, ht, fan_hitScore_to_scale ((Real.sqrt_pos.mpr hb).trans_le (hQ a).1)
    (max_le hD hvel) hlo hhi hh⟩

/-- Whole-word probability under the two verified analytic inputs:
one-edge slice bounds and the fixed-scale path moment. The speed bound may
hold off a null set of internal phases. -/
theorem FanWalk.ordered_two_class_bound {N : ℕ} (W : FanWalk N)
    (B : ExtendedBackground) {s b D C a c K : ℝ} (hs : s ≤ B.T)
    (hb : 0 < b) (hb1 : b ≤ 1) (hD : 10 ≤ D) (ha : 0 ≤ a) (hc : 0 ≤ c) (hK : 0 ≤ K)
    {ι : Type*} [Fintype ι] (Q : ι → ℝ)
    (hQ : ∀ u, Q u ∈ Icc (Real.sqrt b) 1)
    (hcover : ∀ u ∈ Icc (Real.sqrt b) 1, ∃ i, Q i / 2 < u ∧ u ≤ Q i)
    (left right : ℝ → PhasePoint)
    (hX : Measurable (fun t => (left t).1)) (hV : Measurable (fun t => (left t).2))
    (hY : Measurable (fun t => (right t).1)) (hU : Measurable (fun t => (right t).2))
    (bad : Set (Fin (W.nEdge - 1) → PhasePoint))
    (hbad : (Measure.pi (fun _ : Fin (W.nEdge - 1) => phaseDensity (B.f 0))) bad = 0)
    (hSpeed : ∀ z ∉ bad, ∀ j : Fin (W.nEdge - 1 + 1), ∀ t ∈ Icc 0 s,
      ‖(fanWordPhase B.toVlasovBackground left right z j.castSucc t).2 -
        (fanWordPhase B.toVlasovBackground left right z j.succ t).2‖ ≤ D)
    (hMeas : ∀ (F : (ℝ → PhasePoint) → (ℝ → PhasePoint) → Prop),
      (F = fanTrajectoryShort s b D C Q ∨ F = fanTrajectoryHit s b D Q) →
      (∀ ρ, (ρ = left ∨ ρ = right) →
        MeasurableSet {xy : PhasePoint × PhasePoint | F ρ (fun t => B.Φ t xy.2)}) ∧
      MeasurableSet {xy : PhasePoint × PhasePoint | F (fun t => B.Φ t xy.1) (fun t => B.Φ t xy.2)})
    (hShort : ∀ X, (X = left ∨ X = right ∨ ∃ z, X = (fun t => B.Φ t z)) →
      (phaseDensity (B.f 0)).real {y | fanTrajectoryShort s b D C Q X (fun t => B.Φ t y)} ≤ a)
    (hHit : ∀ X, (X = left ∨ X = right ∨ ∃ z, X = (fun t => B.Φ t z)) →
      (phaseDensity (B.f 0)).real {y | fanTrajectoryHit s b D Q X (fun t => B.Φ t y)} ≤ c)
    (hmoment : ∀ u : Fin (W.nEdge - 1 + 1) → ι,
      B.pathExpectation (Icc 0 s) C (fun t => (left t).1) (fun t => (left t).2)
        (fun t => (right t).1) (fun t => (right t).2) (W.nEdge - 1)
        (fun j => b / Q (u j)) (fun j => Q (u j)) ≤ ENNReal.ofReal K) :
    (Measure.pi (fun _ : Fin (W.nEdge - 1) => phaseDensity (B.f 0))).real
      (W.orderedHitTest B.toVlasovBackground s b left right) ≤
      (W.nEdge : ℝ) * (a * c ^ (W.nEdge - 1 - 1)) +
        (Fintype.card ι : ℝ) ^ W.nEdge * (b ^ (2 * W.nEdge) * K) := by
  let n := W.nEdge - 1
  have hn : 0 < n := by have := W.hn.1; dsimp [n]; omega
  have hk : W.nEdge = n + 1 := by have := W.hn.1; dsimp [n]; omega
  let μ := phaseDensity (B.f 0)
  have : IsProbabilityMeasure μ := B.hf_prob 0 ⟨le_rfl, B.hT.le⟩
  let P := Measure.pi (fun _ : Fin n => μ)
  let phase (z : Fin n → PhasePoint) := fanWordPhase B.toVlasovBackground left right z
  let Short := fanTrajectoryShort s b D C Q
  let Hit := fanTrajectoryHit s b D Q
  let A : Set (Fin n → PhasePoint) := {z |
    (∀ j : Fin (n + 1), Hit (phase z j.castSucc) (phase z j.succ)) ∧
      ∃ j : Fin (n + 1), Short (phase z j.castSucc) (phase z j.succ)}
  let L := ⋃ u : Fin (n + 1) → ι, {z |
    FanLargePath B (Icc 0 s) C b (fun t => (left t).1) (fun t => (left t).2)
      (fun t => (right t).1) (fun t => (right t).2) n (fun j => b / Q (u j)) (fun j => Q (u j)) z}
  have hmS := hMeas Short (Or.inl rfl)
  have hmH := hMeas Hit (Or.inr rfl)
  have hA : P.real A ≤ (n + 1 : ℝ) * (a * c ^ (n - 1)) :=
    fanWord_short_class B.toVlasovBackground hn left right Short Hit ha hc
      (fun _ _ => fanTrajectoryShort_symm) (fun _ _ => fanTrajectoryHit_symm)
      hmS.1 hmH.1 hmS.2 hmH.2 hShort hHit
  have hL : P.real L ≤ (Fintype.card ι : ℝ) ^ (n + 1) * (b ^ (2 * (n + 1)) * K) :=
    fan_large_path_scale_union B (Icc 0 s) C hb hK hX hV hY hU n
      (fun i => b / Q i) Q hmoment
  have hsub : W.orderedHitTest B.toVlasovBackground s b left right ⊆ bad ∪ (A ∪ L) := by
    intro z hz
    by_cases hzbad : z ∈ bad
    · exact Or.inl hzbad
    · right
      have hh := (W.orderedHitTest_iff_word hk B.toVlasovBackground s b left right z).1 hz
      have hhit (j : Fin (n + 1)) : Hit (phase z j.castSucc) (phase z j.succ) := by
        obtain ⟨t, ht, hscore⟩ := hh j
        exact fanTrajectoryHit_of_score hb hb1 hD hQ hcover ht (hSpeed z hzbad j t ht) hscore
      by_cases hshort : ∃ j : Fin (n + 1), Short (phase z j.castSucc) (phase z j.succ)
      · exact Or.inl ⟨hhit, hshort⟩
      · right
        have hlarge (j : Fin (n + 1)) :
            ∃ a, ENNReal.ofReal ((b ^ 2)⁻¹) ≤
              fanTrajectoryTest s b C (Q a) (phase z j.castSucc) (phase z j.succ) := by
          obtain ⟨a, ha⟩ := hhit j
          exact ⟨a, le_of_not_gt fun ht => hshort ⟨j, a, ha, ht⟩⟩
        choose u hu using hlarge
        exact mem_iUnion.mpr ⟨u, fanWord_largePath B hs n left right z
          (fun j => b / Q (u j)) (fun j => Q (u j)) hu⟩
  have hb0 : P.real bad = 0 := by rw [Measure.real, hbad, ENNReal.toReal_zero]
  have hW : P.real (W.orderedHitTest B.toVlasovBackground s b left right) ≤ P.real A + P.real L := by
    refine (measureReal_mono (h₂ := measure_ne_top _ _) hsub).trans
      ((measureReal_union_le _ _).trans ?_)
    rw [hb0, zero_add]
    exact measureReal_union_le _ _
  have hout := hW.trans (add_le_add hA hL)
  have hcast : (n : ℝ) + 1 = W.nEdge := by exact_mod_cast hk.symm
  simpa only [hcast, ← hk] using hout


/-- The two edge relations are Borel under joint measurable dependence on
the sampled initial phases and continuity in time on the prefix. -/
theorem fanTrajectory_relations_measurable {α : Type*} [MeasurableSpace α]
    {ι : Type*} [Fintype ι] {s b D C : ℝ} (Q : ι → ℝ) (hs : 0 ≤ s)
    {X Y : α → ℝ → PhasePoint}
    (hXm : Measurable fun a : α × ℝ => X a.1 a.2)
    (hYm : Measurable fun a : α × ℝ => Y a.1 a.2)
    (hXc : ∀ a, ContinuousOn (X a) (Icc 0 s))
    (hYc : ∀ a, ContinuousOn (Y a) (Icc 0 s)) :
    MeasurableSet {a | fanTrajectoryShort s b D C Q (X a) (Y a)} ∧
      MeasurableSet {a | fanTrajectoryHit s b D Q (X a) (Y a)} := by
  have hposX := measurable_fst.comp hXm
  have hvelX := measurable_snd.comp hXm
  have hposY := measurable_fst.comp hYm
  have hvelY := measurable_snd.comp hYm
  have hscale (i : ι) : MeasurableSet {a | fanTrajectoryScaleHit s b D (Q i) (X a) (Y a)} :=
    fan_measurable_scale_hit hs
      (fun _ => hposX.comp (measurable_id.prodMk measurable_const))
      (fun _ => hvelX.comp (measurable_id.prodMk measurable_const))
      (fun _ => hposY.comp (measurable_id.prodMk measurable_const))
      (fun _ => hvelY.comp (measurable_id.prodMk measurable_const))
      (fun a => (hXc a).fst) (fun a => (hXc a).snd) (fun a => (hYc a).fst) (fun a => (hYc a).snd)
  have htest (i : ι) : Measurable fun a => fanTrajectoryTest s b C (Q i) (X a) (Y a) :=
    fan_WTest_measurable _ _ _ _ hposX hvelX hposY hvelY
  have hS : {a | fanTrajectoryShort s b D C Q (X a) (Y a)} =
      ⋃ i, {a | fanTrajectoryScaleHit s b D (Q i) (X a) (Y a)} ∩
        {a | fanTrajectoryTest s b C (Q i) (X a) (Y a) < ENNReal.ofReal ((b ^ 2)⁻¹)} := by
    ext a
    simp [fanTrajectoryShort]
  have hH : {a | fanTrajectoryHit s b D Q (X a) (Y a)} =
      ⋃ i, {a | fanTrajectoryScaleHit s b D (Q i) (X a) (Y a)} := by
    ext a
    simp [fanTrajectoryHit]
  rw [hS, hH]
  exact ⟨MeasurableSet.iUnion fun i => (hscale i).inter (measurableSet_lt (htest i) measurable_const),
    MeasurableSet.iUnion hscale⟩

/-- Analytic slice bounds for a common scale list. The second bound includes
all scale hits by splitting at the same large-test threshold. -/
theorem fanTrajectory_slice_bounds
    (B : ExtendedBackground) {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B.toVlasovBackground N Ω) (j : Fin N)
    {s b D H A : ℝ} (hs : s ≤ B.T) (hb : 0 < b) (hb1 : b ≤ 1)
    (hD : 10 ≤ D) (hH : 0 ≤ H) (hA : 0 ≤ A) {ι : Type*} [Fintype ι] (Q : ι → ℝ)
    (hQ : ∀ a, Q a ∈ Icc (Real.sqrt b) 1)
    (hcover : ∀ u ∈ Icc (Real.sqrt b) 1, ∃ a, Q a / 2 < u ∧ u ≤ Q a)
    (hsumS : (∑ a, b ^ 3 / Q a) ≤ 3 * (b ^ 2 * Real.sqrt b))
    (hsumL : (∑ a, Q a ^ 2) ≤ 3)
    (X : ℝ → PhasePoint) (hXm : Measurable X) (hXc : ContinuousOn X (Icc 0 s))
    (hX : ∀ t ∈ Icc 0 s, ∀ u ∈ Icc 0 s, (X u).1 - (X t).1 = ∫ v in t..u, (X v).2)
    (hpartition : ∀ Q ∈ Icc (Real.sqrt b) 1,
      ∃ (n : ℕ) (l r : Fin n → ℝ), (n : ℝ) ≤ A / Q ∧
        (∀ a, Icc (l a) (r a) ⊆ Icc 0 s ∧ l a ≤ r a ∧ r a - l a ≤ Q ∧
          ∀ t ∈ Icc (l a) (r a), ∀ u ∈ Icc (l a) (r a), ‖(X u).2 - (X t).2‖ ≤ H * Q) ∧
        ∀ t ∈ Icc 0 s, ∃ a, t ∈ Icc (l a) (r a)) :
    let C := 2 * (D + H + B.Emax)
    let A₁ := 3 * A * (B.Cf * ((4 * Real.pi / 3) ^ 2) * C ^ 6)
    let A₂ := 3 * (B.Cf * unitBallVolumeR3 ^ 2 * C ^ 6)
    (phaseDensity (B.f 0)).real {y | fanTrajectoryShort s b D C Q X (fun t => B.Φ t y)} ≤
        A₁ * b ^ 2 * Real.sqrt b ∧
      (phaseDensity (B.f 0)).real {y | fanTrajectoryHit s b D Q X (fun t => B.Φ t y)} ≤
        (A₁ + A₂) * b ^ 2 := by
  dsimp only
  let C := 2 * (D + H + B.Emax)
  let A₁ := 3 * A * (B.Cf * ((4 * Real.pi / 3) ^ 2) * C ^ 6)
  let A₂ := 3 * (B.Cf * unitBallVolumeR3 ^ 2 * C ^ 6)
  let μ := phaseDensity (B.f 0)
  have : IsProbabilityMeasure μ := B.hf_prob 0 ⟨le_rfl, B.hT.le⟩
  let sSet := {y | fanTrajectoryShort s b D C Q X (fun t => B.Φ t y)}
  let lSet := ⋃ a, {y | ENNReal.ofReal ((b ^ 2)⁻¹) ≤
    fanTrajectoryTest s b C (Q a) X (fun t => B.Φ t y)}
  have hsEq : sSet = ⋃ a, fanScaleHit B.toVlasovBackground (fun t => (X t).1)
      (fun t => (X t).2) s b (Q a) D ∩ {y | fanEdgeTest B.toVlasovBackground
        (fun t => (X t).1) (fun t => (X t).2) s b (Q a) C y < ENNReal.ofReal ((b ^ 2)⁻¹)} := by
    ext y
    simp [sSet, fanTrajectoryShort, fanTrajectoryScaleHit, fanTrajectoryTest, fanScaleHit, fanEdgeTest]
  obtain ⟨hS, hL, _⟩ := fan_one_edge_scale_sum_of_scales B S j (fun t => (X t).1)
    (fun t => (X t).2) hs hb hb1 hD hH hA (measurable_fst.comp hXm)
    (measurable_snd.comp hXm) hXc.snd hX Q hQ hcover hsumS hsumL hpartition
  have hSb : μ.real sSet ≤ A₁ * b ^ 2 * Real.sqrt b := by rw [hsEq]; exact hS
  have hLb : μ.real lSet ≤ A₂ * b ^ 2 := hL
  refine ⟨hSb, ?_⟩
  have hsub : {y | fanTrajectoryHit s b D Q X (fun t => B.Φ t y)} ⊆ sSet ∪ lSet := by
    rintro y ⟨a, ha⟩
    rcases lt_or_ge (fanTrajectoryTest s b C (Q a) X (fun t => B.Φ t y))
      (ENNReal.ofReal ((b ^ 2)⁻¹)) with ht | ht
    · exact Or.inl ⟨a, ha, ht⟩
    · exact Or.inr (mem_iUnion.mpr ⟨a, ht⟩)
  have hA₁ : 0 ≤ A₁ := by have := B.hCf; dsimp [A₁]; positivity
  refine ((measureReal_mono (h₂ := measure_ne_top _ _) hsub).trans
    (measureReal_union_le _ _)).trans ?_
  have hsqrt : Real.sqrt b ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hb1
  calc
    _ ≤ A₁ * b ^ 2 * Real.sqrt b + A₂ * b ^ 2 := add_le_add hSb hLb
    _ ≤ A₁ * b ^ 2 * 1 + A₂ * b ^ 2 := add_le_add
      (mul_le_mul_of_nonneg_left hsqrt (mul_nonneg hA₁ (sq_nonneg b))) le_rfl
    _ = _ := by dsimp [A₁, A₂, C]; ring

end CoulombR3.Section2
