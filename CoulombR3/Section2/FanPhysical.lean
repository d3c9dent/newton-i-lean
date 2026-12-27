import CoulombR3.Section2.FanBootstrap

/-! Physical-subsystem witnesses and replacement tests for `p:fan`. -/

open MeasureTheory Set
open scoped BigOperators Classical

namespace CoulombR3.Section2

open CoulombR3.Section1

/-- The weight threshold of a physical edge gives a witness on the physical prefix.
The two labels are put in the same test group by taking the union of their strong
components. Equality of weights uses agreement on the whole prefix. -/
theorem fan_physical_present_hit (B : VlasovBackground) (A₀ : ℝ) (hA₀ : 0 < A₀)
    (kmax : ℕ) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
      {S : CharacteristicSample B N Ω} {ω : Ω} {s : ℝ} {P : GroupSystem N}
      {G : SimpleGraph (Fin N)},
      N₀ ≤ N → IsPhysicalSystem B S ω s P →
      (∀ U, IsUnionOfOneOrTwoStrongComponents G U → FormsBulkTestGroupOn B P s kmax U) →
      ∀ i j : Fin N, i ≠ j →
        (N : ℝ) ^ (-alpha0) ≤ bulkWeight P B.T A₀ i j →
        ∃ t ∈ Icc (0 : ℝ) s, P.r i j t * P.qScale i j t ≤ fanInner N := by
  obtain ⟨M, _, hhit⟩ := testGroup_present_edge_hits kmax B.L0 1 B.C0 B.Emax A₀
    B.hL0 zero_le_one (by linarith [B.hC0]) B.hEmax hA₀
  refine ⟨max 3 ⌈M⌉₊, le_max_left _ _, ?_⟩
  intro N Ω _ S ω s P G hN hP hgroups i j hij hw
  obtain ⟨hs0, hsT, ht0P, ht1P, hPN, _, hcls, _⟩ := hP
  let U := bulkStrongComponent G i ∪ bulkStrongComponent G j
  obtain ⟨m, e, TG, _, hm, hmem, ht0, ht1, hNtg, hL, hC, hE, hG, hclstg,
    hx, hv, _, _⟩ := hgroups U ⟨i, j, rfl⟩
  obtain ⟨a, rfl⟩ := (hmem i).mp (Finset.mem_union_left _ (self_mem_bulkStrongComponent G i))
  obtain ⟨b, rfl⟩ := (hmem j).mp (Finset.mem_union_right _ (self_mem_bulkStrongComponent G j))
  have hab : a ≠ b := fun hab => hij (congrArg e hab)
  have hsim : TG.sim a b := ⟨by rw [hclstg], hab⟩
  have hsimP : P.sim (e a) (e b) := ⟨by rw [hcls], hij⟩
  have hxP (k : Fin m) (t : ℝ) (ht : t ∈ Icc 0 P.t₁) :
      P.x (e k) t = TG.x k t := (hx k t (by simpa only [ht1P] using ht)).symm
  have hvP (k : Fin m) (t : ℝ) (ht : t ∈ Icc 0 P.t₁) :
      P.v (e k) t = TG.v k t := (hv k t (by simpa only [ht1P] using ht)).symm
  have hsep : ∀ t ∈ Icc 0 TG.t₁, 0 < TG.toGroupSystem.r a b t := by
    intro t ht
    exact TG.hsep a b hsim.1 hsim.2 t (by simpa only [GroupSystem.J, ht0] using ht)
  have h3 : 3 ≤ P.N := by rw [hPN]; exact_mod_cast le_trans (le_max_left _ _) hN
  have hle := GroupSystem.totalWeight_le_of_agree P TG.toGroupSystem (e a) (e b) a b
    hNtg.symm (hxP a) (hxP b) (hvP a) (hvP b) ht0P ht0 (by rw [ht1P, ht1])
    h3 B.T A₀ B.hT hA₀ hsimP hsim hsep
  have hlarge : M ≤ TG.N := by
    rw [hNtg, hPN]
    exact (Nat.le_ceil M).trans (by exact_mod_cast le_trans (le_max_right _ _) hN)
  have hW : TG.N ^ (-alpha0) ≤ TG.totalWeight a b B.T A₀ := by
    rw [hNtg, hPN]
    exact hw.trans hle
  obtain ⟨t, ht, hrt⟩ := hhit m hm TG hL hG hC hE a b hsim B.T (by linarith [B.hT])
    (ht1 ▸ hsT) hlarge hW
  have ht' : t ∈ Icc 0 s := by simpa only [GroupSystem.J, ht0, ht1] using ht
  have hr : TG.r a b t = P.r (e a) (e b) t := by
    change ‖TG.x a t - TG.x b t‖ = _
    rw [hx a t ht', hx b t ht']
    rfl
  have hq : TG.qScale a b t = P.qScale (e a) (e b) t := by
    unfold TestGroup.qScale GroupSystem.qScale TestGroup.vRel GroupSystem.vRel
    rw [hr, hv a t ht', hv b t ht', hNtg]
  exact ⟨t, ht', by rwa [hr, hq, hNtg, hPN] at hrt⟩

/-- A physical edge witness transfers to the position and velocity of the substituted
paths, including when the physical scale is clipped at one. -/
theorem fan_physical_hit_transfer {N K : ℝ} (hN : 1 ≤ N) (hK : 0 ≤ K)
    (hb₀ : fanInner N ≤ fanScale N / 4)
    (herr : 2 * K * fanInner N ≤ fanScale N / 4)
    {x y u v X Y U V : R3}
    (hx : ‖X - x‖ ≤ K * fanInner N) (hy : ‖Y - y‖ ≤ K * fanInner N)
    (hu : ‖U - u‖ ≤ K * fanInner N) (hv : ‖V - v‖ ≤ K * fanInner N)
    (hphysical :
      ‖x - y‖ * min 1 (‖x - y‖ + ‖u - v‖ + (Real.sqrt (N * ‖x - y‖))⁻¹) ≤ fanInner N) :
    ‖X - Y‖ ≤ 4 * fanScale N / min 1 (max (Real.sqrt (fanScale N)) ‖U - V‖) := by
  let b := fanScale N
  let b₀ := fanInner N
  let q := min 1 (‖x - y‖ + ‖u - v‖ + (Real.sqrt (N * ‖x - y‖))⁻¹)
  have hb : 0 < b := Real.rpow_pos_of_pos (by linarith) _
  have hb1 : b ≤ 1 := fanScale_le_one hN
  have hb₀0 : 0 ≤ b₀ := (fanInner_pos (by linarith)).le
  have hs : ‖X - Y‖ ≤ ‖x - y‖ + (2 * K) * b₀ := by
    have hnorm := norm_sub_le (X - Y - (x - y)) (-(x - y))
    have hrewrite : X - Y - (x - y) = (X - x) - (Y - y) := by abel
    simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at hnorm
    rw [hrewrite] at hnorm
    linarith [norm_sub_le (X - x) (Y - y)]
  have hvel : ‖U - V‖ ≤ ‖u - v‖ + (2 * K) * b₀ := by
    have hnorm := norm_sub_le (U - V - (u - v)) (-(u - v))
    have hrewrite : U - V - (u - v) = (U - u) - (V - v) := by abel
    simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at hnorm
    rw [hrewrite] at hnorm
    linarith [norm_sub_le (U - u) (V - v)]
  by_cases hq : q = 1
  · change ‖x - y‖ * q ≤ b₀ at hphysical
    rw [hq, mul_one] at hphysical
    have hB : 0 < min 1 (max (Real.sqrt b) ‖U - V‖) :=
      lt_min zero_lt_one ((Real.sqrt_pos.mpr hb).trans_le (le_max_left _ _))
    apply (le_div_iff₀ hB).mpr
    grw [min_le_left (1 : ℝ)]
    simp only [mul_one]
    linarith
  · have heq : q = ‖x - y‖ + ‖u - v‖ + (Real.sqrt (N * ‖x - y‖))⁻¹ := by
      dsimp [q] at hq ⊢
      rw [min_eq_right (le_of_not_ge fun h => hq (min_eq_left h))]
    by_cases hsep : x = y
    · have hB : 0 < min 1 (max (Real.sqrt b) ‖U - V‖) :=
        lt_min zero_lt_one ((Real.sqrt_pos.mpr hb).trans_le (le_max_left _ _))
      apply (le_div_iff₀ hB).mpr
      grw [min_le_left (1 : ℝ)]
      simp [hsep] at hs
      linarith
    · have hpos : 0 < q := by
        rw [heq]
        have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hsep)
        positivity
      have hinv := inv_nonneg.mpr (Real.sqrt_nonneg (N * ‖x - y‖))
      have hdiff : ‖u - v‖ ≤ q := by
        rw [heq]
        linarith [norm_nonneg (x - y), hinv]
      have hdist : ‖x - y‖ ≤ q := by
        rw [heq]
        linarith [norm_nonneg (u - v), hinv]
      exact fan_hit_separation hb hb1 hpos (min_le_left _ _) (norm_nonneg _) hdist hphysical
        hb₀0 (norm_nonneg _) (hvel.trans (add_le_add_left hdiff _)) hs (by positivity) hb₀ herr


/-- Position and velocity replacement of a label with no strong neighbors. The
velocity control follows from the full exterior remainder and the field Lipschitz
bound, so it does not require differentiating the position approximation. -/
theorem fan_nonexceptional_velocity
    {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {B : VlasovBackground} {S : CharacteristicSample B N Ω}
    {ω : Ω} {s : ℝ} {P : GroupSystem N}
    (hP : IsPhysicalSystem B S ω s P)
    (i : Fin N) {b₀ t : ℝ} (ht : t ∈ Icc 0 s) (hb₀ : 0 ≤ b₀)
    (hx : ∀ u ∈ Icc 0 t, ‖P.x i u - S.Y i u ω‖ ≤ b₀)
    (hrem : ‖bulkRemainderIntegral B P i ∅ t‖ ≤ b₀) :
    ‖P.v i t - S.U i t ω‖ ≤ (1 + B.L0) * b₀ := by
  have htT : t ≤ B.T := ht.2.trans hP.2.1
  have hbound : ‖∫ u in (0 : ℝ)..t, (B.E u (P.x i u) - B.E u (S.Y i u ω))‖ ≤
      B.L0 * b₀ := by
    calc
      _ ≤ (B.L0 * b₀) * |t - 0| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro u hu
        have hu' := uIoc_subset_uIcc hu
        rw [uIcc_of_le ht.1] at hu'
        exact (B.hE_lip u ⟨hu'.1, hu'.2.trans htT⟩ _ _).trans
          (mul_le_mul_of_nonneg_left (hx u hu') B.hL0)
      _ ≤ _ := by
        rw [sub_zero, abs_of_nonneg ht.1]
        exact mul_le_of_le_one_right (mul_nonneg B.hL0 hb₀) (htT.trans B.hT_le_one)
  rw [physical_v_sub_background_eq hP i ∅ (by simp) ht.1 ht.2]
  simp only [Finset.sum_empty, intervalIntegral.integral_zero, add_zero]
  exact (norm_add_le _ _).trans (by linarith)

/-- A union of the endpoint components on a given prefix is admissible for the
deterministic net as soon as its per-label exterior remainder is below the net
scale. Both endpoints are covered by one representative and retain their common
interaction class. -/
theorem fan_joint_endpoint_replacement
    {N : ℕ} {B : VlasovBackground} {P : GroupSystem N} {G : SimpleGraph (Fin N)}
    {s b C : ℝ} {kmax : ℕ}
    (hPN : P.N = N)
    (hgroups : ∀ U, IsUnionOfOneOrTwoStrongComponents G U → FormsBulkTestGroupOn B P s kmax U)
    (hrem : ∀ i j l : Fin N, l ∈ bulkStrongComponent G i ∪ bulkStrongComponent G j →
      ∀ t ∈ Icc 0 s,
      ‖bulkRemainderIntegral B P l ((bulkStrongComponent G i ∪ bulkStrongComponent G j).erase l) t‖ ≤ b)
    (cover : ∀ k, k ≤ kmax → ∀ (TG : TestGroup k),
      IsNetGroup B.E B.L0 B.C0 B.Emax b (N : ℝ) s TG.cls TG →
      ∃ R : TestGroup k, IsNetGroup B.E B.L0 B.C0 B.Emax b (N : ℝ) s R.cls R ∧
        (∀ i j, R.cls i = R.cls j ↔ TG.cls i = TG.cls j) ∧
        (∀ i t, t ∈ Icc 0 s → ‖TG.x i t - R.x i t‖ ≤ C * b) ∧
        (∀ i t, t ∈ Icc 0 s → ‖TG.v i t - R.v i t‖ ≤ C * b))
    (i j : Fin N) :
    ∃ (k : ℕ) (_ : k ≤ kmax) (R : TestGroup k) (a d : Fin k),
      IsNetGroup B.E B.L0 B.C0 B.Emax b (N : ℝ) s R.cls R ∧
      R.cls a = R.cls d ∧ (a = d ↔ i = j) ∧
      ∀ t ∈ Icc 0 s, ‖P.x i t - R.x a t‖ ≤ C * b ∧ ‖P.x j t - R.x d t‖ ≤ C * b ∧
        ‖P.v i t - R.v a t‖ ≤ C * b ∧ ‖P.v j t - R.v d t‖ ≤ C * b := by
  let U := bulkStrongComponent G i ∪ bulkStrongComponent G j
  obtain ⟨k, e, TG, he, hk, hmem, ht0, ht1, hN, hL, hC, hE, hG, hcls, hx, hv, hg, hF⟩ :=
    hgroups U ⟨i, j, rfl⟩
  obtain ⟨a, hea⟩ := (hmem i).mp (Finset.mem_union_left _ (self_mem_bulkStrongComponent G i))
  obtain ⟨d, hed⟩ := (hmem j).mp (Finset.mem_union_right _ (self_mem_bulkStrongComponent G j))
  have hTG : IsNetGroup B.E B.L0 B.C0 B.Emax b (N : ℝ) s TG.cls TG := by
    refine ⟨hN.trans hPN, ht1, hL, hC, hE, hG, rfl, hF, ?_⟩
    intro l t ht
    have ht' : t ∈ Icc 0 s := by simpa only [GroupSystem.J, ht0, ht1] using ht
    rw [hg l t ht']
    exact hrem i j (e l) ((hmem (e l)).mpr ⟨l, rfl⟩) t ht'
  obtain ⟨R, hR, hclass, hpx, hpv⟩ := cover k hk TG hTG
  refine ⟨k, hk, R, a, d, hR, (hclass a d).mpr (by rw [hcls]), ?_, ?_⟩
  · rw [← hea, ← hed]
    exact he.eq_iff.symm
  · intro t ht
    exact ⟨by simpa only [hx a t ht, hea] using hpx a t ht,
      by simpa only [hx d t ht, hed] using hpx d t ht,
      by simpa only [hv a t ht, hea] using hpv a t ht,
      by simpa only [hv d t ht, hed] using hpv d t ht⟩


/-- Product form of the encounter inequality. Using a strict enlarged tolerance
allows its witness event to be represented by a countable union of time tests. -/
noncomputable def fanHitScore (b : ℝ) (z z' : PhasePoint) : ℝ :=
  ‖z.1 - z'.1‖ * min 1 (max (Real.sqrt b) ‖z.2 - z'.2‖)

private lemma continuous_fanHitScore (b : ℝ) :
    Continuous (fun z : PhasePoint × PhasePoint => fanHitScore b z.1 z.2) := by
  unfold fanHitScore
  fun_prop

/-- Rounding the witness time down to a shorter prefix costs at most the phase
Lipschitz constant times the omitted time interval. -/
theorem fan_hit_on_replaced_prefix
    {N : ℕ} {s σ M K : ℝ} {P : GroupSystem N} {i j : Fin N}
    (hN : 1 ≤ N) (hσ0 : 0 ≤ σ) (hσs : σ ≤ s) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hshort : M * (s - σ) ≤ fanInner N)
    (hinner : fanInner N ≤ fanScale N / 4)
    (hbudget : 2 * (K + 1) * fanInner N ≤ fanScale N / 4)
    (hPN : P.N = N)
    (hLip : ∀ (l : Fin N) (u v : ℝ), u ∈ Icc 0 s → v ∈ Icc 0 s →
      ‖P.x l u - P.x l v‖ ≤ M * |u - v| ∧ ‖P.v l u - P.v l v‖ ≤ M * |u - v|)
    (z z' : ℝ → PhasePoint)
    (hrepl : ∀ u ∈ Icc 0 σ,
      (‖(z u).1 - P.x i u‖ ≤ K * fanInner N ∧ ‖(z u).2 - P.v i u‖ ≤ K * fanInner N) ∧
      (‖(z' u).1 - P.x j u‖ ≤ K * fanInner N ∧ ‖(z' u).2 - P.v j u‖ ≤ K * fanInner N))
    {t : ℝ} (ht : t ∈ Icc 0 s) (hwitness : P.r i j t * P.qScale i j t ≤ fanInner N) :
    ∃ u ∈ Icc 0 σ, fanHitScore (fanScale N) (z u) (z' u) < 5 * fanScale N := by
  let u := min t σ
  have hu : u ∈ Icc 0 σ := ⟨le_min ht.1 hσ0, min_le_right _ _⟩
  have hu' : u ∈ Icc 0 s := ⟨hu.1, hu.2.trans hσs⟩
  have hgap : |u - t| ≤ s - σ := by
    dsimp [u]
    by_cases h : t ≤ σ
    · rw [min_eq_left h, sub_self, abs_zero]
      linarith
    · rw [min_eq_right (le_of_not_ge h), abs_of_nonpos (by linarith)]
      linarith [ht.2]
  have hcost : M * |u - t| ≤ fanInner N := (mul_le_mul_of_nonneg_left hgap hM).trans hshort
  have bound (x y v : R3) (hxy : ‖x - y‖ ≤ K * fanInner N)
      (hyv : ‖y - v‖ ≤ fanInner N) : ‖x - v‖ ≤ (K + 1) * fanInner N := by
    calc
      _ ≤ ‖x - y‖ + ‖y - v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by nlinarith only [hxy, hyv]
  obtain ⟨⟨hx, hv⟩, ⟨hx', hv'⟩⟩ := hrepl u hu
  have hw : ‖P.x i t - P.x j t‖ *
      min 1 (‖P.x i t - P.x j t‖ + ‖P.v i t - P.v j t‖ +
        (Real.sqrt ((N : ℝ) * ‖P.x i t - P.x j t‖))⁻¹) ≤ fanInner N := by
    simpa only [GroupSystem.r, GroupSystem.qScale, GroupSystem.vRel, hPN] using hwitness
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hle := fan_physical_hit_transfer hN' (by linarith : 0 ≤ K + 1) hinner hbudget
    (bound _ _ _ hx ((hLip i u t hu' ht).1.trans hcost))
    (bound _ _ _ hx' ((hLip j u t hu' ht).1.trans hcost))
    (bound _ _ _ hv ((hLip i u t hu' ht).2.trans hcost))
    (bound _ _ _ hv' ((hLip j u t hu' ht).2.trans hcost)) hw
  have hb : 0 < fanScale N := Real.rpow_pos_of_pos (by linarith) _
  have hscore : fanHitScore (fanScale N) (z u) (z' u) ≤ 4 * fanScale N :=
    (le_div_iff₀ (lt_min zero_lt_one
      ((Real.sqrt_pos.mpr hb).trans_le (le_max_left _ _)))).mp hle
  exact ⟨u, hu, by linarith⟩

/-- Strict hits on a closed time interval are measurable, even when the interval
is a singleton. Clamping the rationals to the interval retains a dense time test. -/
theorem measurableSet_exists_strict_prefix_hit
    {Ω : Type*} [MeasurableSpace Ω] {s c : ℝ} {score : Ω → ℝ → ℝ} (hs : 0 ≤ s)
    (hm : ∀ t, Measurable (fun ω => score ω t))
    (hc : ∀ ω, ContinuousOn (score ω) (Icc 0 s)) :
    MeasurableSet {ω | ∃ t ∈ Icc 0 s, score ω t < c} := by
  let clamp : ℝ → ℝ := fun t => max 0 (min t s)
  have hcl : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)
  have hmap : MapsTo clamp univ (Icc 0 s) := fun t _ =>
    ⟨le_max_left _ _, max_le hs (min_le_right _ _)⟩
  have hfix (t : ℝ) (ht : t ∈ Icc 0 s) : clamp t = t := by
    simp [clamp, min_eq_left ht.2, max_eq_right ht.1]
  have heq : {ω | ∃ t ∈ Icc 0 s, score ω t < c} =
      ⋃ r : ℚ, {ω | score ω (clamp r) < c} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨t, ht, h⟩
      have hcont : Continuous (score ω ∘ clamp) :=
        continuousOn_univ.mp ((hc ω).comp hcl.continuousOn hmap)
      have hopen : IsOpen {x | score ω (clamp x) < c} := isOpen_lt hcont continuous_const
      exact Rat.denseRange_cast.exists_mem_open hopen ⟨t, by simpa only [Set.mem_ofPred_eq, hfix t ht]⟩
    · rintro ⟨r, hr⟩
      exact ⟨clamp r, hmap (mem_univ _), hr⟩
  rw [heq]
  exact MeasurableSet.iUnion fun r => measurableSet_lt (hm (clamp r)) measurable_const


namespace FanWalk

/-- The labels on which the random hit test of a path depends. -/
noncomputable def sampleLabels {N : ℕ} (W : FanWalk N) : Finset (Fin N) :=
  W.internalIdx.image W.vert

private lemma mem_sampleLabels {N : ℕ} {W : FanWalk N} {i : Fin (W.nEdge + 1)}
    (hi : W.IsInternal i) : W.vert i ∈ W.sampleLabels := by
  classical
  exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩

/-- The replacement phase at a path vertex. Endpoints are prescribed functions.
Internal vertices use only the sample restricted to this path. -/
noncomputable def substitute {N : ℕ} (W : FanWalk N) (B : VlasovBackground)
    (left right : ℝ → PhasePoint) (x : W.sampleLabels → PhasePoint)
    (i : Fin (W.nEdge + 1)) (t : ℝ) : PhasePoint :=
  if hi : W.IsInternal i then B.Φ t (x ⟨W.vert i, mem_sampleLabels hi⟩)
  else if i.val = 0 then left t else right t

private lemma measurable_substitute {N : ℕ} (W : FanWalk N) (B : VlasovBackground)
    (left right : ℝ → PhasePoint) (i : Fin (W.nEdge + 1)) (t : ℝ) :
    Measurable (fun x => W.substitute B left right x i t) := by
  classical
  by_cases hi : W.IsInternal i
  · simpa [substitute, hi, Function.comp_def] using (B.hΦ_meas t).comp (measurable_pi_apply (⟨W.vert i, mem_sampleLabels hi⟩ : W.sampleLabels))
  · simp only [substitute, dite_eq_right hi]
    exact measurable_const

private lemma continuousOn_substitute {N : ℕ} (W : FanWalk N) (B : VlasovBackground)
    {s : ℝ} (hs : s ≤ B.T) {left right : ℝ → PhasePoint}
    (hl : ContinuousOn left (Icc 0 s)) (hr : ContinuousOn right (Icc 0 s))
    (x : W.sampleLabels → PhasePoint) (i : Fin (W.nEdge + 1)) :
    ContinuousOn (W.substitute B left right x i) (Icc 0 s) := by
  change ContinuousOn (fun t => W.substitute B left right x i t) (Icc 0 s)
  by_cases hi : W.IsInternal i
  · have h := (B.hΦ_cont_pos (x ⟨W.vert i, mem_sampleLabels hi⟩)).prodMk
      (B.hΦ_cont_vel (x ⟨W.vert i, mem_sampleLabels hi⟩))
    simpa [substitute, hi] using h.mono (Icc_subset_Icc le_rfl hs)
  · by_cases h0 : i.val = 0
    · simpa [substitute, hi, h0] using hl
    · simpa [substitute, hi, h0] using hr

/-- The cylinder used to test one path for a deterministic endpoint pair. -/
def hitTest {N : ℕ} (W : FanWalk N) (B : VlasovBackground)
    (s b : ℝ) (left right : ℝ → PhasePoint) : Set (W.sampleLabels → PhasePoint) :=
  {x | ∀ j : Fin W.nEdge, ∃ t ∈ Icc 0 s,
    fanHitScore b (W.substitute B left right x j.castSucc t)
      (W.substitute B left right x j.succ t) < 5 * b}

set_option maxHeartbeats 1000000 in
theorem measurableSet_hitTest {N : ℕ} (W : FanWalk N) (B : VlasovBackground)
    {s b : ℝ} (hs₀ : 0 ≤ s) (hs : s ≤ B.T)
    {left right : ℝ → PhasePoint} (hl : ContinuousOn left (Icc 0 s)) (hr : ContinuousOn right (Icc 0 s)) :
    MeasurableSet (W.hitTest B s b left right) := by
  rw [show W.hitTest B s b left right = ⋂ j : Fin W.nEdge,
    {x | ∃ t ∈ Icc 0 s, fanHitScore b (W.substitute B left right x j.castSucc t)
      (W.substitute B left right x j.succ t) < 5 * b} by ext; simp [hitTest]]
  apply MeasurableSet.iInter
  intro j
  refine measurableSet_exists_strict_prefix_hit (score := fun (x : W.sampleLabels → PhasePoint) t =>
    fanHitScore b (W.substitute B left right x j.castSucc t) (W.substitute B left right x j.succ t)) hs₀ ?_ ?_
  · intro t
    let phases := fun x : W.sampleLabels → PhasePoint =>
      (W.substitute B left right x j.castSucc t, W.substitute B left right x j.succ t)
    have hm : Measurable phases :=
      (measurable_substitute W B left right j.castSucc t).prodMk
        (measurable_substitute W B left right j.succ t)
    change Measurable ((fun z : PhasePoint × PhasePoint => fanHitScore b z.1 z.2) ∘ phases)
    exact (continuous_fanHitScore b).measurable.comp hm
  · intro x
    let phases := fun t : ℝ =>
      (W.substitute B left right x j.castSucc t, W.substitute B left right x j.succ t)
    have hp : ContinuousOn phases (Icc 0 s) :=
      (continuousOn_substitute W B hs hl hr x j.castSucc).prodMk
        (continuousOn_substitute W B hs hl hr x j.succ)
    change ContinuousOn ((fun z : PhasePoint × PhasePoint => fanHitScore b z.1 z.2) ∘ phases) (Icc 0 s)
    exact (continuous_fanHitScore b).comp_continuousOn hp

/-- Each genuine present path lies in its hit cylinder once the two deterministic
endpoints and the internal characteristic phases meet the replacement error bounds.
The witness is allowed to lie after the rounded time. -/
theorem mem_hitTest_of_physical_path
    {N : ℕ} (W : FanWalk N) {Ω : Type*} [MeasurableSpace Ω]
    {B : VlasovBackground} (S : CharacteristicSample B N Ω) (ω : Ω)
    {s σ M K : ℝ} {P : GroupSystem N}
    (hN : 1 ≤ N) (hσ0 : 0 ≤ σ) (hσs : σ ≤ s) (hM : 0 ≤ M) (hK : 1 ≤ K)
    (hshort : M * (s - σ) ≤ fanInner N)
    (hinner : fanInner N ≤ fanScale N / 4)
    (hbudget : 2 * (K + 1) * fanInner N ≤ fanScale N / 4)
    (hPN : P.N = N)
    (hLip : ∀ (l : Fin N) (u v : ℝ), u ∈ Icc 0 s → v ∈ Icc 0 s →
      ‖P.x l u - P.x l v‖ ≤ M * |u - v| ∧ ‖P.v l u - P.v l v‖ ≤ M * |u - v|)
    (left right : ℝ → PhasePoint)
    (hleft : ∀ t ∈ Icc 0 σ,
      ‖(left t).1 - P.x (W.vert 0) t‖ ≤ K * fanInner N ∧
      ‖(left t).2 - P.v (W.vert 0) t‖ ≤ K * fanInner N)
    (hright : ∀ t ∈ Icc 0 σ,
      ‖(right t).1 - P.x (W.vert (Fin.last W.nEdge)) t‖ ≤ K * fanInner N ∧
      ‖(right t).2 - P.v (W.vert (Fin.last W.nEdge)) t‖ ≤ K * fanInner N)
    (hchar : ∀ l ∈ W.sampleLabels, ∀ t ∈ Icc 0 σ,
      ‖S.Y l t ω - P.x l t‖ ≤ K * fanInner N ∧ ‖S.U l t ω - P.v l t‖ ≤ K * fanInner N)
    (hwitness : ∀ j : Fin W.nEdge, ∃ t ∈ Icc 0 s,
      P.r (W.vert j.castSucc) (W.vert j.succ) t * P.qScale (W.vert j.castSucc) (W.vert j.succ) t ≤
        fanInner N) :
    (fun l : W.sampleLabels => S.Z l.1 ω) ∈ W.hitTest B σ (fanScale N) left right := by
  let x := fun l : W.sampleLabels => S.Z l.1 ω
  have hreplace (i : Fin (W.nEdge + 1)) (t : ℝ) (ht : t ∈ Icc 0 σ) :
      ‖(W.substitute B left right x i t).1 - P.x (W.vert i) t‖ ≤ K * fanInner N ∧
      ‖(W.substitute B left right x i t).2 - P.v (W.vert i) t‖ ≤ K * fanInner N := by
    by_cases hi : W.IsInternal i
    · simpa [substitute, hi, x, CharacteristicSample.Y, CharacteristicSample.U] using
        hchar (W.vert i) (mem_sampleLabels hi) t ht
    · by_cases h0 : i.val = 0
      · have hi0 : i = 0 := Fin.ext h0
        subst i
        simpa [substitute, hi] using hleft t ht
      · have hilast : i = Fin.last W.nEdge := Fin.ext (by
          have hlim := i.isLt
          change i.val = W.nEdge
          unfold IsInternal at hi
          omega)
        subst i
        have hn : W.nEdge ≠ 0 := by have := W.hn.1; omega
        simpa [substitute, hi, hn] using hright t ht
  intro j
  obtain ⟨t, ht, hw⟩ := hwitness j
  exact fan_hit_on_replaced_prefix hN hσ0 hσs hM (by linarith) hshort hinner hbudget
    hPN hLip (W.substitute B left right x j.castSucc) (W.substitute B left right x j.succ)
    (fun u hu => ⟨hreplace j.castSucc u hu, hreplace j.succ u hu⟩) ht hw

end FanWalk


namespace FanWalk

/-- A candidate is indexed by its ordered internal labels, without multiplying
the count by the possible physical endpoint labels. The unused tail is padded
with the first internal label. -/
def code {N : ℕ} (W : FanWalk N) : Fin 301 × (Fin 299 → Fin N) :=
  (⟨W.nEdge, by have := W.hn.2; omega⟩, fun k =>
    if h : k.val + 1 < W.nEdge then W.vert ⟨k.val + 1, by omega⟩
    else W.vert ⟨1, by have := W.hn.1; omega⟩)

theorem nEdge_eq_of_code_eq {N : ℕ} {W W' : FanWalk N} (h : W.code = W'.code) :
    W.nEdge = W'.nEdge := congrArg (fun c => c.1.val) h

private theorem internal_vert_eq_of_code_eq {N : ℕ} {W W' : FanWalk N}
    (h : W.code = W'.code) {i : Fin (W.nEdge + 1)} {j : Fin (W'.nEdge + 1)}
    (hij : i.val = j.val) (hi : W.IsInternal i) :
    W.vert i = W'.vert j := by
  have hn := nEdge_eq_of_code_eq h
  have h299 := W.hn.2
  let k : Fin 299 := ⟨i.val - 1, by have := hi.2; omega⟩
  have hk : k.val + 1 = i.val := by dsimp [k]; have := hi.1; omega
  have he := congrArg (fun c => c.2 k) h
  have hW : k.val + 1 < W.nEdge := by rw [hk]; exact hi.2
  have hW' : k.val + 1 < W'.nEdge := by rwa [← hn]
  have hi' : (⟨k.val + 1, by omega⟩ : Fin (W.nEdge + 1)) = i := Fin.ext hk
  have hj' : (⟨k.val + 1, by omega⟩ : Fin (W'.nEdge + 1)) = j := Fin.ext (hk.trans hij)
  calc
    W.vert i = W.vert ⟨k.val + 1, by omega⟩ := congrArg W.vert hi'.symm
    _ = W'.vert ⟨k.val + 1, by omega⟩ := by simpa only [code, dite_eq_left hW, dite_eq_left hW'] using he
    _ = W'.vert j := congrArg W'.vert hj'

theorem sampleLabels_eq_of_code_eq {N : ℕ} {W W' : FanWalk N} (h : W.code = W'.code) :
    W.sampleLabels = W'.sampleLabels := by
  classical
  have f {A B : FanWalk N} (hc : A.code = B.code) : A.sampleLabels ⊆ B.sampleLabels := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi' : A.IsInternal i := (Finset.mem_filter.mp hi).2
    have hn := nEdge_eq_of_code_eq hc
    let j : Fin (B.nEdge + 1) := ⟨i.val, by rw [← hn]; exact i.isLt⟩
    have hj : B.IsInternal j := ⟨hi'.1, by change i.val < B.nEdge; rw [← hn]; exact hi'.2⟩
    rw [internal_vert_eq_of_code_eq hc (i := i) (j := j) rfl hi']
    exact mem_sampleLabels hj
  exact Finset.Subset.antisymm (f h) (f h.symm)

private theorem substitute_of_code_eq {N : ℕ} {W W' : FanWalk N} (hc : W.code = W'.code)
    {i : Fin (W.nEdge + 1)} {j : Fin (W'.nEdge + 1)} (hij : i.val = j.val)
    (B : VlasovBackground) (left right : ℝ → PhasePoint) (x : Fin N → PhasePoint) (t : ℝ) :
    W.substitute B left right (fun l => x l.1) i t =
      W'.substitute B left right (fun l => x l.1) j t := by
  have hi : W.IsInternal i ↔ W'.IsInternal j := by
    simp only [IsInternal, hij, nEdge_eq_of_code_eq hc]
  by_cases h : W.IsInternal i
  · simp [substitute, h, hi.mp h, internal_vert_eq_of_code_eq hc hij h]
  · have h' : ¬ W'.IsInternal j := by rwa [← hi]
    simp [substitute, h, h', hij]

theorem hitTest_of_code_eq {N : ℕ} {W W' : FanWalk N} (hc : W.code = W'.code)
    (B : VlasovBackground) (s b : ℝ) (left right : ℝ → PhasePoint) (x : Fin N → PhasePoint)
    (h : (fun l : W.sampleLabels => x l.1) ∈ W.hitTest B s b left right) :
    (fun l : W'.sampleLabels => x l.1) ∈ W'.hitTest B s b left right := by
  intro j
  have hn := nEdge_eq_of_code_eq hc
  let i : Fin W.nEdge := ⟨j.val, by rw [hn]; exact j.isLt⟩
  obtain ⟨t, ht, hhit⟩ := h i
  exact ⟨t, ht, by rwa [substitute_of_code_eq hc (i := i.castSucc) (j := j.castSucc) rfl,
    substitute_of_code_eq hc (i := i.succ) (j := j.succ) rfl] at hhit⟩

end FanWalk

/-- One representative per realizable ordered list of internal labels. -/
abbrev FanCandidate (N : ℕ) :=
  {c : Fin 301 × (Fin 299 → Fin N) // ∃ W : FanWalk N, W.code = c}

namespace FanCandidate

noncomputable def walk {N : ℕ} (a : FanCandidate N) : FanWalk N := Classical.choose a.2

theorem walk_code {N : ℕ} (a : FanCandidate N) : a.walk.code = a.1 :=
  Classical.choose_spec a.2

def ofWalk {N : ℕ} (W : FanWalk N) : FanCandidate N := ⟨W.code, ⟨W, rfl⟩⟩

theorem sampleLabels_ofWalk {N : ℕ} (W : FanWalk N) :
    (ofWalk W).walk.sampleLabels = W.sampleLabels :=
  FanWalk.sampleLabels_eq_of_code_eq (walk_code (ofWalk W))

end FanCandidate


universe u v

set_option maxHeartbeats 2000000 in
/-- With the deterministic endpoint list and its one-path probability sums, the
bounded fan conclusion holds on a Borel event. The ordinary paths enter the
disjoint-tuple event using their actual physical edge witnesses and the common
endpoint replacement. -/
theorem fan_physical_path_family_bound
    {N : ℕ} {Ω : Type u} {E : Type v} [MeasurableSpace Ω] [Fintype E]
    (B : VlasovBackground) (S : CharacteristicSample B N Ω)
    (hN : 3 ≤ N) (C4 : ℕ) (hcard : (Fintype.card E : ℝ) ≤ (N : ℝ) ^ (C4 : ℝ))
    (A₀ : ℝ) (hA₀ : 0 < A₀) (kmax : ℕ)
    (hsize : N ≥ (Classical.choose (fan_physical_present_hit.{u} B A₀ hA₀ kmax)))
    (σ : E → ℝ) (hs₀ : ∀ e, 0 ≤ σ e) (hsT : ∀ e, σ e ≤ B.T)
    (left right : E → ℝ → PhasePoint)
    (hl : ∀ e, ContinuousOn (left e) (Icc 0 (σ e)))
    (hr : ∀ e, ContinuousOn (right e) (Icc 0 (σ e)))
    (valid : E → FanCandidate N → Prop)
    (hpath : ∀ e, (∑ a : FanCandidate N, S.P.real
      ((fun ω (l : a.walk.sampleLabels) => S.Z l.1 ω) ⁻¹'
        (if valid e a then a.walk.hitTest B (σ e) (fanScale N) (left e) (right e) else ∅))) ≤
      (N : ℝ) ^ (-(1 / 80 : ℝ))) :
    ∃ bad : Set Ω, MeasurableSet bad ∧ S.P.real bad ≤ (N : ℝ) ^ (-(2 : ℝ)) ∧
      ∀ ω ∉ bad, ∀ {s : ℝ} {P : GroupSystem N} {G : SimpleGraph (Fin N)},
      IsPhysicalSystem B S ω s P →
      (∀ U, IsUnionOfOneOrTwoStrongComponents G U → FormsBulkTestGroupOn B P s kmax U) →
      ∀ {m : ℕ} (walk : Fin m → FanWalk N) (i j : Fin N) (e : E)
        {M K : ℝ}, 0 ≤ M → 1 ≤ K → σ e ≤ s →
        M * (s - σ e) ≤ fanInner N →
        fanInner N ≤ fanScale N / 4 →
        2 * (K + 1) * fanInner N ≤ fanScale N / 4 →
        (∀ k, (walk k).vert 0 = i ∧ (walk k).vert (Fin.last (walk k).nEdge) = j) →
        (∀ k, valid e (FanCandidate.ofWalk (walk k))) →
        (∀ k l : Fin m, k ≠ l → ∀ a, (walk k).IsInternal a →
          ∀ b, (walk l).IsInternal b → (walk k).vert a ≠ (walk l).vert b) →
        (∀ k (a : Fin (walk k).nEdge), (N : ℝ) ^ (-alpha0) ≤ bulkWeight P B.T A₀ ((walk k).vert a.castSucc) ((walk k).vert a.succ)) →
        FanExtendedTree (bulkWeight P B.T A₀) (fun a b => bulkWeight_symm P B.T A₀ a b) ((N : ℝ) ^ (2 : ℝ)) →
        (∀ (l : Fin N) (u v : ℝ), u ∈ Icc 0 s → v ∈ Icc 0 s →
          ‖P.x l u - P.x l v‖ ≤ M * |u - v| ∧ ‖P.v l u - P.v l v‖ ≤ M * |u - v|) →
        (∀ t ∈ Icc 0 (σ e), ‖(left e t).1 - P.x i t‖ ≤ K * fanInner N ∧
          ‖(left e t).2 - P.v i t‖ ≤ K * fanInner N) →
        (∀ t ∈ Icc 0 (σ e), ‖(right e t).1 - P.x j t‖ ≤ K * fanInner N ∧
          ‖(right e t).2 - P.v j t‖ ≤ K * fanInner N) →
        (∀ l : Fin N, (∀ u ≠ l, bulkWeight P B.T A₀ l u ≤ (N : ℝ) ^ beta0) →
          ∀ t ∈ Icc 0 (σ e), ‖S.Y l t ω - P.x l t‖ ≤ K * fanInner N ∧
            ‖S.U l t ω - P.v l t‖ ≤ K * fanInner N) →
        m ≤ fanM0_80 C4 := by
  classical
  have := S.hP
  let labels (a : FanCandidate N) := a.walk.sampleLabels
  let test (e : E) (a : FanCandidate N) : Set (labels a → PhasePoint) :=
    if valid e a then a.walk.hitTest B (σ e) (fanScale N) (left e) (right e) else ∅
  have htest (e : E) (a : FanCandidate N) : MeasurableSet (test e a) := by
    dsimp only [test]
    split
    · exact a.walk.measurableSet_hitTest B (hs₀ e) (hsT e) (hl e) (hr e)
    · exact MeasurableSet.empty
  let count (e : E) (ω : Ω) : ℝ := ∑ t : Fin (fanCount80 C4) → FanCandidate N,
    (if Pairwise (fun a b => Disjoint (labels (t a)) (labels (t b))) then
      ⋂ l, (fun ω (a : labels (t l)) => S.Z a.1 ω) ⁻¹' test e (t l) else ∅).indicator
        (fun _ => (1 : ℝ)) ω
  have hcount (e : E) := fan_disjoint_tuple_expectation S.hZ_iIndep S.hZ_meas labels
    (test e) (htest e) (fanCount80 C4)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hE (e : E) : (∫ ω, count e ω ∂S.P) ≤
      ((N : ℝ) ^ (-(1 / 80 : ℝ))) ^ fanCount80 C4 :=
    (hcount e).2.2.1.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => measureReal_nonneg)
      (hpath e) _)
  obtain ⟨hbadProb, hbound⟩ := proposition_2_2_fan C4 (by omega : 2 ≤ N) hcard count
    (fun e => (hcount e).1) (fun e => (hcount e).2.1) hE
  let bad := {ω | ∃ e, 1 ≤ count e ω}
  have hbad : MeasurableSet bad := by
    have heq : bad = ⋃ e : E, ⋃ t : Fin (fanCount80 C4) → FanCandidate N,
        (if Pairwise (fun a b => Disjoint (labels (t a)) (labels (t b))) then
          ⋂ l, (fun ω (a : labels (t l)) => S.Z a.1 ω) ⁻¹' test e (t l) else ∅) := by
      ext ω
      simp only [bad, Set.mem_ofPred_eq, Set.mem_iUnion]
      apply exists_congr
      intro e
      rw [(hcount e).2.2.2 ω]
      apply exists_congr
      intro t
      split <;> simp_all only [Set.mem_iInter, Set.mem_preimage, Set.notMem_empty,
        true_and, false_and]
    rw [heq]
    refine MeasurableSet.iUnion fun e => MeasurableSet.iUnion fun t => ?_
    split
    · exact MeasurableSet.iInter fun l => (htest e (t l)).preimage
        (Measurable.of_eval fun a => S.hZ_meas a.1)
    · exact MeasurableSet.empty
  refine ⟨bad, hbad, hbadProb, ?_⟩
  intro ω hgood s P G hP hgroups m walk i j e M K hM hK hσs hshort hinn hbud
    hends hvalid hdisj hpres htree hLip hleft hright hchar
  apply hbound ω hgood (bulkWeight P B.T A₀) (fun a b => bulkWeight_symm P B.T A₀ a b) htree walk
    (fun a b => (hends a).1.trans (hends b).1.symm)
    (fun a b => (hends a).2.trans (hends b).2.symm) hdisj hpres
  intro ord hord hbig
  let emb : Fin (fanCount80 C4) ↪ ord :=
    (Fin.castLEEmb hbig).trans ord.equivFin.symm.toEmbedding
  let t := fun a => FanCandidate.ofWalk (walk (emb a).1)
  have htd : Pairwise fun a b => Disjoint (labels (t a)) (labels (t b)) := by
    intro a b hab
    change Disjoint (t a).walk.sampleLabels (t b).walk.sampleLabels
    rw [FanCandidate.sampleLabels_ofWalk, FanCandidate.sampleLabels_ofWalk, Finset.disjoint_left]
    intro l hl₁ hl₂
    obtain ⟨v, hv, hvl⟩ := Finset.mem_image.mp hl₁
    obtain ⟨w, hw, hwl⟩ := Finset.mem_image.mp hl₂
    exact hdisj (emb a).1 (emb b).1 (fun h => hab (emb.injective (Subtype.ext h)))
      v (Finset.mem_filter.mp hv).2 w (Finset.mem_filter.mp hw).2 (hvl.trans hwl.symm)
  refine ⟨e, ((hcount e).2.2.2 ω).mpr ⟨t, htd, ?_⟩⟩
  intro a
  let W := walk (emb a).1
  have hhit : (fun l : W.sampleLabels => S.Z l.1 ω) ∈ W.hitTest B (σ e) (fanScale N) (left e) (right e) := by
    apply W.mem_hitTest_of_physical_path S ω (by omega) (hs₀ e) hσs hM hK hshort hinn hbud
      (isPhysical_facts hP).2.2.2.2.1 hLip
    · intro u hu
      rw [show W.vert 0 = i from (hends (emb a).1).1]
      exact hleft u hu
    · intro u hu
      rw [show W.vert (Fin.last W.nEdge) = j from (hends (emb a).1).2]
      exact hright u hu
    · intro l hl u hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hl
      exact hchar _ (hord (emb a).1 (emb a).2 v (Finset.mem_filter.mp hv).2) u hu
    · intro l
      exact (Classical.choose_spec (fan_physical_present_hit.{u} B A₀ hA₀ kmax)).2 hsize hP hgroups
        _ _ (W.hcons l) (hpres (emb a).1 l)
  have hcode : W.code = (t a).walk.code := (FanCandidate.walk_code (t a)).symm
  have hval : valid e (t a) := hvalid (emb a).1
  simpa only [test, ite_eq_left hval, Set.mem_preimage] using
    FanWalk.hitTest_of_code_eq hcode B (σ e) (fanScale N) (left e) (right e) (fun l => S.Z l ω) hhit


/-- The number of candidate words at one length is at most the number of
ordered lists of internal labels of that length. -/
theorem fan_candidate_card_at_length {N d : ℕ} (hd : d ≤ 300) :
    (Finset.univ.filter (fun a : FanCandidate N => a.walk.nEdge = d)).card ≤ N ^ (d - 1) := by
  classical
  let L := Finset.univ.filter (fun a : FanCandidate N => a.walk.nEdge = d)
  let take (a : L) : Fin (d - 1) → Fin N := fun k => a.1.1.2 ⟨k.1, by have := k.2; omega⟩
  have hinj : Function.Injective take := by
    intro a z h
    have ha := (Finset.mem_filter.mp a.2).2
    have hz := (Finset.mem_filter.mp z.2).2
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      have ha' := congrArg (fun c => c.1.val) (FanCandidate.walk_code a.1)
      have hz' := congrArg (fun c => c.1.val) (FanCandidate.walk_code z.1)
      exact ha'.symm.trans (ha.trans (hz.symm.trans hz'))
    · funext k
      by_cases hk : k.val < d - 1
      · exact congrFun h ⟨k.1, hk⟩
      · have hpad (x : L) : x.1.1.2 k = x.1.1.2 ⟨0, by decide⟩ := by
          have hx := (Finset.mem_filter.mp x.2).2
          rw [← FanCandidate.walk_code x.1]
          have h2 := x.1.walk.hn.1
          have hnot : ¬ k.val + 1 < x.1.walk.nEdge := by omega
          simp only [FanWalk.code, dite_eq_right hnot]
          rw [dite_eq_left (show (0 : ℕ) + 1 < x.1.walk.nEdge by omega)]
        rw [hpad a, hpad z]
        exact congrFun h ⟨0, by have := a.1.walk.hn.1; omega⟩
  have hb := Fintype.card_le_of_injective take hinj
  rwa [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hb

/-- The per-candidate probability estimate implies the endpoint-pair expectation
used in the Borel bootstrap. -/
theorem fan_candidate_expectation_bound (C : ℝ) (hC : 0 ≤ C) :
    ∃ N₀ : ℝ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ (N : ℝ) →
      ∀ p : FanCandidate N → ℝ,
        (∀ a, p a ≤ C * fanScale N ^ (2 * (a.walk.nEdge - 1)) *
          ((N : ℝ) ^ (-(1 / 50 : ℝ)) + fanScale N * (N : ℝ) ^ (6 / 50 : ℝ))) →
        ∑ a, p a ≤ (N : ℝ) ^ (-(1 / 80 : ℝ)) := by
  classical
  obtain ⟨N₀, hN₀, h⟩ := fan_fixed_pair_expected_le C hC
  refine ⟨N₀, hN₀, fun N hN p hp => ?_⟩
  have hNpos : (0 : ℝ) < N := by linarith
  have hB : 0 ≤ (N : ℝ) ^ (-(1 / 50 : ℝ)) + fanScale N * (N : ℝ) ^ (6 / 50 : ℝ) := by
    unfold fanScale
    positivity
  let cnt := fun d => ∑ a ∈ Finset.univ.filter (fun a : FanCandidate N => a.walk.nEdge = d), p a
  have hsum : (∑ a, p a) = ∑ d ∈ Finset.Icc 2 300, cnt d := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (g := fun a : FanCandidate N => a.walk.nEdge)
      (fun a _ => Finset.mem_Icc.mpr a.walk.hn) p
  rw [hsum]
  apply h N hN cnt
  intro d hd
  let M := C * fanScale N ^ (2 * (d - 1)) *
    ((N : ℝ) ^ (-(1 / 50 : ℝ)) + fanScale N * (N : ℝ) ^ (6 / 50 : ℝ))
  have hM : 0 ≤ M := by unfold M fanScale; positivity
  calc
    cnt d ≤ ((Finset.univ.filter (fun a : FanCandidate N => a.walk.nEdge = d)).card : ℝ) * M := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun a ha => by simpa only [(Finset.mem_filter.mp ha).2] using hp a
    _ ≤ (N : ℝ) ^ (d - 1) * M :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast fan_candidate_card_at_length (Finset.mem_Icc.mp hd).2) hM
    _ = _ := by dsimp [M]; rw [mul_pow, ← pow_mul]; ring

/-- A long phase hit contributes at least `b⁻²` to its encounter test.
The interval lies in the original test time domain. -/
theorem fan_WTest_ge_of_hit_interval {J : Set ℝ} {C b Q a z : ℝ}
    {X V Y U : ℝ → R3} (hb : 0 < b) (hQ : 0 < Q)
    (hJ : Icc a z ⊆ J) (hlen : b / Q / Q ≤ z - a)
    (hx : ∀ t ∈ Icc a z, ‖X t - Y t‖ ≤ C * (b / Q))
    (hv : ∀ t ∈ Icc a z, ‖V t - U t‖ ≤ C * Q) :
    ENNReal.ofReal ((b ^ 2)⁻¹) ≤ WTest J C (b / Q) Q X V Y U := by
  have hz : 0 ≤ z - a := (by positivity : 0 ≤ b / Q / Q).trans hlen
  have hp : 0 ≤ ((b / Q) ^ 3 * Q)⁻¹ := by positivity
  unfold WTest
  calc
    _ = ENNReal.ofReal (b / Q / Q) * ENNReal.ofReal (((b / Q) ^ 3 * Q)⁻¹) := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ b / Q / Q), ← div_eq_mul_inv, fan_long_interval hb hQ]
    _ ≤ ENNReal.ofReal (z - a) * ENNReal.ofReal (((b / Q) ^ 3 * Q)⁻¹) :=
      mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hlen) zero_le
    _ = ∫⁻ _ in Icc a z, ENNReal.ofReal (((b / Q) ^ 3 * Q)⁻¹) := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, mul_comm]
    _ = ∫⁻ t in Icc a z, WIntegrand C (b / Q) Q X V Y U t := by
      apply setLIntegral_congr_fun measurableSet_Icc
      intro t ht
      simp [WIntegrand, hx t ht, hv t ht]
    _ ≤ _ := lintegral_mono_set hJ


/-- The bulk exterior remainder fits inside the inner scale of the fan net,
uniformly over time. -/
theorem eventually_fan_remainder_le_inner (C : ℝ) (hC : 0 ≤ C) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ t ∈ Icc (0 : ℝ) 1,
      C * probeLog N * Real.sqrt (probeH N) * bulkRho N gamma0 t ≤ fanInner N := by
  have hγ : 0 < gamma0 / 2 := half_pos gamma0_pos
  obtain ⟨L₀, hlog⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_atTop hγ).bound (c := (C + 1)⁻¹) (by positivity))
  let H₀ := Real.exp ((2 / gamma0) ^ (5 : ℕ))
  refine ⟨max 3 ⌈max L₀ H₀⌉₊, le_max_left _ _, ?_⟩
  intro N hN t ht
  have hN3 : 3 ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL : 1 ≤ probeLog N := (one_lt_log_of_three_le (by exact_mod_cast hN3)).le
  have hbdd : max L₀ H₀ ≤ (N : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast le_trans (le_max_right 3 _) hN)
  have hlarge : (2 / gamma0) ^ (5 : ℕ) ≤ probeLog N :=
    (Real.le_log_iff_exp_le hNpos).mpr ((le_max_right _ _).trans hbdd)
  have hgpos := gamma0_pos
  have hdec : (probeLog N) ^ (-(1 / 5 : ℝ)) ≤ gamma0 / 2 := by
    have h := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (2 / gamma0) ^ (5 : ℕ))
      hlarge (by norm_num : -(1 / 5 : ℝ) ≤ 0)
    have heq : ((2 / gamma0) ^ (5 : ℕ)) ^ (-(1 / 5 : ℝ)) = gamma0 / 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 2 / gamma0), Nat.cast_ofNat,
        show (5 : ℝ) * (-(1 / 5 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
      field_simp [gamma0_pos.ne']
    rwa [heq] at h
  have hh0 : 0 < probeH N := probeH_pos (by omega)
  have hpow : (probeH N)⁻¹ ≤ (gamma0 / 2) * probeLog N := by
    rw [probeH, ← Real.rpow_neg (by linarith : 0 ≤ probeLog N),
      show - (-(4 / 5 : ℝ)) = -(1 / 5 : ℝ) + 1 by ring,
      Real.rpow_add (by linarith : 0 < probeLog N), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right hdec (by linarith)
  have hexp : Real.exp (t / probeH N) ≤ (N : ℝ) ^ (gamma0 / 2) := by
    rw [Real.rpow_def_of_pos hNpos, Real.exp_le_exp]
    change t / probeH N ≤ probeLog N * (gamma0 / 2)
    calc
      _ ≤ 1 / probeH N := div_le_div_of_nonneg_right ht.2 hh0.le
      _ ≤ _ := by simpa only [one_div, mul_comm] using hpow
  have hcoef : C * probeLog N ≤ (N : ℝ) ^ (gamma0 / 2) := by
    have h := hlog (N : ℝ) ((le_max_left _ _).trans hbdd)
    change |probeLog N| ≤ (C + 1)⁻¹ * |(N : ℝ) ^ (gamma0 / 2)| at h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (Real.rpow_nonneg hNpos.le _),
      ← div_eq_inv_mul] at h
    have h' := (le_div_iff₀ (by positivity : 0 < C + 1)).mp h
    nlinarith only [h', hL]
  have hsqrt : Real.sqrt (probeH N) ≤ 1 :=
    Real.sqrt_le_one.mpr (Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num))
  have hstep : C * probeLog N * Real.sqrt (probeH N) ≤ (N : ℝ) ^ (gamma0 / 2) := by
    exact (mul_le_of_le_one_right (by positivity : 0 ≤ C * probeLog N) hsqrt).trans hcoef
  have hsplit : (N : ℝ) ^ gamma0 = (N : ℝ) ^ (gamma0 / 2) * (N : ℝ) ^ (gamma0 / 2) := by
    rw [← Real.rpow_add hNpos]
    congr 1
    ring
  rw [bulkRho, fan_inner_factor hNpos, hsplit]
  calc
    _ = ((N : ℝ) ^ (-(1 / 2 : ℝ) + gamma0)) *
        (C * probeLog N * Real.sqrt (probeH N) * Real.exp (t / probeH N)) := by ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hstep hexp (Real.exp_pos _).le (Real.rpow_nonneg hNpos.le _)) (by positivity)


/-- If a fixed-scale hit fails the large encounter test, the corresponding time
cell must be short, and its left endpoint already lies in a phase ball of volume
proportional to `b³`. -/
theorem fan_small_test_left_endpoint
    {J : Set ℝ} {b Q C l r t : ℝ} {X V Y U : ℝ → R3}
    (hb : 0 < b) (hQ : 0 < Q) (hC : 0 ≤ C)
    (ht : t ∈ Icc l r) (hJ : Icc l r ⊆ J)
    (hx : ‖X t - Y t‖ ≤ C * (b / Q))
    (hv : ∀ u ∈ Icc l r, ‖V u - U u‖ ≤ C * Q)
    (hstep : ∀ u ∈ Icc l r,
      ‖(X u - Y u) - (X t - Y t)‖ ≤ C * Q * |u - t|)
    (htest : WTest J (2 * C) (b / Q) Q X V Y U < ENNReal.ofReal ((b ^ 2)⁻¹)) :
    r - l < b / Q / Q ∧ ‖X l - Y l‖ ≤ (2 * C) * (b / Q) ∧
      ‖V l - U l‖ ≤ (2 * C) * Q := by
  let a := b / Q / Q
  have ha : 0 < a := by dsimp [a]; positivity
  have haQ : Q * a = b / Q := by dsimp [a]; field_simp
  have hCscale : 0 ≤ C * Q := mul_nonneg hC hQ.le
  have hpos (u : ℝ) (hu : u ∈ Icc l r) (hut : |u - t| ≤ a) :
      ‖X u - Y u‖ ≤ (2 * C) * (b / Q) := by
    have hnorm := norm_sub_le ((X u - Y u) - (X t - Y t)) (-(X t - Y t))
    simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at hnorm
    have hscaled := mul_le_mul_of_nonneg_left hut hCscale
    have heq : C * Q * a = C * (b / Q) := by rw [mul_assoc, haQ]
    linarith [hstep u hu, heq]
  have hvel (u : ℝ) (hu : u ∈ Icc l r) : ‖V u - U u‖ ≤ (2 * C) * Q := by
    linarith [hv u hu]
  have hshort : r - l < a := by
    by_contra! hlong
    let z := max l (t - a)
    have hz_le : z ≤ t := max_le ht.1 (sub_le_self _ ha.le)
    have hz_add_le : z + a ≤ r := by
      dsimp [z]
      rw [← max_add_add_right]
      exact max_le (by linarith) (by linarith [ht.2])
    have hsub : Icc z (z + a) ⊆ Icc l r := Icc_subset_Icc (le_max_left _ _) hz_add_le
    have hdist (u) (hu : u ∈ Icc z (z + a)) : |u - t| ≤ a := by
      rw [abs_le]
      have htz : t - a ≤ z := le_max_right _ _
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact (not_le.mpr htest) (fan_WTest_ge_of_hit_interval hb hQ (hsub.trans hJ)
      (by change a ≤ z + a - z; linarith)
      (fun u hu => hpos u (hsub hu) (hdist u hu)) (fun u hu => hvel u (hsub hu)))
  have hl : l ∈ Icc l r := ⟨le_rfl, ht.1.trans ht.2⟩
  refine ⟨hshort, hpos l hl ?_, hvel l hl⟩
  rw [abs_of_nonpos (sub_nonpos.mpr ht.1)]
  linarith [ht.2]

set_option maxHeartbeats 1200000 in
/-- Uniform one-edge estimate for a hit with no large encounter test, once a
deterministic time partition with the required relative phase control is fixed. -/
theorem fan_small_test_prob_of_partition
    (B : VlasovBackground) {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B N Ω) (j : Fin N)
    (X V : ℝ → R3) {s b Q C : ℝ}
    (hb : 0 < b) (hQ : 0 < Q) (hC : 0 ≤ C)
    (hs : s ≤ B.T) (hn : (n : ℝ) ≤ 2 / Q)
    (l r : Fin n → ℝ)
    (hsub : ∀ a, Icc (l a) (r a) ⊆ Icc 0 s) (hlr : ∀ a, l a ≤ r a)
    (hcover : ∀ t ∈ Icc 0 s, ∃ a, t ∈ Icc (l a) (r a))
    (hvel : ∀ ω t a, t ∈ Icc (l a) (r a) →
      ‖X t - S.Y j t ω‖ ≤ C * (b / Q) → ‖V t - S.U j t ω‖ ≤ C * Q →
      ∀ u ∈ Icc (l a) (r a), ‖V u - S.U j u ω‖ ≤ C * Q)
    (hstep : ∀ ω t a, t ∈ Icc (l a) (r a) →
      ‖X t - S.Y j t ω‖ ≤ C * (b / Q) → ‖V t - S.U j t ω‖ ≤ C * Q →
      ∀ u ∈ Icc (l a) (r a),
        ‖(X u - S.Y j u ω) - (X t - S.Y j t ω)‖ ≤ C * Q * |u - t|) :
    S.P.real {ω | (∃ t ∈ Icc 0 s, ‖X t - S.Y j t ω‖ ≤ C * (b / Q) ∧
        ‖V t - S.U j t ω‖ ≤ C * Q) ∧
      WTest (Icc 0 s) (2 * C) (b / Q) Q X V (fun t => S.Y j t ω) (fun t => S.U j t ω) <
        ENNReal.ofReal ((b ^ 2)⁻¹)} ≤
      2 * (B.Cf * ((4 * Real.pi / 3) ^ 2) * (2 * C) ^ 6) * b ^ 3 / Q := by
  let E : Fin n → Set Ω := fun a => {ω |
    probeR X (fun t => S.Y j t ω) (l a) ≤ (2 * C) * (b / Q) ∧
    ‖V (l a) - S.U j (l a) ω‖ ≤ (2 * C) * Q}
  let bad := {ω | (∃ t ∈ Icc 0 s, ‖X t - S.Y j t ω‖ ≤ C * (b / Q) ∧
      ‖V t - S.U j t ω‖ ≤ C * Q) ∧
      WTest (Icc 0 s) (2 * C) (b / Q) Q X V (fun t => S.Y j t ω) (fun t => S.U j t ω) <
        ENNReal.ofReal ((b ^ 2)⁻¹)}
  have hle : S.P.real bad ≤ S.P.real (⋃ a, E a) := by
    have := S.hP
    apply measureReal_mono (h₂ := measure_ne_top S.P _)
    rintro ω ⟨⟨t, ht, hx, hv⟩, htest⟩
    obtain ⟨a, ha⟩ := hcover t ht
    have hsmall := fan_small_test_left_endpoint (J := Icc 0 s) (X := X) (V := V)
      (Y := fun u => S.Y j u ω) (U := fun u => S.U j u ω)
      hb hQ hC ha (hsub a) hx (hvel ω t a ha hx hv) (hstep ω t a ha hx hv) htest
    exact Set.mem_iUnion.mpr ⟨a, hsmall.2⟩
  change S.P.real bad ≤ _
  refine hle.trans ?_
  have hl (a : Fin n) : l a ∈ Icc 0 B.T :=
    Icc_subset_Icc le_rfl hs (hsub a ⟨le_rfl, hlr a⟩)
  have hbnd := fan_grid_probe_prob B S j X V l hl (by positivity : 0 ≤ (2 * C) * (b / Q))
    (by positivity : 0 ≤ (2 * C) * Q)
  refine hbnd.trans ?_
  let K := B.Cf * ((4 * Real.pi / 3) ^ 2) * (2 * C) ^ 6
  have hK : 0 ≤ K := by have := B.hCf; dsimp [K]; positivity
  have hrewrite : B.Cf * ((4 * Real.pi / 3) ^ 2) * ((2 * C) * (b / Q)) ^ 3 * ((2 * C) * Q) ^ 3 =
      K * b ^ 3 := by
    dsimp [K]
    field_simp
  rw [hrewrite]
  calc
    (n : ℝ) * (K * b ^ 3) ≤ (2 / Q) * (K * b ^ 3) :=
      mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by dsimp [K]; ring


/-- The speed and separation bounds of the physical prefix give the phase
Lipschitz constants used for time-grid rounding. -/
theorem fan_physical_phase_lipschitz
    {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {B : VlasovBackground} {S : CharacteristicSample B N Ω}
    {ω : Ω} {s : ℝ} {P : GroupSystem N}
    (hP : IsPhysicalSystem B S ω s P) (hN : 1 ≤ N)
    {C D : ℝ} (hD : 0 < D)
    (hspeed : ∀ i t, t ∈ Icc 0 s → ‖P.v i t‖ ≤ C)
    (hsep : ∀ i j, i ≠ j → ∀ t ∈ Icc 0 s, (D * (N : ℝ))⁻¹ ≤ P.r i j t) :
    ∀ (i : Fin N) (a b : ℝ), a ∈ Icc 0 s → b ∈ Icc 0 s →
      ‖P.x i a - P.x i b‖ ≤ max C ((D * (N : ℝ)) ^ 2) * |a - b| ∧
      ‖P.v i a - P.v i b‖ ≤ max C ((D * (N : ℝ)) ^ 2) * |a - b| := by
  classical
  intro i a b ha hb
  have hpN := (isPhysical_facts hP).2.2.2.2.1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hDN : 0 < D * (N : ℝ) := mul_pos hD hNpos
  have hsub : uIoc b a ⊆ Icc 0 s :=
    uIoc_subset_uIcc.trans (uIcc_subset_Icc hb ha)
  have hj (j : Fin N) (hij : i ≠ j) (t : ℝ) (ht : t ∈ Icc 0 s) :
      ‖bulkPairForce P i j t‖ ≤ (N : ℝ)⁻¹ * (D * (N : ℝ)) ^ 2 := by
    have hi := inv_anti₀ (inv_pos.mpr hDN) (hsep i j hij t ht)
    rw [inv_inv] at hi
    rw [bulkPairForce, norm_smul, Real.norm_eq_abs, hpN, abs_of_nonneg (by positivity),
      norm_coulombK, ← inv_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by
      change 0 ≤ (P.r i j t)⁻¹
      exact inv_nonneg.mpr (norm_nonneg _)) hi 2) (by positivity)
  have hacc (t : ℝ) (ht : t ∈ Icc 0 s) :
      ‖∑ j ∈ Finset.univ.filter (fun j : Fin N => j ≠ i), bulkPairForce P i j t‖ ≤
        (D * (N : ℝ)) ^ 2 := by
    let J := (Finset.univ : Finset (Fin N)).filter fun j => j ≠ i
    have hcard : (J.card : ℝ) ≤ N := by
      exact_mod_cast (show J.card ≤ N by simpa using Finset.card_filter_le Finset.univ (fun j : Fin N => j ≠ i))
    calc
      _ ≤ ∑ j ∈ J, ‖bulkPairForce P i j t‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ J, (N : ℝ)⁻¹ * (D * (N : ℝ)) ^ 2 :=
        Finset.sum_le_sum fun j h => hj j (Ne.symm (Finset.mem_filter.mp h).2) t ht
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
        rw [← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul]
  have h0 := (isPhysical_facts hP).2.2.1
  have h1 := (isPhysical_facts hP).2.2.2.1
  have ha' : a ∈ P.J := by simpa only [GroupSystem.J, h0, h1] using ha
  have hb' : b ∈ P.J := by simpa only [GroupSystem.J, h0, h1] using hb
  constructor
  · rw [P.hx_int i b hb' a ha']
    exact intervalIntegral.norm_integral_le_of_norm_le_const
      (fun t ht => (hspeed i t (hsub ht)).trans (le_max_left _ _))
  · rw [physical_v_sub_eq hP i hb ha]
    exact intervalIntegral.norm_integral_le_of_norm_le_const
      (fun t ht => (hacc t (hsub ht)).trans (le_max_right _ _))


/-- Rounding down takes values in the finite deterministic list used in the endpoint
budget, including at the initial time. -/
theorem fan_grid_time_below {N : ℕ} (hN : 1 ≤ N) {s : ℝ}
    (hs : s ∈ Icc 0 1) :
    ∃ k : Fin (⌊(N : ℝ) ^ (20 : ℕ)⌋₊ + 1),
      timeGridPoint N k.1 ∈ Icc 0 s ∧ s - timeGridPoint N k.1 < timeGridStep N := by
  obtain ⟨k, hk, hgap⟩ := exists_timeGridPoint_le N hN hs.1
  have hstep : 0 < timeGridStep N := timeGridStep_pos hN
  have hk' : (k : ℝ) ≤ (N : ℝ) ^ (20 : ℕ) := by
    have h := (le_div_iff₀ hstep).mpr (show (k : ℝ) * timeGridStep N ≤ 1 from hk.trans hs.2)
    simpa [timeGridStep] using h
  exact ⟨⟨k, Nat.lt_succ_of_le (Nat.le_floor hk')⟩, ⟨by unfold timeGridPoint; positivity, hk⟩, hgap⟩

/-- A fixed physical phase-Lipschitz bound of order `N²` gives an error below
the inner scale when the observation time is moved by one grid step. -/
theorem eventually_fan_grid_phase_error (C : ℝ) (hC : 0 ≤ C) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N ≥ N₀, C * (N : ℝ) ^ (2 : ℕ) * timeGridStep N ≤ fanInner N := by
  have hexp : (-18 : ℝ) < -(1 / 2 : ℝ) + 2 * gamma0 := by linarith [gamma0_pos]
  obtain ⟨M, _, hM⟩ := eventually_const_mul_rpow_le hexp hC
  refine ⟨max 3 ⌈M⌉₊, le_max_left _ _, ?_⟩
  intro N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hMN : M ≤ (N : ℝ) := (Nat.le_ceil M).trans (by exact_mod_cast le_trans (le_max_right _ _) hN)
  have heq : (N : ℝ) ^ (2 : ℕ) * timeGridStep N = (N : ℝ) ^ (-18 : ℝ) := by
    rw [timeGridStep, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_neg hNpos.le,
      ← Real.rpow_add hNpos]
    congr 1
    norm_num
  rw [mul_assoc, heq]
  exact hM _ hMN


/-- Partition a prefix by elapsed time plus accumulated variation. Each cell has
clock increment at most `Q`, and the number of cells is at most `F(s)/Q+1`. -/
theorem fan_clock_partition {s Q : ℝ} (hs : 0 ≤ s) (hQ : 0 < Q)
    {F : ℝ → ℝ} (hc : ContinuousOn F (Icc 0 s)) (hF₀ : F 0 = 0)
    (hgrow : ∀ u ∈ Icc 0 s, ∀ v ∈ Icc 0 s, u ≤ v → v - u ≤ F v - F u) :
    ∃ (n : ℕ) (l r : Fin n → ℝ),
      (n : ℝ) ≤ F s / Q + 1 ∧
      (∀ k, l k ∈ Icc 0 s ∧ r k ∈ Icc 0 s ∧ l k ≤ r k ∧ F (r k) - F (l k) ≤ Q) ∧
      ∀ t ∈ Icc 0 s, ∃ k, t ∈ Icc (l k) (r k) := by
  have hmono : MonotoneOn F (Icc 0 s) := by
    intro u hu v hv huv
    linarith [hgrow u hu v hv huv]
  have hreflect (u v : ℝ) (hu : u ∈ Icc 0 s) (hv : v ∈ Icc 0 s) (h : F u ≤ F v) : u ≤ v := by
    by_contra! hlt
    linarith [hgrow v hv u hu hlt.le]
  have hFs : 0 ≤ F s := hF₀ ▸ hmono ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
  have hinv (k : ℕ) : ∃ t ∈ Icc 0 s, F t = min (F s) ((k : ℝ) * Q) := by
    apply intermediate_value_Icc hs hc
    rw [hF₀]
    exact ⟨le_min hFs (by positivity), min_le_left _ _⟩
  choose cut hcut hcut_eq using hinv
  let n := ⌊F s / Q⌋₊ + 1
  refine ⟨n, fun k => cut k.1, fun k => cut (k.1 + 1), ?_, ?_, ?_⟩
  · dsimp [n]
    push_cast
    exact add_le_add_left (Nat.floor_le (div_nonneg hFs hQ.le)) _
  · intro k
    have hstep : (k : ℝ) * Q ≤ ((k.1 + 1 : ℕ) : ℝ) * Q := by push_cast; nlinarith
    refine ⟨hcut _, hcut _, hreflect _ _ (hcut _) (hcut _) ?_, ?_⟩
    · rw [hcut_eq, hcut_eq]
      exact min_le_min_left _ hstep
    · rw [hcut_eq, hcut_eq, Nat.cast_add, Nat.cast_one]
      by_cases hk : F s ≤ (k : ℝ) * Q
      · rw [min_eq_left hk, min_eq_left (hk.trans (by nlinarith))]
        linarith
      · rw [min_eq_right (le_of_not_ge hk)]
        linarith [min_le_right (F s) (((k : ℝ) + 1) * Q)]
  · intro t ht
    have ht0 : 0 ≤ F t := hF₀ ▸ hmono ⟨le_rfl, hs⟩ ht ht.1
    have htS : F t ≤ F s := hmono ht ⟨hs, le_rfl⟩ ht.2
    let k := ⌊F t / Q⌋₊
    have hk : k < n := Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right htS hQ.le))
    refine ⟨⟨k, hk⟩, hreflect _ _ (hcut _) ht ?_, hreflect _ _ ht (hcut _) ?_⟩
    · rw [hcut_eq]
      exact (min_le_right _ _).trans ((le_div_iff₀ hQ).mp (Nat.floor_le (div_nonneg ht0 hQ.le)))
    · rw [hcut_eq]
      exact le_min htS (by
        push_cast
        exact ((div_lt_iff₀ hQ).mp (Nat.lt_floor_add_one (F t / Q))).le)

/-- An absolutely continuous speed plus a small perturbation admits the time
partition required for the short-hit estimate. The clock counts elapsed time
and the integral of the norm of the corrected acceleration. -/
theorem fan_corrected_velocity_partition
    {s Q M : ℝ} (hs : 0 ≤ s) (hQ : 0 < Q) (hQ1 : Q ≤ 1)
    {v u g a : ℝ → R3} (ha : IntervalIntegrable a volume 0 s)
    (hu : ∀ t ∈ Icc 0 s, ∀ t' ∈ Icc 0 s, u t' - u t = ∫ z in t..t', a z)
    (hv : ∀ t ∈ Icc 0 s, v t = u t + g t)
    (hg : ∀ t ∈ Icc 0 s, ‖g t‖ ≤ Q)
    (hM : (∫ z in (0 : ℝ)..s, ‖a z‖) ≤ M) :
    ∃ (n : ℕ) (l r : Fin n → ℝ),
      (n : ℝ) ≤ (s + M + 1) / Q ∧
      (∀ k, Icc (l k) (r k) ⊆ Icc 0 s ∧ l k ≤ r k ∧ r k - l k ≤ Q ∧
        ∀ t ∈ Icc (l k) (r k), ∀ t' ∈ Icc (l k) (r k), ‖v t' - v t‖ ≤ 3 * Q) ∧
      ∀ t ∈ Icc 0 s, ∃ k, t ∈ Icc (l k) (r k) := by
  let F : ℝ → ℝ := fun t => t + ∫ z in (0 : ℝ)..t, ‖a z‖
  have hprim : ContinuousOn (fun t => ∫ z in (0 : ℝ)..t, ‖a z‖) (Icc 0 s) := by
    simpa only [uIcc_of_le hs] using intervalIntegral.continuousOn_primitive_interval' ha.norm left_mem_uIcc
  have hcont : ContinuousOn F (Icc 0 s) := continuousOn_id.add hprim
  have hzero : F 0 = 0 := by simp [F]
  have hint (t t' : ℝ) (ht : t ∈ Icc 0 s) (ht' : t' ∈ Icc 0 s) :
      (∫ z in (0 : ℝ)..t', ‖a z‖) - (∫ z in (0 : ℝ)..t, ‖a z‖) = ∫ z in t..t', ‖a z‖ := by
    have ha₁ := ha.norm.mono_set (show uIcc (0 : ℝ) t ⊆ uIcc 0 s by
      rw [uIcc_of_le ht.1, uIcc_of_le hs]
      exact Icc_subset_Icc le_rfl ht.2)
    have ha₂ := ha.norm.mono_set (show uIcc t t' ⊆ uIcc 0 s by
      rw [uIcc_of_le hs]
      exact uIcc_subset_Icc ht ht')
    rw [← intervalIntegral.integral_add_adjacent_intervals ha₁ ha₂]
    abel
  have hgrow (t : ℝ) (ht : t ∈ Icc 0 s) (t' : ℝ) (ht' : t' ∈ Icc 0 s) (hle : t ≤ t') :
      t' - t ≤ F t' - F t := by
    have h := intervalIntegral.integral_nonneg (μ := volume) hle (fun z _ => norm_nonneg (a z))
    dsimp [F]
    linarith [hint t t' ht ht']
  obtain ⟨n, l, r, hn, hc, hcover⟩ := fan_clock_partition hs hQ hcont hzero hgrow
  refine ⟨n, l, r, ?_, ?_, hcover⟩
  · have hFs : F s ≤ s + M := by dsimp [F]; linarith
    have h := div_le_div_of_nonneg_right hFs hQ.le
    have hone : 1 ≤ 1 / Q := (one_le_div hQ).mpr hQ1
    rw [add_div]
    linarith
  · intro k
    obtain ⟨hl, hr, hlr, hcell⟩ := hc k
    have hsub : Icc (l k) (r k) ⊆ Icc 0 s := Icc_subset_Icc hl.1 hr.2
    refine ⟨hsub, hlr, (hgrow _ hl _ hr hlr).trans hcell, ?_⟩
    have hmono : MonotoneOn F (Icc 0 s) := by
      intro t ht t' ht' htt'
      linarith [hgrow t ht t' ht' htt']
    have hdiff (t t' : ℝ) (ht : t ∈ Icc (l k) (r k)) (ht' : t' ∈ Icc (l k) (r k)) (h : t ≤ t') :
        ‖v t' - v t‖ ≤ 3 * Q := by
      have hΔ : F t' - F t ≤ Q := by
        linarith [hcell, hmono (hsub ht') hr ht'.2, hmono hl (hsub ht) ht.1]
      have hi : (∫ z in t..t', ‖a z‖) ≤ Q := by
        have hh : F t' - F t = (t' - t) + ∫ z in t..t', ‖a z‖ := by
          dsimp [F]
          rw [← hint t t' (hsub ht) (hsub ht')]
          abel
        linarith
      have hu' : ‖u t' - u t‖ ≤ Q := by
        rw [hu t (hsub ht) t' (hsub ht')]
        exact (intervalIntegral.norm_integral_le_integral_norm h).trans hi
      rw [hv t (hsub ht), hv t' (hsub ht'),
        show u t' + g t' - (u t + g t) = (u t' - u t) + (g t' - g t) by abel]
      exact (norm_add_le _ _).trans (by
        linarith [norm_sub_le (g t') (g t), hg t (hsub ht), hg t' (hsub ht')])
    intro t ht t' ht'
    rcases le_total t t' with h | h
    · exact hdiff t t' ht ht' h
    · simpa only [norm_sub_rev] using hdiff t' t ht' ht h


/-- The time-cell velocity oscillation bounds imply the relative position and
velocity estimates used by the short-hit test. -/
theorem fan_relative_motion_of_cell
    {l r t Q C₀ C₁ C₂ : ℝ} {X Y V U : ℝ → R3}
    (ht : t ∈ Icc l r)
    (hX : ∀ a ∈ Icc l r, ∀ b ∈ Icc l r, X b - X a = ∫ z in a..b, V z)
    (hY : ∀ a ∈ Icc l r, ∀ b ∈ Icc l r, Y b - Y a = ∫ z in a..b, U z)
    (hV : IntervalIntegrable V volume l r) (hU : IntervalIntegrable U volume l r)
    (hv₀ : ‖V t - U t‖ ≤ C₀ * Q)
    (hv₁ : ∀ u ∈ Icc l r, ‖V u - V t‖ ≤ C₁ * Q)
    (hv₂ : ∀ u ∈ Icc l r, ‖U u - U t‖ ≤ C₂ * Q) :
    ∀ u ∈ Icc l r, ‖V u - U u‖ ≤ (C₀ + C₁ + C₂) * Q ∧
      ‖(X u - Y u) - (X t - Y t)‖ ≤ (C₀ + C₁ + C₂) * Q * |u - t| := by
  have hvel (u : ℝ) (hu : u ∈ Icc l r) : ‖V u - U u‖ ≤ (C₀ + C₁ + C₂) * Q := by
    rw [show V u - U u = (V u - V t) + (V t - U t) + (U t - U u) by abel]
    have h := norm_add_le ((V u - V t) + (V t - U t)) (U t - U u)
    have h' := norm_add_le (V u - V t) (V t - U t)
    have hu' : ‖U t - U u‖ ≤ C₂ * Q := by rw [norm_sub_rev]; exact hv₂ u hu
    linarith [h, h', hv₁ u hu]
  intro u hu
  refine ⟨hvel u hu, ?_⟩
  have hsub : uIcc t u ⊆ uIcc l r := by
    rw [uIcc_of_le (ht.1.trans ht.2)]
    exact uIcc_subset_Icc ht hu
  rw [show (X u - Y u) - (X t - Y t) = (X u - X t) - (Y u - Y t) by abel,
    hX t ht u hu, hY t ht u hu,
    ← intervalIntegral.integral_sub (hV.mono_set hsub) (hU.mono_set hsub)]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun a ha =>
    hvel a (uIcc_subset_Icc ht hu (uIoc_subset_uIcc ha))

end CoulombR3.Section2
