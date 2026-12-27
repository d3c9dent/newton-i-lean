import CoulombR3.Section2.FanCatalogExpectation
import CoulombR3.Section1.BulkInitialSeparation

/-! Physical fan bound from the endpoint directory and the bulk estimates. -/

open Set MeasureTheory
open scoped BigOperators Classical

namespace CoulombR3.Section2
open CoulombR3.Section1

universe u

set_option maxHeartbeats 1200000 in
private theorem fan_bulk_tree {N : ℕ} {P : GroupSystem N} {T A₀ : ℝ}
    (hPN : P.N = N)
    (h : FanExtendedTree (bulkWeight P T A₀) (bulkWeight_symm P T A₀) ((N : ℝ) ^ (2 : ℝ))) :
    bulkTreeCondition P T A₀ (bulkK0 beta0) := by
  unfold bulkTreeCondition IsWeightTreeBound
  rw [hPN]
  intro G e he hG _
  refine h _ ?_ G e he hG
  have hm : bulkK0 beta0 ≤ m0 := by
    rw [bulkK0, m0_eq_ceil]
    exact Nat.ceil_mono (div_le_div_of_nonneg_right (by norm_num) beta0_pos.le)
  omega

/-- Two endpoints can be put in one test group for speed and separation
bounds, irrespective of their strong-component membership. -/
private theorem fan_bulk_speed_sep {N : ℕ} (B : VlasovBackground) (P : GroupSystem N)
    {s : ℝ} {G : SimpleGraph (Fin N)} {kmax : ℕ} {R : ℝ}
    (hPN : P.N = N) (hR : TestGroup.gmConst kmax 1 B.C0 B.Emax ≤ R)
    (hgroups : ∀ U, IsUnionOfOneOrTwoStrongComponents G U → FormsBulkTestGroupOn B P s kmax U) :
    (∀ i t, t ∈ Icc 0 s → ‖P.v i t‖ ≤ R) ∧
      (∀ i j, i ≠ j → ∀ t ∈ Icc 0 s, (R * (N : ℝ))⁻¹ ≤ P.r i j t) := by
  have hg (i j : Fin N) :=
    hgroups (bulkStrongComponent G i ∪ bulkStrongComponent G j) ⟨i, j, rfl⟩
  constructor
  · intro i t ht
    obtain ⟨k, e, TG, _, hk, hmem, h₀, h₁, _, _, hC, hE, hG, _, _, hv, _, _⟩ := hg i i
    obtain ⟨a, ha⟩ := (hmem i).mp (Finset.mem_union_left _ (self_mem_bulkStrongComponent G i))
    have hj : t ∈ TG.J := by simpa only [GroupSystem.J, h₀, h₁] using ht
    have h := (TG.apriori_bounds hk).1 a t hj
    rw [hC, hE, hG, hv a t ht, ha] at h
    linarith [norm_nonneg (TG.x a t)]
  · intro i j hij t ht
    obtain ⟨k, e, TG, _, hk, hmem, h₀, h₁, hN, _, hC, hE, hG, hcls, hx, _, _, _⟩ := hg i j
    obtain ⟨a, ha⟩ := (hmem i).mp (Finset.mem_union_left _ (self_mem_bulkStrongComponent G i))
    obtain ⟨d, hd⟩ := (hmem j).mp (Finset.mem_union_right _ (self_mem_bulkStrongComponent G j))
    have had : TG.sim a d := ⟨by rw [hcls], fun hh => hij (ha.symm.trans ((congrArg e hh).trans hd))⟩
    have hj : t ∈ TG.J := by simpa only [GroupSystem.J, h₀, h₁] using ht
    have h := (TG.apriori_bounds hk).2.2.1 a d had t hj
    have hdist : TG.r a d t = P.r i j t := by
      simp only [GroupSystem.r, hx a t ht, hx d t ht, ha, hd]
    have hr : 0 < P.r i j t := hdist ▸ TG.hsep a d had.1 had.2 t hj
    rw [hC, hE, hG, hdist, hN, hPN] at h
    have hN0 : (0 : ℝ) < N := by rw [← hPN]; exact P.hN
    have hp := inv_anti₀ (inv_pos.mpr (mul_pos hN0 hr)) (h.trans hR)
    rw [inv_inv] at hp
    rw [mul_inv]
    calc
      R⁻¹ * (N : ℝ)⁻¹ ≤ ((N : ℝ) * P.r i j t) * (N : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right hp (inv_nonneg.mpr hN0.le)
      _ = _ := by field_simp [hN0.ne']

set_option maxHeartbeats 4500000 in
/-- A uniform Borel fan event, on the separation and probe events from
Section 1. Its path-count constant depends only on the background. -/
theorem proposition_2_2_fan_on_bulk_events (B : ExtendedBackground) :
    ∃ M₀ : ℕ, ∀ (A₀ Cstar Cprobe : ℝ), 0 < A₀ → 0 < Cstar → 0 < Cprobe →
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N ≥ N₀,
        ∀ {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample B.toVlasovBackground N Ω),
        ∃ bad : Set Ω, MeasurableSet bad ∧ S.P.real bad ≤ (N : ℝ) ^ (-(2 : ℝ)) ∧
          ∀ ω ∉ bad,
          (∀ i : Fin N, ‖(S.Z i ω).1‖ + ‖(S.Z i ω).2‖ ≤ B.C0) →
          (∀ i j : Fin N, i ≠ j → (1 : ℝ) / (N : ℝ) ≤ ‖(S.Z i ω).1 - (S.Z j ω).1‖) →
          probeGood S (bulkKStar beta0) Cprobe (dyadicScaleCount N gamma0)
            (dyadicScaleList N gamma0) ω →
          ∀ {s : ℝ} {P : GroupSystem N}, IsPhysicalSystem B.toVlasovBackground S ω s P →
          bulkArmCondition P B.T A₀ ⌊probeLog N⌋₊ Cstar →
          FanExtendedTree (bulkWeight P B.T A₀) (bulkWeight_symm P B.T A₀) ((N : ℝ) ^ (2 : ℝ)) →
          ∀ {m : ℕ} (walk : Fin m → FanWalk N) (i j : Fin N),
          (∀ k, (walk k).vert 0 = i ∧ (walk k).vert (Fin.last (walk k).nEdge) = j) →
          (i = j → ∀ k, 3 ≤ (walk k).nEdge) →
          (∀ k l : Fin m, k ≠ l → ∀ a, (walk k).IsInternal a →
            ∀ b, (walk l).IsInternal b → (walk k).vert a ≠ (walk l).vert b) →
          (∀ k (a : Fin (walk k).nEdge),
            (N : ℝ) ^ (-alpha0) ≤ bulkWeight P B.T A₀
              ((walk k).vert a.castSucc) ((walk k).vert a.succ)) →
          m ≤ M₀ := by
  classical
  let kmax := bulkKStar beta0
  obtain ⟨D, C4, Ndir, hD, hNdir, hdir⟩ := fan_uniform_endpoint_directory B.toVlasovBackground kmax
  refine ⟨fanM0_80 C4, ?_⟩
  intro A₀ Cstar Cprobe hA₀ hCstar hCprobe
  have hβγ : beta0 < gamma0 := by unfold beta0; linarith [gamma0_pos]
  have hγ : gamma0 < 1 / 20 := by norm_num [gamma0]
  obtain ⟨C1, Ctrue, hC1, _hCtrue, Nbulk, hbulk⟩ :=
    proposition_bulk_proof.{u} B.toVlasovBackground beta0 gamma0 beta0_pos hβγ hγ
      Cstar hCstar A₀ hA₀ Cprobe hCprobe
  obtain ⟨Nexp, _, hexp⟩ := fan_catalog_hpath.{u} B kmax
  obtain ⟨Nrem, _, hremSmall⟩ := eventually_fan_remainder_le_inner C1 hC1.le
  obtain ⟨Nsmall, _, hsmall⟩ := eventually_fan_bulk_small C1 hC1.le
  obtain ⟨Npos, _, hpos⟩ := eventually_fan_nonexceptional_position.{u} C1 hC1.le B.toVlasovBackground
  let R := max 1 (TestGroup.gmConst kmax 1 B.C0 B.Emax)
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left ..)
  let K := max D (1 + B.L0)
  have hK : 1 ≤ K := (by linarith [B.hL0] : 1 ≤ 1 + B.L0).trans (le_max_right ..)
  obtain ⟨Nhit, _, hhit⟩ := eventually_fan_hit_small (2 * (K + 1)) (by positivity)
  let Cphase := max R (R ^ 2)
  obtain ⟨Ngrid, _, hgrid⟩ := eventually_fan_grid_phase_error Cphase (le_trans hR.le (le_max_left ..))
  let Npresent := Classical.choose (fan_physical_present_hit.{u} B.toVlasovBackground A₀ hA₀ kmax)
  let N₀ := max Ndir (max Nbulk (max Nexp (max Nrem
    (max Nsmall (max Npos (max ⌈Nhit⌉₊ (max Ngrid Npresent)))))))
  refine ⟨N₀, hNdir.trans (le_max_left ..), ?_⟩
  intro N hN Ω _ S
  have hN3 : 3 ≤ N := (hNdir.trans (le_max_left .. : Ndir ≤ N₀)).trans hN
  simp only [N₀, max_le_iff] at hN
  obtain ⟨hd, hnb, hne, hnr, hns, hnp, hnh, hng, hpresent⟩ := hN
  obtain ⟨M, entry, hM, hentry, hcover⟩ := hdir N hd
  have hrpow : (M : ℝ) ≤ (N : ℝ) ^ (C4 : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hM
  have hL (r : Fin M) : ContinuousOn (entry r).leftPhase (Icc 0 (entry r).time) := by
    have ht := (hentry r).2.2.2.1
    exact (((entry r).group.hx_cont _).prodMk ((entry r).group.hv_cont _)).mono
      (by rw [(entry r).group.ht₀, ht])
  have hR' (r : Fin M) : ContinuousOn (entry r).rightPhase (Icc 0 (entry r).time) := by
    have ht := (hentry r).2.2.2.1
    exact (((entry r).group.hx_cont _).prodMk ((entry r).group.hv_cont _)).mono
      (by rw [(entry r).group.ht₀, ht])
  obtain ⟨bad, hborel, hprob, hbound⟩ := fan_physical_path_family_bound
    B.toVlasovBackground S hN3 C4 (by simpa using hrpow) A₀ hA₀ kmax hpresent
    (fun r => (entry r).time) (fun r => (hentry r).2.1.1) (fun r => (hentry r).2.1.2)
    (fun r => (entry r).leftPhase) (fun r => (entry r).rightPhase) hL hR'
    (fun r => (entry r).valid)
    (fun r => hexp N hne S (entry r) (hentry r).1 (hentry r).2.1 (hentry r).2.2)
  refine ⟨bad, hborel, hprob, ?_⟩
  intro ω hω hSupport hSep0 hProbe s P hP harm htree m walk i j hends hclosed hdisj hw
  have hPN := (isPhysical_facts hP).2.2.2.2.1
  have hs : s ∈ Icc 0 B.T := ⟨hP.1, hP.2.1⟩
  let G := bulkStrongGraph P B.T A₀ beta0
  obtain ⟨hcomp, hgroups, hrem, _⟩ := hbulk N hnb S ω s P hP hSupport hSep0 hProbe
    (fan_bulk_tree hPN htree) harm
  have hs1 := hs.2.trans B.hT_le_one
  have hgroups' (σ : ℝ) (hσ : σ ∈ Icc 0 s) (U) (hU : IsUnionOfOneOrTwoStrongComponents G U) :
      FormsBulkTestGroupOn B.toVlasovBackground P σ kmax U :=
    formsBulkTestGroupOn_prefix_of_remainderBound hP hN3 hσ.1 hσ.2 G hU hcomp hC1.le
      (fun i A ha t ht₀ ht => hrem i A ha t ht₀ (ht.trans hσ.2))
      (hsmall N hns σ hσ.1 (hσ.2.trans hs1)) hSupport hSep0
  have hrem' (i j l : Fin N) (hl : l ∈ bulkStrongComponent G i ∪ bulkStrongComponent G j)
      (t : ℝ) (ht : t ∈ Icc 0 s) :
      ‖bulkRemainderIntegral B.toVlasovBackground P l
        ((bulkStrongComponent G i ∪ bulkStrongComponent G j).erase l) t‖ ≤ fanInner N :=
    (hrem l _ (erase_union_mem_admissible G _ i j hl hcomp) t ht.1 ht.2).trans
      (hremSmall N hnr t ⟨ht.1, ht.2.trans hs1⟩)
  obtain ⟨r, hσ, hgap, hid, hphase⟩ :=
    fan_physical_endpoints_in_catalog (by omega : 1 ≤ N) hs hPN entry hcover hgroups' hrem' i j
  obtain ⟨hspeed, hsep⟩ := fan_bulk_speed_sep B.toVlasovBackground P hPN (le_max_right ..) hgroups
  let Mlip := max R ((R * (N : ℝ)) ^ 2)
  have hMlip : 0 ≤ Mlip := by dsimp [Mlip]; positivity
  have hLip := fan_physical_phase_lipschitz hP (by omega) hR hspeed hsep
  have hMul : Mlip ≤ Cphase * (N : ℝ) ^ (2 : ℕ) := by
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    dsimp [Mlip]
    refine max_le ?_ ?_
    · have hcp : 0 ≤ Cphase := hR.le.trans (le_max_left ..)
      exact (le_max_left ..).trans (le_mul_of_one_le_right hcp (one_le_pow₀ hN1))
    · rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
  have hbudget := hhit N ((Nat.le_ceil _).trans (by exact_mod_cast hnh))
  have hshort : Mlip * (s - (entry r).time) ≤ fanInner N :=
    ((mul_le_mul hMul hgap.le (sub_nonneg.mpr hσ.2) (by positivity)).trans (hgrid N hng))
  have hvalid (k : Fin m) : (entry r).valid (FanCandidate.ofWalk (walk k)) := by
    by_cases hh : i = j
    · right
      have hcode : (FanCandidate.ofWalk (walk k)).walk.code = (walk k).code := FanCandidate.walk_code _
      rw [FanWalk.nEdge_eq_of_code_eq hcode]
      exact hclosed hh k
    · exact Or.inl (fun heq => hh (hid.mp heq))
  have hKmul : D * fanInner N ≤ K * fanInner N :=
    mul_le_mul_of_nonneg_right (le_max_left ..) (fanInner_pos (by positivity)).le
  obtain ⟨f, hfne, hfmax⟩ := exists_offDiag_maximizer (by omega : 2 ≤ N) (bulkWeight P B.T A₀)
  have hchar (l : Fin N) (hl : ∀ u ≠ l, bulkWeight P B.T A₀ l u ≤ (N : ℝ) ^ beta0)
      (t : ℝ) (ht : t ∈ Icc 0 (entry r).time) :
      ‖S.Y l t ω - P.x l t‖ ≤ K * fanInner N ∧ ‖S.U l t ω - P.v l t‖ ≤ K * fanInner N := by
    have hx (u : ℝ) (hu : u ∈ Icc 0 s) : ‖P.x l u - S.Y l u ω‖ ≤ fanInner N :=
      hpos hnp hP hs.1 le_rfl hcomp hrem hSupport hSep0 hA₀ f hfne hfmax
        (fun i j hg => hg.2) l u hu (hl _ (hfne l))
    have ht' := Icc_subset_Icc le_rfl hσ.2 ht
    have hadm : IsBulkAdmissible G (bulkK0 beta0) l ∅ := by
      refine ⟨by simp, ?_, ?_⟩
      · intro u hu
        exact False.elim ((not_lt.mpr (hl u hu.1.symm)) (hPN ▸ hu.2))
      · simp only [Finset.card_empty]
        have hK0 : 0 < bulkK0 beta0 := Nat.ceil_pos.mpr (div_pos (by norm_num) beta0_pos)
        omega
    have hre := (hrem l ∅ hadm t ht'.1 ht'.2).trans (hremSmall N hnr t ⟨ht'.1, ht'.2.trans hs1⟩)
    have hb : 0 ≤ fanInner N := (fanInner_pos (by positivity)).le
    have hv := fan_nonexceptional_velocity hP l ht' hb
      (fun u hu => hx u (Icc_subset_Icc le_rfl ht'.2 hu)) hre
    rw [norm_sub_rev] at hv
    have hgain : fanInner N ≤ K * fanInner N := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hK hb
    refine ⟨?_, hv.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hb)⟩
    rw [norm_sub_rev]
    exact (hx t ht').trans hgain
  exact hbound ω hω hP hgroups walk i j r hMlip hK hσ.2 hshort hbudget.1 hbudget.2
    hends hvalid hdisj hw htree hLip
    (fun t ht => ⟨((hphase t ht).1).trans hKmul, ((hphase t ht).2.1).trans hKmul⟩)
    (fun t ht => ⟨((hphase t ht).2.2.1).trans hKmul, ((hphase t ht).2.2.2).trans hKmul⟩) hchar

end CoulombR3.Section2
