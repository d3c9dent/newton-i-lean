import CoulombR3.Section2.LocalTests
import CoulombR3.Section2.LocalAngular

/-! Transfer the bulk remainder and trace bounds to the local tests. -/

open Set MeasureTheory Filter
open scoped BigOperators Classical Interval

namespace CoulombR3.Section2
open CoulombR3.Section1

private theorem localPhysical_sim {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {B : VlasovBackground} {S : CharacteristicSample B N Ω} {ω : Ω} {s : ℝ}
    {P : GroupSystem N} (hP : IsPhysicalSystem B S ω s P) {i j : Fin N} (hij : i ≠ j) :
    P.sim i j := by
  obtain ⟨_, _, _, _, _, _, hcls, _⟩ := hP
  exact ⟨by rw [hcls], hij⟩

private theorem localPhysical_sep {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {B : VlasovBackground} {S : CharacteristicSample B N Ω} {ω : Ω} {s : ℝ}
    {P : GroupSystem N} (hP : IsPhysicalSystem B S ω s P) {i j : Fin N} (hij : i ≠ j)
    (t : ℝ) (ht : t ∈ Icc 0 P.t₁) : 0 < P.r i j t :=
  P.hsep i j (localPhysical_sim hP hij).1 hij t (by simpa only [hP.2.2.1] using ht)

set_option maxHeartbeats 1200000 in
/-- A bulk test group on the union of the two components transfers the
speed floor and pair-specific trace bound to the original labels. -/
theorem localPair_trace_of_bulk {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {B : VlasovBackground} {S : CharacteristicSample B N Ω} {ω : Ω} {s : ℝ}
    {P : GroupSystem N} (hP : IsPhysicalSystem B S ω s P)
    {β A₀ : ℝ} (hN3 : 3 ≤ N) (hA₀ : 0 < A₀)
    {G : SimpleGraph (Fin N)}
    (hgroups : ∀ U : Finset (Fin N), IsUnionOfOneOrTwoStrongComponents G U →
      FormsBulkTestGroupOn B P s (bulkKStar β) U)
    {i j : Fin N} (hij : i ≠ j) {t : ℝ} (ht : t ∈ Icc 0 P.t₁) :
    P.N ^ (-(1 / 3 : ℝ)) ≤ P.qScale i j t ∧
      P.I_int i j (Icc 0 t) ≤ bulkTraceConst B β *
        Real.sqrt (A₀ * Real.log P.N * P.totalWeight i j B.T A₀ / P.N) := by
  let U := bulkStrongComponent G i ∪ bulkStrongComponent G j
  obtain ⟨m, e, TG, _, hm, hmem, hTG0, hTG1, hTGN, hL, hC, hE, hG, hcls, hx, hv, _, _⟩ :=
    hgroups U ⟨i, j, rfl⟩
  have hi : i ∈ U := Finset.mem_union_left _ (by simp [bulkStrongComponent])
  have hj : j ∈ U := Finset.mem_union_right _ (by simp [bulkStrongComponent])
  obtain ⟨a, ha⟩ := (hmem i).1 hi
  obtain ⟨b, hb⟩ := (hmem j).1 hj
  have hsim : TG.sim a b := ⟨by simp [hcls], fun h => hij (ha ▸ hb ▸ congrArg e h)⟩
  have ht1 : TG.t₁ = P.t₁ := hTG1.trans hP.2.2.2.1.symm
  have hs : P.t₁ ≤ B.T := hP.2.2.2.1 ▸ hP.2.1
  have hN3P : 3 ≤ P.N := by rw [hP.2.2.2.2.1]; exact_mod_cast hN3
  have hN3TG : 3 ≤ TG.N := hTGN ▸ hN3P
  have hJ : TG.J = Icc 0 P.t₁ := by rw [GroupSystem.J, hTG0, ht1]
  have hx_a (u : ℝ) (hu : u ∈ Icc 0 TG.t₁) : TG.x a u = P.x i u := by
    rw [hx _ _ (hTG1 ▸ hu), ha]
  have hx_b (u : ℝ) (hu : u ∈ Icc 0 TG.t₁) : TG.x b u = P.x j u := by
    rw [hx _ _ (hTG1 ▸ hu), hb]
  have hv_a (u : ℝ) (hu : u ∈ Icc 0 TG.t₁) : TG.v a u = P.v i u := by
    rw [hv _ _ (hTG1 ▸ hu), ha]
  have hv_b (u : ℝ) (hu : u ∈ Icc 0 TG.t₁) : TG.v b u = P.v j u := by
    rw [hv _ _ (hTG1 ▸ hu), hb]
  have hW : TG.totalWeight a b B.T A₀ ≤ P.totalWeight i j B.T A₀ :=
    GroupSystem.totalWeight_le_of_agree TG.toGroupSystem P a b i j hTGN hx_a hx_b hv_a hv_b hTG0 hP.2.2.1
      ht1.le hN3TG B.T A₀ B.hT hA₀ hsim (localPhysical_sim hP hij) (localPhysical_sep hP hij)
  have ht' : t ∈ TG.J := hJ.symm ▸ ht
  have hq : TG.qScale a b t = P.qScale i j t := by
    have hh : t ∈ Icc 0 TG.t₁ := ht1.symm ▸ ht
    change TG.toGroupSystem.qScale a b t = _
    simp only [GroupSystem.qScale, GroupSystem.r, GroupSystem.vRel,
      hTGN, hx_a t hh, hx_b t hh, hv_a t hh, hv_b t hh]
  have hfloor := TG.qScale_ge_N_neg_third hsim ht'
  rw [hTGN, hq] at hfloor
  refine ⟨hfloor, ?_⟩
  have hI : P.I_int i j (Icc 0 t) = TG.I_int a b (Icc 0 t) := by
    change P.N⁻¹ * (∫ u in Icc 0 t, (P.r i j u ^ 2)⁻¹) =
      TG.N⁻¹ * (∫ u in Icc 0 t, (TG.r a b u ^ 2)⁻¹)
    rw [hTGN]
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    have hu' := (Icc_subset_Icc le_rfl (ht.2.trans_eq ht1.symm)) hu
    simp only [GroupSystem.r, hx_a u hu', hx_b u hu']
  have hsep (u : ℝ) (hu : u ∈ Icc 0 TG.t₁) : 0 < TG.r a b u :=
    TG.hsep a b hsim.1 hsim.2 u (by simpa only [hTG0] using hu)
  have hsub := GroupSystem.I_int_Icc_le_J TG.toGroupSystem a b hTG0 hsep ht.1
    (ht.2.trans_eq ht1.symm)
  have htrace := (Classical.choose_spec (trace_bounds (bulkKStar β) B.L0 1 B.C0 B.Emax
    B.hL0 zero_le_one (lt_of_lt_of_le zero_lt_one B.hC0) B.hEmax)).2
  have hbnd := (htrace m hm TG hL hG hC hE (T := B.T) (A₀ := A₀) B.hT
    (ht1.le.trans hs) hA₀ hsim).2
  rw [hTGN] at hbnd
  have hLog := log_pos_of_three_le hN3P
  refine ((hI.le.trans hsub).trans hbnd).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (bulkTraceConst_pos B β).le)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hW (by positivity)) P.hN.le

set_option maxHeartbeats 1600000 in
/-- Uniform raw phase scale and scale-restricted impulse on the physical pair. -/
theorem localPair_profile_bounds (B : VlasovBackground) (β : ℝ) :
    ∃ R C : ℝ, 1 ≤ R ∧ 24 ≤ C ∧ 4 * (R + 1) ^ 2 ≤ C ∧
      ∀ {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {S : CharacteristicSample B N Ω}
        {ω : Ω} {s : ℝ} {P : GroupSystem N} (hP : IsPhysicalSystem B S ω s P)
        {G : SimpleGraph (Fin N)},
        (∀ U : Finset (Fin N), IsUnionOfOneOrTwoStrongComponents G U →
          FormsBulkTestGroupOn B P s (bulkKStar β) U) →
        ∀ i j : Fin N, i ≠ j →
          (∀ t ∈ Icc 0 P.t₁,
            P.r i j t + ‖P.vRel i j t‖ + (Real.sqrt (P.N * P.r i j t))⁻¹ ≤ R) ∧
          (∀ Q : ℝ, 0 ≤ Q → (∀ t ∈ Icc 0 P.t₁, P.qScale i j t ≤ Q) →
            P.I_int i j (Icc 0 P.t₁) ≤ C * Q) := by
  obtain ⟨K, hK, hbulk⟩ := TestGroup.lemma_1_2_with_scale_impulse (bulkKStar β) B.L0 1 B.C0 B.Emax
    B.hL0 zero_le_one (zero_lt_one.trans_le B.hC0) B.hEmax
  let R := 1 + 4 * K + Real.sqrt K
  let C := max K (max 24 (4 * (R + 1) ^ 2))
  refine ⟨R, C, ?_, (le_max_left ..).trans (le_max_right ..),
    (le_max_right ..).trans (le_max_right ..), ?_⟩
  · dsimp [R]
    linarith [Real.sqrt_nonneg K]
  intro N Ω _ S ω s P hP G hgroups i j hij
  let U := bulkStrongComponent G i ∪ bulkStrongComponent G j
  obtain ⟨m, e, TG, _, hm, hmem, hTG0, hTG1, hTGN, hL, hC, hE, hG, hcls, hx, hv, _, _⟩ :=
    hgroups U ⟨i, j, rfl⟩
  have hi : i ∈ U := Finset.mem_union_left _ (by simp [bulkStrongComponent])
  have hj : j ∈ U := Finset.mem_union_right _ (by simp [bulkStrongComponent])
  obtain ⟨a, ha⟩ := (hmem i).1 hi
  obtain ⟨b, hb⟩ := (hmem j).1 hj
  have hsim : TG.sim a b := ⟨by simp [hcls], fun h => hij (ha ▸ hb ▸ congrArg e h)⟩
  have ht1 : TG.t₁ = P.t₁ := hTG1.trans hP.2.2.2.1.symm
  have hJ : TG.J = Icc 0 P.t₁ := by rw [GroupSystem.J, hTG0, ht1]
  have hx_a (u : ℝ) (hu : u ∈ Icc 0 TG.t₁) : TG.x a u = P.x i u := by
    rw [hx _ _ (hTG1 ▸ hu), ha]
  have hx_b (u : ℝ) (hu : u ∈ Icc 0 TG.t₁) : TG.x b u = P.x j u := by
    rw [hx _ _ (hTG1 ▸ hu), hb]
  have hv_a (u : ℝ) (hu : u ∈ Icc 0 TG.t₁) : TG.v a u = P.v i u := by
    rw [hv _ _ (hTG1 ▸ hu), ha]
  have hv_b (u : ℝ) (hu : u ∈ Icc 0 TG.t₁) : TG.v b u = P.v j u := by
    rw [hv _ _ (hTG1 ▸ hu), hb]
  have hr (t : ℝ) (ht : t ∈ Icc 0 TG.t₁) : TG.r a b t = P.r i j t := by
    simp only [GroupSystem.r, hx_a t ht, hx_b t ht]
  have hvel (t : ℝ) (ht : t ∈ Icc 0 TG.t₁) : TG.vRel a b t = P.vRel i j t := by
    change TG.toGroupSystem.vRel a b t = _
    simp only [GroupSystem.vRel, hv_a t ht, hv_b t ht]
  obtain ⟨hstate, _, hsep, _, _, hscale⟩ := hbulk m hm TG hL hG hC hE
  constructor
  · intro t ht
    have ht' := hJ.symm ▸ ht
    have hts := ht1.symm ▸ ht
    have hapos := hstate a t ht'
    have hbpos := hstate b t ht'
    have hh := hsep a b hsim t ht'
    rw [hTGN, hr t hts] at hh
    have hsr : (Real.sqrt (P.N * P.r i j t))⁻¹ ≤ Real.sqrt K := by
      rw [← Real.sqrt_inv]
      exact Real.sqrt_le_sqrt hh
    have hdist : P.r i j t ≤ ‖TG.x a t‖ + ‖TG.x b t‖ := by
      rw [← hr t hts]
      exact norm_sub_le _ _
    have hspeed : ‖P.vRel i j t‖ ≤ ‖TG.v a t‖ + ‖TG.v b t‖ := by
      rw [← hvel t hts]
      exact norm_sub_le _ _
    dsimp [R]
    linarith
  · intro Q hQ hmax
    have hscope : ∀ t ∈ TG.J, TG.qScale a b t ≤ Q := by
      intro t ht
      have ht' : t ∈ Icc 0 P.t₁ := hJ ▸ ht
      have hts := ht1.symm ▸ ht'
      change TG.toGroupSystem.qScale a b t ≤ Q
      change min 1 (TG.r a b t + ‖TG.vRel a b t‖ + (Real.sqrt (TG.N * TG.r a b t))⁻¹) ≤ Q
      rw [hTGN, hr t hts, hvel t hts]
      exact hmax t ht'
    have hI := hscale a b hsim TG.J measurableSet_Icc (subset_refl _) Q hQ hscope
    rw [hJ] at hI
    have heq : TG.I_int a b (Icc 0 P.t₁) = P.I_int i j (Icc 0 P.t₁) := by
      change TG.toGroupSystem.I_int a b _ = _
      unfold GroupSystem.I_int
      rw [hTGN]
      congr 1
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      change (TG.r a b t ^ 2)⁻¹ = _
      rw [hr t (ht1.symm ▸ ht)]
    exact heq ▸ hI.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hQ)

private noncomputable def localRetained {N : ℕ} (G : SimpleGraph (Fin N))
    (i j : Fin N) : Finset (Fin N) :=
  insert j (bulkStrongNeighbors G i)

private theorem localRetained_admissible {N K : ℕ} (G : SimpleGraph (Fin N))
    (hcomp : ∀ i, (bulkStrongComponent G i).card ≤ K)
    {i j : Fin N} (hij : i ≠ j) :
    IsBulkAdmissible G K i (localRetained G i j) ∧ (localRetained G i j).card ≤ K := by
  have hself : i ∈ bulkStrongComponent G i := by simp [bulkStrongComponent]
  have hsub : bulkStrongNeighbors G i ⊆ (bulkStrongComponent G i).erase i := by
    intro l hl
    have hal : G.Adj i l := (Finset.mem_filter.mp hl).2
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hal).symm,
      (mem_bulkStrongComponent G i l).mpr hal.reachable⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hself] at hcard
  have hret := (Finset.card_insert_le j (bulkStrongNeighbors G i))
  have hp : 0 < (bulkStrongComponent G i).card := Finset.card_pos.mpr ⟨_, hself⟩
  have hretK : (localRetained G i j).card ≤ K := by
    unfold localRetained
    have := hcomp i
    omega
  have hK : 0 < K := hp.trans_le (hcomp i)
  refine ⟨⟨?_, ?_, by omega⟩, hretK⟩
  · simp [localRetained, bulkStrongNeighbors, hij]
  · intro l hl
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)

private theorem localIncident_weight {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {B : VlasovBackground} {S : CharacteristicSample B N Ω} {ω : Ω} {s : ℝ}
    {P : GroupSystem N} (hP : IsPhysicalSystem B S ω s P) (hN3 : 3 ≤ N)
    {A₀ Tbar W : ℝ} (hA₀ : 0 < A₀) (hTbar : 0 < Tbar)
    (e : LocalEdge P) {i l : Fin N} (hi : i = e.left ∨ i = e.right)
    (hil : i ≠ l) (hl : l ≠ e.left ∧ l ≠ e.right)
    (hweight : ∀ f : LocalEdge P, e.Adj f → (f.omega B.T Tbar A₀).real univ ≤ W) :
    P.totalWeight i l B.T A₀ ≤ W := by
  have hN3P : 3 ≤ P.N := by rw [hP.2.2.2.2.1]; exact_mod_cast hN3
  have hs : P.t₁ ≤ B.T := hP.2.2.2.1 ▸ hP.2.1
  have hreal (f : LocalEdge P) :
      (f.omega B.T Tbar A₀).real univ = P.totalWeight f.left f.right B.T A₀ :=
    P.pulseWeightMeasure_real_univ _ _ hP.2.2.1 f.property.2
      (localPhysical_sep hP f.property.2.2) B.hT hTbar hA₀ hN3P hs
  rcases lt_or_gt_of_ne hil with h | h
  · let f : LocalEdge P := ⟨(i,l), h, localPhysical_sim hP hil⟩
    have hadj : e.Adj f := by
      refine ⟨?_, ?_⟩
      · intro hef
        have hh : e.right = l := congrArg LocalEdge.right hef
        exact hl.2 hh.symm
      · rcases hi with hi | hi
        · exact Or.inl hi.symm
        · exact Or.inr (Or.inr (Or.inl hi.symm))
    exact (hreal f).symm.le.trans (hweight f hadj)
  · let f : LocalEdge P := ⟨(l,i), h, localPhysical_sim hP hil.symm⟩
    have hadj : e.Adj f := by
      refine ⟨?_, ?_⟩
      · intro hef
        have hh : e.left = l := congrArg LocalEdge.left hef
        exact hl.1 hh.symm
      · rcases hi with hi | hi
        · exact Or.inr (Or.inl hi.symm)
        · exact Or.inr (Or.inr (Or.inr hi.symm))
    rw [P.totalWeight_symm i l]
    exact (hreal f).symm.le.trans (hweight f hadj)

set_option maxHeartbeats 1200000 in
/-- Eq. (otherprimitive), with the actual retained sets, actual physical
force primitives, and the individual time-measure masses of neighbors. -/
theorem localPairCorrection_of_bulk {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {B : VlasovBackground} {S : CharacteristicSample B N Ω} {ω : Ω} {s : ℝ}
    {P : GroupSystem N} (hP : IsPhysicalSystem B S ω s P)
    {β A₀ Tbar R W : ℝ} (hN3 : 3 ≤ N) (hA₀ : 0 < A₀) (hTbar : 0 < Tbar)
    {G : SimpleGraph (Fin N)}
    (hcomp : ∀ i, (bulkStrongComponent G i).card ≤ bulkK0 β)
    (hgroups : ∀ U : Finset (Fin N), IsUnionOfOneOrTwoStrongComponents G U →
      FormsBulkTestGroupOn B P s (bulkKStar β) U)
    (hrem : ∀ i A, IsBulkAdmissible G (bulkK0 β) i A → ∀ t ∈ Icc 0 s,
      ‖bulkRemainderIntegral B P i A t‖ ≤ R)
    (e : LocalEdge P) (hweight : ∀ f : LocalEdge P, e.Adj f →
      (f.omega B.T Tbar A₀).real univ ≤ W) {t : ℝ} (ht : t ∈ Icc 0 P.t₁) :
    ‖localPairCorrection B P e.left e.right t‖ ≤
      2 * R + (2 * (bulkK0 β : ℝ) * bulkTraceConst B β) *
        Real.sqrt (A₀ * Real.log P.N * W / P.N) := by
  let i := e.left
  let j := e.right
  let A := localRetained G i j
  let A' := localRetained G j i
  have hij : i ≠ j := e.property.2.2
  obtain ⟨hi, hAi⟩ := localRetained_admissible G hcomp hij
  obtain ⟨hj, hAj⟩ := localRetained_admissible G hcomp hij.symm
  have hji : j ∈ A := Finset.mem_insert_self _ _
  have hij' : i ∈ A' := Finset.mem_insert_self _ _
  have ht' : t ∈ Icc 0 s := hP.2.2.2.1 ▸ ht
  have hbound := local_pair_correction_bound hP hi.1 hj.1 hji hij' ht'
  have hN3P : 3 ≤ P.N := by rw [hP.2.2.2.2.1]; exact_mod_cast hN3
  have hLog := log_pos_of_three_le hN3P
  let cap := bulkTraceConst B β * Real.sqrt (A₀ * Real.log P.N * W / P.N)
  have hcap : 0 ≤ cap := mul_nonneg (bulkTraceConst_pos B β).le (Real.sqrt_nonneg _)
  have hind (r l : Fin N) (hr : r = i ∨ r = j) (hrl : r ≠ l) (hl : l ≠ i ∧ l ≠ j) :
      P.I_int r l (Icc 0 t) ≤ cap := by
    have hI := (localPair_trace_of_bulk hP hN3 hA₀ hgroups hrl ht).2
    have hw := localIncident_weight hP hN3 hA₀ hTbar e hr hrl hl hweight
    exact hI.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by positivity)) P.hN.le))
      (bulkTraceConst_pos B β).le)
  have hsum (r l : Fin N) (U : Finset (Fin N)) (hr : r = i ∨ r = j)
      (hU : r ∉ U) (hcard : U.card ≤ bulkK0 β)
      (hf : ∀ k ∈ U.erase l, k ≠ i ∧ k ≠ j) :
      (∑ k ∈ U.erase l, P.I_int r k (Icc 0 t)) ≤ (bulkK0 β : ℝ) * cap := by
    calc
      _ ≤ ∑ _ ∈ U.erase l, cap :=
        Finset.sum_le_sum fun k hk => hind r k hr
          (fun he => hU (he ▸ Finset.mem_of_mem_erase hk)) (hf k hk)
      _ = ((U.erase l).card : ℝ) * cap := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_erase_le.trans hcard) hcap
  have ha := hsum i j A (Or.inl rfl) hi.1 hAi fun k hk =>
    ⟨by rintro rfl; exact hi.1 (Finset.mem_of_mem_erase hk), (Finset.mem_erase.mp hk).1⟩
  have hb := hsum j i A' (Or.inr rfl) hj.1 hAj fun k hk =>
    ⟨(Finset.mem_erase.mp hk).1, by rintro rfl; exact hj.1 (Finset.mem_of_mem_erase hk)⟩
  have haR := hrem i A hi t ht'
  have hbR := hrem j A' hj t ht'
  change ‖localPairCorrection B P i j t‖ ≤ _
  refine hbound.trans ?_
  calc
    _ ≤ (R + (bulkK0 β : ℝ) * cap) + (R + (bulkK0 β : ℝ) * cap) :=
      add_le_add (add_le_add haR ha) (add_le_add hbR hb)
    _ = _ := by dsimp [cap]; ring

set_option maxHeartbeats 1000000 in
/-- Smallness on an occupied shell, deduced from the two bulk bounds
with explicit numerical thresholds. -/
theorem localPrimitive_of_bulk {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {B : VlasovBackground} {S : CharacteristicSample B N Ω} {ω : Ω} {s : ℝ}
    {P : GroupSystem N} (hP : IsPhysicalSystem B S ω s P)
    {β A₀ Tbar R ε : ℝ} (params : LocalTestParams)
    (hN3 : 3 ≤ N) (hA₀ : 0 < A₀) (hTbar : 0 < Tbar) (hε : 0 ≤ ε)
    {G : SimpleGraph (Fin N)}
    (hcomp : ∀ i, (bulkStrongComponent G i).card ≤ bulkK0 β)
    (hgroups : ∀ U : Finset (Fin N), IsUnionOfOneOrTwoStrongComponents G U →
      FormsBulkTestGroupOn B P s (bulkKStar β) U)
    (hrem : ∀ i A, IsBulkAdmissible G (bulkK0 β) i A → ∀ t ∈ Icc 0 s,
      ‖bulkRemainderIntegral B P i A t‖ ≤ R)
    (hR : 2 * R ≤ ε / 4 * P.N ^ (-(1 / 3 : ℝ)))
    (htrace : (2 * (bulkK0 β : ℝ) * bulkTraceConst B β) *
      Real.sqrt (A₀ * Real.log P.N * P.N ^ (-params.rho)) ≤ ε / 4)
    (e : LocalEdge P) (n : ℕ) (hne : (e.scaleWindow n).Nonempty)
    (hweight : ∀ f : LocalEdge P, e.Adj f → (f.omega B.T Tbar A₀).real univ ≤
      P.N ^ (1 - params.rho) * LocalEdge.dyadicScale n ^ 2)
    (t : ℝ) (ht : t ∈ Icc 0 P.t₁) :
    ‖localPairCorrection B P e.left e.right t‖ ≤ ε * (LocalEdge.dyadicScale n / 2) := by
  obtain ⟨u, hu⟩ := hne
  let q := LocalEdge.dyadicScale n
  have hq : 0 < q := by unfold q LocalEdge.dyadicScale; positivity
  have hs : 0 ≤ P.t₁ := hP.2.2.1 ▸ P.ht
  have hu' : min P.t₁ (max u 0) ∈ Icc 0 P.t₁ :=
    ⟨le_min hs (le_max_right ..), min_le_left ..⟩
  have hfloor := (localPair_trace_of_bulk hP hN3 hA₀ hgroups e.property.2.2 hu').1.trans hu.2
  have hrem' := hR.trans (mul_le_mul_of_nonneg_left hfloor (by positivity))
  have hcor := localPairCorrection_of_bulk hP hN3 hA₀ hTbar hcomp hgroups hrem e hweight ht
  have hN := P.hN
  have hN3P : 3 ≤ P.N := by rw [hP.2.2.2.2.1]; exact_mod_cast hN3
  have hLog := log_pos_of_three_le hN3P
  have hpow : P.N ^ (1 - params.rho) / P.N = P.N ^ (-params.rho) := by
    conv_lhs => arg 2; rw [← Real.rpow_one P.N]
    rw [← Real.rpow_sub hN]
    congr 1
    ring
  have hr : A₀ * Real.log P.N * (P.N ^ (1 - params.rho) * q ^ 2) / P.N =
      (A₀ * Real.log P.N * P.N ^ (-params.rho)) * q ^ 2 := by
    rw [← hpow]
    ring
  change _ ≤ ε * (q / 2)
  change _ ≤ 2 * R + (2 * (bulkK0 β : ℝ) * bulkTraceConst B β) *
      Real.sqrt (A₀ * Real.log P.N * (P.N ^ (1 - params.rho) * q ^ 2) / P.N) at hcor
  rw [hr, Real.sqrt_mul (by positivity), Real.sqrt_sq hq.le] at hcor
  have htr := mul_le_mul_of_nonneg_right htrace hq.le
  linarith only [hcor, hrem', htr]


private theorem local_exp_probeH {d : ℝ} (hd : 0 < d) :
    ∀ᶠ N : ℕ in atTop, Real.exp (1 / probeH N) ≤ (N : ℝ) ^ d := by
  have hlog : Tendsto (fun N : ℕ => probeLog N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop (max 2 (d⁻¹ ^ 5)),
    eventually_ge_atTop (3 : ℕ)] with N hL hN3
  have hN : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLp : 0 < probeLog N := by have := (le_max_left _ _).trans hL; linarith
  have hh : d⁻¹ ≤ (probeLog N) ^ (1 / 5 : ℝ) := by
    have hL' : d⁻¹ ^ 5 ≤ probeLog N := (le_max_right _ _).trans hL
    have h := Real.rpow_le_rpow (show 0 ≤ d⁻¹ ^ 5 by positivity) hL'
      (by norm_num : (0 : ℝ) ≤ 1/5)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hd.le),
      show ((5 : ℕ) : ℝ) * (1 / 5 : ℝ) = 1 by norm_num, Real.rpow_one] at h
  have hmul := mul_le_mul_of_nonneg_left hh
    (mul_nonneg hd.le (Real.rpow_nonneg hLp.le (4 / 5 : ℝ)))
  have h1 : (probeLog N) ^ (4 / 5 : ℝ) * (probeLog N) ^ (1 / 5 : ℝ) = probeLog N := by
    rw [← Real.rpow_add hLp]
    norm_num
  have h2 : 1 / probeH N = (probeLog N) ^ (4 / 5 : ℝ) := by
    unfold probeH
    rw [Real.rpow_neg hLp.le, one_div, inv_inv]
  calc
    _ ≤ Real.exp (d * probeLog N) := Real.exp_le_exp.mpr (by
      rw [h2]
      calc
        _ = (d * (probeLog N) ^ (4 / 5 : ℝ)) * d⁻¹ := by field_simp
        _ ≤ _ := hmul.trans_eq (by rw [mul_assoc, h1]))
    _ = _ := by rw [Real.rpow_def_of_pos hN]; unfold probeLog; ring_nf

set_option maxHeartbeats 1000000 in
private theorem local_remainder_eventually {C₁ γ ε : ℝ}
    (hC : 0 ≤ C₁) (hγ : γ < 1 / 6) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      2 * (C₁ * probeLog N * Real.sqrt (probeH N) * bulkRho N γ 1) ≤
        ε * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
  let d := (1 / 6 - γ) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  have hlog : Tendsto (fun N : ℕ => probeLog N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev := tendsto_natCast_atTop_atTop.eventually
    (eventually_log_mul_rpow_small (a := d) (K := 2 * C₁) (ε := ε) hd (by positivity) hε)
  filter_upwards [local_exp_probeH hd, hev, hlog.eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (3 : ℕ)] with N hExp hSmall hL hN3
  have hN : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLp : 0 < probeLog N := zero_lt_one.trans_le hL
  have hh₀ : 0 < probeH N := Real.rpow_pos_of_pos hLp _
  have hh₁ : probeH N ≤ 1 := by
    unfold probeH
    rw [Real.rpow_neg hLp.le, inv_le_one₀ (Real.rpow_pos_of_pos hLp _)]
    exact Real.one_le_rpow hL (by norm_num)
  have hh : Real.sqrt (probeH N) ≤ 1 := Real.sqrt_le_one.2 hh₁
  have heq : (N : ℝ) ^ (-(1 / 2 : ℝ) + γ) * (N : ℝ) ^ d =
      (N : ℝ) ^ (-d) * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
    rw [← Real.rpow_add hN, ← Real.rpow_add hN]
    congr 1
    dsimp [d]
    ring
  unfold bulkRho
  calc
    _ ≤ 2 * (C₁ * probeLog N * 1 *
        ((N : ℝ) ^ (-(1 / 2 : ℝ) + γ) * (N : ℝ) ^ d)) := by
      gcongr
    _ = (2 * C₁ * Real.log (N : ℝ) * (N : ℝ) ^ (-d)) * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
      rw [heq]; unfold probeLog; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hSmall (Real.rpow_nonneg hN.le _)

private theorem local_shellCount_eventually {a : ℝ} (ha : 0 < a) :
    ∀ᶠ N : ℝ in atTop, ((⌈Real.logb 2 N⌉₊ + 1 : ℕ) : ℝ) < N ^ a := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_log_lt_power ha (show 0 < (Real.log 2)⁻¹ + 2 by positivity),
    eventually_ge_atTop (3 : ℝ)] with N hbig hN
  have hL := one_lt_log_of_three_le hN
  have hL2 : 0 ≤ Real.logb 2 N := by rw [Real.logb]; positivity
  have hc := Nat.ceil_lt_add_one hL2
  calc
    _ ≤ Real.logb 2 N + 2 := by push_cast; linarith
    _ ≤ ((Real.log 2)⁻¹ + 2) * Real.log N := by
      rw [Real.logb]; linarith only [hL, show Real.log N / Real.log 2 =
        (Real.log 2)⁻¹ * Real.log N by ring]
    _ < _ := hbig

set_option maxHeartbeats 2000000 in
/-- The physical classification for large N under the conclusions of
the bulk proposition, with the exterior primitive hypothesis removed. -/
theorem firstThree_of_bulk (B : VlasovBackground)
    {β γ A₀ Tbar C₁ ε : ℝ} (params : LocalTestParams)
    (hγ : γ < 1/6) (hA : 0 < A₀) (hTbar : 0 < Tbar) (hC₁ : 0 ≤ C₁) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N → ∀ {Ω : Type*} [MeasurableSpace Ω]
    {S : CharacteristicSample B N Ω} {ω : Ω} {s : ℝ} {P : GroupSystem N},
    IsPhysicalSystem B S ω s P →
    (let G := bulkStrongGraph P B.T A₀ β
     (∀ i, (bulkStrongComponent G i).card ≤ bulkK0 β) ∧
     (∀ U, IsUnionOfOneOrTwoStrongComponents G U →
       FormsBulkTestGroupOn B P s (bulkKStar β) U) ∧
     (∀ i A, IsBulkAdmissible G (bulkK0 β) i A → ∀ t ∈ Icc 0 s,
       ‖bulkRemainderIntegral B P i A t‖ ≤
         C₁ * probeLog N * Real.sqrt (probeH N) * bulkRho N γ t)) →
    NoStrictFirstThree P params B.T Tbar A₀ →
    (∀ e f : LocalEdge P, e.Adj f →
      (e.omega B.T Tbar A₀).real univ * (f.omega B.T Tbar A₀).real univ ≤
        P.N ^ (1 + params.deltaStar)) →
    (∀ e : LocalEdge P, P.N ^ (2 * params.lam) ≤ (e.omega B.T Tbar A₀).real univ →
      e.IsolatedAtSpeed B ε) ∧
    (∀ e : LocalEdge P, e.IsolatedAtSpeed B ε ∨ (e.dStar Tbar).real univ ≤ P.N ^ (-params.a / 2) ∨
      ((e.omega B.T Tbar A₀).real univ ≤ P.N ^ (4 * params.sigma) ∧
        e.outsideMass B.T Tbar A₀ ≤ P.N ^ (-(1 / 1000 : ℝ)))) := by
  let K := 2 * (bulkK0 β : ℝ) * bulkTraceConst B β
  have hK : 0 ≤ K := by dsimp [K]; positivity [bulkTraceConst_pos B β]
  have hweak := local_remainder_eventually hC₁ hγ (show 0 < ε / 4 by positivity)
  have htrace := tendsto_natCast_atTop_atTop.eventually
    (eventually_log_mul_rpow_small (a := params.rho) (K := K ^ 2 * A₀)
      (ε := (ε / 4) ^ 2) params.rho_pos (by positivity) (by positivity))
  have hcountW := tendsto_natCast_atTop_atTop.eventually (local_shellCount_eventually params.hlam_pos)
  have hcountD := tendsto_natCast_atTop_atTop.eventually
    (local_shellCount_eventually (half_pos params.a_pos))
  have hevent := (eventually_ge_atTop (3 : ℕ)).and (hweak.and (htrace.and (hcountW.and hcountD)))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hevent
  refine ⟨N₀, ?_⟩
  intro N hlarge Ω _ S ω s P hP hbulk htest htree
  obtain ⟨hN3, hweak, htrace, hcountW, hcountD⟩ := hN₀ N hlarge
  obtain ⟨hcomp, hgroups, hrem⟩ := hbulk
  let G := bulkStrongGraph P B.T A₀ β
  let R := C₁ * probeLog N * Real.sqrt (probeH N) * bulkRho N γ 1
  have hPN := hP.2.2.2.2.1
  have hN3P : 3 ≤ P.N := by rw [hPN]; exact_mod_cast hN3
  have hL := log_pos_of_three_le hN3P
  have hh : 0 < probeH N := probeH_pos (by omega)
  have hrem' (i : Fin N) (A : Finset (Fin N)) (hA' : IsBulkAdmissible G (bulkK0 β) i A)
      (t : ℝ) (ht : t ∈ Icc 0 s) : ‖bulkRemainderIntegral B P i A t‖ ≤ R := by
    have ht1 := ht.2.trans (hP.2.1.trans B.hT_le_one)
    refine (hrem i A hA' t ht).trans ?_
    dsimp only [R, bulkRho]
    have hL' : 0 ≤ probeLog N := (probeLog_pos (by omega : 1 < N)).le
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ht1 hh.le))
        (Real.rpow_nonneg (by positivity) _)) (by positivity)
  have htr : K * Real.sqrt (A₀ * Real.log P.N * P.N ^ (-params.rho)) ≤ ε / 4 := by
    have hnn : 0 ≤ A₀ * Real.log P.N * P.N ^ (-params.rho) := by positivity [P.hN]
    have hsq : (K * Real.sqrt (A₀ * Real.log P.N * P.N ^ (-params.rho))) ^ 2 ≤ (ε / 4) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hnn, ← mul_assoc, ← mul_assoc, hPN]
      exact htrace
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq
  apply htest.classification hP.2.2.1 B.hT hN3P hε.le
    (by rw [hPN]; exact hcountW) (by rw [hPN]; exact hcountD.le) htree
  intro e n hne hw t ht
  exact localPrimitive_of_bulk hP params hN3 hA hTbar hε.le hcomp hgroups hrem'
    (by rw [hPN]; exact hweak) htr e n hne hw t ht


theorem localClassification_of_bulk_eventually (B : VlasovBackground)
    {β γ A₀ Tbar C₁ ε : ℝ} (params : LocalTestParams)
    (hγ : γ < 1/6) (hA : 0 < A₀) (hTbar : 0 < Tbar) (hC₁ : 0 ≤ C₁) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N → ∀ {Ω : Type*} [MeasurableSpace Ω]
    {S : CharacteristicSample B N Ω} {ω : Ω} {s : ℝ} {P : GroupSystem N},
    IsPhysicalSystem B S ω s P →
    (let G := bulkStrongGraph P B.T A₀ β
     (∀ i, (bulkStrongComponent G i).card ≤ bulkK0 β) ∧
     (∀ U, IsUnionOfOneOrTwoStrongComponents G U →
       FormsBulkTestGroupOn B P s (bulkKStar β) U) ∧
     (∀ i A, IsBulkAdmissible G (bulkK0 β) i A → ∀ t ∈ Icc 0 s,
       ‖bulkRemainderIntegral B P i A t‖ ≤
         C₁ * probeLog N * Real.sqrt (probeH N) * bulkRho N γ t)) →
    NoStrictPhysicalLocalTests P params B.T Tbar A₀ →
    (∀ e f : LocalEdge P, e.Adj f →
      (e.omega B.T Tbar A₀).real univ * (f.omega B.T Tbar A₀).real univ ≤
        P.N ^ (1 + params.deltaStar)) →
    (∀ e : LocalEdge P, P.N ^ (2 * params.lam) ≤ (e.omega B.T Tbar A₀).real univ →
      e.IsolatedAtSpeed B ε) ∧
    (∀ e : LocalEdge P, e.IsolatedAtSpeed B ε ∨ (e.dStar Tbar).real univ ≤ P.N ^ (-params.a / 2) ∨
      ((e.omega B.T Tbar A₀).real univ ≤ P.N ^ (4 * params.sigma) ∧
        e.outsideMass B.T Tbar A₀ ≤ P.N ^ (-(1 / 1000 : ℝ)))) := by
  obtain ⟨n,h⟩ := firstThree_of_bulk B (β := β) params hγ hA hTbar hC₁ hε
  refine ⟨n,?_⟩
  intro N hN Ω _ S ω s P hP hbulk htest
  exact h hN hP hbulk ⟨htest.weight,htest.slow,htest.spread⟩

set_option maxHeartbeats 1400000 in
/-- The heavy-edge conclusion of part (a), with the actual relative
force primitive bounded by the stated power of N. -/
theorem localHeavyCorrection_of_bulk_eventually (B : VlasovBackground)
    {β γ A₀ Tbar C₁ : ℝ} (params : LocalTestParams)
    (hγ : γ < 1/6) (hA : 0 < A₀) (hTbar : 0 < Tbar) (hC₁ : 0 ≤ C₁) :
    ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N → ∀ {Ω : Type*} [MeasurableSpace Ω]
    {S : CharacteristicSample B N Ω} {ω : Ω} {s : ℝ} {P : GroupSystem N},
    IsPhysicalSystem B S ω s P →
    (let G := bulkStrongGraph P B.T A₀ β
     (∀ i, (bulkStrongComponent G i).card ≤ bulkK0 β) ∧
     (∀ U, IsUnionOfOneOrTwoStrongComponents G U →
       FormsBulkTestGroupOn B P s (bulkKStar β) U) ∧
     (∀ i A, IsBulkAdmissible G (bulkK0 β) i A → ∀ t ∈ Icc 0 s,
       ‖bulkRemainderIntegral B P i A t‖ ≤
         C₁ * probeLog N * Real.sqrt (probeH N) * bulkRho N γ t)) →
    (∀ e f : LocalEdge P, e.Adj f →
      (e.omega B.T Tbar A₀).real univ * (f.omega B.T Tbar A₀).real univ ≤
        P.N ^ (1 + params.deltaStar)) →
    ∀ e : LocalEdge P, P.N ^ (7 / 10 : ℝ) < (e.omega B.T Tbar A₀).real univ →
      ∀ t ∈ Icc 0 P.t₁,
        ‖localPairCorrection B P e.left e.right t‖ ≤ P.N ^ (-(3 / 10 : ℝ)) := by
  let K := 2 * (bulkK0 β : ℝ) * bulkTraceConst B β
  have hK : 0 ≤ K := by dsimp [K]; positivity [bulkTraceConst_pos B β]
  have hdelta : params.deltaStar < 1/10 :=
    params.deltaStar_le_sigma.trans_lt (params.sigma_le_ten_neg10.trans_lt (by norm_num))
  have hweak := local_remainder_eventually hC₁ hγ (show 0 < (1/2 : ℝ) by norm_num)
  have htrace := tendsto_natCast_atTop_atTop.eventually
    (eventually_log_mul_rpow_small (a := 1 / 10 - params.deltaStar) (K := K ^ 2 * A₀)
      (ε := 1 / 4) (sub_pos.mpr hdelta) (by positivity) (by norm_num))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((eventually_ge_atTop (3 : ℕ)).and (hweak.and htrace))
  refine ⟨N₀, ?_⟩
  intro N hlarge Ω _ S ω s P hP hbulk htree e he t ht
  obtain ⟨hN3, hweak, htrace⟩ := hN₀ N hlarge
  obtain ⟨hcomp, hgroups, hrem⟩ := hbulk
  let G := bulkStrongGraph P B.T A₀ β
  let R := C₁ * probeLog N * Real.sqrt (probeH N) * bulkRho N γ 1
  have hPN := hP.2.2.2.2.1
  have hN3P : 3 ≤ P.N := by rw [hPN]; exact_mod_cast hN3
  have hN := P.hN
  have hN1 : 1 < P.N := by linarith
  have hL := log_pos_of_three_le hN3P
  have hh : 0 < probeH N := probeH_pos (by omega)
  have hL' : 0 ≤ probeLog N := (probeLog_pos (by omega : 1 < N)).le
  have hrem' (i : Fin N) (A : Finset (Fin N)) (hA' : IsBulkAdmissible G (bulkK0 β) i A)
      (t : ℝ) (ht : t ∈ Icc 0 s) : ‖bulkRemainderIntegral B P i A t‖ ≤ R := by
    have ht1 := ht.2.trans (hP.2.1.trans B.hT_le_one)
    refine (hrem i A hA' t ht).trans ?_
    dsimp only [R, bulkRho]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ht1 hh.le))
        (Real.rpow_nonneg (by positivity) _)) (by positivity)
  have hnb f (hf : e.Adj f) : (f.omega B.T Tbar A₀).real univ ≤
      P.N ^ (3 / 10 + params.deltaStar) :=
    local_neighbor_of_heavy hN1 he measureReal_nonneg (htree e f hf)
  have hcor := localPairCorrection_of_bulk hP hN3 hA hTbar hcomp hgroups hrem' e hnb ht
  have hR : 2 * R ≤ (1/2 : ℝ) * P.N ^ (-(3 / 10 : ℝ)) := by
    rw [hPN]
    exact hweak.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (by rw [← hPN]; exact hN1.le) (by norm_num)) (by norm_num))
  have heq : P.N ^ (3 / 10 + params.deltaStar) / P.N =
      P.N ^ (-(1 / 10 - params.deltaStar)) * P.N ^ (-(3 / 5 : ℝ)) := by
    calc
      _ = P.N ^ ((3 / 10 + params.deltaStar) - 1) := by
        conv_lhs => arg 2; rw [← Real.rpow_one P.N]
        rw [Real.rpow_sub hN]
      _ = _ := by rw [← Real.rpow_add hN]; congr 1; ring
  have htr : K * Real.sqrt (A₀ * Real.log P.N *
      P.N ^ (3 / 10 + params.deltaStar) / P.N) ≤ (1/2 : ℝ) * P.N ^ (-(3 / 10 : ℝ)) := by
    have harg : 0 ≤ A₀ * Real.log P.N * P.N ^ (3 / 10 + params.deltaStar) / P.N :=
      by positivity
    have hsq : (K * Real.sqrt (A₀ * Real.log P.N *
        P.N ^ (3 / 10 + params.deltaStar) / P.N)) ^ 2 ≤
        ((1/2 : ℝ) * P.N ^ (-(3 / 10 : ℝ))) ^ 2 := by
      rw [show (K * Real.sqrt (A₀ * Real.log P.N *
          P.N ^ (3 / 10 + params.deltaStar) / P.N)) ^ 2 =
          K ^ 2 * (Real.sqrt (A₀ * Real.log P.N *
          P.N ^ (3 / 10 + params.deltaStar) / P.N)) ^ 2 by ring,
        Real.sq_sqrt harg, mul_div_assoc, heq]
      have ht' : K ^ 2 * A₀ * Real.log P.N * P.N ^ (-(1 / 10 - params.deltaStar)) ≤ 1/4 := by
        rw [hPN]
        exact htrace
      have hp : (P.N ^ (-(3 / 10 : ℝ))) ^ (2 : ℕ) = P.N ^ (-(3 / 5 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
        norm_num
      calc
        _ = (K ^ 2 * A₀ * Real.log P.N * P.N ^ (-(1 / 10 - params.deltaStar))) *
            P.N ^ (-(3 / 5 : ℝ)) := by ring
        _ ≤ (1 / 4 : ℝ) * P.N ^ (-(3 / 5 : ℝ)) :=
          mul_le_mul_of_nonneg_right ht' (Real.rpow_nonneg hN.le _)
        _ = _ := by rw [← hp]; ring
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq
  change _ ≤ 2 * R + K * _ at hcor
  linarith only [hcor, hR, htr]

end CoulombR3.Section2
