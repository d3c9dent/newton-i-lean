import CoulombR3.Section2.HardJoined
open Set MeasureTheory Filter
open scoped Interval
namespace CoulombR3.Section2.Repeat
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
theorem inverse_radius_of_bulk {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {B : VlasovBackground} {S : CharacteristicSample B N Ω} {ω : Ω} {s : ℝ}
    {P : GroupSystem N} (hP : IsPhysicalSystem B S ω s P)
    {β A₀ : ℝ} (hN3 : 3 ≤ N) (hA₀ : 0 < A₀)
    {G : SimpleGraph (Fin N)}
    (hgroups : ∀ U : Finset (Fin N), IsUnionOfOneOrTwoStrongComponents G U →
      FormsBulkTestGroupOn B P s (bulkKStar β) U)
    {i j : Fin N} (hij : i ≠ j) {t : ℝ} (ht : t ∈ Icc 0 P.t₁) :
    ((P.r i j t)⁻¹)^2 ≤ bulkTraceConst B β * A₀ * P.N * Real.log P.N *
      P.totalWeight i j B.T A₀ := by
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
  have htrace := (Classical.choose_spec (trace_bounds (bulkKStar β) B.L0 1 B.C0 B.Emax
    B.hL0 zero_le_one (lt_of_lt_of_le zero_lt_one B.hC0) B.hEmax)).2
  have hbnd := (htrace m hm TG hL hG hC hE (T := B.T) (A₀ := A₀) B.hT
    (ht1.le.trans hs) hA₀ hsim).1 t ht'
  have ht'' : t ∈ Icc 0 TG.t₁ := ht1.symm ▸ ht
  have he : TG.r a b t = P.r i j t := by
    change TG.toGroupSystem.r a b t = _
    simp only [GroupSystem.r,hx_a t ht'',hx_b t ht'']
  rw [he,hTGN] at hbnd
  exact hbnd.trans (mul_le_mul_of_nonneg_left hW
    (by positivity [bulkTraceConst_pos B β,log_pos_of_three_le hN3P,P.hN] :
      0 ≤ bulkTraceConst B β * A₀ * P.N * Real.log P.N))

set_option maxHeartbeats 2200000 in
theorem mixed_width_physical {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {B : ExtendedBackground} {S : CharacteristicSample B.toVlasovBackground N Ω} {ω : Ω} {s : ℝ}
    {P Q : GroupSystem N} (hP : IsPhysicalSystem B.toVlasovBackground S ω s P)
    {β A₀ K : ℝ} (hN3 : 3 ≤ N) (hA : 0 < A₀) (hk : 0 ≤ K)
    {G : SimpleGraph (Fin N)}
    (hg : ∀ U : Finset (Fin N), IsUnionOfOneOrTwoStrongComponents G U →
      FormsBulkTestGroupOn B.toVlasovBackground P s (bulkKStar β) U)
    (e : LocalEdge P) (f : LocalEdge Q) (F : PulseProfile Q f.left f.right)
    (heq : Q.N = P.N) (ht : Q.t₁ ≤ B.T)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ min P.t₁ Q.t₁) :
    let H := bulkTraceConst B.toVlasovBackground β
    let L := A₀ * Real.log P.N
    let D := min ((4 * F.C ^ 2 * F.Cq ^ 2)⁻¹) (((8 * F.C ^ 3) * F.qFactor)⁻¹)
    let w := Q.totalWeight f.left f.right B.T A₀
    let v := P.totalWeight e.left e.right B.T A₀
    (∫ t in a..b, (1 + |t-F.tau| / F.h) *
        secantKernel K P.N (radius f t) (radius e t)) ≤
      K * (H+1) / F.c * (1 + 2 * Real.log (1 + F.Q * Q.t₁ / F.p) / F.c) *
        Real.sqrt (L/D) * Real.sqrt (w * (L*v)) := by
  intro H L D w v
  have hn : 3 ≤ P.N := by rw [hP.2.2.2.2.1]; exact_mod_cast hN3
  have hn' : 3 ≤ Q.N := heq.symm ▸ hn
  have hN := P.hN
  have hl : 0 < L := mul_pos hA (log_pos_of_three_le hn)
  have hh : 0 < H := bulkTraceConst_pos _ _
  have hfq : 0 < F.Cq := zero_lt_one.trans_le F.hCq
  have hd : 0 < D := lt_min (by positivity [F.hC]) (by positivity [F.hC,F.qFactor_pos])
  have hs : b ≤ P.t₁ := hb.trans (min_le_left ..)
  have hq : b ≤ Q.t₁ := hb.trans (min_le_right ..)
  have hr := regular e hP.2.2.1 hs
  have hr' := regular f F.h0 hq
  have hsub : Icc a b ⊆ Icc 0 b := Icc_subset_Icc_left ha
  have hv : 0 ≤ v := by
    have ht' : P.t₁ ≤ B.T := hP.2.2.2.1 ▸ hP.2.1
    unfold v
    rw [← P.pulseWeightMeasure_real_univ e.left e.right hP.2.2.1 e.property.2
      (regular e hP.2.2.1 le_rfl).pos B.hT B.hTbar hA hn ht']
    exact measureReal_nonneg
  have hw : 0 ≤ w := by
    unfold w
    rw [← Q.pulseWeightMeasure_real_univ f.left f.right F.h0 F.hsim F.hsep B.hT B.hTbar hA hn' ht]
    exact measureReal_nonneg
  refine lemma_2_3_mixedpulse_width (r := radius f) (r' := radius e)
    (k := fun t => secantKernel K P.N (radius f t) (radius e t)) hN F.p_pos F.hQ F.hQ1 F.hc
    F.htau ⟨ha,hab.trans hq⟩ ⟨ha.trans hab,hq⟩ hab hk (by positivity) (by positivity)
    hw (mul_nonneg hl.le hv) F.r_cont (fun t h => (F.hr t h).1) (hr.cont.mono hsub)
    (fun t h => hr.pos t (hsub h)) (((continuous hN hr' hr K).mono hsub).intervalIntegrable_of_Icc hab)
    ?_ ?_ ?_ ?_
  · intro t h
    have := hr.pos t (hsub h)
    have := hr'.pos t (hsub h)
    unfold secantKernel
    field_simp
    exact le_of_eq (by ring)
  · intro t h
    have hu := inverse_radius_of_bulk hP hN3 hA hg e.property.2.2
      (show t ∈ Icc 0 P.t₁ from ⟨ha.trans h.1,h.2.trans hs⟩)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    refine hu.trans ?_
    change H * A₀ * P.N * Real.log P.N * v ≤ _
    rw [show H * A₀ * P.N * Real.log P.N * v = H * (P.N * (L*v)) by unfold L; ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  · have hu := (localPair_trace_of_bulk hP hN3 hA hg e.property.2.2
      (show P.t₁ ∈ Icc 0 P.t₁ from ⟨(ha.trans hab).trans hs,le_rfl⟩)).2
    rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc]
    have hi : ContinuousOn (fun t => (P.N*radius e t^2)⁻¹) (Icc 0 b) :=
      (continuousOn_const.mul (hr.cont.pow 2)).inv₀ fun t h =>
        (mul_pos hN (pow_pos (hr.pos t h) 2)).ne'
    refine (setIntegral_mono_set (hi.integrableOn_compact isCompact_Icc)
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall
        (fun t h => by positivity [hr.pos t h]))) (Eventually.of_forall hsub)).trans
      ((impulse_le e hP.2.2.1 hs).trans (hu.trans ?_))
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
  · have h := F.totalWeight_lower B.hT hA hn' ht
    unfold PulseProfile.Wscale pulseAmp at h
    rw [heq,one_div] at h
    change L⁻¹ * (D * (P.N * F.p^2 * F.Q^2)⁻¹) ≤ w at h
    rw [← div_eq_inv_mul,div_le_iff₀ hl] at h
    rw [div_mul_eq_mul_div,le_div_iff₀ hd,mul_comm _ D,mul_comm L]
    exact h
end CoulombR3.Section2.Repeat
