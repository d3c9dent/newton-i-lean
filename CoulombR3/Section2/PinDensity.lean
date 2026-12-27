import CoulombR3.Section2.FreePin
open MeasureTheory Set Filter
open scoped ENNReal
namespace CoulombR3.Section2.FreePin
open CoulombR3.Section1
noncomputable section
set_option maxHeartbeats 1000000

def rho (s : ℝ) (x : R3) := ENNReal.ofReal ((max s ‖x‖ ^ 3)⁻¹)
def spatial (s D : ℝ) := ((volume : Measure R3).restrict (ball D)).withDensity (rho s)
def B (R : ℝ) := (1+R)*R
def Z (c R : ℝ) := unitBallVolumeR3 + K c (B R)

theorem spatial_bound {N c R : ℝ} (hn : 3 ≤ N) (hc : 0 < c) (hr : 1 ≤ R) (hs : c/N ≤ R) :
    spatial (c/N) (B R) univ ≤ ENNReal.ofReal (Z c R * Real.log N) := by
  have hN : 0 < N := by linarith
  have h := div_pos hc hN
  have hb : c/N ≤ B R := hs.trans (by unfold B; nlinarith)
  have sub : ball (B R) ⊆ Metric.ball (0:R3) (c/N) ∪ ann (c/N) (B R) := by
    intro x hx
    rcases lt_or_ge ‖x‖ (c/N) with h|h
    · exact Or.inl (by simpa using h)
    exact Or.inr ⟨h,by simpa [ball] using hx⟩
  rw [spatial, withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  apply (lintegral_mono' (Measure.restrict_mono sub le_rfl) (le_refl (rho (c/N)))).trans
  apply (lintegral_union_le _ _ _).trans
  rw [Z,add_mul, ENNReal.ofReal_add (mul_nonneg unitBallVolumeR3_nonneg
    (by linarith [one_lt_log_of_three_le hn])) (mul_nonneg (K_nn ..) (by linarith [one_lt_log_of_three_le hn]))]
  apply add_le_add
  · apply le_trans (b := ∫⁻ _ in Metric.ball (0:R3) (c/N), ENNReal.ofReal (((c/N)^3)⁻¹))
    · apply lintegral_mono
      intro x
      unfold rho
      apply ENNReal.ofReal_le_ofReal
      gcongr
      exact le_max_left .. 
    rw [setLIntegral_const,volume_ball_R3 _ h.le,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
        inv_mul_cancel₀ (by positivity),ENNReal.ofReal_one,one_mul]
    apply le_trans (b:=ENNReal.ofReal unitBallVolumeR3)
    · rw [unitBallVolumeR3, ENNReal.ofReal_toReal (measure_ball_lt_top.ne)]
    exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right unitBallVolumeR3_nonneg (one_lt_log_of_three_le hn).le)
  apply le_trans _ (cube hn hc (show 1 ≤ B R by unfold B; nlinarith) hb)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet (ann (c/N) (B R)) by unfold ann; measurability)] with x hx
  exact le_of_eq (by simp [rho,max_eq_right hx.1])

theorem shear_mp : MeasurePreserving shear (volume : Measure RoughPin) volume := by
  rw [Measure.volume_eq_prod ℝ (R3 × R3)]
  exact (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (g:=fun t z => Background.shear t z) (by unfold Function.uncurry Background.shear; fun_prop)
    (Eventually.of_forall fun t => (Background.shear_volume t).map_eq)

def P (c R T : ℝ) := R^2 * (2/T) + R * (2+|Real.log c|)^2
def G (a R : ℝ) := R * (1+R)^3 * (1+R/a)
theorem positive_point {N c R T r u : ℝ} (hn : 3 ≤ N) (hc : 0 < c)
    (hr : 1 ≤ R) (ht : 0 < T) (hs : c/N ≤ 1) (hx : c/N ≤ r) (hx' : r ≤ R)
    (hu : 0 < u) (hu' : u ≤ R) :
    (blockLen T N)⁻¹ * (r^2)⁻¹ + W N r u ≤
      P c R T * Real.log N ^ 2 * (r^3)⁻¹ * u⁻¹ := by
  have hN : 0 < N := by linarith
  have h := (div_pos hc hN).trans_le hx
  have hL := one_lt_log_of_three_le hn
  have hl : 0 < Real.log N := by linarith
  have hm := blockCount_pos hn
  have hm' : (blockCount N : ℝ) ≤ 2 * Real.log N ^ 2 := by
    unfold blockCount
    nlinarith [Nat.ceil_lt_add_one hl.le]
  obtain ⟨hq,h1,hv⟩ := q_bounds (N:=N) h hu.le hr hu'
  have low : c/N ≤ q N r u := le_min hs (by linarith [inv_nonneg.mpr (Real.sqrt_nonneg (N*r))])
  have log := Real.log_le_log (div_pos hc hN) low
  rw [Real.log_div hc.ne' hN.ne'] at log
  have hlo : 1+|Real.log (q N r u)| ≤ (2+|Real.log c|)*Real.log N := by
    rw [abs_of_nonpos (Real.log_nonpos hq.le h1)]
    nlinarith [neg_le_abs (Real.log c),abs_nonneg (Real.log c)]
  unfold P W
  rw [add_mul,add_mul,add_mul]
  apply add_le_add
  · unfold blockLen
    field_simp
    nlinarith [mul_le_mul hm' (mul_le_mul hx' hu' hu.le (by linarith)) (by positivity) (by positivity)]
  · field_simp
    have H := mul_le_mul (pow_le_pow_left₀ (by positivity) hlo 2) hv hu.le (by positivity)
    nlinarith


theorem negative_point {N a R s r u y : ℝ} (ha : 0 < a) (hr : 1 ≤ R)
    (hs : 0 < s) (hx : s ≤ r) (hx' : r ≤ R) (hu : 0 < u) (hu' : u ≤ R)
    (hy : y ≤ r + b a N r u * u) :
    y ≤ B R ∧ initial a N r u ≤ G a R * (max s y ^ 3)⁻¹ * u⁻¹ := by
  have h := hs.trans_le hx
  have hR : 0 < R := by linarith
  obtain ⟨hq,_,hv⟩ := q_bounds (N:=N) h hu.le hr hu'
  have hb : 0 < b a N r u := lt_min ha (div_pos h hq)
  have hb' : b a N r u * q N r u ≤ r := (le_div_iff₀ hq).mp (min_le_right ..)
  have hmax : max s y ≤ (1+R)*r := by
    have H := mul_le_mul_of_nonneg_left hv hb.le
    exact max_le (by nlinarith) (by nlinarith [mul_le_mul_of_nonneg_left hb' hR.le])
  have hmin : r ≤ (1+R/a) * b a N r u * q N r u := by
    unfold b
    rcases le_total a (r / q N r u) with h'|h'
    · rw [min_eq_left h',add_mul,one_mul,div_mul_cancel₀ _ ha.ne']
      have hqr : r ≤ R * q N r u := by
        unfold q
        rw [mul_min_of_nonneg _ _ hR.le,mul_one]
        apply le_min hx'
        exact (show r ≤ r+u+(Real.sqrt (N*r))⁻¹ by
          linarith [inv_nonneg.mpr (Real.sqrt_nonneg (N*r))]).trans (le_mul_of_one_le_left (by positivity) hr)
      nlinarith
    rw [min_eq_right h',mul_assoc,div_mul_cancel₀ _ hq.ne']
    exact le_mul_of_one_le_left h.le (by simp; positivity)
  refine ⟨(le_max_right _ _).trans (hmax.trans (mul_le_mul_of_nonneg_left hx' (by positivity))),?_⟩
  have hsy : 0 < max s y := lt_of_lt_of_le hs (le_max_left ..)
  unfold initial G
  field_simp
  have H := mul_le_mul (pow_le_pow_left₀ hsy.le hmax 3) hv hu.le (by positivity)
  have H' := mul_le_mul_of_nonneg_left hmin (show 0 ≤ (1+R)^3 * r^2 * R * q N r u by positivity)
  field_simp at H'
  linarith [mul_le_mul_of_nonneg_left H ha.le,mul_le_mul_of_nonneg_left H' (show 0 ≤ (1+R)^3 * r^2 * R * q N r u by positivity)]

def ref (a T R : ℝ) (m : Measure R3) :=
  ((volume : Measure ℝ).restrict (Icc (-a) T)).prod (m.prod (roughPinVelocityLaw R))
def box (a T R : ℝ) := Icc (-a) T ×ˢ (ball (B R) ×ˢ ball R)
def den (s : ℝ) (p : RoughPin) := rho s p.2.1 * ENNReal.ofReal ‖p.2.2‖⁻¹

theorem ref_eq (a T R s : ℝ) :
    ref a T R (spatial s (B R)) =
      ((volume : Measure RoughPin).restrict (box a T R)).withDensity (den s) := by
  unfold ref spatial roughPinVelocityLaw den box ball
  rw [prod_withDensity (by unfold rho; fun_prop) (by fun_prop),
      prod_withDensity_right (by unfold rho; fun_prop),
      Measure.prod_restrict,Measure.prod_restrict,
      Measure.volume_eq_prod ℝ (R3 × R3),Measure.volume_eq_prod R3 R3]

theorem compare {a T R s D : ℝ} {E : Set RoughPin} (he : MeasurableSet E)
    (g : RoughPin → RoughPin) (hg : MeasurePreserving g volume volume)
    (f : RoughPin → ℝ≥0∞) (h : ∀ p ∈ E, p.2.2 ≠ 0 →
      f p = 0 ∨ (g p ∈ box a T R ∧ f p ≤ ENNReal.ofReal D * den s (g p))) :
    (((volume : Measure RoughPin).restrict E).withDensity f).map g ≤
      ENNReal.ofReal D • ref a T R (spatial s (B R)) := by
  have hd : Measurable (den s) := by unfold den rho; fun_prop
  have hb : MeasurableSet (box a T R) := measurableSet_Icc.prod
    (Metric.isClosed_closedBall.measurableSet.prod Metric.isClosed_closedBall.measurableSet)
  have hz : ∀ᵐ p : RoughPin ∂volume, p.2.2 ≠ 0 := by
    rw [Measure.volume_eq_prod ℝ (R3 × R3),Measure.volume_eq_prod R3 R3]
    apply (Measure.ae_prod_iff_ae_ae (by measurability)).mpr
    filter_upwards with t
    apply (Measure.ae_prod_iff_ae_ae (by measurability)).mpr
    filter_upwards with x
    simp [ae_iff]
  apply Measure.le_iff.mpr
  intro U hu
  rw [Measure.map_apply hg.measurable hu,withDensity_apply _ (hg.measurable hu),
      Measure.restrict_restrict (hg.measurable hu),ref_eq,smul_apply,smul_eq_mul,
      withDensity_apply _ hu,Measure.restrict_restrict hu,
      ← hg.setLIntegral_comp_preimage (hu.inter hb) hd, ← lintegral_const_mul _ (show Measurable (fun p => den s (g p)) from hd.comp hg.measurable),
      ← lintegral_indicator ((hg.measurable hu).inter he),
      ← lintegral_indicator (hg.measurable (hu.inter hb))]
  apply lintegral_mono_ae
  filter_upwards [hz] with p hp
  by_cases hx : p ∈ g ⁻¹' U ∩ E
  · rw [indicator_of_mem hx]
    rcases h p hx.2 hp with h0 | ⟨h1,h2⟩
    · exact h0.le.trans (bot_le)
    rw [indicator_of_mem (show p ∈ g ⁻¹' (U ∩ box a T R) from ⟨hx.1,h1⟩)]
    exact h2
  rw [indicator_of_notMem hx]
  exact bot_le


theorem pos_dom {N c R a T : ℝ} (hn : 3 ≤ N) (hc : 0 < c) (hr : 1 ≤ R)
    (ht : 0 < T) (hs : c/N ≤ 1) {J : Set ℝ} (hj : MeasurableSet J) (hj' : J ⊆ Icc (-a) T) :
    pos N c R (blockLen T N) J ≤ ENNReal.ofReal (P c R T * Real.log N ^ 2) •
      ref a T R (spatial (c/N) (B R)) := by
  have eq : Prod.fst ⁻¹' J = J ×ˢ (univ : Set (R3 × R3)) := by ext; simp
  rw [pos,base,eq,← Measure.restrict_prod_eq_prod_univ,Measure.prod_restrict,
    ← Measure.volume_eq_prod R3 R3,← Measure.volume_eq_prod ℝ (R3 × R3)]
  apply le_trans (le_of_eq (Measure.map_id (μ:=_)).symm)
  apply compare (hj.prod (by unfold phase; measurability)) id (MeasurePreserving.id _)
  intro p hp hu
  have hx := hp.2.1
  have hx' := hp.2.2.1
  have hu' := hp.2.2.2
  right
  refine ⟨⟨hj' hp.1,?_,?_⟩,?_⟩
  · simpa [ball] using hx'.trans (show R ≤ B R by unfold B; nlinarith)
  · simpa [ball] using hu'
  simp only [den,rho,id,max_eq_right hx]
  have hR : 0 < R := by linarith
  unfold P
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (positive_point hn hc hr ht hs hx hx' (norm_pos_iff.mpr hu) hu')

theorem neg_dom {N c R a T : ℝ} (hn : 3 ≤ N) (hc : 0 < c) (hr : 1 ≤ R)
    (ht : 0 < T) (ha : 0 < a) :
    neg N c R a ≤ ENNReal.ofReal (G a R) • ref a T R (spatial (c/N) (B R)) := by
  have hN : 0 < N := by linarith
  have hR : 0 < R := by linarith
  rw [neg,base,← Measure.restrict_univ (μ:= (volume : Measure ℝ)),Measure.prod_restrict,
    ← Measure.volume_eq_prod R3 R3,← Measure.volume_eq_prod ℝ (R3 × R3)]
  apply compare (MeasurableSet.univ.prod (by unfold phase; measurability)) shear shear_mp
  intro p hp hu
  by_cases h : p.1 ∈ Icc (-b a N ‖p.2.1‖ ‖p.2.2‖) 0
  · rw [indicator_of_mem h]
    have hy : ‖p.2.1 + p.1 • p.2.2‖ ≤ ‖p.2.1‖ + b a N ‖p.2.1‖ ‖p.2.2‖ * ‖p.2.2‖ := by
      apply (norm_add_le ..).trans
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonpos h.2]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (neg_le.mp h.1) (norm_nonneg _))
    obtain ⟨hB,hD⟩ := negative_point ha hr (div_pos hc hN) hp.2.1 hp.2.2.1
      (norm_pos_iff.mpr hu) hp.2.2.2 hy
    right
    refine ⟨⟨⟨(neg_le_neg (min_le_left ..)).trans h.1,h.2.trans ht.le⟩,?_,?_⟩,?_⟩
    · simpa [ball,shear] using hB
    · simpa [ball,shear] using hp.2.2.2
    unfold den rho G
    rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hD
  exact Or.inl (indicator_of_notMem h _)


theorem normalize (μ : Measure R3) (h : μ univ ≠ ⊤) :
    ∃ m : Measure R3, IsProbabilityMeasure m ∧ μ = μ univ • m := by
  by_cases z : μ univ = 0
  · exact ⟨Measure.dirac 0,inferInstance,by rw [z,zero_smul]; exact Measure.measure_univ_eq_zero.mp z⟩
  refine ⟨(μ univ)⁻¹ • μ, ⟨by rw [smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel z h]⟩,?_⟩
  rw [smul_smul, ENNReal.mul_inv_cancel z h,one_smul]

theorem trunc_sub {N T a : ℝ} (hn : 3 ≤ N) (ht : 0 < T) (ha : 0 < a) (s : ℝ)
    {i : ℕ} (hi : i ∈ Finset.range (blockCount N)) :
    blockTrunc T N s (i+1) ⊆ Icc (-a) T := by
  intro t h
  have hl := blockLen_pos ht hn
  refine ⟨(neg_nonpos.mpr ha.le).trans h.2.1,h.1.2.trans ?_⟩
  have H : (↑(i+1 : ℕ) : ℝ) ≤ blockCount N := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
  exact (mul_le_mul_of_nonneg_right H hl.le).trans_eq (by
    unfold blockLen
    exact mul_div_cancel₀ _ (blockCount_pos hn).ne')

def Cden (c R a T A : ℝ) := 2 * (P c R T + G a R) * Z c R / A
theorem roughdensity {N c R a T A : ℝ} (hn : 3 ≤ N) (hc : 0 < c) (hr : 1 ≤ R)
    (ht : 0 < T) (ha : 0 < a) (hA : 0 < A) (hs : c/N ≤ 1) (s : ℝ) :
    ∃ m : Measure R3, IsProbabilityMeasure m ∧
      law N c R a T A s ≤ ENNReal.ofReal (Cden c R a T A * Real.log N ^ 3) • ref a T R m := by
  have hl := one_lt_log_of_three_le hn
  have hL : 0 < Real.log N := by linarith
  have hR : 0 < R := by linarith
  have hp : 0 ≤ P c R T := by unfold P; positivity
  have hg : 0 ≤ G a R := by unfold G; positivity
  have hz : 0 ≤ Z c R := add_nonneg unitBallVolumeR3_nonneg (K_nn ..)
  have hm : (blockCount N : ℝ) ≤ 2 * Real.log N := by
    unfold blockCount
    linarith [Nat.ceil_lt_add_one hL.le]
  let μ := spatial (c/N) (B R)
  have hμ := spatial_bound hn hc hr (hs.trans hr)
  obtain ⟨m,hprob,he⟩ := normalize μ (hμ.trans_lt ENNReal.ofReal_lt_top).ne
  let := hprob
  let : IsFiniteMeasure (roughPinVelocityLaw R) := ⟨(roughPinVelocityLaw_total hR).trans_lt ENNReal.ofReal_lt_top⟩
  have eq : ref a T R μ = μ univ • ref a T R m := by
    calc
      _ = ref a T R (μ univ • m) := congrArg (ref a T R) he
      _ = _ := by unfold ref; rw [Measure.prod_smul_left,Measure.prod_smul_right]
  refine ⟨m,hprob,Measure.le_iff.mpr ?_⟩
  intro U hu
  rw [law,sum_apply,smul_apply,smul_eq_mul]
  apply le_trans (b := ∑ _i ∈ Finset.range (blockCount N),
    ENNReal.ofReal ((A * Real.log N)⁻¹) * ((ENNReal.ofReal (P c R T * Real.log N ^ 2) +
      ENNReal.ofReal (G a R)) * ref a T R μ U))
  · apply Finset.sum_le_sum
    intro i hi
    rw [block,smul_apply,smul_eq_mul,add_apply,add_mul]
    apply mul_le_mul_right
    apply add_le_add
    · exact pos_dom hn hc hr ht hs (measurableSet_Icc.inter measurableSet_Icc) (trunc_sub hn ht ha s hi) U
    split
    · exact neg_dom hn hc hr ht ha U
    · simp
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,eq,smul_apply,smul_eq_mul,
    ← ENNReal.ofReal_natCast]
  simp only [← mul_assoc (G:=ℝ≥0∞)]
  apply mul_le_mul_left
  apply (mul_le_mul_right hμ _).trans
  repeat' first | rw [← ENNReal.ofReal_mul (by positivity)] | rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ 2 * Real.log N * (A * Real.log N)⁻¹ *
        (P c R T * Real.log N ^ 2 + G a R * Real.log N ^ 2) * (Z c R * Real.log N) := by
      have H : G a R ≤ G a R * Real.log N ^ 2 := le_mul_of_one_le_right hg (by nlinarith)
      gcongr
    _ = _ := by unfold Cden; field_simp


end
end CoulombR3.Section2.FreePin
