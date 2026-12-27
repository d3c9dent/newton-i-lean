import CoulombR3.Section2.RoughPriorTest
open Set SimpleGraph Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace Sym2
namespace CoulombR3.Section2
open CoulombR3.Section1
universe u

set_option maxHeartbeats 2600000 in
theorem rough_fixed_chain {M : ℝ} (hm : 1 ≤ M) {a T R C A q : ℝ} (B : RoughSpatialField)
    (HB : RoughShortField B a T) (h0 : 0 ∈ Icc (-a) T) (hT : 0 ≤ T) (hR : 0 < R)
    (hC : 0 < C) (hA : 1 ≤ A) (hq : 0 ≤ q) :
    ∀ᶠ N : ℝ in atTop,
    let δ := roughDelta N
    let η := C * δ ^ (150 : ℝ)
    let D := A * Real.log N ^ q
    ∀ {X : Type u} [Fintype X] [DecidableEq X] (Dtree : SimpleGraph X) (htree : Dtree.IsTree) [DecidableRel Dtree.Adj]
      (root₀ : X),
    ∀ (H : SimpleGraph X), (∀ {v x y}, H.Adj v x → H.Adj v y → x = y) →
    ∀ (F : X → RoughPin → ℝ → R3)
      (hi : ∀ x p, IntegrableOn (F x p) (Icc (-a) T)),
    (∀ x, Measurable (Function.uncurry (F x))) →
    let g := roughIncident Dtree htree root₀ H F hi
    ∀ (z : PhasePoint)
      (ν : X → Measure RoughPin) [∀ x, IsFiniteMeasure (ν x)]
      (m : X → Measure R3) [∀ x, IsProbabilityMeasure (m x)],
    (∀ x, ν x univ ≤ ENNReal.ofReal M) →
    (∀ x (hx : 0 < Dtree.dist root₀ x), ¬ H.Adj (treeParent Dtree htree root₀ x hx) x →
      ν x ≤ ENNReal.ofReal D •
        (((volume : Measure ℝ).restrict (Icc (-a) T)).prod ((m x).prod (roughPinVelocityLaw R)))) →
    ∀ (v w y : X) (free : X → Prop) [DecidablePred free]
      (fixed : {x // ¬ free x} → RoughPin), free v → free w →
    ∀ (hv : 0 < Dtree.dist root₀ v) (hw : 0 < Dtree.dist root₀ w),
    treeParent Dtree htree root₀ w hw = v →
    ¬ H.Adj (treeParent Dtree htree root₀ v hv) v → ¬ H.Adj v w →
    v ∉ (treePath Dtree htree root₀ y).support →
    w ∉ (treePath Dtree htree root₀ y).support →
    ∀ E : Set (X → RoughPin), MeasurableSet E →
    let Z := roughOrbit Dtree htree root₀ B g h0 (fun _ => z)
    (∀ p ∈ E, (p w).1 ∈ Icc (-a) T ∧ (∀ t ∈ Icc (-a) T, ‖(Z p y t).2‖ ≤ C ∧ ‖(Z p w t).2‖ ≤ C) ∧
      ∃ t ∈ Icc 0 T, ‖(Z p w t).1 - (Z p y t).1‖ ≤ η) →
    Measure.pi (fun x : Subtype free => ν x) (roughPinSection free fixed E) ≤
      ENNReal.ofReal (N ^ (-roughD0)) * ENNReal.ofReal M ^ Fintype.card (Subtype free) := by
  classical
  let K₁ : ℝ := 8 * (257 * unitBallVolumeR3) * ((2+2*C)/(14/15))^2
  let K₂ : ℝ := 8 * (257 * unitBallVolumeR3) * ((2+2*C)/(1/3))^2
  let K := K₁ + K₂
  let G := (Real.exp (max 1 B.lip * (T - (-a))))^2
  let J : ℝ := 257 * unitBallVolumeR3 * R^2
  let L := A * ((T+a)*K + 4*J)
  have ha := HB.tbar_pos
  have ha' := zero_lt_one.trans_le hA
  have hk₁ : 0 ≤ K₁ := by unfold K₁; positivity [unitBallVolumeR3_nonneg]
  have hk₂ : 0 ≤ K₂ := by unfold K₂; positivity [unitBallVolumeR3_nonneg]
  have hk : 0 ≤ K := add_nonneg hk₁ hk₂
  have hj : 0 ≤ J := by unfold J; positivity [unitBallVolumeR3_nonneg]
  have hl : 0 ≤ L := by unfold L; positivity
  have td : Tendsto roughDelta atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3000)
  filter_upwards [rough_long_cost_with_logs (2*L) 0 q 0 (by positivity) le_rfl,
    td.eventually (gt_mem_nhds (by positivity : (0:ℝ) < min 1 C⁻¹)),
    (td.pow 2).eventually (gt_mem_nhds (by norm_num : (0:ℝ)^2 < 1/2)),
    ((td.pow 2).const_mul G).eventually (gt_mem_nhds (by norm_num : G*(0:ℝ)^2 < 1/4)),
    eventually_ge_atTop (1:ℝ)] with N h hsmall hs2 hgs hN
  intro δ η D X _ _ Dt ht _ rt H matchH F hi hf g z ν _ m _ hν hdom
    v w y free _ fixed fv fw hv hw hpar hn hnw ho how E hmeas Z htest
  have hδ : 0 < δ := Real.rpow_pos_of_pos (zero_lt_one.trans_le hN) _
  have hη : 0 < η := mul_pos hC (Real.rpow_pos_of_pos hδ _)
  have hd1 : δ ≤ 1 := (lt_min_iff.mp hsmall).1.le
  have hd2 : C * δ ≤ 1 := by
    rw [mul_comm,← le_div_iff₀ hC,one_div]
    exact (lt_min_iff.mp hsmall).2.le
  have hη2 : η ≤ δ^4 := by
    have hh : δ^(150:ℝ) ≤ δ^5 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hδ hd1 (by norm_num)
    exact (mul_le_mul_of_nonneg_left hh hC.le).trans (by
      nlinarith [mul_le_mul_of_nonneg_right hd2 (show 0 ≤ δ^4 by positivity)])
  have hD : η ≤ δ^3 := hη2.trans (pow_le_pow_of_le_one hδ.le hd1 (by norm_num))
  have hd3 : δ^3 ≤ δ := by simpa using pow_le_pow_of_le_one hδ.le hd1 (show 1 ≤ 3 by decide)
  have hlog := Real.log_nonneg hN
  have hD0 : 0 ≤ D := by unfold D; positivity
  have cost (k d : ℝ) (hk0 : 0 ≤ k) (hkk : k ≤ K) (hd : d ≤ δ) (hd0 : 0 ≤ d) : ENNReal.ofReal D * ENNReal.ofReal (T+a) * ENNReal.ofReal (k*(η/δ^3)) +
      ENNReal.ofReal D * ENNReal.ofReal (4*d) * ENNReal.ofReal J ≤
      ENNReal.ofReal (L * Real.log N ^ q * δ) := by
    rw [← ENNReal.ofReal_mul hD0, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hD0, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hh : η/δ^3 ≤ δ := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    calc
      _ ≤ D * (T+a) * (K*δ) + D * (4*δ) * J := by gcongr
      _ = _ := by unfold D L; ring
  obtain ⟨hforce,hg,_⟩ := roughIncident_inputs Dt ht rt H F hi hf
  let α := fun _ : X => z
  have hne : v ≠ w := by
    have hp := (treeParent_spec Dt ht rt w hw).2
    rw [hpar] at hp
    rintro rfl
    omega
  have fix (i : X) (hi : 0 < Dt.dist rt i) (hn' : ¬ H.Adj (treeParent Dt ht rt i hi) i)
      (p : X → RoughPin) (x : RoughPin) : g (Function.update p i x) = g p := by
    apply hforce
    intro k hk hh
    exact Function.update_of_ne (by rintro rfl; exact hn' hh) _ _
  have hn' : ¬ H.Adj (treeParent Dt ht rt w hw) w := by rwa [hpar]
  have b₁ := roughEndTest_bound Dt ht rt g h0 α HB hg hw
    (w := y) (by rintro rfl; exact how (treePath Dt ht rt w).end_mem_support)
    how (fix w hw hn') (by positivity : 0 < δ^3) hη hD hC.le hR hmeas
    (fun p hp t ht' => ((htest p hp).2.1 t ht').symm) (ν w) (m w) (hdom w hw hn')
  have b₂ := roughPriorTest_bound Dt ht rt g h0 α HB hg hv hne hw hpar ho (fix v hv hn)
    hδ hη hD hC.le hR hmeas (fun p hp => (htest p hp).1)
    (fun p hp t ht' => ((htest p hp).2.1 t ht').symm) (ν v) (m v) (hdom v hv hn)
  let A₁ := roughEndTest Dt ht rt g h0 α B E w y (δ^3) η
  let A₂ := roughPriorTest Dt ht rt g h0 α B E v w y δ η
  have sub : E ⊆ A₁ ∪ A₂ := by
    intro p hp
    obtain ⟨t,ht',gap⟩ := (htest p hp).2.2
    by_cases h1 : δ^3 ≤ |t - (p w).1|
    · exact Or.inl (Or.inl ⟨hp,t,ht',h1,le_rfl,gap⟩)
    right
    by_cases h2 : |(p v).1 - (p w).1| ≤ 2*δ
    · exact Or.inr h2
    rw [abs_sub_comm] at h2
    obtain ⟨htv,hm,hg'⟩ := rough_short_successor_clock (a := (p v).1) hδ hs2.le hgs.le
      (by linarith : δ ≤ |(p w).1 - (p v).1|) (le_of_not_ge h1)
    exact Or.inl ⟨hp,t,ht',htv,max_le (sub_nonpos.mpr hm) (sub_nonpos.mpr hg'),gap⟩
  have bound (x : Subtype free) :
      ∏ y ∈ Finset.univ.erase x, ν y.val univ ≤ ENNReal.ofReal M ^ Fintype.card (Subtype free) := by
    refine (Finset.prod_le_prod' (fun y _ => hν y.val)).trans ?_
    rw [Finset.prod_const]
    exact pow_le_pow_right₀ (ENNReal.one_le_ofReal.mpr hm) (Finset.card_le_univ _)
  have h1 := rough_path_charge ν free fixed ⟨w,fw⟩ b₁.1 (fun p => (b₁.2 p).trans
    (cost K₁ (δ^3) hk₁ (le_add_of_nonneg_right hk₂) hd3 (by positivity)))
  have h2 := rough_path_charge ν free fixed ⟨v,fv⟩ b₂.1 (fun p => (b₂.2 p).trans
    (cost K₂ δ hk₂ (le_add_of_nonneg_left hk₁) le_rfl hδ.le))
  have hs : roughPinSection free fixed E ⊆ roughPinSection free fixed A₁ ∪
      roughPinSection free fixed A₂ := fun _ hp => sub hp
  refine (measure_mono hs).trans ((measure_union_le _ _).trans ((add_le_add
    (h1.trans (mul_le_mul' le_rfl (bound ⟨w,fw⟩)))
    (h2.trans (mul_le_mul' le_rfl (bound ⟨v,fv⟩)))).trans ?_))
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  have he : δ ^ (1/2 : ℝ) ≤ N ^ (-roughD0) := by
    unfold δ roughDelta
    rw [← Real.rpow_mul (zero_le_one.trans hN)]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num [roughD0])
  exact le_trans (by ring_nf; exact le_rfl) (h.1.trans he)
end CoulombR3.Section2
