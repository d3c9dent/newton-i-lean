import CoulombR3.Section2.RoughTwoEnds
open Set SimpleGraph Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace Sym2
namespace CoulombR3.Section2
open CoulombR3.Section1
universe u

set_option maxHeartbeats 2600000 in
theorem rough_fixed_two_ends {M : ℝ} (hm : 1 ≤ M) {a T R C A q : ℝ} (B : RoughSpatialField)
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
    ∀ (v w : X) (free : X → Prop) [DecidablePred free]
      (fixed : {x // ¬ free x} → RoughPin), v ≠ w → free v → free w →
    (∀ x y, (x = v ∧ y = w) ∨ (x = w ∧ y = v) →
      x ∉ (treePath Dtree htree root₀ y).support ∧
      ∃ hx, ¬ H.Adj (treeParent Dtree htree root₀ x hx) x) →
    ∀ E : Set (X → RoughPin), MeasurableSet E →
    let Z := roughOrbit Dtree htree root₀ B g h0 (fun _ => z)
    (∀ p ∈ E, (∀ t ∈ Icc (-a) T, ‖(Z p v t).2‖ ≤ C ∧ ‖(Z p w t).2‖ ≤ C) ∧
      ∃ t ∈ Icc 0 T, ‖(Z p v t).1 - (Z p w t).1‖ ≤ η) →
    Measure.pi (fun x : Subtype free => ν x) (roughPinSection free fixed E) ≤
      ENNReal.ofReal (N ^ (-roughD0)) * ENNReal.ofReal M ^ Fintype.card (Subtype free) := by
  classical
  let K := 8 * (257 * unitBallVolumeR3) * ((2+2*C)/(14/15))^2
  let J := 257 * unitBallVolumeR3 * R^2
  let L := A * ((T+a)*K + 4*J)
  have ha := HB.tbar_pos
  have ha' := zero_lt_one.trans_le hA
  have hk : 0 ≤ K := by unfold K; positivity [unitBallVolumeR3_nonneg]
  have hj : 0 ≤ J := by unfold J; positivity [unitBallVolumeR3_nonneg]
  have hl : 0 ≤ L := by unfold L; positivity
  have td : Tendsto roughDelta atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3000)
  filter_upwards [rough_long_cost_with_logs (2*L) 0 q 0 (by positivity) le_rfl,
    td.eventually (gt_mem_nhds (by positivity : (0:ℝ) < min 1 C⁻¹)),
    eventually_ge_atTop (1:ℝ)] with N h hsmall hN
  intro δ η D X _ _ Dt ht _ rt H matchH F hi hf g z ν _ m _ hν hdom
    l d free _ fixed hne fl fd ends E hmeas Z htest
  have hδ : 0 < δ := Real.rpow_pos_of_pos (zero_lt_one.trans_le hN) _
  have hη : 0 < η := mul_pos hC (Real.rpow_pos_of_pos hδ _)
  have hd1 : δ ≤ 1 := (lt_min_iff.mp hsmall).1.le
  have hd2 : C * δ ≤ 1 := by
    rw [mul_comm,← le_div_iff₀ hC,one_div]
    exact (lt_min_iff.mp hsmall).2.le
  have hη2 : η ≤ δ^2 := by
    have hh : δ^(150:ℝ) ≤ δ^3 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hδ hd1 (by norm_num)
    exact (mul_le_mul_of_nonneg_left hh hC.le).trans (by
      nlinarith [mul_le_mul_of_nonneg_right hd2 (sq_nonneg δ)])
  have hD : η ≤ δ := hη2.trans (by nlinarith)
  have hlog := Real.log_nonneg hN
  have hD0 : 0 ≤ D := by unfold D; positivity
  have cost : ENNReal.ofReal D * ENNReal.ofReal (T+a) * ENNReal.ofReal (K*(η/δ)) +
      ENNReal.ofReal D * ENNReal.ofReal (4*δ) * ENNReal.ofReal J ≤
      ENNReal.ofReal (L * Real.log N ^ q * δ) := by
    rw [← ENNReal.ofReal_mul hD0, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hD0, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hh : η/δ ≤ δ := (div_le_iff₀ hδ).mpr (by nlinarith)
    calc
      _ ≤ D * (T+a) * (K*δ) + D * (4*δ) * J := by gcongr
      _ = _ := by unfold D L; ring
  obtain ⟨hforce,hg,_⟩ := roughIncident_inputs Dt ht rt H F hi hf
  let α := fun _ : X => z
  let hit := fun v w => roughEndTest Dt ht rt g h0 α B E v w δ η
  have both (v w : X) (hor : (v = l ∧ w = d) ∨ (v = d ∧ w = l)) :
      MeasurableSet (hit v w) ∧ ∀ p, ν v {x | Function.update p v x ∈ hit v w} ≤
        ENNReal.ofReal (L * Real.log N ^ q * δ) := by
    obtain ⟨ho,hv,hn⟩ := ends v w hor
    have fix (p : X → RoughPin) (x : RoughPin) : g (Function.update p v x) = g p := by
      apply hforce
      intro y hy hh
      exact Function.update_of_ne (by rintro rfl; exact hn hh) _ _
    have aux := roughEndTest_bound Dt ht rt g h0 α HB hg hv (w := w) (by grind) ho fix
      hδ hη hD hC.le hR hmeas (fun p hp t ht' => by
        have hh := (htest p hp).1 t ht'
        rcases hor with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact hh
        · exact hh.symm)
      (ν v) (m v) (hdom v hv hn)
    exact ⟨aux.1,fun p => (aux.2 p).trans cost⟩
  let A₁ := hit (l) (d)
  let A₂ := hit (d) (l)
  have b₁ := both (l) (d) (.inl ⟨rfl,rfl⟩)
  have b₂ := both (d) (l) (.inr ⟨rfl,rfl⟩)
  have sub : E ⊆ A₁ ∪ A₂ := by
    intro p hp
    obtain ⟨t,ht',gap⟩ := (htest p hp).2
    by_cases h1 : δ ≤ |t - (p l).1|
    · exact Or.inl (Or.inl ⟨hp,t,ht',h1,le_rfl,gap⟩)
    by_cases h2 : δ ≤ |t - (p d).1|
    · exact Or.inr (Or.inl ⟨hp,t,ht',h2,le_rfl,by rw [norm_sub_rev] at gap; exact gap⟩)
    left
    right
    change |(p l).1 - (p d).1| ≤ 2*δ
    rw [abs_le]
    constructor <;> linarith [abs_lt.mp (lt_of_not_ge h1),abs_lt.mp (lt_of_not_ge h2)]
  have bound (x : Subtype free) :
      ∏ y ∈ Finset.univ.erase x, ν y.val univ ≤ ENNReal.ofReal M ^ Fintype.card (Subtype free) := by
    refine (Finset.prod_le_prod' (fun y _ => hν y.val)).trans ?_
    rw [Finset.prod_const]
    exact pow_le_pow_right₀ (ENNReal.one_le_ofReal.mpr hm) (Finset.card_le_univ _)
  have h1 := rough_path_charge ν free fixed ⟨l,fl⟩ b₁.1 b₁.2
  have h2 := rough_path_charge ν free fixed ⟨d,fd⟩ b₂.1 b₂.2
  have hs : roughPinSection free fixed E ⊆ roughPinSection free fixed A₁ ∪
      roughPinSection free fixed A₂ := fun _ hp => sub hp
  refine (measure_mono hs).trans ((measure_union_le _ _).trans ((add_le_add
    (h1.trans (mul_le_mul' le_rfl (bound ⟨l,fl⟩)))
    (h2.trans (mul_le_mul' le_rfl (bound ⟨d,fd⟩)))).trans ?_))
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  have he : δ ^ (1/2 : ℝ) ≤ N ^ (-roughD0) := by
    unfold δ roughDelta
    rw [← Real.rpow_mul (zero_le_one.trans hN)]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num [roughD0])
  exact le_trans (by ring_nf; exact le_rfl) (h.1.trans he)
end CoulombR3.Section2
