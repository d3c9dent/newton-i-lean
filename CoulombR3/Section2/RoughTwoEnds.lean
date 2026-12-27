import CoulombR3.Section2.RoughTerminalPair
open Set SimpleGraph Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace Sym2
namespace CoulombR3.Section2
open CoulombR3.Section1
universe u

set_option maxHeartbeats 2600000 in
theorem rough_two_ends_integral {M : ℝ} (hm : 1 ≤ M) {a T R C A q : ℝ} (B : RoughSpatialField)
    (HB : RoughShortField B a T) (h0 : 0 ∈ Icc (-a) T) (hT : 0 ≤ T) (hR : 0 < R)
    (hC : 0 < C) (hA : 1 ≤ A) (hq : 0 ≤ q)
    (hSym : ∀ t ∈ Icc (-a) T, ∀ z x y, ⟪B.spatial t z x, y⟫ = ⟪x, B.spatial t z y⟫)
    (hNeg : ∀ t ∈ interior (Icc (-a) 0), ∀ x, ContinuousAt (Function.uncurry B.spatial) (t,x))
    (hPos : ∀ t ∈ interior (Icc 0 T), ∀ x, ContinuousAt (Function.uncurry B.spatial) (t,x))
    {Q : Set PhasePoint} (hQ : MeasurableSet Q) (hQfin : (volume : Measure PhasePoint) Q < ⊤) :
    ∀ᶠ N : ℝ in atTop,
    let δ := roughDelta N
    let η := C * δ ^ (150 : ℝ)
    let D := A * Real.log N ^ q
    ∀ {X : Type u} [Fintype X] [DecidableEq X] (Dtree : SimpleGraph X) (htree : Dtree.IsTree) [DecidableRel Dtree.Adj]
      (root₀ : X) (P : SimpleGraph X) {r M₀ : ℕ}, 0 < r → FanPathBound P M₀ →
    ∀ chords : Finset (Sym2 X), (∀ e ∈ chords, IsPresentChord Dtree htree P e) →
    packK (2*r) M₀ ≤ chords.card →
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
    ∀ E : Set (X → RoughPin), MeasurableSet E →
    (∀ p ∈ E, ∀ x, (p x).1 ∈ Icc (-a) T ∧ ‖(p x).2.2‖ ≤ R ∧
      (roughArrayForest Dtree htree root₀ (g p) h0 ∅ p).vertexPhase B h0 (fun _ => z) x ∈ Q) →
    (∀ p ∈ E,
      let Y := fun x (t : Icc (-a) T) => B.transport ((g p).integrable x) ⟨0,h0⟩
        ((roughArrayForest Dtree htree root₀ (g p) h0 ∅ p).vertexPhase B h0 (fun _ => z) x) t
      (∀ x t, ‖(Y x t).2‖ ≤ C) ∧
      ∀ x y, s(x,y) ∈ chords → ∃ t : Icc 0 T,
        let t' : Icc (-a) T := ⟨t,h0.1.trans t.property.1,t.property.2⟩
        ‖(Y x t').1 - (Y y t').1‖ ≤ η) →
    ∀ (l d i j : Sym2 X → X) (Qe : Sym2 X → RoughPin → ℝ),
    let test := fun e => roughPathEvent Dtree htree root₀ B g h0 (fun _ => z)
      e (l e) (d e) (i e) (j e) (Qe e) T C C η
    (∀ e ∈ chords, chordCycleLen Dtree e ≤ 300 →
      let S := chordCycleVerts Dtree htree e
      Measurable (Qe e) ∧ (l e ∈ S ∧ d e ∈ S ∧ i e ∈ S ∧ j e ∈ S) ∧ E ⊆ test e ∧
      l e ≠ d e ∧
      ∀ v w, (v = l e ∧ w = d e) ∨ (v = d e ∧ w = l e) →
        roughPathPin Dtree htree root₀ e v ∧ v ∉ (treePath Dtree htree root₀ w).support ∧
        ∀ hv, ¬ H.Adj (treeParent Dtree htree root₀ v hv) v) →
    let n := Fintype.card X
    Measure.pi ν E ≤ (4 * ENNReal.ofReal M ^ 3)^n *
      ENNReal.ofReal (N ^ (-roughD0 * r)) := by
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
  filter_upwards [rough_incident_integral.{u} (qs := q) hl hm B h0 le_rfl hT hR hC hA hq
    hSym hNeg hPos hQ hQfin, td.eventually (gt_mem_nhds (by positivity : (0:ℝ) < min 1 C⁻¹)),
    eventually_ge_atTop (1:ℝ)] with N h hsmall hN
  intro δ η D X _ _ Dt ht _ rt P r m₀ hr fan chords hc hk' H matchH F hi hf g z ν _ m _ hν hdom
    E hE hsup hdyn l d i j Qe test htest
  refine h Dt ht rt P hr fan chords hc hk' H matchH F hi hf z ν m hν hdom E hE hsup hdyn
    l d i j Qe ?_
  intro e he hlen
  obtain ⟨hQe,hmem,hsub,hne,ends⟩ := htest e he hlen
  refine ⟨hQe,hmem,hsub,?_⟩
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
  have hmeas : MeasurableSet (test e) :=
    roughPathEvent_measurable Dt ht rt B g h0 α hg e _ _ _ _ hQe hT le_rfl C C η
  let hit := fun v w => roughEndTest Dt ht rt g h0 α B (test e) v w δ η
  have both (v w : X) (hor : (v = l e ∧ w = d e) ∨ (v = d e ∧ w = l e)) :
      MeasurableSet (hit v w) ∧ ∀ p, ν v {x | Function.update p v x ∈ hit v w} ≤
        ENNReal.ofReal (L * Real.log N ^ q * δ) := by
    obtain ⟨⟨hv',hv,_⟩,ho,hn⟩ := ends v w hor
    have hw : w ∈ chordCycleVerts Dt ht e := by
      rcases hor with ⟨_,rfl⟩ | ⟨_,rfl⟩
      · exact hmem.2.1
      · exact hmem.1
    have fix (p : X → RoughPin) (x : RoughPin) : g (Function.update p v x) = g p := by
      apply hforce
      intro y hy hh
      exact Function.update_of_ne (by rintro rfl; exact hn hy hh) _ _
    have aux := roughEndTest_bound Dt ht rt g h0 α HB hg hv (w := w) (by grind) ho fix
      hδ hη hD hC.le hR hmeas (fun p hp t ht' => ⟨hp.1 v hv' t ht',hp.1 w hw t ht'⟩)
      (ν v) (m v) (hdom v hv (hn hv))
    exact ⟨aux.1,fun p => (aux.2 p).trans cost⟩
  let A₁ := hit (l e) (d e)
  let A₂ := hit (d e) (l e)
  have b₁ := both (l e) (d e) (.inl ⟨rfl,rfl⟩)
  have b₂ := both (d e) (l e) (.inr ⟨rfl,rfl⟩)
  let free := roughPathPin Dt ht rt e
  let f := fun x : Subtype free => if x.val = l e then A₁ else if x.val = d e then A₂ else ∅
  refine ⟨f,?_,?_,?_⟩
  · intro p hp
    obtain ⟨t,ht',gap,_⟩ := hp.2.2
    have left : p ∈ A₁ → p ∈ ⋃ x, f x := by
      intro ha
      exact mem_iUnion.mpr ⟨⟨l e,(ends _ _ (.inl ⟨rfl,rfl⟩)).1⟩,by simpa [f] using ha⟩
    by_cases h1 : δ ≤ |t - (p (l e)).1|
    · exact left (Or.inl ⟨hp,t,ht',h1,le_rfl,gap⟩)
    by_cases h2 : δ ≤ |t - (p (d e)).1|
    · have hr' : p ∈ A₂ := Or.inl ⟨hp,t,ht',h2,le_rfl,by rw [norm_sub_rev] at gap; exact gap⟩
      exact mem_iUnion.mpr ⟨⟨d e,(ends _ _ (.inr ⟨rfl,rfl⟩)).1⟩,by simpa [f,hne.symm] using hr'⟩
    apply left
    right
    change |(p (l e)).1 - (p (d e)).1| ≤ 2*δ
    rw [abs_le]
    constructor <;> linarith [abs_lt.mp (lt_of_not_ge h1),abs_lt.mp (lt_of_not_ge h2)]
  · intro x
    unfold f
    split
    · exact b₁.1
    split
    · exact b₂.1
    exact MeasurableSet.empty
  · intro x p
    unfold f
    by_cases hx : x.val = l e
    · rw [hx,if_pos rfl]
      exact b₁.2 p
    simp only [hx,if_false]
    by_cases hy : x.val = d e
    · rw [hy,if_pos rfl]
      exact b₂.2 p
    simp [hy]
end CoulombR3.Section2
