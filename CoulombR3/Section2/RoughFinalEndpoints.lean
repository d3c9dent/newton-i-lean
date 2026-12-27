import CoulombR3.Section2.RoughGoodPipeline

/-! The endpoint integration on the final root coordinates. -/

open Set MeasureTheory
open scoped ENNReal BigOperators RealInnerProductSpace

namespace CoulombR3.Section2
open CoulombR3.Section1

/-- Read the chosen root coordinates separately from the remaining
roots, the time/position metadata, and the other pins. -/
def roughReadFinal {k : ℕ} {ι Extra Y Rest : Type*} (e : Fin k ⊕ Extra ≃ ι)
    (p : (ι → PhasePoint × Y) × Rest) :
    (Fin k → PhasePoint) × (Extra → PhasePoint) × (ι → Y) × Rest :=
  (fun i => (p.1 (e (.inl i))).1, (fun j => (p.1 (e (.inr j))).1),
    (fun i => (p.1 i).2), p.2)

theorem roughReadFinal_preserves {k : ℕ} {ι Extra Y Rest : Type*}
    [Fintype ι] [Fintype Extra] [MeasurableSpace Y] [MeasurableSpace Rest]
    (e : Fin k ⊕ Extra ≃ ι) (rootLaw : ι → Measure PhasePoint) (tags : ι → Measure Y)
    [∀ i, SigmaFinite (rootLaw i)] [∀ i, SigmaFinite (tags i)]
    (ν : Measure Rest) [SigmaFinite ν] :
    MeasurePreserving (roughReadFinal e)
      ((Measure.pi fun i => (rootLaw i).prod (tags i)).prod ν)
      ((Measure.pi fun i => rootLaw (e (.inl i))).prod
        ((Measure.pi fun j => rootLaw (e (.inr j))).prod ((Measure.pi tags).prod ν))) := by
  let M₁ := Measure.pi fun i => rootLaw (e (.inl i))
  let M₂ := Measure.pi fun j => rootLaw (e (.inr j))
  let M₃ := Measure.pi tags
  let P := Measure.pi rootLaw
  have hsplit := measurePreserving_arrowProdEquivProdArrow PhasePoint Y ι rootLaw tags
  have hre := MeasurePreserving.symm (MeasurableEquiv.piCongrLeft (fun _ => PhasePoint) e)
    (measurePreserving_piCongrLeft rootLaw e)
  have hroots := (measurePreserving_sumPiEquivProdPi (fun i => rootLaw (e i))).comp hre
  have h₁ := hsplit.prod (MeasurePreserving.id ν)
  have h₂ := measurePreserving_prodAssoc P M₃ ν
  have h₃ := hroots.prod (MeasurePreserving.id (M₃.prod ν))
  have h₄ := measurePreserving_prodAssoc M₁ M₂ (M₃.prod ν)
  exact h₄.comp (h₃.comp (h₂.comp h₁))

/-- The final root law may contain roots of components without a
designated test. Those roots are frozen and paid for by their total
phase volumes. The chosen roots pay the joint endpoint fiber cost. -/
theorem rough_final_conditioned {k : ℕ} {ι Extra Y Rest : Type*}
    [Fintype ι] [Fintype Extra] [MeasurableSpace Y] [MeasurableSpace Rest]
    (e : Fin k ⊕ Extra ≃ ι) (rootLaw : ι → Measure PhasePoint) (tags : ι → Measure Y)
    [∀ i, SigmaFinite (rootLaw i)] [∀ i, SigmaFinite (tags i)]
    (ν : Measure Rest) [SigmaFinite ν] (law : Measure ((ι → PhasePoint × Y) × Rest))
    (hLaw : law ≤ (Measure.pi fun i => (rootLaw i).prod (tags i)).prod ν)
    {E : Set ((Fin k → PhasePoint) × (Extra → PhasePoint) × (ι → Y) × Rest)}
    (hE : MeasurableSet E) {cost : ℝ≥0∞}
    (hfiber : ∀ y, (Measure.pi fun i => rootLaw (e (.inl i))) {x | (x,y) ∈ E} ≤ cost) :
    law (roughReadFinal e ⁻¹' E) ≤
      cost * ((∏ j : Extra, rootLaw (e (.inr j)) univ) * (∏ i, tags i univ) * ν univ) := by
  have hm := roughReadFinal_preserves e rootLaw tags ν
  refine (Measure.le_iff'.mp hLaw _).trans ?_
  rw [← Measure.map_apply hm.measurable hE, hm.map_eq, Measure.prod_apply_symm hE]
  refine (lintegral_mono hfiber).trans_eq ?_
  rw [lintegral_const]
  let P := Measure.pi fun j => rootLaw (e (.inr j))
  let M := Measure.pi tags
  have h₁ : (P.prod (M.prod ν)) univ = P univ * (M.prod ν) univ := by
    rw [show (univ : Set ((Extra → PhasePoint) × (ι → Y) × Rest)) = univ ×ˢ univ from univ_prod_univ.symm, Measure.prod_prod]
  have h₂ : (M.prod ν) univ = M univ * ν univ := by
    rw [show (univ : Set ((ι → Y) × Rest)) = univ ×ˢ univ from univ_prod_univ.symm, Measure.prod_prod]
  have hmass : (P.prod (M.prod ν)) univ =
      (∏ j, rootLaw (e (.inr j)) univ) * (∏ i, tags i univ) * ν univ := by
    rw [h₁,h₂,← mul_assoc]
    dsimp only [P,M]
    rw [Measure.pi_univ, Measure.pi_univ]
  exact congrArg (cost * ·) hmass

/-- The joint endpoint bound applies to sections of the actual forest
event. Opposing paths are frozen in each section since their roots are
different from every designated root. -/
theorem rough_retained_endpoints_fiber {k : ℕ} {V Y : Type*} [DecidableEq V]
    {a b T η C W : ℝ} (B : RoughSpatialField) (h0 : 0 ∈ Icc a b)
    (hSym : ∀ r ∈ Icc a b, ∀ z x y, ⟪B.spatial r z x, y⟫ = ⟪x, B.spatial r z y⟫)
    (hTb : T ≤ b) (hT : 0 ≤ T) (hη : 0 < η) (hC : 0 ≤ C) (hW : 0 ≤ W)
    (tree : Y → RoughRootedForest V a b) (centre opp : Fin k → V)
    (hroot : ∀ y, Function.Injective ((tree y).root ∘ centre))
    (hopp : ∀ y i j, (tree y).root (centre i) ≠ (tree y).root (opp j))
    (fixed : Y → V → PhasePoint) (gc gw : Fin k → ℝ → R3)
    (hc : ∀ i, IntegrableOn (gc i) (Icc a b)) (hw : ∀ i, IntegrableOn (gw i) (Icc a b))
    (μ : Fin k → Measure PhasePoint) [∀ i, IsFiniteMeasure (μ i)]
    (weight : Fin k → ℝ≥0∞) (hμ : ∀ i, μ i ≤ weight i • volume)
    {E : Set ((Fin k → PhasePoint) × Y)}
    (hE : ∀ q y, (q,y) ∈ E → let D := tree y
      let α := Function.extend (D.root ∘ centre) q (fixed y)
      ∀ i,
        (∀ t ∈ Icc 0 T, ‖(D.vertexAt B h0 (hc i) α (centre i) t).2‖ ≤ C) ∧
        (∀ u ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
          ‖(D.vertexAt B h0 (hc i) α (centre i) u).1 -
            (D.vertexAt B h0 (hc i) α (centre i) t).1‖ ≤ W * |u - t|) ∧
        (∀ u ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
          ‖(D.vertexAt B h0 (hw i) α (opp i) u).1 -
            (D.vertexAt B h0 (hw i) α (opp i) t).1‖ ≤ W * |u - t|) ∧
        ∃ t ∈ Icc 0 T, ‖(D.vertexAt B h0 (hc i) α (centre i) t).1 -
          (D.vertexAt B h0 (hw i) α (opp i) t).1‖ ≤ η) :
    ∀ y, Measure.pi μ {q | (q,y) ∈ E} ≤ ∏ i, weight i *
      ENNReal.ofReal ((T + η) * (1 + 2 * W) ^ 3 * C ^ 3 * unitBallVolumeR3 ^ 2 * η ^ 2) := by
  classical
  intro y
  let F := {q | (q,y) ∈ E}
  change Measure.pi μ F ≤ _
  rcases Set.eq_empty_or_nonempty F with he | ⟨q,hq⟩
  · simp [he]
  let D := tree y
  let α := Function.extend (D.root ∘ centre) q (fixed y)
  have hfrozen (i : Fin k) : α (D.root (opp i)) = fixed y (D.root (opp i)) :=
    Function.extend_apply' q (fixed y) _ (fun ⟨j, hj⟩ => hopp y j i hj)
  refine D.detached_group_product B h0 hSym hTb hT hη hC hW centre opp (hroot y)
    (hopp y) (fixed y) gc gw hc hw μ weight hμ ?_ ?_
  · intro i u hu t ht
    rw [← D.vertexAt_congr B h0 (hw i) u (hfrozen i),
      ← D.vertexAt_congr B h0 (hw i) t (hfrozen i)]
    exact (hE q y hq i).2.2.1 u hu t ht
  · intro p hp i
    have he := hE p y hp i
    exact ⟨he.1, he.2.1, he.2.2.2⟩

/-- A close encounter over a closed time interval is measurable.
Continuity in time identifies the minimum with the measurable
infimum of the fixed-time distances. -/
theorem rough_closeEncounter_measurable {Ω : Type*} [MeasurableSpace Ω]
    {T η : ℝ} (hT : 0 ≤ T) (hη : 0 ≤ η)
    (d : Ω → Icc 0 T → ℝ)
    (hm : ∀ t, Measurable (fun ω => d ω t))
    (hc : ∀ ω, Continuous (d ω)) (hn : ∀ ω t, 0 ≤ d ω t) :
    MeasurableSet {ω | ∃ t : Icc 0 T, d ω t ≤ η} := by
  letI : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0,le_rfl,hT⟩⟩
  let F (t : Icc 0 T) (ω : Ω) := ENNReal.ofReal (d ω t)
  have hme : Measurable (fun ω => ⨅ t, F t ω) := by
    have hh := measurable_iInf_of_upperSemicontinuous (f := F)
      (fun t => (hm t).ennreal_ofReal)
      (fun ω => (ENNReal.continuous_ofReal.comp (hc ω)).upperSemicontinuous)
    have he : (fun ω => ⨅ t, F t ω) = ⨅ t, F t := funext fun ω => iInf_apply.symm
    exact he.symm ▸ hh
  have he : {ω | ∃ t : Icc 0 T, d ω t ≤ η} =
      {ω | (⨅ t, F t ω) ≤ ENNReal.ofReal η} := by
    ext ω
    constructor
    · rintro ⟨t,ht⟩
      exact (iInf_le (fun t => F t ω) t).trans (ENNReal.ofReal_le_ofReal ht)
    · intro h
      obtain ⟨t, _, ht⟩ := (isCompact_univ : IsCompact (univ : Set (Icc (0 : ℝ) T))).exists_isMinOn
        Set.univ_nonempty (hc ω).continuousOn
      have ht' : F t ω ≤ ⨅ q, F q ω := le_iInf (fun q => ENNReal.ofReal_le_ofReal (ht (mem_univ q)))
      exact ⟨t, (ENNReal.ofReal_le_ofReal_iff hη).mp (ht'.trans h)⟩
  rw [he]
  exact measurableSet_le hme measurable_const

/-- The uniform Lipschitz restrictions in the endpoint estimate are
jointly measurable on the same closed time interval. -/
theorem rough_timeSpeed_measurable {Ω : Type*} [MeasurableSpace Ω]
    {T W : ℝ} (hW : 0 ≤ W) (Z : Ω → Icc (0 : ℝ) T → R3)
    (hm : ∀ t, Measurable (fun ω => Z ω t)) (hc : ∀ ω, Continuous (Z ω)) :
    MeasurableSet {ω | ∀ u t : Icc (0 : ℝ) T, ‖Z ω u - Z ω t‖ ≤ W * |(u : ℝ) - t|} := by
  let F (p : Icc (0 : ℝ) T × Icc (0 : ℝ) T) (ω : Ω) :=
    ENNReal.ofReal (‖Z ω p.1 - Z ω p.2‖ - W * |(p.1 : ℝ) - p.2|)
  have hf (p : Icc (0 : ℝ) T × Icc (0 : ℝ) T) : Measurable (F p) :=
    (((hm p.1).sub (hm p.2)).norm.sub measurable_const).ennreal_ofReal
  have hcont (ω : Ω) : Continuous (fun p => F p ω) := by
    unfold F
    have h₁ : Continuous (fun p : Icc (0 : ℝ) T × Icc (0 : ℝ) T =>
        ‖Z ω p.1 - Z ω p.2‖) := (((hc ω).comp continuous_fst).sub
          ((hc ω).comp continuous_snd)).norm
    have h₂ : Continuous (fun p : Icc (0 : ℝ) T × Icc (0 : ℝ) T =>
        W * |(p.1 : ℝ) - p.2|) := continuous_const.mul
          (((continuous_subtypeVal.comp continuous_fst).sub
            (continuous_subtypeVal.comp continuous_snd)).abs)
    exact ENNReal.continuous_ofReal.comp (h₁.sub h₂)
  have hme : Measurable (fun ω => ⨆ p, F p ω) := by
    have hh := measurable_iSup_of_lowerSemicontinuous hf (fun ω => (hcont ω).lowerSemicontinuous)
    have he : (fun ω => ⨆ p, F p ω) = ⨆ p, F p := funext fun ω => iSup_apply.symm
    exact he.symm ▸ hh
  have he : {ω | ∀ u t : Icc (0 : ℝ) T, ‖Z ω u - Z ω t‖ ≤ W * |(u : ℝ) - t|} =
      {ω | (⨆ p, F p ω) ≤ 0} := by
    ext ω
    simp only [mem_setOf_eq, iSup_le_iff]
    constructor
    · intro h p
      exact ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (h p.1 p.2)) |>.le
    · intro h u t
      exact sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp (le_antisymm (h (u,t)) bot_le))
  rw [he]
  exact measurableSet_le hme measurable_const

end CoulombR3.Section2
