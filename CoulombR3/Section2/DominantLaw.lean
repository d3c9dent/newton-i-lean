import CoulombR3.Section2.DominantHalf
open Filter SimpleGraph Set MeasureTheory ProbabilityTheory
open scoped Classical
namespace CoulombR3.Section2
variable {V : Type} {G : SimpleGraph V} {m : ℕ}

/-- On a null stamp or unused coordinate the arbitrary probability law is immaterial. -/
noncomputable def timeLaw29 (μ : Measure ℝ) (s : Set ℝ) : Measure ℝ :=
  if μ s = 0 then Measure.dirac 0 else ProbabilityTheory.cond μ s

instance timeProb29 (μ : Measure ℝ) [IsFiniteMeasure μ] (s : Set ℝ) :
    IsProbabilityMeasure (timeLaw29 μ s) := by
  unfold timeLaw29
  split
  · infer_instance
  next h => exact cond_isProbabilityMeasure h

noncomputable def timeBad29 (μ : Sym2 V → Measure ℝ) (κ : Sym2 V → ℝ → Fin m)
    (E : Sym2 V → Set ℝ) (e : Sym2 V) (l : Fin m) :=
  (timeLaw29 (μ e) {t | κ e t = l}).real (E e)

lemma time_total29 (μ : Sym2 V → Measure ℝ) [∀ e, IsFiniteMeasure (μ e)]
    (κ : Sym2 V → ℝ → Fin m) (hm : ∀ e l, MeasurableSet {t | κ e t = l})
    (E : Sym2 V → Set ℝ) (he : ∀ e, MeasurableSet (E e)) (e : Sym2 V) :
    ∑ l, (μ e).real {t | κ e t = l} * timeBad29 μ κ E e l = (μ e).real (E e) := by
  let s := fun l => {t | κ e t = l}
  have eq : (⋃ l, s l ∩ E e) = E e := by ext; simp [s]
  have dis : Pairwise (Function.onFun Disjoint (fun l => s l ∩ E e)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun t hi hj => hij ((show κ e t = i from hi.1).symm.trans hj.1)
  have u := measureReal_iUnion_fintype (μ:=μ e) dis (fun l => (hm e l).inter (he e))
  rw [eq] at u
  rw [u]
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : μ e (s l) = 0
  · have z : μ e (s l ∩ E e) = 0 := measure_mono_null inter_subset_left h
    change (μ e).real (s l) * _ = _
    simp [measureReal_def,h,z]
  · change (μ e).real (s l) * (timeLaw29 (μ e) (s l)).real (E e) = _
    rw [timeLaw29,if_neg h,measureReal_def,measureReal_def,measureReal_def,
      cond_apply (show MeasurableSet (s l) from hm e l),ENNReal.toReal_mul,ENNReal.toReal_inv,
      ← mul_assoc,mul_inv_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨h,measure_ne_top _ _⟩),one_mul]

noncomputable def assigned29 [Fintype V] (μ : Sym2 V → Measure ℝ) [∀ e, IsFiniteMeasure (μ e)]
    (κ : Sym2 V → ℝ → Fin m) (E : Sym2 V → Set ℝ) (X : ConnStampedSubgraph G (Fin m)) :=
  let law := fun e => timeLaw29 (μ e) {t | X.1.stamp e = some (κ e t)}
  let allowed := fun e => if X.1.stamp e = none then (Set.univ : Set ℝ) else (E e)ᶜ
  (Measure.pi law).real (Set.pi Set.univ allowed)

lemma assigned_eq29 [Fintype V] (μ : Sym2 V → Measure ℝ) [∀ e, IsFiniteMeasure (μ e)]
    (κ : Sym2 V → ℝ → Fin m) (E : Sym2 V → Set ℝ) (he : ∀ e, MeasurableSet (E e))
    (X : ConnStampedSubgraph G (Fin m)) :
    assigned29 μ κ E X = clean29 (timeBad29 μ κ E) X := by
  unfold assigned29 clean29
  dsimp only
  rw [measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro e _
  rw [← measureReal_def]
  unfold bad29
  cases h : X.1.stamp e with
  | none => simp
  | some l =>
    simp only [reduceCtorEq,↓reduceIte,Option.some.injEq,measureReal_compl (he e)]
    simp [timeBad29,eq_comm]

/-- A selection cutoff independent of the large graph constant and the arm bound. -/
noncomputable def selectionCut29 (ε : ℝ) : ℝ := min 1 (ε / (600 * Real.log 2))

lemma selectionCut29_pos {ε : ℝ} (h : 0 < ε) : 0 < selectionCut29 ε :=
  lt_min zero_lt_one (by positivity [Real.log_pos (by norm_num : (1:ℝ) < 2)])

lemma selectionCut29_one (ε : ℝ) : selectionCut29 ε ≤ 1 := min_le_left ..

set_option maxHeartbeats 1600000 in

theorem proposition_2_9_selection_paper {K : ℕ} {δ α ε d : ℝ} (hk : 10 ≤ K) (hd : 0 < δ) (hu : δ < 1/10)
    (hp : 0 < α) (he : 0 < ε) (he' : ε < α/10) (k : ℕ)
    (hd1 : 0 < d) :
    let g := firstRank (K:=K) (by omega) δ (-30)
    let r := firstRank (K:=K) (by omega) δ (-64)
    α*(r:ℝ) < 1 →
    (∀ j < r, α < rankThreshold K δ j - rankThreshold K δ (j+1)) →
    ∀ᶠ B : ℝ in atTop, ∃ c₀ : ℝ, 0 < c₀ ∧ selectionCut29 ε ≤ c₀ ∧ ∀ c : ℝ, 0 < c → c < c₀ →
    ∀ᶠ N : ℝ in atTop,
    ∀ {U : Type} [Fintype U] {G : SimpleGraph U}
    [DecidableEq U] [DecidableRel G.Adj]
    (F : Finset (Sym2 U)), (F : Set (Sym2 U)) ⊆ G.edgeSet →
    ∀ (ζ : ℝ) {m : ℕ} (μ : Sym2 U → Measure ℝ) [∀ e, IsFiniteMeasure (μ e)]
      (κ : Sym2 U → ℝ → Fin m) (E : Sym2 U → Set ℝ),
    (∀ e l, MeasurableSet {t | κ e t = l}) → (∀ e, MeasurableSet (E e)) →
    (∀ e ∈ G.edgeSet, 0 < (μ e).real univ) →
    (∀ e ∈ G.edgeSet, (μ e).real (E e) ≤ N^(-d) * (μ e).real univ) →
    let M := N^ζ
    let w := fun e => if e ∈ G.edgeSet then (μ e).real univ else 1
    let wl := fun e l => if e ∈ G.edgeSet then (μ e).real {t | κ e t = l}
      else if κ e 0 = l then (1:ℝ) else 0
    let W := weightP (G:=G) M c B (Real.log N) w wl
    (∀ j ≤ r, rankSum F W j ≤ N ^ rankThreshold K δ j) →
    ∀ (A : G.Subgraph) (a s : ℕ → ℝ),
    ((∃ i ≤ r, A = ⊥ ∧ rankSum F W i = N ^ rankThreshold K δ i ∧
      a = plain29 i ∧ s = fun _ => N^(-4/(K:ℝ))) ∨
      (A.Connected ∧ A.edgeSet.ncard ≤ k ∧ seedRank29 F A ≤ r ∧
       N^(-2:ℝ) ≤ capFactor M w A * ∏ e ∈ (Set.toFinite A.edgeSet).toFinset, w e ∧
       a = tilt29 N α (seedRank29 F A) ∧ s = fun _ => N^(-4*α))) →
    let n := ⌊300*c*Real.log N⌋₊
    let T := cutoff29 N α ε (rankThreshold K δ)
    let Good : ConnStampedSubgraph G (Fin m) → Prop := fun H =>
      A ≤ H.1.sub ∧ stampedRank F H.1 < g ∧ graphSizeD c B (Real.log N) H.1 ≤ 100 ∧
      (∀ j ≤ r - stampedRank F H.1, extensionWeight F W n H j ≤ T (stampedRank F H.1) j) ∧
      (∀ e ∈ cyclicEdgesOutside A H, s (stampedRank F H.1) ≤ w e)
    1/2 ≤ ∑ H : ConnStampedSubgraph G (Fin m),
      if Good H then selectionMass F A r a W H * assigned29 μ κ E H else 0 := by

  intro g r har gap
  filter_upwards [eventually_ge_atTop 2,eventually_gt_atTop (404/d),
    large_square29 he (8*(k:ℝ)^2)] with B hb hbd hbk
  have hb' : 404/B < d := (div_lt_iff₀ (by linarith : 0 < B)).mpr
    (by linarith [(div_lt_iff₀ hd1).mp hbd])
  have log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨min 1 (ε/(600*Real.log 2)),lt_min one_pos (by positivity),le_rfl,?_⟩
  intro c hc hc0
  obtain ⟨hc1,hc2⟩ := lt_min_iff.mp hc0
  have hc' : 300*c*Real.log 2 < ε/2 := by
    linarith [(lt_div_iff₀ (by positivity : 0 < 600*Real.log 2)).mp hc2]
  filter_upwards [eventually_gt_atTop 1,retained_mass29 hk hd hu hp he he' k hb hb' hbk hc hc1.le
    hc' har gap (1/2) (by norm_num)] with N hn half
  intro U _ G _ _ F hf ζ m μ _ κ E hm hE hμ hbad M w wl W hz A a s fam n T Good
  have np : 0 < N := by linarith
  have hw : ∀ e, 0 < w e := by
    intro e
    unfold w; split
    next h => exact hμ e h
    next => exact one_pos
  have hw' : ∀ e l, 0 ≤ wl e l := by
    intro e l
    unfold wl; split
    · exact measureReal_nonneg
    · split <;> norm_num
  have hs : ∀ e, ∑ l, wl e l = w e := by
    intro e
    by_cases h : e ∈ G.edgeSet
    · simp only [wl,w,h,↓reduceIte]
      have dis : Pairwise (Function.onFun Disjoint (fun l => {t | κ e t = l})) := by
        intro i j hij
        exact Set.disjoint_left.mpr fun t hi hj => hij ((show κ e t = i from hi).symm.trans hj)
      rw [← measureReal_iUnion_fintype dis (hm e),show (⋃ l, {t | κ e t = l}) = univ by ext; simp]
    · simp [wl,w,h]
  let q := fun e l => if e ∈ G.edgeSet then timeBad29 μ κ E e l else 0
  have hq : ∀ e l, 0 ≤ q e l := by
    intro e l; unfold q; split; exact measureReal_nonneg; exact le_rfl
  have hq' : ∀ e l, q e l ≤ 1 := by
    intro e l; unfold q timeBad29; split
    · exact (measureReal_mono (subset_univ _)).trans (by simp)
    · exact zero_le_one
  have hbnd : ∀ e, ∑ l, wl e l * q e l ≤ N^(-d)*w e := by
    intro e
    by_cases h : e ∈ G.edgeSet
    · simp only [wl,q,w,h,↓reduceIte]
      rw [time_total29 μ κ hm E hE e]
      exact hbad e h
    · simp [wl,w,q,h]; positivity
  have result := half (G:=G) F hf M (Real.rpow_pos_of_pos np _) w hw wl hw' hs q hq hq' hbnd hz A a s fam
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at result
  refine result.trans (Finset.sum_le_sum ?_)
  intro X _
  change (if Good X then selectionMass F A r a W X * clean29 q X else 0) ≤ _
  rw [assigned_eq29 μ κ E hE]
  have eq : clean29 q X = clean29 (timeBad29 μ κ E) X := by
    apply Finset.prod_congr rfl
    intro e _
    by_cases h : e ∈ G.edgeSet
    · simp [bad29,q,h]
    · have miss : e ∉ X.1.sub.edgeSet := fun he => h (X.1.sub.edgeSet_subset he)
      simp [bad29,X.1.stamp_eq_none_of_not_mem miss]
  rw [eq]

end CoulombR3.Section2
