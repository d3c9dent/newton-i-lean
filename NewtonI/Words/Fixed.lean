import NewtonI.Words.Configuration
import NewtonI.Words.Sigma

/- Adapted from CoulombR3.Section3.WordsWalk. Newton uses two local
centres and one full first moment per edge. -/
open MeasureTheory Set SimpleGraph CoulombR3.Section3
open scoped Classical ENNReal
namespace NewtonI.Words
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4200
variable {V : Type*} [DecidableEq V]

private lemma lintegral_biUnion_finset_le' {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset β) (t : β → Set α) (f : α → ℝ≥0∞) :
    (∫⁻ x in ⋃ i ∈ s, t i, f x ∂μ) ≤ ∑ i ∈ s, ∫⁻ x in t i, f x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (MeasureTheory.lintegral_union_le f (t a) _).trans (add_le_add le_rfl ih)

abbrev adjustedGap (D : Finset (Sym2 V)) (C : Centers (Sym2 V)) (t : D → ℝ) :=
  (∏ e ∈ D, (C.U e)^2) * sortedKeptGapProd D t

omit [DecidableEq V] in
lemma adjusted_nn (D : Finset (Sym2 V)) (C : Centers (Sym2 V)) (t : D → ℝ) :
    0 ≤ adjustedGap D C t := mul_nonneg (Finset.prod_nonneg fun _ _ => sq_nonneg _)
      (orderedGapProd_nonneg _)

variable [Fintype V]

theorem fixed_repetitions
    (D : Finset (Sym2 V)) (AllowedE : ∀ {l : ℕ}, (Fin l → Sym2 V) → Prop)
    (r : D → ℕ) (l : ℕ)
    (k : Sym2 V → ℝ → ℝ≥0∞) (hk : ∀ e, Measurable (k e))
    (C : Centers (Sym2 V)) (s : ℝ)
    (P : (D → ℝ) → Prop) (hP_meas : MeasurableSet {t : D → ℝ | P t})
    (hP_realized : ∀ (E : Fin l → Sym2 V) (K : D → Fin l),
      AllowedE E → IsValidRepConfig D r l E K →
      ∀ t ∈ strictOrderedSimplex s l, t ∈ nearRegion D C.τ E K → P (t ∘ K)) :
    fixedRepEdgeSum D AllowedE k s r l ≤
      (∏ e : D, (2 * moment k C s e) ^ (r e) / ((r e).factorial : ℝ≥0∞)) *
        ∫⁻ t in {t : D → ℝ | (∀ e, t e ∈ Set.Icc 0 s) ∧ P t},
          (∏ e : D, k e.val (t e)) * ENNReal.ofReal (adjustedGap D C t) := by
  unfold fixedRepEdgeSum
  -- Define the finite set of allowed valid `(E, K)` configurations for `(D, r, l)`
  let ValidPairs : Finset ((Fin l → Sym2 V) × (D → Fin l)) :=
    Finset.univ.filter fun p => AllowedE p.1 ∧ IsValidRepConfig D r l p.1 p.2
  -- Step 1: Bound each `edgeWordWeight k s E` by summing over `K` in `ValidPairs` on `strictOrderedSimplex s l ∩ nearRegion`
  have hstep1 :
      (∑ E ∈ (Finset.univ.filter fun E : Fin l → Sym2 V =>
          AllowedE E ∧ (∀ j, E j ∈ D) ∧ ∀ e : D, (Finset.univ.filter fun j => E j = e.val).card = r e + 1),
        edgeWordWeight k s E) ≤
      ∑ p ∈ ValidPairs,
        ∫⁻ t in strictOrderedSimplex s l ∩ nearRegion D C.τ p.1 p.2,
          (∏ j : Fin l, k (p.1 j) (t j)) * ENNReal.ofReal (orderedGapProd (List.ofFn t)) := by
    -- First replace `orderedSimplex s l` by `strictOrderedSimplex s l` (equal a.e.)
    have hae_simplex : (orderedSimplex s l : Set (Fin l → ℝ)) =ᵐ[volume] strictOrderedSimplex s l := by
      refine MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩
      · have hsub : orderedSimplex s l \ strictOrderedSimplex s l ⊆
            {t : Fin l → ℝ | ¬ Function.Injective t} := by
          intro t ⟨⟨hIcc, hmono⟩, hnot⟩ hinj
          exact hnot ⟨hIcc, fun a b hab =>
            lt_of_le_of_ne (hmono (le_of_lt hab)) (fun h => ne_of_lt hab (hinj h))⟩
        exact measure_mono_null hsub volume_not_injective_eq_zero
      · have : strictOrderedSimplex s l \ orderedSimplex s l = ∅ := by
          ext t
          simp only [Set.mem_sdiff, strictOrderedSimplex, orderedSimplex, Set.mem_ofPred_eq,
            Set.mem_empty_iff_false, iff_false, not_and]
          exact fun ⟨h1, h2⟩ h => h h1 h2.monotone
        rw [this, measure_empty]
    -- Partition `ValidPairs` by first coordinate `E`
    have hE_bound : ∀ E ∈ (Finset.univ.filter fun E : Fin l → Sym2 V =>
        AllowedE E ∧ (∀ j, E j ∈ D) ∧ ∀ e : D, (Finset.univ.filter fun j => E j = e.val).card = r e + 1),
        edgeWordWeight k s E ≤
          ∑ K ∈ (Finset.univ.filter fun K : D → Fin l => IsValidRepConfig D r l E K),
            ∫⁻ t in strictOrderedSimplex s l ∩ nearRegion D C.τ E K,
              (∏ j : Fin l, k (E j) (t j)) * ENNReal.ofReal (orderedGapProd (List.ofFn t)) := by
      intro E hE
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hE
      unfold edgeWordWeight
      rw [MeasureTheory.setLIntegral_congr hae_simplex]
      have hsurj : ∀ e ∈ D, ∃ j : Fin l, E j = e := by
        intro e he
        have hpos : 0 < (Finset.univ.filter fun j : Fin l => E j = e).card := by
          rw [hE.2.2 ⟨e, he⟩]; omega
        obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
        exact ⟨j, (Finset.mem_filter.mp hj).2⟩
      have hcov : strictOrderedSimplex s l ⊆
          ⋃ K ∈ (Finset.univ.filter fun K : D → Fin l => IsValidRepConfig D r l E K),
            (strictOrderedSimplex s l ∩ nearRegion D C.τ E K) := by
        intro t ht
        obtain ⟨K, hKE, hKnear⟩ := exists_nearRegion D C.τ E hsurj t
        refine Set.mem_biUnion ?_ ⟨ht, hKnear⟩
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, hE.2.1, hKE, fun e => ?_⟩
        have hcard_e := hE.2.2 e
        have herase : (Finset.univ.filter fun j : Fin l => E j = e.val ∧ j ≠ K e) =
            (Finset.univ.filter fun j : Fin l => E j = e.val).erase (K e) := by
          ext j; simp [and_comm]
        rw [herase, Finset.card_erase_of_mem (by simp [hKE e]), hcard_e]
        omega
      exact (MeasureTheory.lintegral_mono_set hcov).trans (lintegral_biUnion_finset_le' _ _ _)
    calc (∑ E ∈ (Finset.univ.filter fun E : Fin l → Sym2 V =>
            AllowedE E ∧ (∀ j, E j ∈ D) ∧ ∀ e : D, (Finset.univ.filter fun j => E j = e.val).card = r e + 1),
          edgeWordWeight k s E)
        ≤ ∑ E ∈ (Finset.univ.filter fun E : Fin l → Sym2 V =>
            AllowedE E ∧ (∀ j, E j ∈ D) ∧ ∀ e : D, (Finset.univ.filter fun j => E j = e.val).card = r e + 1),
          ∑ K ∈ (Finset.univ.filter fun K : D → Fin l => IsValidRepConfig D r l E K),
            ∫⁻ t in strictOrderedSimplex s l ∩ nearRegion D C.τ E K,
              (∏ j : Fin l, k (E j) (t j)) * ENNReal.ofReal (orderedGapProd (List.ofFn t)) :=
          Finset.sum_le_sum hE_bound
      _ ≤ ∑ p ∈ ValidPairs,
            ∫⁻ t in strictOrderedSimplex s l ∩ nearRegion D C.τ p.1 p.2,
              (∏ j : Fin l, k (p.1 j) (t j)) * ENNReal.ofReal (orderedGapProd (List.ofFn t)) := by
          rw [Finset.sum_sigma']
          have hinj : ∀ a ∈ (Finset.univ.filter fun E : Fin l → Sym2 V =>
              AllowedE E ∧ (∀ j, E j ∈ D) ∧ ∀ e : D, (Finset.univ.filter fun j => E j = e.val).card = r e + 1).sigma
              (fun E => Finset.univ.filter fun K : D → Fin l => IsValidRepConfig D r l E K),
              (a.1, a.2) ∈ ValidPairs := by
            intro a ha
            rw [Finset.mem_sigma] at ha
            simp only [ValidPairs, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
            exact ⟨ha.1.1, ha.2⟩
          rw [← Finset.sum_image (f := fun p : (Fin l → Sym2 V) × (D → Fin l) =>
            ∫⁻ t in strictOrderedSimplex s l ∩ nearRegion D C.τ p.1 p.2,
              (∏ j : Fin l, k (p.1 j) (t j)) * ENNReal.ofReal (orderedGapProd (List.ofFn t)))
            (g := fun a : Σ _ : Fin l → Sym2 V, D → Fin l => (a.1, a.2))
            (fun ⟨e₁, k₁⟩ _ ⟨e₂, k₂⟩ _ hEq => by cases hEq; rfl)]
          exact Finset.sum_le_sum_of_subset fun p hp => by
            rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
            exact hinj a ha
  -- Step 2: Push each `(E, K)` integral into `RepIdx D r → ℝ` using `repConfigEquiv`,
  -- apply `lagword_of_repConfig`, and sum over pairwise-disjoint images!
  let G_y : (RepIdx D r → ℝ) → ℝ≥0∞ := fun y =>
    ((∏ e : D, k e.val (y (Sum.inl e))) *
      ENNReal.ofReal (adjustedGap D C (fun e => y (Sum.inl e)))) *
    ∏ e : D, ∏ a : Fin (r e),
      (ENNReal.ofReal (2 * (C.d e.val (y (Sum.inr ⟨e, a⟩)))) * k e.val (y (Sum.inr ⟨e, a⟩)))
  let GoodY : Set (RepIdx D r → ℝ) :=
    {y | (∀ e : D, y (Sum.inl e) ∈ Set.Icc 0 s) ∧ P (fun e => y (Sum.inl e)) ∧
         (∀ e : D, (fun a : Fin (r e) => y (Sum.inr ⟨e, a⟩)) ∈ strictOrderedSimplex s (r e))}
  let imgSet : ∀ p : (Fin l → Sym2 V) × (D → Fin l), IsValidRepConfig D r l p.1 p.2 →
      Set (RepIdx D r → ℝ) := fun p hp =>
    (MeasurableEquiv.piCongrLeft (fun _ : Fin l => ℝ) (repConfigEquiv hp)) ⁻¹'
      (strictOrderedSimplex s l ∩ nearRegion D C.τ p.1 p.2)
  have himg_meas : ∀ (p : (Fin l → Sym2 V) × (D → Fin l)) (hp : IsValidRepConfig D r l p.1 p.2),
      MeasurableSet (imgSet p hp) := fun p hp =>
    ((strictOrderedSimplex_measurableSet s l).inter (nearRegion_measurableSet D C.τ p.1 p.2)).preimage
      (MeasurableEquiv.piCongrLeft _ (repConfigEquiv hp)).measurable
  have himg_sub : ∀ (p : (Fin l → Sym2 V) × (D → Fin l)) (hall : AllowedE p.1)
      (hp : IsValidRepConfig D r l p.1 p.2),
      imgSet p hp ⊆ GoodY := by
    intro p hall hp y hy
    rcases hy with ⟨⟨hIcc, hstrict⟩, hnear⟩
    refine ⟨?_, ?_, ?_⟩
    · intro e
      have := hIcc (repConfigEquiv hp (Sum.inl e))
      simpa [MeasurableEquiv.piCongrLeft] using this
    · have hP := hP_realized p.1 p.2 hall hp _ ⟨hIcc, hstrict⟩ hnear
      have heq : (MeasurableEquiv.piCongrLeft (fun _ : Fin l => ℝ) (repConfigEquiv hp) y) ∘ p.2 =
          fun e => y (Sum.inl e) := by
        funext e
        change (MeasurableEquiv.piCongrLeft (fun _ : Fin l => ℝ) (repConfigEquiv hp) y)
          (repConfigEquiv hp (Sum.inl e)) = y (Sum.inl e)
        simp [MeasurableEquiv.piCongrLeft]
      rwa [heq] at hP
    · intro e
      refine ⟨fun a => by
        have := hIcc (repConfigEquiv hp (Sum.inr ⟨e, a⟩))
        simpa [MeasurableEquiv.piCongrLeft] using this, ?_⟩
      intro a₁ a₂ hlt
      have h1 := hstrict (repConfigEquiv_inr_strictMono hp e hlt)
      simpa [MeasurableEquiv.piCongrLeft] using h1
  have himg_disj : Set.Pairwise (ValidPairs : Set _) (fun p₁ p₂ =>
      Disjoint
        (if h₁ : IsValidRepConfig D r l p₁.1 p₁.2 then imgSet p₁ h₁ else ∅)
        (if h₂ : IsValidRepConfig D r l p₂.1 p₂.2 then imgSet p₂ h₂ else ∅)) := by
    intro p₁ hp₁ p₂ hp₂ hne
    have h₁ : IsValidRepConfig D r l p₁.1 p₁.2 := (Finset.mem_filter.mp hp₁).2.2
    have h₂ : IsValidRepConfig D r l p₂.1 p₂.2 := (Finset.mem_filter.mp hp₂).2.2
    simp only [h₁, h₂, ↓reduceDIte]
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    let t₁ := MeasurableEquiv.piCongrLeft (fun _ : Fin l => ℝ) (repConfigEquiv h₁) y
    let t₂ := MeasurableEquiv.piCongrLeft (fun _ : Fin l => ℝ) (repConfigEquiv h₂) y
    have ht₁ : StrictMono t₁ := hy₁.1.2
    have ht₂ : StrictMono t₂ := hy₂.1.2
    have hEq : t₁ ∘ repConfigEquiv h₁ = t₂ ∘ repConfigEquiv h₂ := by
      ext x; simp [t₁, t₂, MeasurableEquiv.piCongrLeft]
    obtain ⟨hE, hK, _⟩ := repConfig_merging_injective h₁ h₂ ht₁ ht₂ hEq
    exact hne (Prod.ext hE hK)
  have hterm_push : ∀ p ∈ ValidPairs,
      (∫⁻ t in strictOrderedSimplex s l ∩ nearRegion D C.τ p.1 p.2,
          (∏ j : Fin l, k (p.1 j) (t j)) * ENNReal.ofReal (orderedGapProd (List.ofFn t))) ≤
      ∫⁻ y in (if hp : IsValidRepConfig D r l p.1 p.2 then imgSet p hp else ∅), G_y y := by
    intro p hp
    have hvalid : IsValidRepConfig D r l p.1 p.2 := (Finset.mem_filter.mp hp).2.2
    simp only [hvalid, ↓reduceDIte]
    let eRep := repConfigEquiv hvalid
    have hmp := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin l => ℝ) eRep
    -- Push forward via `eRep.symm`
    have hpoint : ∀ t ∈ strictOrderedSimplex s l ∩ nearRegion D C.τ p.1 p.2,
        (∏ j : Fin l, k (p.1 j) (t j)) * ENNReal.ofReal (orderedGapProd (List.ofFn t)) ≤
          G_y (t ∘ eRep) := by
      intro t ⟨⟨_, ht_strict⟩, ht_near⟩
      have hlag := two_center_deletion hvalid C ht_strict ht_near
      change _ ≤ adjustedGap D C (t ∘ p.2) * _ at hlag
      have hgap_nn : 0 ≤ adjustedGap D C (t ∘ p.2) := by
        exact adjusted_nn D C _
      have hofReal : ENNReal.ofReal (orderedGapProd (List.ofFn t)) ≤
          ENNReal.ofReal (adjustedGap D C (t ∘ p.2)) *
            ∏ e : D, ∏ a : Fin (r e), ENNReal.ofReal (2 * (C.d e.val (t (eRep (Sum.inr ⟨e, a⟩))))) := by
        refine (ENNReal.ofReal_le_ofReal hlag).trans ?_
        rw [ENNReal.ofReal_mul hgap_nn,
          ENNReal.ofReal_prod_of_nonneg (fun e _ => Finset.prod_nonneg fun a _ => mul_nonneg (by norm_num) (C.dn _ _))]
        refine le_of_eq (congrArg _ (Finset.prod_congr rfl fun e _ => ?_))
        exact ENNReal.ofReal_prod_of_nonneg (fun a _ => mul_nonneg (by norm_num) (C.dn _ _))
      have hk_split : (∏ j : Fin l, k (p.1 j) (t j)) =
          (∏ e : D, k e.val (t (eRep (Sum.inl e)))) *
            ∏ e : D, ∏ a : Fin (r e), k e.val (t (eRep (Sum.inr ⟨e, a⟩))) := by
        rw [← Equiv.prod_comp eRep (fun j => k (p.1 j) (t j)), Fintype.prod_sum_type, Fintype.prod_sigma]
        congr 1
        · refine Finset.prod_congr rfl fun e _ => ?_
          rw [repConfigEquiv_edge hvalid (Sum.inl e)]; rfl
        · refine Finset.prod_congr rfl fun e _ => Finset.prod_congr rfl fun a _ => ?_
          rw [repConfigEquiv_edge hvalid (Sum.inr ⟨e, a⟩)]; rfl
      have hkept_fn : (t ∘ p.2) = fun e => (t ∘ eRep) (Sum.inl e) := by
        funext e; exact congrArg t (repConfigEquiv_inl hvalid e).symm
      calc (∏ j : Fin l, k (p.1 j) (t j)) * ENNReal.ofReal (orderedGapProd (List.ofFn t))
          ≤ (∏ j : Fin l, k (p.1 j) (t j)) *
              (ENNReal.ofReal (adjustedGap D C (t ∘ p.2)) *
                ∏ e : D, ∏ a : Fin (r e), ENNReal.ofReal (2 * (C.d e.val (t (eRep (Sum.inr ⟨e, a⟩)))))) :=
            mul_le_mul' le_rfl hofReal
        _ = G_y (t ∘ eRep) := by
            rw [hk_split, hkept_fn]
            simp only [G_y, Function.comp_apply]
            have hprod_mul :
                (∏ e : D, ∏ a : Fin (r e), k e.val (t (eRep (Sum.inr ⟨e, a⟩)))) *
                (∏ e : D, ∏ a : Fin (r e), ENNReal.ofReal (2 * (C.d e.val (t (eRep (Sum.inr ⟨e, a⟩)))))) =
                ∏ e : D, ∏ a : Fin (r e),
                  (ENNReal.ofReal (2 * (C.d e.val (t (eRep (Sum.inr ⟨e, a⟩))))) * k e.val (t (eRep (Sum.inr ⟨e, a⟩)))) := by
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun e _ => ?_
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun a _ => mul_comm _ _
            calc ((∏ e : D, k e.val (t (eRep (Sum.inl e)))) *
                    ∏ e : D, ∏ a : Fin (r e), k e.val (t (eRep (Sum.inr ⟨e, a⟩)))) *
                  (ENNReal.ofReal (adjustedGap D C fun e => t (eRep (Sum.inl e))) *
                    ∏ e : D, ∏ a : Fin (r e), ENNReal.ofReal (2 * (C.d e.val (t (eRep (Sum.inr ⟨e, a⟩))))))
                = ((∏ e : D, k e.val (t (eRep (Sum.inl e)))) *
                    ENNReal.ofReal (adjustedGap D C fun e => t (eRep (Sum.inl e)))) *
                  ((∏ e : D, ∏ a : Fin (r e), k e.val (t (eRep (Sum.inr ⟨e, a⟩)))) *
                    ∏ e : D, ∏ a : Fin (r e), ENNReal.ofReal (2 * (C.d e.val (t (eRep (Sum.inr ⟨e, a⟩)))))) := by ring
              _ = _ := by rw [hprod_mul]
    have hmeas_S := (strictOrderedSimplex_measurableSet s l).inter (nearRegion_measurableSet D C.τ p.1 p.2)
    calc (∫⁻ t in strictOrderedSimplex s l ∩ nearRegion D C.τ p.1 p.2,
            (∏ j : Fin l, k (p.1 j) (t j)) * ENNReal.ofReal (orderedGapProd (List.ofFn t)))
        ≤ ∫⁻ t in strictOrderedSimplex s l ∩ nearRegion D C.τ p.1 p.2, G_y (t ∘ eRep) :=
          MeasureTheory.setLIntegral_mono' hmeas_S hpoint
      _ = ∫⁻ y in imgSet p hvalid, G_y y := by
          symm
          calc ∫⁻ y in imgSet p hvalid, G_y y
              = ∫⁻ y in (MeasurableEquiv.piCongrLeft (fun _ : Fin l => ℝ) eRep) ⁻¹'
                  (strictOrderedSimplex s l ∩ nearRegion D C.τ p.1 p.2),
                  (fun t : Fin l → ℝ => G_y (t ∘ eRep))
                    (MeasurableEquiv.piCongrLeft (fun _ : Fin l => ℝ) eRep y) := by
                refine MeasureTheory.setLIntegral_congr_fun (himg_meas p hvalid) fun y _ => ?_
                congr 1; ext x; simp [MeasurableEquiv.piCongrLeft]
            _ = ∫⁻ t in strictOrderedSimplex s l ∩ nearRegion D C.τ p.1 p.2, G_y (t ∘ eRep) := by
                exact hmp.setLIntegral_comp_preimage_emb
                  (MeasurableEquiv.piCongrLeft (fun _ : Fin l => ℝ) eRep).measurableEmbedding
                  (fun t => G_y (t ∘ eRep)) _
  -- Step 3: Sum over `ValidPairs` using disjointness inside `GoodY`, then split via `sumPiEquivProdPi` + Tonelli!
  have hsum_good :
      (∑ p ∈ ValidPairs,
        ∫⁻ y in (if hp : IsValidRepConfig D r l p.1 p.2 then imgSet p hp else ∅), G_y y) ≤
      ∫⁻ y in GoodY, G_y y := by
    rw [← MeasureTheory.lintegral_biUnion_finset (s := ValidPairs) himg_disj
      (fun p hp => by
        have hvalid : IsValidRepConfig D r l p.1 p.2 := (Finset.mem_filter.mp hp).2.2
        simp only [hvalid, ↓reduceDIte]
        exact himg_meas p hvalid)]
    refine MeasureTheory.lintegral_mono_set ?_
    intro y hy
    rcases Set.mem_iUnion₂.mp hy with ⟨p, hp, hyp⟩
    have hall : AllowedE p.1 := (Finset.mem_filter.mp hp).2.1
    have hvalid : IsValidRepConfig D r l p.1 p.2 := (Finset.mem_filter.mp hp).2.2
    simp only [hvalid, ↓reduceDIte] at hyp
    exact himg_sub p hall hvalid hyp
  -- Step 4: Evaluate `∫⁻ y in GoodY, G_y y` by Tonelli + `lintegral_orderedSimplex_prod`
  have heval_good :
      (∫⁻ y in GoodY, G_y y) =
      (∏ e : D, (2 * moment k C s e) ^ (r e) / ((r e).factorial : ℝ≥0∞)) *
        ∫⁻ t in {t : D → ℝ | (∀ e, t e ∈ Set.Icc 0 s) ∧ P t},
          (∏ e : D, k e.val (t e)) * ENNReal.ofReal (adjustedGap D C t) := by
    let eSum := MeasurableEquiv.sumPiEquivProdPi (fun _ : RepIdx D r => ℝ)
    have hmpSum := MeasureTheory.volume_measurePreserving_sumPiEquivProdPi (fun _ : RepIdx D r => ℝ)
    let S₁ : Set (D → ℝ) := {t | (∀ e, t e ∈ Set.Icc 0 s) ∧ P t}
    let S₂ : Set ((Σ e : D, Fin (r e)) → ℝ) :=
      {u | ∀ e : D, (fun a : Fin (r e) => u ⟨e, a⟩) ∈ strictOrderedSimplex s (r e)}
    let F₁ : (D → ℝ) → ℝ≥0∞ := fun t => (∏ e : D, k e.val (t e)) * ENNReal.ofReal (adjustedGap D C t)
    let F₂ : ((Σ e : D, Fin (r e)) → ℝ) → ℝ≥0∞ := fun u =>
      ∏ e : D, ∏ a : Fin (r e), (ENNReal.ofReal (2 * (C.d e.val (u ⟨e, a⟩))) * k e.val (u ⟨e, a⟩))
    have hGood_eq : GoodY = eSum ⁻¹' (S₁ ×ˢ S₂) := by
      ext y
      simp only [GoodY, eSum, S₁, S₂, Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq,
        MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.coe_mk, Equiv.sumPiEquivProdPi_apply]
      tauto
    have hG_eq : ∀ y, G_y y = F₁ (eSum y).1 * F₂ (eSum y).2 := fun _ => rfl
    rw [hGood_eq]
    have h1 : (∫⁻ y in eSum ⁻¹' (S₁ ×ˢ S₂), G_y y) =
        ∫⁻ p in S₁ ×ˢ S₂, F₁ p.1 * F₂ p.2 := by
      exact hmpSum.setLIntegral_comp_preimage_emb eSum.measurableEmbedding (fun p => F₁ p.1 * F₂ p.2) (S₁ ×ˢ S₂)
    rw [h1]
    have hS₁_meas : MeasurableSet S₁ := by
      have hIcc : MeasurableSet {t : D → ℝ | ∀ e : D, t e ∈ Set.Icc 0 s} := by
        have : {t : D → ℝ | ∀ e : D, t e ∈ Set.Icc 0 s} =
            ⋂ e : D, (fun t : D → ℝ => t e) ⁻¹' Set.Icc 0 s := by ext t; simp
        rw [this]
        exact MeasurableSet.iInter fun e => measurableSet_Icc.preimage (measurable_pi_apply e)
      exact hIcc.inter hP_meas
    have hS₂_meas : MeasurableSet S₂ := by
      have : S₂ = ⋂ e : D, (fun u : (Σ e : D, Fin (r e)) → ℝ => fun a : Fin (r e) => u ⟨e, a⟩) ⁻¹'
          strictOrderedSimplex s (r e) := by ext u; simp [S₂]
      rw [this]
      refine MeasurableSet.iInter fun e => (strictOrderedSimplex_measurableSet s (r e)).preimage ?_
      exact measurable_pi_iff.mpr fun a => measurable_pi_apply (⟨e, a⟩ : Σ e : D, Fin (r e))
    have hF₁_meas : Measurable F₁ :=
      (Finset.measurable_prod _ fun e _ => (hk e.val).comp (measurable_pi_apply e)).mul
        (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_sortedKeptGapProd D)))
    have hF₂_meas : Measurable F₂ := by
      refine Finset.measurable_prod _ fun e _ => Finset.measurable_prod _ fun a _ => ?_
      exact (ENNReal.measurable_ofReal.comp
        (measurable_const.mul ((C.cd e.val).measurable.comp (measurable_pi_apply (⟨e, a⟩ : Σ e : D, Fin (r e)))))).mul
        ((hk e.val).comp (measurable_pi_apply (⟨e, a⟩ : Σ e : D, Fin (r e))))
    rw [← MeasureTheory.lintegral_indicator (hS₁_meas.prod hS₂_meas)]
    have hind_prod : (S₁ ×ˢ S₂).indicator (fun p : (D → ℝ) × ((Σ e : D, Fin (r e)) → ℝ) => F₁ p.1 * F₂ p.2) =
        fun p => S₁.indicator F₁ p.1 * S₂.indicator F₂ p.2 := by
      ext ⟨t, u⟩
      by_cases h1 : t ∈ S₁ <;> by_cases h2 : u ∈ S₂ <;> simp [h1, h2]
    rw [hind_prod, Measure.volume_eq_prod,
      MeasureTheory.lintegral_prod_mul (hF₁_meas.indicator hS₁_meas).aemeasurable
        (hF₂_meas.indicator hS₂_meas).aemeasurable]
    rw [MeasureTheory.lintegral_indicator hS₁_meas, MeasureTheory.lintegral_indicator hS₂_meas, mul_comm]
    congr 1
    have hfull := extra_integral D r k hk C s Finset.univ
    let eUniv : (Σ e : (Finset.univ : Finset D), Fin (r e.val)) ≃ (Σ e : D, Fin (r e)) :=
      { toFun := fun ⟨e, a⟩ => ⟨e.val, a⟩
        invFun := fun ⟨e, a⟩ => ⟨⟨e, Finset.mem_univ e⟩, a⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    have hmpU := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Σ e : D, Fin (r e) => ℝ) eUniv
    have hlhs : (∫⁻ u in S₂, F₂ u) =
        ∫⁻ u : (Σ e : (Finset.univ : Finset D), Fin (r e.val)) → ℝ,
          ∏ e : (Finset.univ : Finset D), (strictOrderedSimplex s (r e.val)).indicator
            (fun w : Fin (r e.val) → ℝ =>
              ∏ a : Fin (r e.val), (ENNReal.ofReal (2 * (C.d e.val.val (w a))) * k e.val.val (w a)))
            (fun a => u ⟨e, a⟩) := by
      rw [← MeasureTheory.lintegral_indicator hS₂_meas]
      rw [← hmpU.lintegral_comp_emb (MeasurableEquiv.piCongrLeft _ eUniv).measurableEmbedding]
      congr 1; ext u
      have heU : ∀ (e : (Finset.univ : Finset D)) (a : Fin (r e.val)),
          MeasurableEquiv.piCongrLeft (fun _ : Σ e : D, Fin (r e) => ℝ) eUniv u ⟨e.val, a⟩ = u ⟨e, a⟩ := by
        intro e a
        change Equiv.piCongrLeft (fun _ : Σ e : D, Fin (r e) => ℝ) eUniv u (eUniv ⟨e, a⟩) = u ⟨e, a⟩
        simpa using Equiv.piCongrLeft_apply_apply (fun _ : Σ e : D, Fin (r e) => ℝ) eUniv u ⟨e, a⟩
      by_cases hu : MeasurableEquiv.piCongrLeft (fun _ => ℝ) eUniv u ∈ S₂
      · rw [Set.indicator_of_mem hu]
        simp only [F₂]
        rw [← Finset.prod_attach Finset.univ]
        refine Finset.prod_congr rfl fun e _ => ?_
        have he_mem : (fun a : Fin (r e.val) => u ⟨e, a⟩) ∈ strictOrderedSimplex s (r e.val) := by
          have := hu e.val
          convert this using 1
          funext a; exact (heU e a).symm
        rw [Set.indicator_of_mem he_mem]
        refine Finset.prod_congr rfl fun a _ => by rw [heU e a]
      · rw [Set.indicator_of_notMem hu]
        simp only [S₂, Set.mem_ofPred_eq, not_forall] at hu
        rcases hu with ⟨e₀, he₀⟩
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ ⟨e₀, Finset.mem_univ e₀⟩) ?_
        refine Set.indicator_of_notMem ?_ _
        intro hmem
        apply he₀
        convert hmem using 1
        funext a; exact heU ⟨e₀, Finset.mem_univ e₀⟩ a
    rw [hlhs, hfull]
  exact hstep1.trans ((Finset.sum_le_sum hterm_push).trans (hsum_good.trans (le_of_eq heval_good)))

end
end NewtonI.Words
