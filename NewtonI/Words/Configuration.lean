import NewtonI.Words.Gaps

/- Adapted from CoulombR3.Section3.WordsWalk. Newton uses two local
centres and one full first moment per edge. -/
open MeasureTheory Set SimpleGraph CoulombR3.Section3
open scoped Classical ENNReal
namespace NewtonI.Words
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4200
variable {V : Type*} [DecidableEq V]

private lemma list_eq_of_pairwise_lt_mem_iff {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ _ hmem
    cases l₂ with
    | nil => rfl
    | cons b bs => exact absurd ((hmem b).mpr (List.mem_cons_self ..)) (List.not_mem_nil)
  | cons a as ih =>
    intro l₂ h1 h2 hmem
    cases l₂ with
    | nil => exact absurd ((hmem a).mp (List.mem_cons_self ..)) (List.not_mem_nil)
    | cons b bs =>
      have hab : a = b := by
        have ha_in : a ∈ b :: bs := (hmem a).mp (List.mem_cons_self ..)
        have hb_in : b ∈ a :: as := (hmem b).mpr (List.mem_cons_self ..)
        rcases List.mem_cons.mp ha_in with rfl | ha_bs
        · rfl
        · rcases List.mem_cons.mp hb_in with rfl | hb_as
          · rfl
          · have hlt1 : a < b := (List.pairwise_cons.mp h1).1 b hb_as
            have hlt2 : b < a := (List.pairwise_cons.mp h2).1 a ha_bs
            exact absurd (lt_trans hlt1 hlt2) (lt_irrefl a)
      subst hab
      congr 1
      refine ih (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2 fun x => ?_
      have hx := hmem x
      simp only [List.mem_cons] at hx
      constructor
      · intro hxa
        have hne : x ≠ a := ne_of_gt ((List.pairwise_cons.mp h1).1 x hxa)
        exact (hx.mp (Or.inr hxa)).resolve_left hne
      · intro hxb
        have hne : x ≠ a := ne_of_gt ((List.pairwise_cons.mp h2).1 x hxb)
        exact (hx.mpr (Or.inr hxb)).resolve_left hne

theorem two_center_deletion {D : Finset (Sym2 V)} {r : D → ℕ} {l : ℕ}
    {E : Fin l → Sym2 V} {K : D → Fin l} (h : IsValidRepConfig D r l E K)
    (C : Centers (Sym2 V)) {t : Fin l → ℝ} (ht : StrictMono t) (hnear : t ∈ nearRegion D C.τ E K) :
    orderedGapProd (List.ofFn t) ≤
      (∏ e ∈ D, (C.U e)^2) * sortedKeptGapProd D (t ∘ K) *
        ∏ e : D, ∏ a : Fin (r e), (2 * (C.d e.val (t (repConfigEquiv h (Sum.inr ⟨e, a⟩))))) := by
  -- Build tagged list `L` of length `l` with `Bool` flag = `(j ∈ Set.range K)`
  let isKept : Fin l → Bool := fun j => decide (∃ e : D, K e = j)
  let L : List (ℝ × Sym2 V × Bool) := List.ofFn fun j : Fin l => (t j, E j, isKept j)
  have hmap_fst : L.map Prod.fst = List.ofFn t := by
    simp [L, List.map_ofFn, Function.comp_def]
  have hsort : (L.map Prod.fst).Pairwise (· ≤ ·) := by
    rw [hmap_fst, List.pairwise_ofFn]
    exact fun i j hij => le_of_lt (ht hij)
  have hnear_L : ∀ p ∈ L, p.2.2 = false →
      ∃ q ∈ L, q.2.1 = p.2.1 ∧ q.2.2 = true ∧ |q.1 - C.τ p.2.1| ≤ |p.1 - C.τ p.2.1| := by
    intro p hp hfalse
    rw [List.mem_ofFn] at hp
    rcases hp with ⟨j, rfl⟩
    let e : D := ⟨E j, h.1 j⟩
    refine ⟨(t (K e), E (K e), isKept (K e)), List.mem_ofFn.mpr ⟨K e, rfl⟩, ?_, ?_, ?_⟩
    · exact h.2.1 e
    · simp only [isKept, decide_eq_true_eq]; exact ⟨e, rfl⟩
    · exact hnear e j rfl
  have hcov : C.covers (D ×ˢ (Finset.univ : Finset Bool)) L := by
    intro p hp _
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hp
    exact Finset.mem_product.mpr ⟨h.1 j,Finset.mem_univ _⟩
  have hlag := C.lagword L _ hsort hnear_L hcov
  rw [C.fee_all] at hlag
  unfold Centers.gaps Centers.kept Centers.weight Centers.extras at hlag
  rw [hmap_fst] at hlag
  -- Identify the kept sublist with `t ∘ σ` for the unique order-preserving `σ : Fin D.card ≃ D`
  have hK_inj : Function.Injective K := by
    intro e₁ e₂ hEq
    have : e₁.val = e₂.val := by rw [← h.2.1 e₁, ← h.2.1 e₂, hEq]
    exact Subtype.ext this
  let Kset : Finset (Fin l) := Finset.univ.image K
  have hKcard : Kset.card = D.card := by
    rw [Finset.card_image_of_injective _ hK_inj, Finset.card_univ, Fintype.card_coe]
  let ordK : Fin D.card ≃o Kset := Finset.orderIsoOfFin Kset hKcard
  let σ : Fin D.card ≃ D :=
    ordK.toEquiv.trans (Equiv.ofBijective (fun e : D => (⟨K e, Finset.mem_image_of_mem K (Finset.mem_univ e)⟩ : Kset))
      ⟨fun _ _ hEq => hK_inj (congrArg Subtype.val hEq), fun ⟨j, hj⟩ => by
        rcases Finset.mem_image.mp hj with ⟨e, _, rfl⟩; exact ⟨e, rfl⟩⟩).symm
  have hKσ : ∀ i : Fin D.card, K (σ i) = (ordK i).val := by
    intro i
    have := (Equiv.ofBijective (fun e : D => (⟨K e, Finset.mem_image_of_mem K (Finset.mem_univ e)⟩ : Kset))
      ⟨fun _ _ hEq => hK_inj (congrArg Subtype.val hEq), fun ⟨j, hj⟩ => by
        rcases Finset.mem_image.mp hj with ⟨e, _, rfl⟩; exact ⟨e, rfl⟩⟩).apply_symm_apply (ordK i)
    exact congrArg Subtype.val this
  have hσ_strict : StrictMono ((t ∘ K) ∘ σ) := by
    intro a b hab
    change t (K (σ a)) < t (K (σ b))
    rw [hKσ, hKσ]
    exact ht (ordK.strictMono hab)
  have hkept_list : (L.filter fun p => p.2.2).map Prod.fst = List.ofFn ((t ∘ K) ∘ σ) := by
    -- Both lists are strictly sorted and have the exact same set of elements!
    have hflt_eq : (L.filter fun p => p.2.2).map Prod.fst =
        ((List.finRange l).filter fun j => isKept j).map t := by
      simp only [L, List.ofFn_eq_map, List.filter_map, List.map_map]
      rfl
    rw [hflt_eq]
    have hlen1 : (((List.finRange l).filter fun j => isKept j).map t).length = D.card := by
      rw [List.length_map]
      have hnd : ((List.finRange l).filter fun j => isKept j).Nodup :=
        (List.nodup_finRange l).filter _
      have htoFinset : ((List.finRange l).filter fun j => isKept j).toFinset = Kset := by
        ext j
        simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, isKept,
          decide_eq_true_eq, Kset, Finset.mem_image, Finset.mem_univ]
      rw [← List.toFinset_card_of_nodup hnd, htoFinset, hKcard]
    have hidx_eq : ((List.finRange l).filter fun j => isKept j) =
        List.ofFn (fun i : Fin D.card => (ordK i).val) := by
      have h1 : ((List.finRange l).filter fun j => isKept j).Pairwise (· < ·) :=
        (List.pairwise_lt_finRange l).filter _
      have h2 : (List.ofFn fun i : Fin D.card => (ordK i).val).Pairwise (· < ·) := by
        rw [List.pairwise_ofFn]; exact fun a b hab => ordK.strictMono hab
      refine list_eq_of_pairwise_lt_mem_iff h1 h2 fun j => ?_
      simp only [List.mem_filter, List.mem_finRange, true_and, isKept, decide_eq_true_eq,
        List.mem_ofFn]
      constructor
      · rintro ⟨e, rfl⟩
        exact ⟨ordK.symm ⟨K e, Finset.mem_image_of_mem K (Finset.mem_univ e)⟩,
          congrArg Subtype.val (ordK.apply_symm_apply _)⟩
      · rintro ⟨i, rfl⟩
        rcases Finset.mem_image.mp (ordK i).2 with ⟨e, _, he⟩
        exact ⟨e, he⟩
    rw [hidx_eq, List.map_ofFn]
    congr 1; funext i; exact congrArg t (hKσ i).symm
  -- Identify the non-kept product with the double `Finset.prod` over `e : D`, `a : Fin (r e)`
  have hnonkept_prod :
      ((L.filter fun p => !p.2.2).map fun p => 2 * (C.d p.2.1 (p.1))).prod =
        ∏ e : D, ∏ a : Fin (r e), (2 * (C.d e.val (t (repConfigEquiv h (Sum.inr ⟨e, a⟩))))) := by
    have h1 : ((L.filter fun p => !p.2.2).map fun p => 2 * (C.d p.2.1 (p.1))).prod =
        (((List.finRange l).filter fun j => !isKept j).map fun j => 2 * (C.d (E j) (t j))).prod := by
      simp only [L, List.ofFn_eq_map, List.filter_map, List.map_map]; rfl
    rw [h1]
    let nonKeptSet : Finset (Fin l) := Finset.univ.filter fun j => !isKept j
    have h2 : (((List.finRange l).filter fun j => !isKept j).map fun j => 2 * (C.d (E j) (t j))).prod =
        ∏ j ∈ nonKeptSet, (2 * (C.d (E j) (t j))) := by
      have hnd : ((List.finRange l).filter fun j => !isKept j).Nodup :=
        (List.nodup_finRange l).filter _
      have hfin : ((List.finRange l).filter fun j => !isKept j).toFinset = nonKeptSet := by
        ext j; simp [nonKeptSet]
      rw [← hfin, List.prod_toFinset _ hnd]
    rw [h2, ← Fintype.prod_sigma (f := fun p : (Σ e : D, Fin (r e)) =>
      2 * (C.d p.1.val (t (repConfigEquiv h (Sum.inr p)))))]
    symm
    refine Finset.prod_bij (fun (p : Σ e : D, Fin (r e)) _ => repConfigEquiv h (Sum.inr p)) ?_ ?_ ?_ ?_
    · intro p _
      simp only [nonKeptSet, Finset.mem_filter, Finset.mem_univ, true_and, isKept,
        Bool.not_eq_true', decide_eq_false_iff_not]
      rintro ⟨e, he⟩
      have he' : repConfigEquiv h (Sum.inl e) = repConfigEquiv h (Sum.inr p) := by
        rw [repConfigEquiv_inl]; exact he
      exact Sum.inl_ne_inr ((repConfigEquiv h).injective he')
    · intro p₁ _ p₂ _ hEq
      exact Sum.inr.inj ((repConfigEquiv h).injective hEq)
    · intro j hj
      have hnotK : ∀ e : D, (repConfigEquiv h).symm j ≠ Sum.inl e := by
        intro e hcontra
        simp only [nonKeptSet, Finset.mem_filter, Finset.mem_univ, true_and, isKept,
          Bool.not_eq_true', decide_eq_false_iff_not] at hj
        have : K e = j := by
          rw [← repConfigEquiv_inl h e, ← hcontra, (repConfigEquiv h).apply_symm_apply]
        exact hj ⟨e, this⟩
      cases h' : (repConfigEquiv h).symm j with
      | inl e => exact absurd h' (hnotK e)
      | inr p =>
        refine ⟨p, Finset.mem_univ p, ?_⟩
        rw [← h', (repConfigEquiv h).apply_symm_apply]
    · intro p _
      have hE_eq : E (repConfigEquiv h (Sum.inr p)) = p.1.val := by
        rw [repConfigEquiv_edge h (Sum.inr p)]; rfl
      rw [hE_eq]
  rw [hkept_list, ← sortedKeptGapProd_eq_of_strictMono hσ_strict, hnonkept_prod] at hlag
  exact hlag

end
end NewtonI.Words
