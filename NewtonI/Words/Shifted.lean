import CoulombR3.Section3.WordsIntegral

/- Adapted from CoulombR3.Section3.WordsIntegral. The real support
may be disconnected after removal of binary placeholders. The admissible
stamps can depend on the lifted support. -/
open MeasureTheory Set SimpleGraph CoulombR3.Section2 CoulombR3.Section3
open scoped Classical ENNReal
namespace NewtonI.Words
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 4500
variable {V : Type*} [Fintype V] {G : SimpleGraph V}


abbrev support (D : G.Subgraph) := (Set.toFinite D.edgeSet).toFinset
def restricted {m : ℕ} (D : G.Subgraph) (b : ℝ) (w : Sym2 V → Fin m → ℝ)
    (Legal : (support D → Fin m) → Prop) :=
  b * ∑ ℓ ∈ Finset.univ.filter Legal, ∏ e : support D, w e.val (ℓ e)

lemma restricted_nn {m : ℕ} (D : G.Subgraph) {b : ℝ} (hb : 0 ≤ b) {w : Sym2 V → Fin m → ℝ}
    (hw : ∀ e l, 0 ≤ w e l) (Legal : (support D → Fin m) → Prop) :
    0 ≤ restricted D b w Legal :=
  mul_nonneg hb (Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => hw _ _)))

theorem expanded
    {m : ℕ} (hm : 0 < m) (D : G.Subgraph)
    (E_exc : Finset (Sym2 V)) (hE_exc_sub : E_exc ⊆ (Set.toFinite D.edgeSet).toFinset)
    (RealizedGood : Finset (((Set.toFinite D.edgeSet).toFinset \ E_exc : Finset (Sym2 V)) → Fin m))
    (w_blk : Sym2 V → Fin m → ℝ) (hw : ∀ e l, 0 ≤ w_blk e l)
    (Legal : ((Set.toFinite D.edgeSet).toFinset → Fin m) → Prop)
    (hvalid : ∀ ℓ_g ∈ RealizedGood, ∀ ℓ : (Set.toFinite D.edgeSet).toFinset → Fin m,
      (∀ e : ((Set.toFinite D.edgeSet).toFinset \ E_exc : Finset (Sym2 V)),
        ℓ ⟨e.val, Finset.sdiff_subset e.2⟩ = ℓ_g e ∨
        (0 < (ℓ_g e).val ∧ (ℓ ⟨e.val, Finset.sdiff_subset e.2⟩).val + 1 = (ℓ_g e).val)) →
      Legal ℓ) :
    (∏ e ∈ E_exc, ∑ l : Fin m, w_blk e l) *
      (∑ ℓ_g ∈ RealizedGood,
        ∏ e : ((Set.toFinite D.edgeSet).toFinset \ E_exc : Finset (Sym2 V)),
          (w_blk e.val (ℓ_g e) + prevWeight w_blk e.val (ℓ_g e))) ≤
    (2 : ℝ) ^ (Set.toFinite D.edgeSet).toFinset.card *
      ∑ ℓ ∈ (Finset.univ.filter fun ℓ : (Set.toFinite D.edgeSet).toFinset → Fin m =>
          Legal ℓ),
        ∏ e : (Set.toFinite D.edgeSet).toFinset, w_blk e.val (ℓ e) := by
  let D_e := (Set.toFinite D.edgeSet).toFinset
  let E_good := D_e \ E_exc
  -- Expand `∏_{e ∈ E_exc} ∑_l w_{e, l} = ∑_{ℓ_e : E_exc → Fin m} ∏_{e : E_exc} w_{e, ℓ_e e}`
  have hexp_exc : (∏ e ∈ E_exc, ∑ l : Fin m, w_blk e l) =
      ∑ ℓ_e : E_exc → Fin m, ∏ e : E_exc, w_blk e.val (ℓ_e e) := by
    rw [← Finset.prod_coe_sort E_exc (fun e => ∑ l : Fin m, w_blk e l), Fintype.prod_sum]
  -- Expand `∏_{e : E_good} (w(ℓ_g e) + prevWeight(ℓ_g e))` as a sum over `b : E_good → Bool`
  have hexp_good : ∀ ℓ_g : E_good → Fin m,
      (∏ e : E_good, (w_blk e.val (ℓ_g e) + prevWeight w_blk e.val (ℓ_g e))) =
      ∑ b : E_good → Bool,
        ∏ e : E_good, if b e then prevWeight w_blk e.val (ℓ_g e) else w_blk e.val (ℓ_g e) := by
    intro ℓ_g
    have hsum_bool : ∀ e : E_good,
        w_blk e.val (ℓ_g e) + prevWeight w_blk e.val (ℓ_g e) =
        ∑ bit : Bool, if bit then prevWeight w_blk e.val (ℓ_g e) else w_blk e.val (ℓ_g e) := by
      intro e; simp [add_comm]
    simp_rw [hsum_bool]
    rw [Fintype.prod_sum]
  -- Index set of all expanded triples `T = (ℓ_e, ℓ_g, b)` with `ℓ_g ∈ RealizedGood` and valid shift
  let Triples : Finset ((E_exc → Fin m) × (E_good → Fin m) × (E_good → Bool)) :=
    (Finset.univ ×ˢ (RealizedGood ×ˢ Finset.univ)).filter fun t =>
      ∀ e : E_good, t.2.2 e = true → 0 < (t.2.1 e).val
  -- Map each valid triple `t = (ℓ_e, ℓ_g, b) ∈ Triples` to its combined stamp list `combine t : D_e → Fin m`
  let combine : ((E_exc → Fin m) × (E_good → Fin m) × (E_good → Bool)) → (D_e → Fin m) :=
    fun t e =>
      if h : e.val ∈ E_exc then t.1 ⟨e.val, h⟩
      else
        let eg : E_good := ⟨e.val, Finset.mem_sdiff.mpr ⟨e.2, h⟩⟩
        if hb : t.2.2 eg = true then
          if hpos : 0 < (t.2.1 eg).val then ⟨(t.2.1 eg).val - 1, by omega⟩ else ⟨0, hm⟩
        else t.2.1 eg
  -- Rewrite the LHS as `∑ t ∈ Triples, ∏ e : D_e, w_blk e.val (combine t e)`
  have hlhs_eq :
      (∏ e ∈ E_exc, ∑ l : Fin m, w_blk e l) *
        (∑ ℓ_g ∈ RealizedGood,
          ∏ e : E_good, (w_blk e.val (ℓ_g e) + prevWeight w_blk e.val (ℓ_g e))) =
      ∑ t ∈ Triples, ∏ e : D_e, w_blk e.val (combine t e) := by
    rw [hexp_exc]
    simp_rw [hexp_good]
    rw [Finset.sum_mul_sum]
    -- Flatten nested sums into `(Finset.univ ×ˢ (RealizedGood ×ˢ Finset.univ))`
    have hflat : (∑ ℓ_e : E_exc → Fin m, ∑ ℓ_g ∈ RealizedGood,
        (∏ e : E_exc, w_blk e.val (ℓ_e e)) *
          ∑ b : E_good → Bool, ∏ e : E_good, if b e then prevWeight w_blk e.val (ℓ_g e) else w_blk e.val (ℓ_g e)) =
      ∑ t ∈ (Finset.univ ×ˢ (RealizedGood ×ˢ Finset.univ) :
          Finset ((E_exc → Fin m) × (E_good → Fin m) × (E_good → Bool))),
        (∏ e : E_exc, w_blk e.val (t.1 e)) *
          ∏ e : E_good, if t.2.2 e then prevWeight w_blk e.val (t.2.1 e) else w_blk e.val (t.2.1 e) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun ℓ_e _ => ?_
      rw [Finset.sum_product]
    rw [hflat]
    -- Restrict from all triples to `Triples` (vanishing triples have a `prevWeight` at `l = 0` which is `0`)
    rw [← Finset.sum_subset (show Triples ⊆ Finset.univ ×ˢ (RealizedGood ×ˢ Finset.univ) from Finset.filter_subset _ _)]
    · refine Finset.sum_congr rfl fun t ht => ?_
      have hvalid_b : ∀ e : E_good, t.2.2 e = true → 0 < (t.2.1 e).val := (Finset.mem_filter.mp ht).2
      -- Combine the `E_exc` and `E_good` products into `∏ e : D_e, w_blk e.val (combine t e)`
      trans ∏ e ∈ D_e, if h : e ∈ D_e then w_blk e (combine t ⟨e, h⟩) else 1
      swap
      · rw [← Finset.prod_coe_sort D_e (fun e => if h : e ∈ D_e then w_blk e (combine t ⟨e, h⟩) else 1)]
        exact Finset.prod_congr rfl fun e _ => by simp [e.2]
      have hsplit_prod : (∏ e ∈ D_e, if h : e ∈ D_e then w_blk e (combine t ⟨e, h⟩) else 1) =
          (∏ e ∈ E_exc, if h : e ∈ D_e then w_blk e (combine t ⟨e, h⟩) else 1) *
          (∏ e ∈ E_good, if h : e ∈ D_e then w_blk e (combine t ⟨e, h⟩) else 1) := by
        rw [← Finset.prod_sdiff hE_exc_sub, mul_comm]
      rw [hsplit_prod]
      congr 1
      · rw [← Finset.prod_coe_sort E_exc (fun e => if h : e ∈ D_e then w_blk e (combine t ⟨e, h⟩) else 1)]
        refine Finset.prod_congr rfl fun e _ => ?_
        have heD : e.val ∈ D_e := hE_exc_sub e.2
        simp only [heD, ↓reduceDIte, combine, e.2]
      · rw [← Finset.prod_coe_sort E_good (fun e => if h : e ∈ D_e then w_blk e (combine t ⟨e, h⟩) else 1)]
        refine Finset.prod_congr rfl fun e _ => ?_
        have heD : e.val ∈ D_e := Finset.sdiff_subset e.2
        have hnot : e.val ∉ E_exc := (Finset.mem_sdiff.mp e.2).2
        simp only [heD, ↓reduceDIte, combine, hnot]
        by_cases hb : t.2.2 e = true
        · have hpos := hvalid_b e hb
          simp [hb, prevWeight, hpos]
        · simp [hb]
    · intro t _ ht_not
      have hex : ∃ e : E_good, t.2.2 e = true ∧ ¬ (0 < (t.2.1 e).val) := by
        by_contra hall; push Not at hall
        exact ht_not (Finset.mem_filter.mpr ⟨‹_›, hall⟩)
      rcases hex with ⟨e₀, hb₀, hpos₀⟩
      have hzero : (∏ e : E_good, if t.2.2 e then prevWeight w_blk e.val (t.2.1 e) else w_blk e.val (t.2.1 e)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ e₀) ?_
        simp [hb₀, prevWeight, hpos₀]
      rw [hzero, mul_zero]
  rw [hlhs_eq]
  -- Every `t ∈ Triples` maps into `GoodStamps`!
  let GoodStamps : Finset (D_e → Fin m) :=
    Finset.univ.filter fun ℓ : D_e → Fin m => Legal ℓ
  have hmaps : ∀ t ∈ Triples, combine t ∈ GoodStamps := by
    intro t ht
    have ht_mem := Finset.mem_filter.mp ht
    have hlg : t.2.1 ∈ RealizedGood := (Finset.mem_product.mp (Finset.mem_product.mp ht_mem.1).2).1
    have hvalid_b := ht_mem.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvalid t.2.1 hlg (combine t) fun e => ?_⟩
    have hnot : e.val ∉ E_exc := (Finset.mem_sdiff.mp e.2).2
    dsimp only [combine]
    simp only [hnot, ↓reduceDIte]
    have eta : (⟨e.val, Finset.mem_sdiff.mpr ⟨Finset.sdiff_subset e.2,hnot⟩⟩ : E_good) = e := rfl
    simp only [eta]
    by_cases hb : t.2.2 e = true
    · right
      have hpos := hvalid_b e hb
      simp only [hb, hpos, ↓reduceDIte]
      exact ⟨trivial, by omega⟩
    · left
      simp [hb]
  -- Group fiberwise over `ℓ ∈ GoodStamps`; each fiber has cardinality ≤ `2^{|E_good|} ≤ 2^{|D_e|}`!
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have hfib_val : ∀ t ∈ Triples.filter (fun t => combine t = ℓ),
      (∏ e : D_e, w_blk e.val (combine t e)) = ∏ e : D_e, w_blk e.val (ℓ e) := by
    intro t ht
    rw [(Finset.mem_filter.mp ht).2]
  rw [Finset.sum_congr rfl hfib_val, Finset.sum_const, nsmul_eq_mul]
  -- Bound fiber cardinality by `2^{|E_good|} ≤ 2^{|D_e|}` via injectivity of `t ↦ t.2.2 : E_good → Bool`!
  have hfib_card : (Triples.filter fun t => combine t = ℓ).card ≤ 2 ^ D_e.card := by
    have hinj : Set.InjOn (fun t : (E_exc → Fin m) × (E_good → Fin m) × (E_good → Bool) => t.2.2)
        ((Triples.filter fun t => combine t = ℓ : Finset _) : Set _) := by
      intro t₁ ht₁ t₂ ht₂ hbEq
      change t₁.2.2 = t₂.2.2 at hbEq
      rw [Finset.mem_coe, Finset.mem_filter] at ht₁ ht₂
      have hcomb : combine t₁ = combine t₂ := ht₁.2.trans ht₂.2.symm
      have h1 : t₁.1 = t₂.1 := by
        funext e
        have h := congrFun hcomb ⟨e.val, hE_exc_sub e.2⟩
        simpa [combine, e.2] using h
      have h2 : t₁.2.1 = t₂.2.1 := by
        funext e
        have h := congrFun hcomb ⟨e.val, Finset.sdiff_subset e.2⟩
        have hnot : e.val ∉ E_exc := (Finset.mem_sdiff.mp e.2).2
        have eta : (⟨e.val, Finset.mem_sdiff.mpr ⟨Finset.sdiff_subset e.2,hnot⟩⟩ : E_good) = e := rfl
        simp only [combine, hnot, ↓reduceDIte,eta] at h
        by_cases hb : t₁.2.2 e = true
        · have hb2 : t₂.2.2 e = true := by rw [← hbEq]; exact hb
          have hp1 : 0 < (t₁.2.1 e).val := (Finset.mem_filter.mp ht₁.1).2 e hb
          have hp2 : 0 < (t₂.2.1 e).val := (Finset.mem_filter.mp ht₂.1).2 e hb2
          simp only [hb, hb2, hp1, hp2, ↓reduceDIte] at h
          have hv := congrArg Fin.val h
          change (t₁.2.1 e).val - 1 = (t₂.2.1 e).val - 1 at hv
          exact Fin.ext (by omega)
        · have hb2 : ¬ (t₂.2.2 e = true) := by rw [← hbEq]; exact hb
          simpa [hb, hb2] using h
      exact Prod.ext h1 (Prod.ext h2 hbEq)
    calc (Triples.filter fun t => combine t = ℓ).card
        = ((Triples.filter fun t => combine t = ℓ).image fun t => t.2.2).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (E_good → Bool)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 2 ^ E_good.card := by simp [Fintype.card_bool]
      _ ≤ 2 ^ D_e.card := Nat.pow_le_pow_right (by norm_num) (Finset.card_le_card Finset.sdiff_subset)
  have hcast : (((Triples.filter fun t => combine t = ℓ).card : ℕ) : ℝ) ≤ (2 : ℝ) ^ D_e.card := by
    exact_mod_cast hfib_card
  exact mul_le_mul_of_nonneg_right hcast (Finset.prod_nonneg fun e _ => hw e.val (ℓ e))

end
end NewtonI.Words
