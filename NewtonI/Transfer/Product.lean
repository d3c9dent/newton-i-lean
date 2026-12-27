import NewtonI.Transfer.Gauge

/-! Disjoint intervals may be unordered, adjacent, reversed, or have
zero length. The product of their gains is bounded by a single gain. -/
open Set
namespace NewtonI.Transfer
noncomputable section
set_option maxHeartbeats 700000

def gain (W : ℝ → ℝ) (a b : ℝ) := W (max a b) / W (min a b)
variable {W : ℝ → ℝ} {a b c : ℝ} {ι : Type*}

lemma gain_comm (W : ℝ → ℝ) (a b : ℝ) : gain W a b = gain W b a := by
  rw [gain,gain,max_comm,min_comm]
lemma gain_of_le (W : ℝ → ℝ) (h : a ≤ b) : gain W a b = W b / W a := by
  rw [gain,max_eq_right h,min_eq_left h]
lemma gain_ge (hp : ∀ t, 0 < W t) (hm : Monotone W) (a b : ℝ) : 1 ≤ gain W a b :=
  (one_le_div (hp _)).mpr (hm min_le_max)
lemma gain_mono (hp : ∀ t, 0 < W t) (hm : Monotone W) {s t : ℝ} (h : uIcc a b ⊆ uIcc s t) :
    gain W a b ≤ gain W s t := by
  obtain ⟨hl,hr⟩ := Icc_subset_Icc_iff (show min a b ≤ max a b from min_le_max) |>.mp h
  exact div_le_div₀ (hp _).le (hm hr) (hp _) (hm hl)

lemma gain_mul (hp : ∀ t, 0 < W t) (h : c ∈ uIcc a b) :
    gain W a c * gain W c b = gain W a b := by
  rcases mem_uIcc.mp h with h|h
  · rw [mul_comm,gain_of_le W h.1,gain_of_le W h.2,gain_of_le W (h.1.trans h.2),
      div_mul_div_cancel₀ (hp _).ne']
  · rw [gain_comm W a c,gain_comm W c b,gain_comm W a b,gain_of_le W h.1,
      gain_of_le W h.2,gain_of_le W (h.1.trans h.2),div_mul_div_cancel₀ (hp _).ne']

lemma prod_intervals (hp : ∀ t, 0 < W t) (hm : Monotone W) (S : Finset ι)
    (l r : ι → ℝ) (hab : a ≤ b) (hl : ∀ i ∈ S, a ≤ l i) (hr : ∀ i ∈ S, r i ≤ b)
    (hs : ∀ i ∈ S, l i < r i)
    (hd : (↑S : Set ι).PairwiseDisjoint (fun i => Ioo (l i) (r i))) :
    ∏ i ∈ S, (W (r i) / W (l i)) ≤ W b / W a := by
  classical
  induction S using Finset.strongInductionOn generalizing a with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|hne
    · rw [he,Finset.prod_empty]
      exact (one_le_div (hp _)).mpr (hm hab)
    obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image S l hne
    have hrest (j) (hj : j ∈ S.erase i) : r i ≤ l j := by
      obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
      have hd' := Ioo_disjoint_Ioo.mp (hd hi hj (Ne.symm hne))
      rw [max_eq_right (hmin j hj)] at hd'
      exact (min_le_iff.mp hd').resolve_right (hs j hj).not_ge
    have sub := Finset.erase_subset i S
    have hi' := ih (S.erase i) (Finset.erase_ssubset hi) (hr i hi) hrest
      (fun j hj => hr j (sub hj)) (fun j hj => hs j (sub hj)) (hd.subset sub)
    rw [← Finset.prod_erase_mul _ _ hi]
    apply (mul_le_mul_of_nonneg_right hi' (div_pos (hp _) (hp _)).le).trans
    rw [div_mul_div_cancel₀ (hp _).ne']
    exact div_le_div₀ (hp _).le le_rfl (hp _) (hm (hl i hi))

theorem gain_product (hp : ∀ t, 0 < W t) (hm : Monotone W) (S : Finset ι)
    (l r : ι → ℝ) (hab : a ≤ b) (hl : ∀ i ∈ S, l i ∈ Icc a b)
    (hr : ∀ i ∈ S, r i ∈ Icc a b)
    (hd : (↑S : Set ι).PairwiseDisjoint
      (fun i => Ioo (min (l i) (r i)) (max (l i) (r i)))) :
    ∏ i ∈ S, gain W (l i) (r i) ≤ gain W a b := by
  classical
  let A := S.filter fun i => min (l i) (r i) < max (l i) (r i)
  have he : ∏ i ∈ A, gain W (l i) (r i) = ∏ i ∈ S, gain W (l i) (r i) := by
    apply Finset.prod_filter_of_ne
    intro i _ h
    exact min_le_max.lt_of_ne fun e => h (by rw [gain,e,div_self (hp _).ne'])
  have sub : A ⊆ S := Finset.filter_subset _ _
  rw [← he,gain_of_le W hab]
  exact prod_intervals hp hm A (fun i => min (l i) (r i)) (fun i => max (l i) (r i)) hab
    (fun i hi => le_min (hl i (sub hi)).1 (hr i (sub hi)).1)
    (fun i hi => max_le (hl i (sub hi)).2 (hr i (sub hi)).2)
    (fun _ hi => (Finset.mem_filter.mp hi).2) (hd.subset sub)

def weight (δ τ : ℝ) (k : ℕ) (t : ℝ) := gauge δ τ t ^ k
lemma weight_pos {δ : ℝ} (hd : 0 < δ) (τ : ℝ) (k : ℕ) (t : ℝ) :
    0 < weight δ τ k t := pow_pos (gauge_pos hd _ _) _
lemma weight_mono {δ : ℝ} (hd : 0 < δ) (τ : ℝ) (k : ℕ) :
    Monotone (weight δ τ k) :=
  fun _ _ h => pow_le_pow_left₀ (gauge_pos hd _ _).le (gauge_mono hd τ h) k

lemma gain_span {δ τ T : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (ht : τ ∈ Icc 0 T)
    (hT : T ≤ 1) (k : ℕ) :
    gain (weight δ τ k) 0 T ≤ (2 / δ)^(2*k) := by
  rw [gain_of_le _ (ht.1.trans ht.2),weight,weight,← div_pow,pow_mul]
  exact pow_le_pow_left₀ (div_pos (gauge_pos hd _ _) (gauge_pos hd _ _)).le
    (gauge_span hd hd' ht hT) k

end
end NewtonI.Transfer
