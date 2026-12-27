import NewtonI.Net.Leaves

/-! Newton-I, §3.1. Adapted from CoulombR3.Section1.{Defs,Weights,Net}.
The code scale N is the square of the particle number Z. Interactions are
attractive and the graph can be an arbitrary retained subset. -/
open scoped BigOperators Classical
open MeasureTheory Set
open CoulombR3.Section1 hiding
  TestGroup goodDyadicInterval dyadInterval_subset_J goodDyadicInterval_of_ancestor_add
  goodDyadicLeaves adaptiveTree adaptiveLeaves goodSubLeaves
  adaptiveLeaves_ne_nil goodSubLeaves_of_good goodSubLeaves_child_union goodSubLeaves_root
  adaptiveLeaves_toFinset_eq_goodSubLeaves goodSubLeaves_children_disjoint adaptiveLeaves_nodup adaptiveLeaves_length_eq_goodDyadicLeaves
  adaptiveLeaves_level_ge adaptiveTree_depths
namespace NewtonI.Net
noncomputable section
set_option maxHeartbeats 1600000

noncomputable def adaptiveTree {k : ℕ} (TG : TestGroup k) (δ : ℝ) :
    ℕ → ℕ → ℕ → DyadicTree
  | 0, _, _ => DyadicTree.leaf
  | d + 1, m, j =>
      if goodDyadicInterval TG δ m j then DyadicTree.leaf
      else DyadicTree.node (adaptiveTree TG δ d (m + 1) (2 * j))
          (adaptiveTree TG δ d (m + 1) (2 * j + 1))

/-- The leaves of the adaptive tree, in left-to-right order, with their dyadic indices. -/
noncomputable def adaptiveLeaves {k : ℕ} (TG : TestGroup k) (δ : ℝ) :
    ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, m, j => [(m, j)]
  | d + 1, m, j =>
      if goodDyadicInterval TG δ m j then [(m, j)]
      else adaptiveLeaves TG δ d (m + 1) (2 * j) ++
        adaptiveLeaves TG δ d (m + 1) (2 * j + 1)

/-- The maximal good leaves (from `goodDyadicLeaves`) that lie inside a dyadic node. -/
noncomputable def goodSubLeaves {k : ℕ} (TG : TestGroup k) (δ : ℝ) (D m j : ℕ) :
    Finset (ℕ × ℕ) :=
  (goodDyadicLeaves TG δ D).filter (fun p : ℕ × ℕ =>
    dyadInterval TG.t₁ p.1 p.2 ⊆ dyadInterval TG.t₁ m j)

lemma adaptiveLeaves_ne_nil {k : ℕ} (TG : TestGroup k) (δ : ℝ) :
    ∀ d m j, adaptiveLeaves TG δ d m j ≠ [] := by
  intro d
  induction d with
  | zero => intro m j; simp [adaptiveLeaves]
  | succ d ih =>
      intro m j
      by_cases hg : goodDyadicInterval TG δ m j
      · simp [adaptiveLeaves, hg]
      · have h1 := ih (m + 1) (2 * j)
        simp [adaptiveLeaves, hg, h1]

lemma goodSubLeaves_of_good {k : ℕ} (TG : TestGroup k) {δ : ℝ}
    (hs : 0 < TG.t₁) {D m j : ℕ} (hmD : m ≤ D) (hj : j < 2 ^ m)
    (hgood : goodDyadicInterval TG δ m j)
    (hpar : m = 0 ∨ ¬ goodDyadicInterval TG δ (m - 1) (j / 2)) :
    goodSubLeaves TG δ D m j = {(m, j)} := by
  have hnode : (m, j) ∈ dyadicNodes D := by
    rw [mem_dyadicNodes]
    exact ⟨hmD, hj⟩
  have hleaf : (m, j) ∈ goodDyadicLeaves TG δ D := by
    rw [goodDyadicLeaves, Finset.mem_filter]
    exact ⟨hnode, hgood, hpar⟩
  have hmem : (m, j) ∈ goodSubLeaves TG δ D m j := by
    rw [goodSubLeaves, Finset.mem_filter]
    exact ⟨hleaf, subset_rfl⟩
  have huniq : ∀ q ∈ goodSubLeaves TG δ D m j, q = (m, j) := by
    intro q hq
    rcases q with ⟨q1, q2⟩
    rw [goodSubLeaves, Finset.mem_filter] at hq
    rcases hq with ⟨hqleaf, hqsub⟩
    have hqleaf0 := hqleaf
    rw [goodDyadicLeaves, Finset.mem_filter] at hqleaf
    rcases hqleaf with ⟨hqnode, hqgood, hqpar⟩
    rw [mem_dyadicNodes] at hqnode
    have hqj : q2 < 2 ^ q1 := hqnode.2
    have hmlq : m ≤ q1 := by
      by_contra hnot
      have hlt : q1 < m := Nat.lt_of_not_ge hnot
      have hlen_le := dyadInterval_length_le_of_subset hs.le hqsub
      rw [dyadic_length, dyadic_length] at hlen_le
      have hpow : (2 : ℝ) ^ q1 < (2 : ℝ) ^ m :=
        pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hlt
      have hdiv_lt : TG.t₁ / (2 : ℝ) ^ m < TG.t₁ / (2 : ℝ) ^ q1 :=
        div_lt_div_of_pos_left hs (by positivity) hpow
      linarith
    have hanc := dyadic_ancestor_eq_of_interval_subset (s := TG.t₁) hs
      (m := m) (m' := q1) (j := j) (j' := q2) hmlq hqj hqsub
    by_cases hEq : q1 = m
    · subst hEq
      have hq2 : q2 = j := by simpa using hanc
      exact Prod.ext rfl hq2
    · have hlt : m < q1 := lt_of_le_of_ne hmlq (Ne.symm hEq)
      let d := q1 - m
      have hd : 1 ≤ d := by omega
      have hpdiv : (q2 / 2) / 2 ^ (d - 1) = j := by
        rw [Nat.div_div_eq_div_mul]
        have hpow : 2 * 2 ^ (d - 1) = 2 ^ d := by
          conv_rhs => rw [← Nat.sub_add_cancel hd]
          rw [pow_succ]
          ring
        rw [hpow]
        exact hanc
      have hindex_lt : q2 / 2 < 2 ^ (m + (d - 1)) := by
        have hltpow : q2 < 2 ^ (m + d) := by
          have hq1 : q1 = m + d := by omega
          rwa [hq1] at hqj
        have h2 : 2 ^ (m + d) = 2 * 2 ^ (m + (d - 1)) := by
          have hm : m + d = (m + (d - 1)) + 1 := by omega
          rw [hm, pow_succ, mul_comm]
        rw [h2] at hltpow
        exact Nat.div_lt_of_lt_mul hltpow
      have hgood_parent : goodDyadicInterval TG δ (q1 - 1) (q2 / 2) := by
        have hgood' := goodDyadicInterval_of_ancestor_add (TG := TG) (δ := δ) hs
          (m := m) (d := d - 1) (j := q2 / 2) hindex_lt (by
            rw [hpdiv]
            exact hgood)
        have hlevel : m + (d - 1) = q1 - 1 := by omega
        rwa [hlevel] at hgood'
      have hqnot0 : q1 ≠ 0 := by omega
      rcases hqpar with h0 | hnot
      · exact absurd h0 hqnot0
      · exact absurd hgood_parent hnot

  ext q
  simp only [Finset.mem_singleton]
  constructor
  · intro hq
    exact huniq q hq
  · intro hq
    rw [hq]
    exact hmem

lemma goodSubLeaves_child_union {k : ℕ} (TG : TestGroup k) {δ : ℝ}
    (hs : 0 < TG.t₁) {D m j : ℕ} (_hmD : m < D) (hj : j < 2 ^ m)
    (hnotgood : ¬ goodDyadicInterval TG δ m j) :
    goodSubLeaves TG δ D m j =
      goodSubLeaves TG δ D (m + 1) (2 * j) ∪
        goodSubLeaves TG δ D (m + 1) (2 * j + 1) := by
  have hpow : (2 : ℕ) ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
  have h2j : 2 * j < 2 ^ (m + 1) := by rw [hpow]; omega
  have h2j1 : 2 * j + 1 < 2 ^ (m + 1) := by omega
  have hchildL : dyadInterval TG.t₁ (m + 1) (2 * j) ⊆ dyadInterval TG.t₁ m j := by
    have h := dyadInterval_subset_parent (s := TG.t₁) hs.le (m := m + 1) (j := 2 * j)
      (by omega) h2j
    simpa using h
  have hchildR : dyadInterval TG.t₁ (m + 1) (2 * j + 1) ⊆ dyadInterval TG.t₁ m j := by
    have h := dyadInterval_subset_parent (s := TG.t₁) hs.le (m := m + 1)
      (j := 2 * j + 1) (by omega) h2j1
    have hidx : (2 * j + 1) / 2 = j := by omega
    simpa [hidx] using h
  ext q
  constructor
  · intro hq
    rcases q with ⟨q1, q2⟩
    rw [goodSubLeaves, Finset.mem_filter] at hq
    rcases hq with ⟨hqleaf, hqsub⟩
    have hqleaf0 := hqleaf
    rw [goodDyadicLeaves, Finset.mem_filter] at hqleaf
    rcases hqleaf with ⟨hqnode, hqgood, hqpar⟩
    rw [mem_dyadicNodes] at hqnode
    have hqj : q2 < 2 ^ q1 := hqnode.2
    have hmlq : m ≤ q1 := level_le_of_interval_subset hs hqsub
    have hq1gt : m < q1 := by
      rcases lt_or_eq_of_le hmlq with hlt | hEq
      · exact hlt
      · subst hEq
        have hq2 : q2 = j := by
          have hanc := dyadic_ancestor_eq_of_interval_subset (s := TG.t₁) hs
            (m := m) (m' := m) (j := j) (j' := q2) le_rfl hqj hqsub
          simpa using hanc
        rw [hq2] at hqgood
        exact absurd hqgood hnotgood
    have hanc := dyadic_ancestor_eq_of_interval_subset (s := TG.t₁) hs
      (m := m) (m' := q1) (j := j) (j' := q2) hmlq hqj hqsub
    let e := q1 - (m + 1)
    let kk := q2 / 2 ^ e
    have he1 : e + 1 = q1 - m := by omega
    have hkdiv : kk / 2 = j := by
      dsimp [kk]
      rw [Nat.div_div_eq_div_mul]
      have hpow2 : 2 ^ e * 2 = 2 ^ (e + 1) := by
        rw [pow_succ]
      rw [hpow2, he1]
      exact hanc
    have hk_cases : kk = 2 * j ∨ kk = 2 * j + 1 := by
      have hmod : kk % 2 = 0 ∨ kk % 2 = 1 := by
        have hlt := Nat.mod_lt kk (by norm_num : 0 < 2)
        omega
      have hdecomp := Nat.div_add_mod kk 2
      rw [hkdiv] at hdecomp
      rcases hmod with hmod | hmod <;> omega
    have hq2lt : q2 < 2 ^ q1 := hqj
    have hsubk : dyadInterval TG.t₁ q1 q2 ⊆ dyadInterval TG.t₁ (m + 1) kk := by
      have hq2pow : q2 < 2 ^ ((m + 1) + e) := by
        rwa [show (m + 1) + e = q1 by omega]
      have h := dyadInterval_subset_ancestor (s := TG.t₁) hs.le
        (m := m + 1) (d := e) (j := q2) hq2pow
      simpa [kk, show (m + 1) + e = q1 by omega] using h
    have hmemk : (q1, q2) ∈ goodSubLeaves TG δ D (m + 1) kk := by
      rw [goodSubLeaves, Finset.mem_filter]
      exact ⟨hqleaf0, hsubk⟩
    rcases hk_cases with hk | hk
    · rw [hk] at hmemk
      exact Finset.mem_union_left _ hmemk
    · rw [hk] at hmemk
      exact Finset.mem_union_right _ hmemk
  · intro hq
    rcases Finset.mem_union.mp hq with hq | hq
    · rw [goodSubLeaves, Finset.mem_filter] at hq
      rcases hq with ⟨hqleaf, hqsub⟩
      rw [goodSubLeaves, Finset.mem_filter]
      exact ⟨hqleaf, hqsub.trans hchildL⟩
    · rw [goodSubLeaves, Finset.mem_filter] at hq
      rcases hq with ⟨hqleaf, hqsub⟩
      rw [goodSubLeaves, Finset.mem_filter]
      exact ⟨hqleaf, hqsub.trans hchildR⟩

lemma goodSubLeaves_root {k : ℕ} (TG : TestGroup k) {δ : ℝ} (hs : 0 < TG.t₁) (D : ℕ) :
    goodSubLeaves TG δ D 0 0 = goodDyadicLeaves TG δ D := by
  ext p
  constructor
  · intro hp
    exact (Finset.mem_filter.mp hp).1
  · intro hp
    rw [goodDyadicLeaves] at hp
    rw [goodSubLeaves, Finset.mem_filter]
    refine ⟨hp, ?_⟩
    have hpnode : p ∈ dyadicNodes D := (Finset.mem_filter.mp hp).1
    rw [mem_dyadicNodes] at hpnode
    have hpj := hpnode.2
    have hsubJ := dyadInterval_subset_J TG hs hpj
    have hroot : TG.J = dyadInterval TG.t₁ 0 0 := by
      rw [dyadInterval_zero_zero]
      change Icc TG.t₀ TG.t₁ = Icc 0 TG.t₁
      rw [TG.ht₀]
    rwa [hroot] at hsubJ

lemma adaptiveLeaves_toFinset_eq_goodSubLeaves {k : ℕ} (TG : TestGroup k) {δ : ℝ}
    (hs : 0 < TG.t₁) {D : ℕ}
    (hDgood : ∀ j < 2 ^ D, goodDyadicInterval TG δ D j) :
    ∀ d m j, m + d = D → j < 2 ^ m →
      (m = 0 ∨ ¬ goodDyadicInterval TG δ (m - 1) (j / 2)) →
      (adaptiveLeaves TG δ d m j).toFinset = goodSubLeaves TG δ D m j := by
  intro d
  induction d with
  | zero =>
      intro m j hmd hj hpar
      have hmD : m ≤ D := by omega
      have hgood : goodDyadicInterval TG δ m j := by
        have hEq : m = D := by omega
        subst hEq
        exact hDgood j hj
      have hsub := goodSubLeaves_of_good (TG := TG) (δ := δ) hs
        (D := D) (m := m) (j := j) hmD hj hgood hpar
      simp [adaptiveLeaves, hsub]
  | succ d ih =>
      intro m j hmd hj hpar
      by_cases hgood : goodDyadicInterval TG δ m j
      · have hsub := goodSubLeaves_of_good (TG := TG) (δ := δ) hs
          (D := D) (m := m) (j := j) (by omega) hj hgood hpar
        simp [adaptiveLeaves, hgood, hsub]
      · have hpow : (2 : ℕ) ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
        have h2j : 2 * j < 2 ^ (m + 1) := by rw [hpow]; omega
        have h2j1 : 2 * j + 1 < 2 ^ (m + 1) := by omega
        have hL := ih (m + 1) (2 * j) (by omega) h2j (Or.inr (by simpa using hgood))
        have hR := ih (m + 1) (2 * j + 1) (by omega) h2j1
          (Or.inr (by
            have hidx : (2 * j + 1) / 2 = j := by omega
            simpa [hidx] using hgood))
        have hchild := goodSubLeaves_child_union (TG := TG) (δ := δ) hs
          (D := D) (m := m) (j := j) (by omega) hj hgood
        rw [adaptiveLeaves, ite_eq_right hgood, List.toFinset_append, hL, hR, hchild]

lemma goodSubLeaves_children_disjoint {k : ℕ} (TG : TestGroup k) {δ : ℝ}
    (hs : 0 < TG.t₁) (D m j : ℕ) :
    Disjoint (goodSubLeaves TG δ D (m + 1) (2 * j))
      (goodSubLeaves TG δ D (m + 1) (2 * j + 1)) := by
  rw [Finset.disjoint_left]
  intro q hqL hqR
  rw [goodSubLeaves, Finset.mem_filter] at hqL hqR
  rcases hqL with ⟨hqleaf, hqsubL⟩
  rcases hqR with ⟨_, hqsubR⟩
  rw [goodDyadicLeaves, Finset.mem_filter] at hqleaf
  have hqnode := hqleaf.1
  rw [mem_dyadicNodes] at hqnode
  have hqj := hqnode.2
  rcases dyadInterval_Ioo_nonempty (s := TG.t₁) hs q.1 q.2 with ⟨x, hx⟩
  have hxL : x ∈ Ioo (dyadicLeft TG.t₁ (m + 1) (2 * j))
      (dyadicRight TG.t₁ (m + 1) (2 * j)) := by
    have hIoo := Ioo_subset_Ioo_of_Icc_subset (dyadicLeft_le_right hs.le q.1 q.2)
      (by simpa only [dyadInterval_eq_Icc_dyadic] using hqsubL)
    exact hIoo hx
  have hxR : x ∈ Ioo (dyadicLeft TG.t₁ (m + 1) (2 * j + 1))
      (dyadicRight TG.t₁ (m + 1) (2 * j + 1)) := by
    have hIoo := Ioo_subset_Ioo_of_Icc_subset (dyadicLeft_le_right hs.le q.1 q.2)
      (by simpa only [dyadInterval_eq_Icc_dyadic] using hqsubR)
    exact hIoo hx
  have hdisj := dyadInterval_disjoint_of_ne (s := TG.t₁) hs (m := m + 1)
    (j := 2 * j) (j' := 2 * j + 1) (by omega)
  exact (Set.disjoint_left.mp hdisj hxL) hxR

lemma adaptiveLeaves_nodup {k : ℕ} (TG : TestGroup k) {δ : ℝ} (hs : 0 < TG.t₁)
    {D : ℕ} (hDgood : ∀ j < 2 ^ D, goodDyadicInterval TG δ D j) :
    ∀ d m j, m + d = D → j < 2 ^ m →
      (m = 0 ∨ ¬ goodDyadicInterval TG δ (m - 1) (j / 2)) →
      (adaptiveLeaves TG δ d m j).Nodup := by
  intro d
  induction d with
  | zero => intro m j hmd hj hpar; simp [adaptiveLeaves]
  | succ d ih =>
      intro m j hmd hj hpar
      by_cases hgood : goodDyadicInterval TG δ m j
      · simp [adaptiveLeaves, hgood]
      · rw [adaptiveLeaves, ite_eq_right hgood]
        have hpow : (2 : ℕ) ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
        have h2j : 2 * j < 2 ^ (m + 1) := by rw [hpow]; omega
        have h2j1 : 2 * j + 1 < 2 ^ (m + 1) := by omega
        have hparL : m + 1 = 0 ∨
            ¬ goodDyadicInterval TG δ (m + 1 - 1) ((2 * j) / 2) :=
          Or.inr (by simpa using hgood)
        have hparR : m + 1 = 0 ∨
            ¬ goodDyadicInterval TG δ (m + 1 - 1) ((2 * j + 1) / 2) :=
          Or.inr (by
            have hidx : (2 * j + 1) / 2 = j := by omega
            simpa [hidx] using hgood)
        have hL := ih (m + 1) (2 * j) (by omega) h2j hparL
        have hR := ih (m + 1) (2 * j + 1) (by omega) h2j1 hparR
        have hdisj : Disjoint (adaptiveLeaves TG δ d (m + 1) (2 * j)).toFinset
            (adaptiveLeaves TG δ d (m + 1) (2 * j + 1)).toFinset := by
          rw [adaptiveLeaves_toFinset_eq_goodSubLeaves (TG := TG) (δ := δ) hs
              (D := D) hDgood d (m + 1) (2 * j) (by omega) h2j hparL,
            adaptiveLeaves_toFinset_eq_goodSubLeaves (TG := TG) (δ := δ) hs
              (D := D) hDgood d (m + 1) (2 * j + 1) (by omega) h2j1 hparR]
          exact goodSubLeaves_children_disjoint TG hs D m j
        rw [List.nodup_append]
        refine ⟨hL, hR, ?_⟩
        intro a ha b hb hab
        subst hab
        have ha' : a ∈ (adaptiveLeaves TG δ d (m + 1) (2 * j)).toFinset :=
          List.mem_toFinset.mpr ha
        have hb' : a ∈ (adaptiveLeaves TG δ d (m + 1) (2 * j + 1)).toFinset :=
          List.mem_toFinset.mpr hb
        exact (Finset.disjoint_left.mp hdisj ha') hb'

lemma adaptiveLeaves_length_eq_goodDyadicLeaves {k : ℕ} (TG : TestGroup k) {δ : ℝ}
    (hs : 0 < TG.t₁) {D : ℕ}
    (hDgood : ∀ j < 2 ^ D, goodDyadicInterval TG δ D j) :
    (adaptiveLeaves TG δ D 0 0).length = (goodDyadicLeaves TG δ D).card := by
  have hnodup := adaptiveLeaves_nodup (TG := TG) (δ := δ) hs (D := D) hDgood
    D 0 0 (by omega) (by norm_num) (Or.inl rfl)
  have hset := adaptiveLeaves_toFinset_eq_goodSubLeaves (TG := TG) (δ := δ) hs
    (D := D) hDgood D 0 0 (by omega) (by norm_num) (Or.inl rfl)
  have hset' : (adaptiveLeaves TG δ D 0 0).toFinset = goodDyadicLeaves TG δ D := by
    rw [hset, goodSubLeaves_root TG hs D]
  have hcard := List.toFinset_card_of_nodup hnodup
  rw [hset'] at hcard
  exact hcard.symm

lemma adaptiveLeaves_level_ge {k : ℕ} (TG : TestGroup k) (δ : ℝ) :
    ∀ d m j, ∀ p ∈ adaptiveLeaves TG δ d m j, m ≤ p.1 := by
  intro d
  induction d with
  | zero =>
      intro m j p hp
      simp [adaptiveLeaves] at hp
      subst hp
      omega
  | succ d ih =>
      intro m j p hp
      by_cases hgood : goodDyadicInterval TG δ m j
      · simp [adaptiveLeaves, hgood] at hp
        subst hp
        omega
      · rw [adaptiveLeaves, ite_eq_right hgood] at hp
        rcases List.mem_append.mp hp with hp | hp
        · have hge := ih (m + 1) (2 * j) p hp
          omega
        · have hge := ih (m + 1) (2 * j + 1) p hp
          omega

lemma adaptiveTree_depths {k : ℕ} (TG : TestGroup k) (δ : ℝ) :
    ∀ d m j, (adaptiveTree TG δ d m j).depths =
      (adaptiveLeaves TG δ d m j).map (fun p : ℕ × ℕ => p.1 - m) := by
  intro d
  induction d with
  | zero =>
      intro m j
      simp [adaptiveTree, adaptiveLeaves, DyadicTree.depths]
  | succ d ih =>
      intro m j
      by_cases hgood : goodDyadicInterval TG δ m j
      · simp [adaptiveTree, adaptiveLeaves, hgood, DyadicTree.depths]
      · rw [adaptiveTree, ite_eq_right hgood, adaptiveLeaves, ite_eq_right hgood]
        simp only [DyadicTree.depths]
        let L := adaptiveLeaves TG δ d (m + 1) (2 * j)
        let R := adaptiveLeaves TG δ d (m + 1) (2 * j + 1)
        have hmapL : (L.map (fun p : ℕ × ℕ => p.1 - (m + 1))).map (· + 1) =
            L.map (fun p : ℕ × ℕ => p.1 - m) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro p hp
          simp only [Function.comp_apply]
          have hge := adaptiveLeaves_level_ge (TG := TG) (δ := δ) d (m + 1) (2 * j) p hp
          omega
        have hmapR : (R.map (fun p : ℕ × ℕ => p.1 - (m + 1))).map (· + 1) =
            R.map (fun p : ℕ × ℕ => p.1 - m) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro p hp
          simp only [Function.comp_apply]
          have hge := adaptiveLeaves_level_ge (TG := TG) (δ := δ) d
            (m + 1) (2 * j + 1) p hp
          omega
        rw [ih (m + 1) (2 * j), ih (m + 1) (2 * j + 1)]
        dsimp [L, R] at hmapL hmapR
        rw [hmapL, hmapR, List.map_append]

end
end NewtonI.Net
