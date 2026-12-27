import NewtonI.Net.Dyadic

/-! Newton-I, §3.1. Adapted from CoulombR3.Section1.{Defs,Weights,Net}.
The code scale N is the square of the particle number Z. Interactions are
attractive and the graph can be an arbitrary retained subset. -/
open scoped BigOperators Classical
open MeasureTheory Set
open CoulombR3.Section1 hiding
  GroupSystem TestGroup intervalB badDyadicInterval
  goodDyadicInterval goodDyadic_leaves_disjoint_of_level_le good_dyadic_level_depth card_bad_dyadicLevelNodes_le
  goodDyadicLeaves goodDyadicLeaves_props
namespace NewtonI.Net
noncomputable section
set_option maxHeartbeats 1600000

noncomputable def goodDyadicLeaves {k : ℕ} (TG : TestGroup k) (δ : ℝ) (D : ℕ) :
    Finset (ℕ × ℕ) :=
  (dyadicNodes D).filter (fun p : ℕ × ℕ =>
    goodDyadicInterval TG δ p.1 p.2 ∧
      (p.1 = 0 ∨ ¬ goodDyadicInterval TG δ (p.1 - 1) (p.2 / 2)))

/-- **Existence of the adaptive dyadic covering and its leaf count.**

Under a uniform bound `B(I) ≤ CB N²` and the per-level bad-interval estimate, the maximal
good dyadic intervals form a covering of `[0, s]` with at most
`1 + 2 (2s/δ + 2s/√(1/(2(1+L₀))) + Cbad (D+1))` members, where
`D = dyadicDepth N CB = ⌈log₂ (N (1 + √CB))⌉`. -/
theorem goodDyadicLeaves_props
    {k : ℕ} (TG : TestGroup k) {δ CB : ℝ}
    (hs : 0 < TG.t₁) (hδ1 : TG.N⁻¹ ≤ δ) (_hδ2 : δ ≤ 1)
    (hCB : 0 ≤ CB)
    (hBbound : ∀ (m j : ℕ), j < 2 ^ m →
      intervalB TG.toGroupSystem (dyadicLeft TG.t₁ m j) (dyadicRight TG.t₁ m j) ≤
        CB * TG.N ^ 2)
    (Cbad : ℕ)
    (hBad : ∀ (m : ℕ), ((TG.t₁ / (2 : ℝ) ^ m) ^ 2 * (1 + TG.L₀) ≤ 1 / 2) →
        (Finset.univ.filter (fun j : Fin (2 ^ m) => badDyadicInterval TG m j)).card ≤ Cbad) :
      (∀ p ∈ (goodDyadicLeaves TG δ (dyadicDepth TG.N CB)), p.2 < 2 ^ p.1) ∧
      (∀ p ∈ (goodDyadicLeaves TG δ (dyadicDepth TG.N CB)), goodDyadicInterval TG δ p.1 p.2) ∧
      (∀ p ∈ (goodDyadicLeaves TG δ (dyadicDepth TG.N CB)), p.1 = 0 ∨ ¬ goodDyadicInterval TG δ (p.1 - 1) (p.2 / 2)) ∧
      (∀ t ∈ Icc 0 TG.t₁, ∃ p ∈ (goodDyadicLeaves TG δ (dyadicDepth TG.N CB)), t ∈ dyadInterval TG.t₁ p.1 p.2) ∧
      (((goodDyadicLeaves TG δ (dyadicDepth TG.N CB)).card : ℝ) ≤ 1 + 2 * (2 * TG.t₁ / δ +
        2 * TG.t₁ / Real.sqrt (1 / (2 * (1 + TG.L₀))) +
        (Cbad : ℝ) * (dyadicDepth TG.N CB + 1))) ∧
      (∀ p ∈ (goodDyadicLeaves TG δ (dyadicDepth TG.N CB)), ∀ q ∈ (goodDyadicLeaves TG δ (dyadicDepth TG.N CB)), p ≠ q →
        Disjoint (Ioo (dyadicLeft TG.t₁ p.1 p.2) (dyadicRight TG.t₁ p.1 p.2))
          (Ioo (dyadicLeft TG.t₁ q.1 q.2) (dyadicRight TG.t₁ q.1 q.2))) := by
  classical
  let D := dyadicDepth TG.N CB
  let nodes := dyadicNodes D
  let leaves := goodDyadicLeaves TG δ D
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hpnode : p ∈ nodes := (Finset.mem_filter.mp hp).1
    exact (mem_dyadicNodes.mp hpnode).2
  · intro p hp
    exact (Finset.mem_filter.mp hp).2.1
  · intro p hp
    exact (Finset.mem_filter.mp hp).2.2
  · intro t ht
    rcases exists_mem_dyadInterval hs D ht.1 ht.2 with ⟨jD, htD⟩
    let jd : ℕ := (jD : ℕ)
    have hjd : jd < 2 ^ D := jD.isLt
    have hgoodD : goodDyadicInterval TG δ D jd :=
      good_dyadic_level_depth TG hs hδ1 hCB hBbound hjd
    let P : ℕ → Prop := fun m => m ≤ D ∧ goodDyadicInterval TG δ m (jd / 2 ^ (D - m))
    have hPD : P D := by
      refine ⟨le_rfl, ?_⟩
      simpa [P] using hgoodD
    have hPex : ∃ m, P m := ⟨D, hPD⟩
    let m0 := Nat.find hPex
    have hm0P : P m0 := Nat.find_spec hPex
    have hmin : ∀ m < m0, ¬ P m := fun m hm => Nat.find_min hPex hm
    have hj0 : jd / 2 ^ (D - m0) < 2 ^ m0 := by
      apply Nat.div_lt_of_lt_mul
      have hpow : 2 ^ (D - m0) * 2 ^ m0 = 2 ^ D := by
        rw [← pow_add, Nat.sub_add_cancel hm0P.1]
      rwa [hpow]
    have hparent_notgood : m0 = 0 ∨
        ¬ goodDyadicInterval TG δ (m0 - 1) ((jd / 2 ^ (D - m0)) / 2) := by
      by_cases hm0 : m0 = 0
      · exact Or.inl hm0
      · right
        have hm0pos : 1 ≤ m0 := Nat.pos_of_ne_zero hm0
        have hnotP := hmin (m0 - 1) (by omega)
        have hidx : jd / 2 ^ (D - (m0 - 1)) = (jd / 2 ^ (D - m0)) / 2 := by
          have hd : D - (m0 - 1) = (D - m0) + 1 := by omega
          calc jd / 2 ^ (D - (m0 - 1)) = jd / (2 ^ (D - m0) * 2) := by
                rw [hd, pow_succ]
            _ = (jd / 2 ^ (D - m0)) / 2 := by
                rw [← Nat.div_div_eq_div_mul]
        intro hg
        apply hnotP
        refine ⟨by omega, ?_⟩
        rw [hidx]
        exact hg
    have hpnode : (m0, jd / 2 ^ (D - m0)) ∈ nodes := by
      rw [mem_dyadicNodes]
      exact ⟨hm0P.1, hj0⟩
    have hpleaf : (m0, jd / 2 ^ (D - m0)) ∈ leaves := by
      change (m0, jd / 2 ^ (D - m0)) ∈
        nodes.filter (fun p : ℕ × ℕ =>
          goodDyadicInterval TG δ p.1 p.2 ∧
            (p.1 = 0 ∨ ¬ goodDyadicInterval TG δ (p.1 - 1) (p.2 / 2)))
      rw [Finset.mem_filter]
      exact ⟨hpnode, hm0P.2, hparent_notgood⟩
    have hjanc : jd < 2 ^ (m0 + (D - m0)) := by
      rw [Nat.add_sub_of_le hm0P.1]
      exact hjd
    have hanc := dyadInterval_subset_ancestor (s := TG.t₁) hs.le
      (m := m0) (d := D - m0) (j := jd) hjanc
    rw [Nat.add_sub_of_le hm0P.1] at hanc
    exact ⟨(m0, jd / 2 ^ (D - m0)), hpleaf, hanc htD⟩
  · -- leaf count
    let badNodes : Finset (ℕ × ℕ) :=
      nodes.filter (fun p : ℕ × ℕ => ¬ goodDyadicInterval TG δ p.1 p.2)
    have hleaves_le : leaves.card ≤ badNodes.card * 2 + 1 := by
      let nonRoot := leaves.filter (fun p : ℕ × ℕ => p.1 ≠ 0)
      have hsubset : leaves ⊆ nonRoot ∪ {(0, 0)} := by
        intro p hp
        by_cases h0 : p.1 = 0
        · rw [Finset.mem_union]
          right
          have hpnode : p ∈ nodes := (Finset.mem_filter.mp hp).1
          have hlt := (mem_dyadicNodes.mp hpnode).2
          have h2 : p.2 = 0 := by
            have hlt0 : p.2 < 2 ^ 0 := by simpa [h0] using hlt
            simp at hlt0
            omega
          exact Finset.mem_singleton.mpr (Prod.ext h0 h2)
        · rw [Finset.mem_union]
          left
          exact Finset.mem_filter.mpr ⟨hp, h0⟩
      have hcard1 : leaves.card ≤ nonRoot.card + 1 := by
        have h1 := Finset.card_le_card hsubset
        have h2 : (nonRoot ∪ ({(0, 0)} : Finset (ℕ × ℕ))).card ≤ nonRoot.card + 1 := by
          simpa using Finset.card_union_le nonRoot ({(0, 0)} : Finset (ℕ × ℕ))
        omega
      let childSet : ℕ × ℕ → Finset (ℕ × ℕ) := fun q =>
        {(q.1 + 1, 2 * q.2), (q.1 + 1, 2 * q.2 + 1)}
      let childrenBad : Finset (ℕ × ℕ) := badNodes.biUnion childSet
      have hnonroot_sub : nonRoot ⊆ childrenBad := by
        intro p hp
        rw [Finset.mem_filter] at hp
        rcases hp with ⟨hpleaf, hne0⟩
        rcases Finset.mem_filter.mp hpleaf with ⟨hpnode, hgood, hparent⟩
        have hbadparent : ¬ goodDyadicInterval TG δ (p.1 - 1) (p.2 / 2) := by
          rcases hparent with h0 | hnot
          · exact absurd h0 hne0
          · exact hnot
        have hpInfo := mem_dyadicNodes.mp hpnode
        have hparentnode : (p.1 - 1, p.2 / 2) ∈ badNodes := by
          rw [Finset.mem_filter]
          refine ⟨?_, hbadparent⟩
          rw [mem_dyadicNodes]
          constructor
          · omega
          · apply Nat.div_lt_of_lt_mul
            have hpow : 2 ^ p.1 = 2 * 2 ^ (p.1 - 1) := by
              have hp1 : p.1 = (p.1 - 1) + 1 := by omega
              calc 2 ^ p.1 = 2 ^ ((p.1 - 1) + 1) := congrArg (fun n => 2 ^ n) hp1
                _ = 2 ^ (p.1 - 1) * 2 := pow_succ _ _
                _ = 2 * 2 ^ (p.1 - 1) := by ring
            simpa [hpow] using hpInfo.2
        have hpchild : p ∈ childSet (p.1 - 1, p.2 / 2) := by
          have hq1 : (p.1 - 1) + 1 = p.1 := by omega
          have hq2 : p.2 = 2 * (p.2 / 2) + p.2 % 2 := by
            have := Nat.div_add_mod p.2 2
            omega
          rw [Finset.mem_insert, Finset.mem_singleton]
          rcases Nat.mod_two_eq_zero_or_one p.2 with hmod0 | hmod1
          · left
            apply Prod.ext
            · exact hq1.symm
            · have : p.2 = 2 * (p.2 / 2) := by omega
              exact this
          · right
            apply Prod.ext
            · exact hq1.symm
            · have : p.2 = 2 * (p.2 / 2) + 1 := by omega
              exact this
        exact Finset.mem_biUnion.mpr ⟨(p.1 - 1, p.2 / 2), hparentnode, hpchild⟩
      have hchildren_card : childrenBad.card ≤ badNodes.card * 2 := by
        calc childrenBad.card ≤ ∑ q ∈ badNodes, (childSet q).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _q ∈ badNodes, 2 := by
                refine Finset.sum_le_sum fun q _ => ?_
                simp [childSet]
          _ = badNodes.card * 2 := by simp
      have hnonroot_card : nonRoot.card ≤ badNodes.card * 2 :=
        (Finset.card_le_card hnonroot_sub).trans hchildren_card
      omega
    -- decompose bad nodes
    let longNodes := nodes.filter (fun p : ℕ × ℕ => δ < TG.t₁ / (2 : ℝ) ^ p.1)
    let c0 : ℝ := Real.sqrt (1 / (2 * (1 + TG.L₀)))
    let baseNodes := nodes.filter (fun p : ℕ × ℕ => c0 < TG.t₁ / (2 : ℝ) ^ p.1)
    let deepNodes := nodes.filter (fun p : ℕ × ℕ =>
      ((TG.t₁ / (2 : ℝ) ^ p.1) ^ 2 * (1 + TG.L₀) ≤ 1 / 2) ∧
        badDyadicInterval TG p.1 p.2)
    have hbad_sub : badNodes ⊆ (longNodes ∪ baseNodes) ∪ deepNodes := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rcases hp with ⟨hpnode, hnotgood⟩
      have hpInfo := mem_dyadicNodes.mp hpnode
      by_cases hlong : δ < TG.t₁ / (2 : ℝ) ^ p.1
      · rw [Finset.mem_union]
        left
        rw [Finset.mem_union]
        left
        exact Finset.mem_filter.mpr ⟨hpnode, hlong⟩
      · push Not at hlong
        have hlen_eq : dyadicRight TG.t₁ p.1 p.2 - dyadicLeft TG.t₁ p.1 p.2 =
            TG.t₁ / (2 : ℝ) ^ p.1 := dyadic_length TG.t₁ p.1 p.2
        have hleδ : dyadicRight TG.t₁ p.1 p.2 - dyadicLeft TG.t₁ p.1 p.2 ≤ δ := by
          rw [hlen_eq]
          exact hlong
        have hnotB : ¬ ((dyadicRight TG.t₁ p.1 p.2 - dyadicLeft TG.t₁ p.1 p.2) ^ 2 *
            intervalB TG.toGroupSystem (dyadicLeft TG.t₁ p.1 p.2)
              (dyadicRight TG.t₁ p.1 p.2) ≤ 1) := by
          intro hB
          exact hnotgood ⟨hleδ, hB⟩
        have hBgt : 1 < (dyadicRight TG.t₁ p.1 p.2 - dyadicLeft TG.t₁ p.1 p.2) ^ 2 *
            intervalB TG.toGroupSystem (dyadicLeft TG.t₁ p.1 p.2)
              (dyadicRight TG.t₁ p.1 p.2) := lt_of_not_ge hnotB
        have hbadB : badDyadicInterval TG p.1 p.2 := hBgt
        by_cases hbase : (TG.t₁ / (2 : ℝ) ^ p.1) ^ 2 * (1 + TG.L₀) ≤ 1 / 2
        · rw [Finset.mem_union]
          right
          refine Finset.mem_filter.mpr ⟨hpnode, hbase, ?_⟩
          simpa [hlen_eq] using hbadB
        · push Not at hbase
          rw [Finset.mem_union]
          left
          rw [Finset.mem_union]
          right
          refine Finset.mem_filter.mpr ⟨hpnode, ?_⟩
          have hpos : (0 : ℝ) < 1 + TG.L₀ := by linarith [TG.hL₀]
          have hsq : 1 / (2 * (1 + TG.L₀)) < (TG.t₁ / (2 : ℝ) ^ p.1) ^ 2 := by
            field_simp [ne_of_gt hpos] at hbase ⊢
            nlinarith
          have hlen_nn : 0 ≤ TG.t₁ / (2 : ℝ) ^ p.1 := by positivity
          exact (Real.sqrt_lt (by positivity : (0 : ℝ) ≤ 1 / (2 * (1 + TG.L₀)))
            hlen_nn).mpr hsq
    have hlong_card : (longNodes.card : ℝ) ≤ 2 * TG.t₁ / δ := by
      have hδpos : 0 < δ := lt_of_lt_of_le (inv_pos.mpr TG.hN) hδ1
      exact card_nodes_length_gt_le D hs hδpos
    have hbase_card : (baseNodes.card : ℝ) ≤ 2 * TG.t₁ / c0 := by
      have hc0pos : 0 < c0 := by
        have hpos : (0 : ℝ) < 1 / (2 * (1 + TG.L₀)) := by
          have : (0 : ℝ) < 1 + TG.L₀ := by linarith [TG.hL₀]
          positivity
        exact Real.sqrt_pos.mpr hpos
      exact card_nodes_length_gt_le D hs hc0pos
    have hdeep_card : deepNodes.card ≤ Cbad * (D + 1) := by
      let baseCond : ℕ → Prop := fun m =>
        ((TG.t₁ / (2 : ℝ) ^ m) ^ 2 * (1 + TG.L₀) ≤ 1 / 2)
      let levelDeep : ℕ → Finset (ℕ × ℕ) := fun m =>
        if baseCond m then
          (dyadicLevelNodes m).filter (fun p => badDyadicInterval TG p.1 p.2)
        else ∅
      have hdeep_sub : deepNodes ⊆ (Finset.range (D + 1)).biUnion levelDeep := by
        rintro ⟨m, j⟩ hp
        rw [Finset.mem_filter] at hp
        rcases hp with ⟨hpnode, hbaseCond, hbad⟩
        have hmj := mem_dyadicNodes.mp hpnode
        refine Finset.mem_biUnion.mpr ⟨m, ?_, ?_⟩
        · rw [Finset.mem_range]
          omega
        · have hbaseCond' : baseCond m := hbaseCond
          simp only [levelDeep, hbaseCond', ite_true]
          rw [Finset.mem_filter]
          exact ⟨(mem_dyadicLevelNodes).mpr hmj.2, hbad⟩
      have hlevel_card : ∀ m, (levelDeep m).card ≤ Cbad := by
        intro m
        by_cases hcond : baseCond m
        · simp only [levelDeep, hcond, ite_true]
          exact card_bad_dyadicLevelNodes_le TG m Cbad (hBad m hcond)
        · simp [levelDeep, hcond]
      have h1 : deepNodes.card ≤ ((Finset.range (D + 1)).biUnion levelDeep).card :=
        Finset.card_le_card hdeep_sub
      have h2 : ((Finset.range (D + 1)).biUnion levelDeep).card ≤
          ∑ m ∈ Finset.range (D + 1), (levelDeep m).card := Finset.card_biUnion_le
      have h3 : (∑ m ∈ Finset.range (D + 1), (levelDeep m).card) ≤
          ∑ _m ∈ Finset.range (D + 1), Cbad :=
        Finset.sum_le_sum fun m _ => hlevel_card m
      have h4 : (∑ _m ∈ Finset.range (D + 1), Cbad) = Cbad * (D + 1) := by
        rw [mul_comm]
        simp
      exact h1.trans (h2.trans (h3.trans_eq h4))
    have hbad_card_nat : badNodes.card ≤ longNodes.card + baseNodes.card + deepNodes.card := by
      have h1 : badNodes.card ≤ ((longNodes ∪ baseNodes) ∪ deepNodes).card :=
        Finset.card_le_card hbad_sub
      have h2 : ((longNodes ∪ baseNodes) ∪ deepNodes).card ≤
          (longNodes ∪ baseNodes).card + deepNodes.card := Finset.card_union_le _ _
      have h3 : (longNodes ∪ baseNodes).card ≤ longNodes.card + baseNodes.card :=
        Finset.card_union_le _ _
      omega
    have hleavesR : (leaves.card : ℝ) ≤ (badNodes.card : ℝ) * 2 + 1 := by
      exact_mod_cast hleaves_le
    have hbadR : (badNodes.card : ℝ) ≤ 2 * TG.t₁ / δ + 2 * TG.t₁ / c0 +
        (Cbad : ℝ) * (D + 1) := by
      have hdeepR : (deepNodes.card : ℝ) ≤ (Cbad : ℝ) * (D + 1) := by
        exact_mod_cast hdeep_card
      have hcast : (badNodes.card : ℝ) ≤
          (longNodes.card : ℝ) + (baseNodes.card : ℝ) + (deepNodes.card : ℝ) := by
        exact_mod_cast hbad_card_nat
      linarith [hlong_card, hbase_card, hdeepR, hcast]
    have hconv : 1 + 2 * (2 * TG.t₁ / δ + 2 * TG.t₁ / c0 +
        (Cbad : ℝ) * (D + 1)) =
        2 * (2 * TG.t₁ / δ + 2 * TG.t₁ / c0 + (Cbad : ℝ) * (D + 1)) + 1 := by ring
    rw [hconv]
    linarith
  · intro p hp q hq hpq
    have hpnode : p ∈ nodes := (Finset.mem_filter.mp hp).1
    have hqnode : q ∈ nodes := (Finset.mem_filter.mp hq).1
    have hpj : p.2 < 2 ^ p.1 := (mem_dyadicNodes.mp hpnode).2
    have hqj : q.2 < 2 ^ q.1 := (mem_dyadicNodes.mp hqnode).2
    have hgp : goodDyadicInterval TG δ p.1 p.2 := (Finset.mem_filter.mp hp).2.1
    have hppar : p.1 = 0 ∨ ¬ goodDyadicInterval TG δ (p.1 - 1) (p.2 / 2) :=
      (Finset.mem_filter.mp hp).2.2
    have hgq : goodDyadicInterval TG δ q.1 q.2 := (Finset.mem_filter.mp hq).2.1
    have hqpar : q.1 = 0 ∨ ¬ goodDyadicInterval TG δ (q.1 - 1) (q.2 / 2) :=
      (Finset.mem_filter.mp hq).2.2
    by_cases hle : p.1 ≤ q.1
    · exact goodDyadic_leaves_disjoint_of_level_le (δ := δ) TG hs hpj hqj hgp hppar hgq hqpar hle hpq
    · have hle' : q.1 ≤ p.1 := le_of_lt (lt_of_not_ge hle)
      have h := goodDyadic_leaves_disjoint_of_level_le (δ := δ) TG hs hqj hpj hgq hqpar
        hgp hppar hle' hpq.symm
      exact disjoint_comm.mpr h

end
end NewtonI.Net
