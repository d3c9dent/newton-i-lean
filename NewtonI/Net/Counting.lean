import NewtonI.Net.Transition

/-! Newton-I, §3.1. Adapted from CoulombR3.Section1.{Defs,Weights,Net}.
The code scale N is the square of the particle number Z. Interactions are
attractive and the graph can be an arbitrary retained subset. -/
open scoped BigOperators Classical
open MeasureTheory Set
open CoulombR3.Section1 hiding
  GroupSystem TestGroup IsNetGroup intervalB
  goodDyadicInterval adaptiveTree stateTokenAt treeToken
  exists_initial_finset exists_next_finset_of_prefix tree_token_count
namespace NewtonI.Net
noncomputable section
set_option maxHeartbeats 1600000

lemma tree_token_count
    {k : ℕ} (hk : 0 < k) (E : ℝ → R3 → R3) (L0 C0 Emax : ℝ)
    (hL0 : 0 ≤ L0) (hC0 : 0 < C0) (hEmax : 0 ≤ Emax)
    (hE_lip : ∀ t x y, ‖E t x - E t y‖ ≤ L0 * ‖x - y‖)
    (cls : Fin k → Fin k → Bool) {b N s δ : ℝ} {D : ℕ} {T : DyadicTree}
    {X : Type} (val : X → TestGroup k) {M : ℝ}
    (hs : 0 < s) (hN3 : 3 ≤ N) (hbpos : 0 < b) (hM : 0 ≤ M) (hδ2 : δ ≤ 1)
    {CB Ca : ℝ} (hCB : 0 ≤ CB) (hCa_ge : max 1 CB ≤ Ca)
    (hBbound : ∀ x, ∀ (m j : ℕ), j < 2 ^ m →
      intervalB (val x).toGroupSystem (dyadicLeft (val x).t₁ m j)
        (dyadicRight (val x).t₁ m j) ≤ CB * (val x).N ^ 2)
    (hDgood : ∀ x, ∀ j < 2 ^ D, goodDyadicInterval (val x) δ D j)
    (htree : ∀ x, adaptiveTree (val x) δ D 0 0 = T)
    (hclass : ∀ x, IsNetGroup E L0 C0 Emax b N s cls (val x))
    (hMbound : ∀ x i, ‖(val x).x i 0‖ ≤ M ∧ ‖(val x).u i 0‖ ≤ M) :
    let tok : X → Fin T.leaves → StateToken k := fun x => treeToken T s N b (val x)
    ∃ P : Finset (Fin T.leaves → StateToken k),
      (∀ x : X, PrefixCounting.prefixOf tok x T.leaves le_rfl ∈ P) ∧
      P.card ≤ ∏ j ∈ Finset.range T.leaves, treeBound k M s N b Ca L0 T j := by
  dsimp only
  let tok : X → Fin T.leaves → StateToken k := fun x => treeToken T s N b (val x)
  let B : ℕ → ℕ := fun i =>
    if h0 : i = 0 then initialBound k M s N b T
    else if hi : i < T.leaves then
      transitionBound k s N b Ca L0 T i (Nat.pos_of_ne_zero h0) hi
    else 1
  have hNpos : 0 < N := by linarith
  have hinit : ∃ T0 : Finset (StateToken k),
      T0.card ≤ initialBound k M s N b T ∧
      ∀ x : X, stateTokenAt (val x) s N b
        (DyadicTree.leafAt T ⟨0, DyadicTree.leaves_pos T⟩) ∈ T0 :=
    exists_initial_finset (k := k) (N := N) (s := s) (b := b) (δ := δ) (D := D)
      (T := T) X val (hs := hs) (hNpos := hNpos) (hbpos := hbpos) (hM := hM)
      (h_t₁ := fun x => (hclass x).2.1) (htree := htree) (hDgood := hDgood)
      (hMbound := hMbound)
  obtain ⟨initSet, hinit_card, hinit_mem⟩ := hinit
  have hnext_exists : ∀ (i : ℕ) (hi0 : 0 < i) (hiK : i < T.leaves) (x0 : X),
      ∃ F : Finset (StateToken k),
        F.card ≤ transitionBound k s N b Ca L0 T i hi0 hiK ∧
        ∀ x : X,
          PrefixCounting.prefixOf tok x i (le_of_lt hiK) =
            PrefixCounting.prefixOf tok x0 i (le_of_lt hiK) →
          tok x ⟨i, hiK⟩ ∈ F := by
    intro i hi0 hiK x0
    have h := exists_next_finset_of_prefix (k := k) (hk := hk) (E := E)
      (L0 := L0) (C0 := C0) (Emax := Emax) (hL0 := hL0) (hC0 := hC0)
      (hEmax := hEmax) (hE_lip := hE_lip) (cls := cls) (val := val)
      (hs := hs) (hN3 := hN3) (hbpos := hbpos) (hδ2 := hδ2)
      (hCB := hCB) (hCa_ge := hCa_ge) (hBbound := hBbound)
      (hDgood := hDgood) (htree := htree) (hclass := hclass)
      (i := i) (hi0 := hi0) (hiK := hiK) (x0 := x0)
    simpa [tok, treeToken] using h
  let next : ∀ i, (Fin i → StateToken k) → Finset (StateToken k) := fun i p =>
    if h0 : i = 0 then initSet
    else if hi : i < T.leaves then
      if h : ∃ x0 : X, PrefixCounting.prefixOf tok x0 i (le_of_lt hi) = p then
        Classical.choose (hnext_exists i (Nat.pos_of_ne_zero h0) hi (Classical.choose h))
      else ∅
    else ∅
  have hcard_next : ∀ i p, (next i p).card ≤ B i := by
    intro i p
    by_cases h0 : i = 0
    · subst h0
      simpa [next, B] using hinit_card
    · by_cases hi : i < T.leaves
      · by_cases h : ∃ x0 : X, PrefixCounting.prefixOf tok x0 i (le_of_lt hi) = p
        · have hspec := Classical.choose_spec
            (hnext_exists i (Nat.pos_of_ne_zero h0) hi (Classical.choose h))
          have hcard := hspec.1
          simpa [next, B, h0, hi, h] using hcard
        · simp [next, B, h0, hi, h]
      · simp [next, B, h0, hi]
  have hcover : ∀ (i : ℕ) (hiK : i < T.leaves) (p : Fin i → StateToken k) (x : X),
      PrefixCounting.prefixOf tok x i (le_of_lt hiK) = p →
      tok x ⟨i, hiK⟩ ∈ next i p := by
    intro i hiK p x hxp
    by_cases h0 : i = 0
    · have hieq : (⟨i, hiK⟩ : Fin T.leaves) =
          ⟨0, DyadicTree.leaves_pos T⟩ := by
        ext
        exact h0
      rw [hieq]
      simpa [next, h0, tok, treeToken] using hinit_mem x
    · have hreal : ∃ x0 : X, PrefixCounting.prefixOf tok x0 i (le_of_lt hiK) = p :=
        ⟨x, hxp⟩
      have hx0spec := Classical.choose_spec hreal
      have hspec := Classical.choose_spec
        (hnext_exists i (Nat.pos_of_ne_zero h0) hiK (Classical.choose hreal))
      have hmem := hspec.2 x (by rw [hxp, hx0spec])
      simpa [next, h0, hiK, hreal] using hmem
  have hpref_mem : ∀ x : X,
      PrefixCounting.prefixOf tok x T.leaves le_rfl ∈
        PrefixCounting.prefSet next T.leaves :=
    fun x => PrefixCounting.mem_prefSet_of_realized (tok := tok) (next := next)
      (hcover := hcover) T.leaves le_rfl x
  have hcard_pref := PrefixCounting.prefSet_card_le (Token := StateToken k)
    next B hcard_next T.leaves
  refine ⟨PrefixCounting.prefSet next T.leaves, ?_, ?_⟩
  · intro x
    exact hpref_mem x
  · simpa [B, treeBound, tok] using hcard_pref

end
end NewtonI.Net
