import NewtonI.Net.Tokens

/-! Newton-I, §3.1. Adapted from CoulombR3.Section1.{Defs,Weights,Net}.
The code scale N is the square of the particle number Z. Interactions are
attractive and the graph can be an arbitrary retained subset. -/
open scoped BigOperators Classical
open MeasureTheory Set
open CoulombR3.Section1 hiding
  GroupSystem TestGroup IsNetGroup intervalB
  intervalB_le goodDyadicInterval leaf_stability adaptiveTree
  leafAt_good leafAt_mem_dyadicNodes leafAt_adjacent leafAt_interval_subset_J
  leafScale_sq_mul_intervalB_le stateTokenAt treeToken stateTokenAt_eq_record
  leaf_transition_bound exists_next_finset_of_prefix
namespace NewtonI.Net
noncomputable section
set_option maxHeartbeats 1600000

lemma leaf_transition_bound
    {k : ℕ} (hk : 0 < k) (E : ℝ → R3 → R3) (L0 C0 Emax : ℝ)
    (_hL0 : 0 ≤ L0) (_hC0 : 0 < C0) (_hEmax : 0 ≤ Emax)
    (hE_lip : ∀ t x y, ‖E t x - E t y‖ ≤ L0 * ‖x - y‖)
    (cls : Fin k → Fin k → Bool) (TG₁ TG₂ : TestGroup k)
    {b N s δ CB Ca : ℝ} {D : ℕ} {T : DyadicTree}
    (hs : 0 < s) (hN3 : 3 ≤ N) (hδ2 : δ ≤ 1)
    (hCB : 0 ≤ CB) (hCa_ge : max 1 CB ≤ Ca)
    (hBbound₁ : ∀ (m j : ℕ), j < 2 ^ m →
      intervalB TG₁.toGroupSystem (dyadicLeft TG₁.t₁ m j) (dyadicRight TG₁.t₁ m j) ≤
        CB * TG₁.N ^ 2)
    (hBbound₂ : ∀ (m j : ℕ), j < 2 ^ m →
      intervalB TG₂.toGroupSystem (dyadicLeft TG₂.t₁ m j) (dyadicRight TG₂.t₁ m j) ≤
        CB * TG₂.N ^ 2)
    (hDgood₁ : ∀ j < 2 ^ D, goodDyadicInterval TG₁ δ D j)
    (hDgood₂ : ∀ j < 2 ^ D, goodDyadicInterval TG₂ δ D j)
    (hTree₁ : adaptiveTree TG₁ δ D 0 0 = T)
    (hTree₂ : adaptiveTree TG₂ δ D 0 0 = T)
    (hclass₁ : IsNetGroup E L0 C0 Emax b N s cls TG₁)
    (hclass₂ : IsNetGroup E L0 C0 Emax b N s cls TG₂)
    (hbpos : 0 < b) (j : ℕ) (hj : j + 1 < T.leaves)
    (htok : stateTokenAt TG₁ s N b (DyadicTree.leafAt T ⟨j, by omega⟩) =
      stateTokenAt TG₂ s N b (DyadicTree.leafAt T ⟨j, by omega⟩)) :
    let p := DyadicTree.leafAt T ⟨j, by omega⟩
    let q := DyadicTree.leafAt T ⟨j + 1, hj⟩
    (∀ i : Fin k, ‖TG₁.x i (dyadicLeft s q.1 q.2) -
        TG₂.x i (dyadicLeft s q.1 q.2)‖ ≤
      leafStabilityConst k Ca L0 * leafScale s N p * b) ∧
    (∀ i : Fin k, ‖TG₁.u i (dyadicLeft s q.1 q.2) -
        TG₂.u i (dyadicLeft s q.1 q.2)‖ ≤
      (leafStabilityConst k Ca L0 + 2) * b) := by
  dsimp only
  rcases hclass₁ with ⟨hN₁, h_s₁, hL₀₁, hC₀₁, hE₀₁, hG₁, hcls₁, hF₁, hg₁J⟩
  rcases hclass₂ with ⟨hN₂, h_s₂, hL₀₂, hC₀₂, hE₀₂, hG₂, hcls₂, hF₂, hg₂J⟩
  set p : ℕ × ℕ := DyadicTree.leafAt T ⟨j, by omega⟩
  set q : ℕ × ℕ := DyadicTree.leafAt T ⟨j + 1, hj⟩
  set α : ℝ := dyadicLeft s p.1 p.2
  set β : ℝ := dyadicRight s p.1 p.2
  set a : ℝ := leafScale s N p
  have hs₁ : 0 < TG₁.t₁ := by rw [h_s₁]; exact hs
  have hs₂ : 0 < TG₂.t₁ := by rw [h_s₂]; exact hs
  have hNpos : 0 < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hgood₁ : goodDyadicInterval TG₁ δ p.1 p.2 := by
    simpa [p] using leafAt_good TG₁ hs₁ hTree₁ hDgood₁ ⟨j, by omega⟩
  have hgood₂ : goodDyadicInterval TG₂ δ p.1 p.2 := by
    simpa [p] using leafAt_good TG₂ hs₂ hTree₂ hDgood₂ ⟨j, by omega⟩
  have hpnode₁ : p ∈ dyadicNodes D := by
    simpa [p] using leafAt_mem_dyadicNodes TG₁ hs₁ hTree₁ hDgood₁ ⟨j, by omega⟩
  have hpnode₂ : p ∈ dyadicNodes D := by
    simpa [p] using leafAt_mem_dyadicNodes TG₂ hs₂ hTree₂ hDgood₂ ⟨j, by omega⟩
  have hpj₁ : p.2 < 2 ^ p.1 := (mem_dyadicNodes.mp hpnode₁).2
  have hpj₂ : p.2 < 2 ^ p.1 := (mem_dyadicNodes.mp hpnode₂).2
  have hBclosen₁ := leafScale_sq_mul_intervalB_le TG₁ hCB hs₁ p
    (hBbound₁ p.1 p.2 hpj₁) hgood₁
  have hBclosen₂ := leafScale_sq_mul_intervalB_le TG₂ hCB hs₂ p
    (hBbound₂ p.1 p.2 hpj₂) hgood₂
  have hB₁ : a ^ 2 * intervalB TG₁.toGroupSystem α β ≤ Ca := by
    have h' : a ^ 2 * intervalB TG₁.toGroupSystem α β ≤ max 1 CB := by
      simpa [a, α, β, p, h_s₁, hN₁] using hBclosen₁
    exact h'.trans hCa_ge
  have hB₂ : a ^ 2 * intervalB TG₂.toGroupSystem α β ≤ Ca := by
    have h' : a ^ 2 * intervalB TG₂.toGroupSystem α β ≤ max 1 CB := by
      simpa [a, α, β, p, h_s₂, hN₂] using hBclosen₂
    exact h'.trans hCa_ge
  have ha : 0 < a := by simpa [a, p] using leafScale_pos hs hNpos p
  have hLgood₁_le : β - α ≤ δ := by simpa [dyadInterval, α, β, p, h_s₁] using hgood₁.1
  have ha1 : a ≤ 1 := by
    simpa [a, p] using leafScale_le_one (s := s) (N := N) (δ := δ) hN1 hδ2 hLgood₁_le
  have hαβ : α ≤ β := by
    simpa [α, β] using dyadicLeft_le_right (s := s) hs.le p.1 p.2
  have hlenI : β - α ≤ a := by
    simpa [a, α, β] using leafScale_len_le s N p
  have hI₁ : Icc α β ⊆ TG₁.J := by
    have h := leafAt_interval_subset_J TG₁ hs₁ hTree₁ hDgood₁ ⟨j, by omega⟩
    rw [dyadInterval_eq_Icc_dyadic] at h
    simpa [α, β, p, h_s₁] using h
  have hI₂ : Icc α β ⊆ TG₂.J := by
    have h := leafAt_interval_subset_J TG₂ hs₂ hTree₂ hDgood₂ ⟨j, by omega⟩
    rw [dyadInterval_eq_Icc_dyadic] at h
    simpa [α, β, p, h_s₂] using h
  have hg₁ : ∀ i, ∀ t ∈ Icc α β, ‖TG₁.g i t‖ ≤ b := by
    intro i t ht
    exact hg₁J i t (hI₁ ht)
  have hg₂ : ∀ i, ∀ t ∈ Icc α β, ‖TG₂.g i t‖ ≤ b := by
    intro i t ht
    exact hg₂J i t (hI₂ ht)
  have hrec : (∀ i, ‖TG₁.x i α - TG₂.x i α‖ ≤ a * b) ∧
      (∀ i, ‖TG₁.u i α - TG₂.u i α‖ ≤ b) := by
    have h := stateTokenAt_eq_record TG₁ TG₂ hs hNpos hbpos p htok
    constructor
    · intro i
      simpa [a, α, p] using h.1 i
    · intro i
      simpa [α, p] using h.2 i
  have hN_eq : TG₁.N = TG₂.N := by rw [hN₁, hN₂]
  have hcls_eq : TG₁.cls = TG₂.cls := by rw [hcls₁, hcls₂]
  have hE_lip₁ : ∀ t x y, ‖E t x - E t y‖ ≤ TG₁.L₀ * ‖x - y‖ := by
    intro t x y
    rw [hL₀₁]
    exact hE_lip t x y
  have hCa : 0 ≤ Ca := by
    have hmax : 0 ≤ max 1 CB := le_trans zero_le_one (le_max_left _ _)
    exact hmax.trans hCa_ge
  have hstab := leaf_stability (k := k) hk TG₁ TG₂ hN_eq hcls_eq E hF₁ hF₂ hE_lip₁
    (a := a) (Ca := Ca) (b := b) (α := α) (β := β)
    ha ha1 hCa hbpos.le hαβ hlenI hI₁ hI₂ hB₁ hB₂ hg₁ hg₂ hrec.1 hrec.2
  have hβI : β ∈ Icc α β := ⟨hαβ, le_rfl⟩
  have hadj := leafAt_adjacent TG₁ δ hTree₁ hj
  have hβq : β = dyadicLeft s q.1 q.2 := by
    have hadj' : dyadicRight s p.1 p.2 = dyadicLeft s q.1 q.2 := by
      simpa [p, q, h_s₁] using hadj
    rw [← hadj']
  have hCs : leafStabilityConst k Ca TG₁.L₀ = leafStabilityConst k Ca L0 := by rw [hL₀₁]
  constructor
  · intro i
    have h := hstab.1 i β hβI
    have h' : ‖TG₁.x i β - TG₂.x i β‖ ≤
        leafStabilityConst k Ca L0 * a * b := by
      simpa [hCs] using h
    simpa [a, hβq] using h'
  · intro i
    have hv := hstab.2 i β hβI
    have hv' : ‖TG₁.v i β - TG₂.v i β‖ ≤ leafStabilityConst k Ca L0 * b := by
      simpa [hCs] using hv
    have hβJ₁ : β ∈ TG₁.J := hI₁ hβI
    have hβJ₂ : β ∈ TG₂.J := hI₂ hβI
    have hu_eq : TG₁.u i β - TG₂.u i β =
        (TG₁.v i β - TG₂.v i β) - (TG₁.g i β - TG₂.g i β) := by
      rw [TG₁.hv_eq i β hβJ₁, TG₂.hv_eq i β hβJ₂]
      abel
    have hu_bound : ‖TG₁.u i β - TG₂.u i β‖ ≤
        ‖TG₁.v i β - TG₂.v i β‖ + ‖TG₁.g i β - TG₂.g i β‖ := by
      rw [hu_eq]
      exact norm_sub_le _ _
    have hgdiff : ‖TG₁.g i β - TG₂.g i β‖ ≤ 2 * b := by
      have h1 : ‖TG₁.g i β‖ ≤ b := hg₁ i β hβI
      have h2 : ‖TG₂.g i β‖ ≤ b := hg₂ i β hβI
      have h3 : ‖TG₁.g i β - TG₂.g i β‖ ≤ ‖TG₁.g i β‖ + ‖TG₂.g i β‖ :=
        norm_sub_le _ _
      linarith
    have hu' : ‖TG₁.u i β - TG₂.u i β‖ ≤
        (leafStabilityConst k Ca L0 + 2) * b := by
      have hcomb : ‖TG₁.v i β - TG₂.v i β‖ + ‖TG₁.g i β - TG₂.g i β‖ ≤
          leafStabilityConst k Ca L0 * b + 2 * b := by
        linarith
      calc ‖TG₁.u i β - TG₂.u i β‖
          ≤ ‖TG₁.v i β - TG₂.v i β‖ + ‖TG₁.g i β - TG₂.g i β‖ := hu_bound
        _ ≤ leafStabilityConst k Ca L0 * b + 2 * b := hcomb
        _ = (leafStabilityConst k Ca L0 + 2) * b := by ring
    simpa [hβq] using hu'

lemma exists_next_finset_of_prefix
    {k : ℕ} (hk : 0 < k) (E : ℝ → R3 → R3) (L0 C0 Emax : ℝ)
    (hL0 : 0 ≤ L0) (hC0 : 0 < C0) (hEmax : 0 ≤ Emax)
    (hE_lip : ∀ t x y, ‖E t x - E t y‖ ≤ L0 * ‖x - y‖)
    (cls : Fin k → Fin k → Bool) {b N s δ : ℝ} {D : ℕ} {T : DyadicTree}
    {X : Type} (val : X → TestGroup k)
    (hs : 0 < s) (hN3 : 3 ≤ N) (hbpos : 0 < b) (hδ2 : δ ≤ 1)
    {CB Ca : ℝ} (hCB : 0 ≤ CB) (hCa_ge : max 1 CB ≤ Ca)
    (hBbound : ∀ x, ∀ (m j : ℕ), j < 2 ^ m →
      intervalB (val x).toGroupSystem (dyadicLeft (val x).t₁ m j)
        (dyadicRight (val x).t₁ m j) ≤ CB * (val x).N ^ 2)
    (hDgood : ∀ x, ∀ j < 2 ^ D, goodDyadicInterval (val x) δ D j)
    (htree : ∀ x, adaptiveTree (val x) δ D 0 0 = T)
    (hclass : ∀ x, IsNetGroup E L0 C0 Emax b N s cls (val x))
    (i : ℕ) (hi0 : 0 < i) (hiK : i < T.leaves) (x0 : X) :
    let tok : X → Fin T.leaves → StateToken k := fun x => treeToken T s N b (val x)
    ∃ F : Finset (StateToken k),
      F.card ≤ transitionBound k s N b Ca L0 T i hi0 hiK ∧
      ∀ x : X,
        PrefixCounting.prefixOf tok x i (le_of_lt hiK) =
          PrefixCounting.prefixOf tok x0 i (le_of_lt hiK) →
        tok x ⟨i, hiK⟩ ∈ F := by
  dsimp only
  let tok : X → Fin T.leaves → StateToken k := fun x => treeToken T s N b (val x)
  let pprev := DyadicTree.leafAt T ⟨i - 1, by omega⟩
  let pcur := DyadicTree.leafAt T ⟨i, hiK⟩
  let a_prev := leafScale s N pprev
  let a_cur := leafScale s N pcur
  let Cs := leafStabilityConst k Ca L0
  let α := dyadicLeft s pcur.1 pcur.2
  let Dpos := Cs * a_prev * b
  let Dvel := (Cs + 2) * b
  have hNpos : 0 < N := by linarith
  have ha_prev : 0 < a_prev := leafScale_pos hs hNpos pprev
  have ha_cur : 0 < a_cur := leafScale_pos hs hNpos pcur
  have hCs_pos : 0 < Cs := leafStabilityConst_pos k Ca L0
  have hpos_pos : 0 < a_cur * b / 4 := by positivity
  have hvel_pos : 0 < b / 4 := by positivity
  have hDpos_nn : 0 ≤ Dpos := by positivity
  have hDvel_nn : 0 ≤ Dvel := by positivity
  let F : Finset (StateToken k) :=
    (posCover (a_cur * b / 4) Dpos hpos_pos hDpos_nn (fun j => (val x0).x j α)).product
      (velCover (b / 4) Dvel hvel_pos hDvel_nn (fun j => (val x0).u j α))
  refine ⟨F, ?_, ?_⟩
  · have hp := posCover_card_le (h := a_cur * b / 4) (D := Dpos) hpos_pos hDpos_nn
      (fun j => (val x0).x j α)
    have hv := velCover_card_le (h := b / 4) (D := Dvel) hvel_pos hDvel_nn
      (fun j => (val x0).u j α)
    have hcardι : Fintype.card (Fin k × Fin 3) = 3 * k := by
      simp [Fintype.card_prod]
      omega
    rw [hcardι] at hp hv
    change F.card ≤
      (Nat.floor (2 * (Cs * a_prev * b) / (a_cur * b / 4)) + 3) ^ (3 * k) *
        (Nat.floor (2 * ((Cs + 2) * b) / (b / 4)) + 3) ^ (3 * k)
    rw [show F.card = (posCover (a_cur * b / 4) Dpos hpos_pos hDpos_nn
        (fun j => (val x0).x j α)).card *
        (velCover (b / 4) Dvel hvel_pos hDvel_nn (fun j => (val x0).u j α)).card by
      simp [F]]
    exact Nat.mul_le_mul hp hv
  · intro x hprefix
    have htokprev : tok x ⟨i - 1, by omega⟩ = tok x0 ⟨i - 1, by omega⟩ := by
      have h := congrFun hprefix ⟨i - 1, by omega⟩
      simpa [PrefixCounting.prefixOf] using h
    have htrans := leaf_transition_bound (k := k) (hk := hk) (E := E) (L0 := L0)
      (C0 := C0) (Emax := Emax) (_hL0 := hL0) (_hC0 := hC0) (_hEmax := hEmax)
      (hE_lip := hE_lip) (cls := cls) (TG₁ := val x0) (TG₂ := val x)
      (b := b) (N := N) (s := s) (δ := δ) (CB := CB) (Ca := Ca) (D := D) (T := T)
      (hs := hs) (hN3 := hN3) (hδ2 := hδ2) (hCB := hCB) (hCa_ge := hCa_ge)
      (hBbound₁ := hBbound x0) (hBbound₂ := hBbound x)
      (hDgood₁ := hDgood x0) (hDgood₂ := hDgood x)
      (hTree₁ := htree x0) (hTree₂ := htree x)
      (hclass₁ := hclass x0) (hclass₂ := hclass x)
      (hbpos := hbpos) (j := i - 1) (hj := by omega)
      (htok := by
        simpa [tok, treeToken] using htokprev.symm)
    have hqleaf : DyadicTree.leafAt T ⟨i - 1 + 1, by omega⟩ =
        DyadicTree.leafAt T ⟨i, hiK⟩ := by
      congr 1
      apply Fin.ext
      dsimp
      omega
    have hxclose : ∀ j : Fin k, ‖(val x).x j α - (val x0).x j α‖ ≤ Dpos := by
      intro j
      have h := htrans.1 j
      have h' : ‖(val x0).x j α - (val x).x j α‖ ≤ Dpos := by
        simpa [hqleaf, α, Dpos] using h
      simpa [norm_sub_rev] using h'
    have huclosen : ∀ j : Fin k, ‖(val x).u j α - (val x0).u j α‖ ≤ Dvel := by
      intro j
      have h := htrans.2 j
      have h' : ‖(val x0).u j α - (val x).u j α‖ ≤ Dvel := by
        simpa [hqleaf, α, Dvel] using h
      simpa [norm_sub_rev] using h'
    have hpin : posGrid (a_cur * b / 4) (fun j => (val x).x j α) ∈
        posCover (a_cur * b / 4) Dpos hpos_pos hDpos_nn (fun j => (val x0).x j α) :=
      posCover_mem (h := a_cur * b / 4) (D := Dpos) hpos_pos hDpos_nn
        (fun j => (val x0).x j α) (fun j => (val x).x j α) hxclose
    have hvin : velGrid (b / 4) (fun j => (val x).u j α) ∈
        velCover (b / 4) Dvel hvel_pos hDvel_nn (fun j => (val x0).u j α) :=
      velCover_mem (h := b / 4) (D := Dvel) hvel_pos hDvel_nn
        (fun j => (val x0).u j α) (fun j => (val x).u j α) huclosen
    have hmem : (posGrid (a_cur * b / 4) (fun j => (val x).x j α),
        velGrid (b / 4) (fun j => (val x).u j α)) ∈ F :=
      Finset.mem_product.mpr ⟨hpin, hvin⟩
    simpa [tok, treeToken, stateTokenAt, F, pcur, a_cur, α] using hmem

end
end NewtonI.Net
