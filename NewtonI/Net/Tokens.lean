import NewtonI.Net.Traversal
import NewtonI.Net.Stability

/-! Newton-I, §3.1. Adapted from CoulombR3.Section1.{Defs,Weights,Net}.
The code scale N is the square of the particle number Z. Interactions are
attractive and the graph can be an arbitrary retained subset. -/
open scoped BigOperators Classical
open MeasureTheory Set
open CoulombR3.Section1 hiding
  GroupSystem TestGroup IsNetGroup intervalB
  intervalB_le goodDyadicInterval leaf_stability adaptiveTree
  adaptiveLeaves adaptiveFirstLeaf adaptiveFirstLeaf_left adaptiveLeaves_head?_eq
  adaptiveLeaves_eq_leafPositions adaptiveLeaves_eq_leafPositions_of_tree leafAt_good leafAt_mem_dyadicNodes
  leafAt_interval_subset_J leafScale_sq_mul_intervalB_le stateTokenAt treeToken
  stateTokenAt_eq_record exists_initial_finset leaf_record_stability
namespace NewtonI.Net
noncomputable section
set_option maxHeartbeats 1600000

lemma stateTokenAt_eq_record {k : ℕ} (TG₁ TG₂ : TestGroup k) {s N b : ℝ}
    (hs : 0 < s) (hN : 0 < N) (hb : 0 < b) (p : ℕ × ℕ)
    (h : stateTokenAt TG₁ s N b p = stateTokenAt TG₂ s N b p) :
    (∀ i : Fin k, ‖TG₁.x i (dyadicLeft s p.1 p.2) -
        TG₂.x i (dyadicLeft s p.1 p.2)‖ ≤ leafScale s N p * b) ∧
      (∀ i : Fin k, ‖TG₁.u i (dyadicLeft s p.1 p.2) -
        TG₂.u i (dyadicLeft s p.1 p.2)‖ ≤ b) := by
  let α := dyadicLeft s p.1 p.2
  let a := leafScale s N p
  have hx : posGrid (a * b / 4) (fun i => TG₁.x i α) =
      posGrid (a * b / 4) (fun i => TG₂.x i α) := by
    simpa [stateTokenAt, α, a] using congrArg Prod.fst h
  have hu : velGrid (b / 4) (fun i => TG₁.u i α) =
      velGrid (b / 4) (fun i => TG₂.u i α) := by
    simpa [stateTokenAt, α, a] using congrArg Prod.snd h
  have ha : 0 < a := leafScale_pos hs hN p
  constructor
  · intro i
    have hclose := norm_sub_le_of_posGrid_eq (h := a * b / 4)
      (by positivity : 0 < a * b / 4) hx i
    have hle : 3 * (a * b / 4) ≤ a * b := by nlinarith
    exact hclose.trans hle
  · intro i
    have hclose := norm_sub_le_of_velGrid_eq (h := b / 4)
      (by positivity : 0 < b / 4) hu i
    have hle : 3 * (b / 4) ≤ b := by nlinarith
    exact hclose.trans hle

lemma exists_initial_finset {k : ℕ} {N s b δ : ℝ} {D : ℕ} {T : DyadicTree}
    (X : Type) (val : X → TestGroup k) {M : ℝ}
    (hs : 0 < s) (hNpos : 0 < N) (hbpos : 0 < b) (hM : 0 ≤ M)
    (h_t₁ : ∀ x, (val x).t₁ = s)
    (htree : ∀ x, adaptiveTree (val x) δ D 0 0 = T)
    (hDgood : ∀ x, ∀ j < 2 ^ D, goodDyadicInterval (val x) δ D j)
    (hMbound : ∀ x i, ‖(val x).x i 0‖ ≤ M ∧ ‖(val x).u i 0‖ ≤ M) :
    ∃ T0 : Finset (StateToken k),
      T0.card ≤ initialBound k M s N b T ∧
      ∀ x : X, stateTokenAt (val x) s N b
        (DyadicTree.leafAt T ⟨0, DyadicTree.leaves_pos T⟩) ∈ T0 := by
  let p0 := DyadicTree.leafAt T ⟨0, DyadicTree.leaves_pos T⟩
  let a0 := leafScale s N p0
  have ha0 : 0 < a0 := leafScale_pos hs hNpos p0
  have hpos0 : 0 < a0 * b / 4 := by positivity
  have hvel0 : 0 < b / 4 := by positivity
  let T0 : Finset (StateToken k) :=
    (posCover (a0 * b / 4) M hpos0 hM (fun _ : Fin k => (0 : R3))).product
      (velCover (b / 4) M hvel0 hM (fun _ : Fin k => (0 : R3)))
  refine ⟨T0, ?_, ?_⟩
  · have hp := posCover_card_le (h := a0 * b / 4) (D := M) hpos0 hM
      (fun _ : Fin k => (0 : R3))
    have hv := velCover_card_le (h := b / 4) (D := M) hvel0 hM
      (fun _ : Fin k => (0 : R3))
    have hcardι : Fintype.card (Fin k × Fin 3) = 3 * k := by
      simp [Fintype.card_prod]
      omega
    rw [hcardι] at hp hv
    rw [show T0.card = (posCover (a0 * b / 4) M hpos0 hM
        (fun _ : Fin k => (0 : R3))).card *
        (velCover (b / 4) M hvel0 hM (fun _ : Fin k => (0 : R3))).card by
      simp [T0]]
    exact Nat.mul_le_mul hp hv
  · intro x
    have hsx : 0 < (val x).t₁ := by rw [h_t₁ x]; exact hs
    have hsub := leafAt_interval_subset_J (val x) hsx (htree x) (hDgood x)
      ⟨0, DyadicTree.leaves_pos T⟩
    rw [dyadInterval_eq_Icc_dyadic, h_t₁ x] at hsub
    have hle := dyadicLeft_le_right (s := s) hs.le p0.1 p0.2
    have hαJ : dyadicLeft s p0.1 p0.2 ∈ (val x).J :=
      hsub ⟨le_rfl, by simpa [p0] using hle⟩
    have hleft : dyadicLeft s p0.1 p0.2 = 0 := by
      have hh := adaptiveLeaves_head?_eq (val x) δ D 0 0
      rw [adaptiveLeaves_eq_leafPositions_of_tree (val x) δ (htree x)] at hh
      have heq : p0 = adaptiveFirstLeaf (val x) δ D 0 0 := by
        have hp : 0 < (T.leafPositions 0 0).length := by
          rw [DyadicTree.leafPositions_length]
          exact T.leaves_pos
        rw [List.head?_eq_some_head (by exact List.ne_nil_of_length_pos hp)] at hh
        simpa only [p0, DyadicTree.leafAt, List.head_eq_getElem, List.get_eq_getElem] using Option.some.inj hh
      rw [heq, ← h_t₁ x, adaptiveFirstLeaf_left]
      simp [dyadicLeft]
    have hxclose : ∀ i, ‖(val x).x i (dyadicLeft s p0.1 p0.2) - (0 : R3)‖ ≤ M := by
      intro i
      simpa [hleft] using (hMbound x i).1
    have huclosen : ∀ i, ‖(val x).u i (dyadicLeft s p0.1 p0.2) - (0 : R3)‖ ≤ M := by
      intro i
      simpa [hleft] using (hMbound x i).2
    have hpin : posGrid (a0 * b / 4) (fun i => (val x).x i (dyadicLeft s p0.1 p0.2)) ∈
        posCover (a0 * b / 4) M hpos0 hM (fun _ : Fin k => (0 : R3)) :=
      posCover_mem (h := a0 * b / 4) (D := M) hpos0 hM
        (fun _ : Fin k => (0 : R3)) (fun i => (val x).x i (dyadicLeft s p0.1 p0.2)) hxclose
    have hvin : velGrid (b / 4) (fun i => (val x).u i (dyadicLeft s p0.1 p0.2)) ∈
        velCover (b / 4) M hvel0 hM (fun _ : Fin k => (0 : R3)) :=
      velCover_mem (h := b / 4) (D := M) hvel0 hM
        (fun _ : Fin k => (0 : R3)) (fun i => (val x).u i (dyadicLeft s p0.1 p0.2)) huclosen
    have hmem : (posGrid (a0 * b / 4) (fun i => (val x).x i (dyadicLeft s p0.1 p0.2)),
        velGrid (b / 4) (fun i => (val x).u i (dyadicLeft s p0.1 p0.2))) ∈
        (posCover (a0 * b / 4) M hpos0 hM (fun _ : Fin k => (0 : R3))).product
          (velCover (b / 4) M hvel0 hM (fun _ : Fin k => (0 : R3))) :=
      Finset.mem_product.mpr ⟨hpin, hvin⟩
    simpa [stateTokenAt, T0, p0, a0] using hmem

lemma leaf_record_stability
    {k : ℕ} (hk : 0 < k) (E : ℝ → R3 → R3) (L0 C0 Emax : ℝ)
    (_hL0 : 0 ≤ L0) (_hC0 : 0 < C0) (_hEmax : 0 ≤ Emax)
    (hE_lip : ∀ t x y, ‖E t x - E t y‖ ≤ L0 * ‖x - y‖)
    (cls : Fin k → Fin k → Bool) (TG₁ TG₂ : TestGroup k)
    {b N s δ CB Ca : ℝ} {D : ℕ} {T : DyadicTree}
    (hs : 0 < s) (hN3 : 3 ≤ N) (hδ1 : N⁻¹ ≤ δ) (hδ2 : δ ≤ 1)
    (hbpos : 0 < b) (hCB : 0 ≤ CB) (hCa_ge : max 1 CB ≤ Ca)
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
    (i : Fin T.leaves)
    (htok : treeToken T s N b TG₁ i = treeToken T s N b TG₂ i) :
    let p := DyadicTree.leafAt T i
    (∀ j : Fin k, ∀ t ∈ Icc (dyadicLeft s p.1 p.2) (dyadicRight s p.1 p.2),
      ‖TG₁.x j t - TG₂.x j t‖ ≤ leafStabilityConst k Ca L0 * δ * b) ∧
    (∀ j : Fin k, ∀ t ∈ Icc (dyadicLeft s p.1 p.2) (dyadicRight s p.1 p.2),
      ‖TG₁.v j t - TG₂.v j t‖ ≤ leafStabilityConst k Ca L0 * b) := by
  dsimp only
  rcases hclass₁ with ⟨hN₁, h_s₁, hL₀₁, hC₀₁, hE₀₁, hG₁, hcls₁, hF₁, hg₁J⟩
  rcases hclass₂ with ⟨hN₂, h_s₂, hL₀₂, hC₀₂, hE₀₂, hG₂, hcls₂, hF₂, hg₂J⟩
  set p : ℕ × ℕ := DyadicTree.leafAt T i
  set α : ℝ := dyadicLeft s p.1 p.2
  set β : ℝ := dyadicRight s p.1 p.2
  set a : ℝ := leafScale s N p
  have hs₁ : 0 < TG₁.t₁ := by rw [h_s₁]; exact hs
  have hs₂ : 0 < TG₂.t₁ := by rw [h_s₂]; exact hs
  have hNpos : 0 < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hgood₁ : goodDyadicInterval TG₁ δ p.1 p.2 := by
    simpa [p] using leafAt_good TG₁ hs₁ hTree₁ hDgood₁ i
  have hgood₂ : goodDyadicInterval TG₂ δ p.1 p.2 := by
    simpa [p] using leafAt_good TG₂ hs₂ hTree₂ hDgood₂ i
  have hpnode₁ : p ∈ dyadicNodes D := by
    simpa [p] using leafAt_mem_dyadicNodes TG₁ hs₁ hTree₁ hDgood₁ i
  have hpnode₂ : p ∈ dyadicNodes D := by
    simpa [p] using leafAt_mem_dyadicNodes TG₂ hs₂ hTree₂ hDgood₂ i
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
  have hLgood₁_le : β - α ≤ δ := by simpa [α, β, p, h_s₁] using hgood₁.1
  have ha_delta : a ≤ δ := by
    simpa [a, p] using leafScale_le_delta (s := s) (N := N) (δ := δ) hδ1 hLgood₁_le
  have ha1 : a ≤ 1 := ha_delta.trans hδ2
  have hαβ : α ≤ β := by
    simpa [α, β] using dyadicLeft_le_right (s := s) hs.le p.1 p.2
  have hlenI : β - α ≤ a := by
    simpa [a, α, β] using leafScale_len_le s N p
  have hI₁ : Icc α β ⊆ TG₁.J := by
    have h := leafAt_interval_subset_J TG₁ hs₁ hTree₁ hDgood₁ i
    rw [dyadInterval_eq_Icc_dyadic] at h
    simpa [α, β, p, h_s₁] using h
  have hI₂ : Icc α β ⊆ TG₂.J := by
    have h := leafAt_interval_subset_J TG₂ hs₂ hTree₂ hDgood₂ i
    rw [dyadInterval_eq_Icc_dyadic] at h
    simpa [α, β, p, h_s₂] using h
  have hg₁ : ∀ j, ∀ t ∈ Icc α β, ‖TG₁.g j t‖ ≤ b := by
    intro j t ht
    exact hg₁J j t (hI₁ ht)
  have hg₂ : ∀ j, ∀ t ∈ Icc α β, ‖TG₂.g j t‖ ≤ b := by
    intro j t ht
    exact hg₂J j t (hI₂ ht)
  have hrec : (∀ j, ‖TG₁.x j α - TG₂.x j α‖ ≤ a * b) ∧
      (∀ j, ‖TG₁.u j α - TG₂.u j α‖ ≤ b) := by
    have h := stateTokenAt_eq_record TG₁ TG₂ hs hNpos hbpos p htok
    constructor
    · intro j
      simpa [a, α, p] using h.1 j
    · intro j
      simpa [α, p] using h.2 j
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
  have hCs : leafStabilityConst k Ca TG₁.L₀ = leafStabilityConst k Ca L0 := by rw [hL₀₁]
  constructor
  · intro j t ht
    have h := hstab.1 j t ht
    have h' : ‖TG₁.x j t - TG₂.x j t‖ ≤ leafStabilityConst k Ca L0 * a * b := by
      simpa [hCs] using h
    have hle : leafStabilityConst k Ca L0 * a * b ≤ leafStabilityConst k Ca L0 * δ * b := by
      have hCsb : 0 ≤ leafStabilityConst k Ca L0 * b :=
        mul_nonneg (leafStabilityConst_pos k Ca L0).le hbpos.le
      have h := mul_le_mul_of_nonneg_left ha_delta hCsb
      calc leafStabilityConst k Ca L0 * a * b =
            (leafStabilityConst k Ca L0 * b) * a := by ring
        _ ≤ (leafStabilityConst k Ca L0 * b) * δ := h
        _ = leafStabilityConst k Ca L0 * δ * b := by ring
    exact h'.trans hle
  · intro j t ht
    have h := hstab.2 j t ht
    simpa [hCs] using h

end
end NewtonI.Net
