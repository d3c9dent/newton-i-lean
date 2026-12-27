import Mathlib
import CoulombR3.Section2.Terminal
import CoulombR3.Section2.LocalMain
import CoulombR3.Section3.Words
import CoulombR3.Section3.WordsWalk

/-!
# Section 3.1 (Part B): Complete Proof of Lemma `l:walkshape`

Provides the full graph-theoretic proof of Lemma `l:walkshape` (`Coulomb_R3_readable.tex`,
lines 3111–3124) directly on `ForceWalk G l` and `CoulombR3.Section2.StampedSubgraph G (Fin m)`,
together with the single-edge and finite-set stamp-perturbation bounds needed in Lemma
`l:walkintegral`:
- `stampVariation_change_one_edge_le` / `stampVariation_change_set_le`: changing the stamp on
  each edge in a finite set `S` changes `stampVariation H` by at most `2 * S.card`.
- `card_verts_le_card_edges_add_card_quot`: fundamental contraction inequality
  `|V| ≤ |E| + |V / ~_E|` proved by induction on `E`.
- `WalkContraction` & `walkContraction_step1`: Step 1 (contracting `E_rep`, suppressed block
  walk, pruning attachments, `(q - v) + a ≤ R`, and `lemma_2_8_join` bound `≤ 138 * a`).
- `walkContraction_step2_marked`: Step 2 (bounding marked blocks via matching property,
  `≤ 8 + 6 R + 8 M`).
- `walkContraction_step3_unmarked`: Step 3 (bounding unmarked visited blocks via `doublePrune`
  and `chronological_stamp_variation_le`, `≤ 1 + 2 n / m`).
- `lemma_3_1_walkshape` & `lemma_3_1_walkshape_bounded`: full Lemma `l:walkshape`.
-/

open SimpleGraph CoulombR3.Section2
open scoped BigOperators Classical

namespace CoulombR3
namespace Section3

variable {V : Type*} [Fintype V]
variable {G : SimpleGraph V}

/-! ### Part 1: Elementary `vertexVariation` and stamp-perturbation bounds -/

/-- Antitone variant of `chronological_stamp_variation_le` (for time-reversed walks). -/
theorem chronological_stamp_variation_le_antitone {m q : ℕ} (hm : 0 < m)
    (s s' : Fin (q + 1) → Fin m) (hs_anti : Antitone s)
    (hshift : ∀ i, |((s' i : ℕ) : ℝ) - (s i : ℕ)| ≤ 1) :
    (∑ i : Fin q, |((s' i.succ : ℕ) : ℝ) - (s' i.castSucc : ℕ)| / (m : ℝ)) ≤
      1 + 2 * (q : ℝ) / (m : ℝ) := by
  let sRev : Fin (q + 1) → Fin m := fun i => s i.rev
  let sRev' : Fin (q + 1) → Fin m := fun i => s' i.rev
  have hsRev_mono : Monotone sRev := fun a b hab => hs_anti (Fin.rev_le_rev.mpr hab)
  have hshiftRev : ∀ i, |((sRev' i : ℕ) : ℝ) - (sRev i : ℕ)| ≤ 1 := fun i => hshift i.rev
  have hmono := chronological_stamp_variation_le hm sRev sRev' hsRev_mono hshiftRev
  have heq : (∑ i : Fin q, |((s' i.succ : ℕ) : ℝ) - (s' i.castSucc : ℕ)| / (m : ℝ)) =
      ∑ i : Fin q, |((sRev' i.succ : ℕ) : ℝ) - (sRev' i.castSucc : ℕ)| / (m : ℝ) := by
    refine Fintype.sum_equiv (Fin.revPerm : Fin q ≃ Fin q) _ _ fun i => ?_
    simp only [sRev', Fin.revPerm_apply]
    have h1 : i.rev.succ.rev = i.castSucc := by
      ext; simp [Fin.val_rev]; omega
    have h2 : i.rev.castSucc.rev = i.succ := by
      ext; simp [Fin.val_rev]; omega
    rw [h1, h2, abs_sub_comm]
  rw [heq]
  exact hmono

/-- At every vertex `v`, `vertexVariation H v` is at most the degree `subDeg (doublePrune H.sub) v`. -/
lemma vertexVariation_le_subDeg {m : ℕ} (H : StampedSubgraph G (Fin m)) (v : V) :
    vertexVariation H v ≤ (subDeg (doublePrune H.sub) v : ℝ) := by
  unfold vertexVariation
  rw [card_subNhd]
  split_ifs with h3 h2
  · linarith
  · have h2' : (subNhd (doublePrune H.sub) v).card = 2 := by rwa [card_subNhd]
    rw [h2]
    obtain ⟨w₁, w₂, hne, hpair⟩ := Finset.card_eq_two.mp h2'
    rw [hpair, Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne]
    simp only [sub_self, abs_zero, zero_add, add_zero, abs_sub_comm (normStamp H s(v, w₂))]
    have h01 := normStamp_nonneg H s(v, w₁)
    have h11 := normStamp_le_one H s(v, w₁)
    have h02 := normStamp_nonneg H s(v, w₂)
    have h12 := normStamp_le_one H s(v, w₂)
    have habs : |normStamp H s(v, w₁) - normStamp H s(v, w₂)| ≤ 1 := by
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    norm_num
    linarith
  · exact Nat.cast_nonneg _

/-- If `v` has at most two neighbors `w₁, w₂` in `doublePrune H.sub`, then
`vertexVariation H v ≤ |normStamp H s(v, w₁) - normStamp H s(v, w₂)|`. -/
lemma vertexVariation_le_abs_of_subNhd_subset_pair {m : ℕ} (H : StampedSubgraph G (Fin m))
    {v w₁ w₂ : V} (hne : w₁ ≠ w₂) (hsub : subNhd (doublePrune H.sub) v ⊆ {w₁, w₂}) :
    vertexVariation H v ≤ |normStamp H s(v, w₁) - normStamp H s(v, w₂)| := by
  have hcard_le : (subNhd (doublePrune H.sub) v).card ≤ 2 := by
    calc (subNhd (doublePrune H.sub) v).card ≤ ({w₁, w₂} : Finset V).card := Finset.card_le_card hsub
      _ = 2 := Finset.card_pair hne
  by_cases h2 : (subNhd (doublePrune H.sub) v).card = 2
  · have hEq : subNhd (doublePrune H.sub) v = {w₁, w₂} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne, h2])
    rw [vertexVariation_eq_pair H hne hEq]
  · unfold vertexVariation
    have h3 : ¬ ((subNhd (doublePrune H.sub) v).card ≥ 3) := by omega
    simp only [h3, h2, ↓reduceIte]
    exact abs_nonneg _

/-- If `subDeg (doublePrune H.sub) v ≤ 1`, then `vertexVariation H v = 0`. -/
lemma vertexVariation_eq_zero_of_deg_le_one {m : ℕ} (H : StampedSubgraph G (Fin m)) {v : V}
    (hd : subDeg (doublePrune H.sub) v ≤ 1) :
    vertexVariation H v = 0 := by
  unfold vertexVariation
  rw [card_subNhd]
  have h3 : ¬ (subDeg (doublePrune H.sub) v ≥ 3) := by omega
  have h2 : ¬ (subDeg (doublePrune H.sub) v = 2) := by omega
  simp [h3, h2]

/-- Single-edge stamp perturbation bound (used in Lemma `l:walkintegral`, line 3164):
changing the stamp of a single edge `e₀` changes `stampVariation` by at most `2`. -/
theorem stampVariation_change_one_edge_le {m : ℕ} (H H' : StampedSubgraph G (Fin m))
    (hsub : H.sub = H'.sub) (e₀ : Sym2 V)
    (hagree : ∀ e : Sym2 V, e ≠ e₀ → H.stamp e = H'.stamp e) :
    |stampVariation H - stampVariation H'| ≤ 2 := by
  have hnhd : ∀ v : V, subNhd (doublePrune H.sub) v = subNhd (doublePrune H'.sub) v := fun v => by
    rw [hsub]
  have hpt : ∀ v : V, |vertexVariation H v - vertexVariation H' v| ≤ if v ∈ e₀ then (1 : ℝ) else 0 := by
    intro v
    by_cases hv : v ∈ e₀
    · simp only [hv, ↓reduceIte]
      unfold vertexVariation
      rw [hnhd v]
      split_ifs with h3 h2
      · simp
      · obtain ⟨w₁, w₂, hne, hpair⟩ := Finset.card_eq_two.mp h2
        have hval : ∀ (K : StampedSubgraph G (Fin m)),
            (1 / 2 : ℝ) * ∑ u₁ ∈ subNhd (doublePrune H'.sub) v,
              ∑ u₂ ∈ subNhd (doublePrune H'.sub) v, |normStamp K s(v, u₁) - normStamp K s(v, u₂)| =
            |normStamp K s(v, w₁) - normStamp K s(v, w₂)| := by
          intro K
          rw [hpair, Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne]
          simp only [sub_self, abs_zero, zero_add, add_zero, abs_sub_comm (normStamp K s(v, w₂))]
          ring
        rw [hval H, hval H']
        have hbd : ∀ (K : StampedSubgraph G (Fin m)),
            0 ≤ |normStamp K s(v, w₁) - normStamp K s(v, w₂)| ∧
            |normStamp K s(v, w₁) - normStamp K s(v, w₂)| ≤ 1 := by
          intro K
          refine ⟨abs_nonneg _, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
            linarith [normStamp_nonneg K s(v, w₁), normStamp_le_one K s(v, w₁),
              normStamp_nonneg K s(v, w₂), normStamp_le_one K s(v, w₂)]
        rw [abs_le]
        exact ⟨by linarith [(hbd H).1, (hbd H').2], by linarith [(hbd H).2, (hbd H').1]⟩
      · simp
    · simp only [hv, ↓reduceIte]
      have heq : vertexVariation H v = vertexVariation H' v := by
        unfold vertexVariation
        rw [hnhd v]
        split_ifs with h3 h2
        · rfl
        · congr 1
          refine Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ => ?_
          have hne1 : s(v, w₁) ≠ e₀ := fun h => hv (by rw [← h]; exact Sym2.mem_mk_left v w₁)
          have hne2 : s(v, w₂) ≠ e₀ := fun h => hv (by rw [← h]; exact Sym2.mem_mk_left v w₂)
          simp only [normStamp, hagree _ hne1, hagree _ hne2]
        · rfl
      rw [heq, sub_self, abs_zero]
  unfold stampVariation
  rw [← Finset.sum_sub_distrib]
  calc |∑ v : V, (vertexVariation H v - vertexVariation H' v)|
      ≤ ∑ v : V, |vertexVariation H v - vertexVariation H' v| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ v : V, (if v ∈ e₀ then (1 : ℝ) else 0) := Finset.sum_le_sum fun v _ => hpt v
    _ = ((Finset.univ.filter fun v : V => v ∈ e₀).card : ℝ) := by simp [Finset.sum_boole]
    _ = (e₀.toFinset.card : ℝ) := by
        congr 1; congr 1; ext v; simp
    _ ≤ 2 := by exact_mod_cast sym2_card_toFinset_le e₀

/-- Multi-edge stamp perturbation bound: changing the stamps on a finite edge set `S` changes
`stampVariation` by at most `2 * S.card`. -/
theorem stampVariation_change_set_le {m : ℕ} (S : Finset (Sym2 V)) :
    ∀ (H H' : StampedSubgraph G (Fin m)),
      H.sub = H'.sub →
      (∀ e : Sym2 V, e ∉ S → H.stamp e = H'.stamp e) →
      |stampVariation H - stampVariation H'| ≤ 2 * (S.card : ℝ) := by
  induction S using Finset.induction_on with
  | empty =>
    intro H H' hsub hagree
    have heq : H = H' := StampedSubgraph.ext hsub (funext fun e => hagree e (Finset.notMem_empty e))
    rw [heq, sub_self, abs_zero]
    simp
  | @insert e₀ T he₀ ih =>
    intro H H' hsub hagree
    let Hmid : StampedSubgraph G (Fin m) :=
      { sub := H.sub
        stamp := fun e => if e = e₀ then H'.stamp e else H.stamp e
        stamp_support := fun e => by
          by_cases h : e = e₀
          · simp only [h, ↓reduceIte]
            rw [hsub]
            exact H'.stamp_support e₀
          · simp only [h, ↓reduceIte]
            exact H.stamp_support e }
    have h1 : |stampVariation H - stampVariation Hmid| ≤ 2 :=
      stampVariation_change_one_edge_le H Hmid rfl e₀ fun e hne => by simp [Hmid, hne]
    have h2 : |stampVariation Hmid - stampVariation H'| ≤ 2 * (T.card : ℝ) := by
      refine ih Hmid H' hsub fun e heT => ?_
      by_cases h : e = e₀
      · simp [Hmid, h]
      · simp only [Hmid, h, ↓reduceIte]
        exact hagree e (by simp [Finset.mem_insert, h, heT])
    have htri : |stampVariation H - stampVariation H'| ≤
        |stampVariation H - stampVariation Hmid| + |stampVariation Hmid - stampVariation H'| := by
      have : stampVariation H - stampVariation H' =
          (stampVariation H - stampVariation Hmid) + (stampVariation Hmid - stampVariation H') := by ring
      rw [this]
      exact abs_add_le _ _
    rw [Finset.card_insert_of_notMem he₀]
    push_cast
    linarith

/-! ### Part 2: Fundamental graph contraction inequality -/

/-- Edge relation induced by a finite edge set `E : Finset (Sym2 V)`. -/
def edgeRel (E : Finset (Sym2 V)) (u v : V) : Prop := s(u, v) ∈ E

omit [Fintype V] in
lemma edgeRel_symm (E : Finset (Sym2 V)) {u v : V} (h : edgeRel E u v) : edgeRel E v u := by
  unfold edgeRel at h ⊢
  rwa [Sym2.eq_swap]

omit [Fintype V] in
lemma reflTransGen_edgeRel_symm (E : Finset (Sym2 V)) {u v : V}
    (h : Relation.ReflTransGen (edgeRel E) u v) :
    Relation.ReflTransGen (edgeRel E) v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (edgeRel_symm E hstep) ih

omit [Fintype V] in
/-- Adding a single edge `s(u, v)` to `E` merges only the `E`-components of `u` and `v`. -/
lemma reflTransGen_insert_edge {E : Finset (Sym2 V)} {u v x y : V}
    (h : Relation.ReflTransGen (edgeRel (insert s(u, v) E)) x y) :
    Relation.ReflTransGen (edgeRel E) x y ∨
    (Relation.ReflTransGen (edgeRel E) x u ∧ Relation.ReflTransGen (edgeRel E) v y) ∨
    (Relation.ReflTransGen (edgeRel E) x v ∧ Relation.ReflTransGen (edgeRel E) u y) := by
  induction h with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    simp only [edgeRel, Finset.mem_insert] at hbc
    rcases hbc with heq | hmem
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨hb, hc⟩ | ⟨hb, hc⟩
      · rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inr (Or.inl ⟨hb ▸ h1, hc ▸ Relation.ReflTransGen.refl⟩)
        · exact Or.inr (Or.inl ⟨h1, hc ▸ Relation.ReflTransGen.refl⟩)
        · exact Or.inl (hc ▸ h1)
      · rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inr (Or.inr ⟨hb ▸ h1, hc ▸ Relation.ReflTransGen.refl⟩)
        · exact Or.inl (hc ▸ h1)
        · exact Or.inr (Or.inr ⟨h1, hc ▸ Relation.ReflTransGen.refl⟩)
    · have hstep : Relation.ReflTransGen (edgeRel E) b c := Relation.ReflTransGen.single hmem
      rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (h1.trans hstep)
      · exact Or.inr (Or.inl ⟨h1, h2.trans hstep⟩)
      · exact Or.inr (Or.inr ⟨h1, h2.trans hstep⟩)

omit [Fintype V] in
/-- Fundamental contraction inequality: for any finite vertex set `Vset` and finite edge set `E`,
`|Vset| ≤ |E| + |Vset / ~_E|`. -/
theorem card_verts_le_card_edges_add_card_quot (Vset : Finset V) (E : Finset (Sym2 V)) :
    Vset.card ≤ E.card + (Vset.image (Quot.mk (Relation.ReflTransGen (edgeRel E)))).card := by
  induction E using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, zero_add]
    have hinj : Function.Injective (Quot.mk (Relation.ReflTransGen (edgeRel (∅ : Finset (Sym2 V))))) := by
      intro x y hxy
      have hrel : Relation.ReflTransGen (edgeRel (∅ : Finset (Sym2 V))) x y :=
        (Quot.eqvGen_exact hxy).rec
          (fun _ _ h => h) (fun _ => Relation.ReflTransGen.refl)
          (fun _ _ _ h => reflTransGen_edgeRel_symm ∅ h) (fun _ _ _ _ _ h1 h2 => h1.trans h2)
      cases hrel with
      | refl => rfl
      | tail _ hstep => exact absurd hstep (Finset.notMem_empty _)
    rw [Finset.card_image_of_injective Vset hinj]
  | @insert e₀ F he₀ ih =>
    rw [Finset.card_insert_of_notMem he₀]
    induction e₀ using Sym2.ind with
    | _ u v =>
      set qF : V → Quot (Relation.ReflTransGen (edgeRel F)) := Quot.mk _
      set qIns : V → Quot (Relation.ReflTransGen (edgeRel (insert s(u, v) F))) := Quot.mk _
      have hmono : ∀ a b, Relation.ReflTransGen (edgeRel F) a b →
          Relation.ReflTransGen (edgeRel (insert s(u, v) F)) a b := by
        intro a b h
        induction h with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hst ih => exact ih.tail (Finset.mem_insert_of_mem hst)
      let φ : Quot (Relation.ReflTransGen (edgeRel F)) →
          Quot (Relation.ReflTransGen (edgeRel (insert s(u, v) F))) :=
        Quot.lift qIns fun a b hab => Quot.sound (hmono a b hab)
      have hinj_on : Set.InjOn φ (((Vset.image qF).erase (qF u) : Finset _) : Set _) := by
        intro c₁ hc₁ c₂ hc₂ hφeq
        rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_image] at hc₁ hc₂
        rcases hc₁ with ⟨hc₁_ne, x, _, rfl⟩
        rcases hc₂ with ⟨hc₂_ne, y, _, rfl⟩
        have hrel_ins : Relation.ReflTransGen (edgeRel (insert s(u, v) F)) x y :=
          (Quot.eqvGen_exact hφeq).rec (fun _ _ h => h) (fun _ => Relation.ReflTransGen.refl)
            (fun _ _ _ h => reflTransGen_edgeRel_symm _ h) (fun _ _ _ _ _ h1 h2 => h1.trans h2)
        rcases reflTransGen_insert_edge hrel_ins with hxy | ⟨hxu, _⟩ | ⟨_, huy⟩
        · exact Quot.sound hxy
        · exact absurd (Quot.sound hxu) hc₁_ne
        · exact absurd (Quot.sound (reflTransGen_edgeRel_symm F huy)) hc₂_ne
      have hsub : ((Vset.image qF).erase (qF u)).image φ ⊆ Vset.image qIns := by
        intro c hc
        rcases Finset.mem_image.mp hc with ⟨c', hc', rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hc') with ⟨x, hx, rfl⟩
        exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
      have hcard_drop : (Vset.image qF).card ≤ (Vset.image qIns).card + 1 := by
        have h1 : (Vset.image qF).card - 1 ≤ ((Vset.image qF).erase (qF u)).card :=
          Finset.pred_card_le_card_erase
        have h2 : ((Vset.image qF).erase (qF u)).card = (((Vset.image qF).erase (qF u)).image φ).card :=
          (Finset.card_image_of_injOn hinj_on).symm
        have h3 : (((Vset.image qF).erase (qF u)).image φ).card ≤ (Vset.image qIns).card :=
          Finset.card_le_card hsub
        omega
      omega

omit [Fintype V] in
/-- Exact equivalence characterization for `Quot.mk (Relation.ReflTransGen (edgeRel E))`. -/
lemma quot_edgeRel_eq_iff (E : Finset (Sym2 V)) {x y : V} :
    Quot.mk (Relation.ReflTransGen (edgeRel E)) x =
      Quot.mk (Relation.ReflTransGen (edgeRel E)) y ↔
    Relation.ReflTransGen (edgeRel E) x y := by
  constructor
  · intro h
    exact (Quot.eqvGen_exact h).rec (fun _ _ hr => hr)
      (fun _ => Relation.ReflTransGen.refl)
      (fun _ _ _ hr => reflTransGen_edgeRel_symm E hr)
      (fun _ _ _ _ _ h1 h2 => h1.trans h2)
  · exact Quot.sound

/-! ### Part 3: Matching classification of repeated-edge blocks -/

omit [Fintype V] in
/-- If `E_rep \ Reg` is a matching and `e = s(u, v) ∈ E_rep \ Reg` shares no endpoint with any
edge in `E_rep ∩ Reg`, then its `E_rep`-component is literally `{u, v}`. -/
lemma isolated_nonreg_component
    {E_rep : Finset (Sym2 V)} {Reg : Set (Sym2 V)}
    (hmatch : ∀ e₁ ∈ E_rep, ∀ e₂ ∈ E_rep, e₁ ∉ Reg → e₂ ∉ Reg → e₁ ≠ e₂ →
      ∀ x : V, x ∈ e₁ → x ∉ e₂)
    {u v : V} (he : s(u, v) ∈ E_rep) (he_nr : s(u, v) ∉ Reg)
    (hno_reg : ∀ e' ∈ E_rep, e' ∈ Reg → u ∉ e' ∧ v ∉ e') :
    ∀ x : V, Relation.ReflTransGen (edgeRel E_rep) u x → x = u ∨ x = v := by
  intro x hux
  induction hux with
  | refl => exact Or.inl rfl
  | @tail b c _ hbc ih =>
    have hbc_mem : s(b, c) ∈ E_rep := hbc
    have hb_in : b ∈ s(u, v) := by
      rcases ih with rfl | rfl <;> simp
    have hbc_nr : s(b, c) ∉ Reg := by
      intro hreg
      have hnr := hno_reg s(b, c) hbc_mem hreg
      rcases ih with rfl | rfl
      · exact hnr.1 (Sym2.mem_mk_left _ _)
      · exact hnr.2 (Sym2.mem_mk_left _ _)
    have heq : s(b, c) = s(u, v) := by
      by_contra hne
      exact hmatch s(u, v) he s(b, c) hbc_mem he_nr hbc_nr (Ne.symm hne) b hb_in (Sym2.mem_mk_left _ _)
    have hc_in : c ∈ s(u, v) := by rw [← heq]; exact Sym2.mem_mk_right b c
    exact Sym2.mem_iff.mp hc_in

omit [Fintype V] in
/-- If a block `B` of `E_rep` contains no edge of `E_rep ∩ Reg`, then `B` is either a singleton
or a single matching edge `{u, v}` in `E_rep`. -/
lemma nonreg_block_structure
    {E_rep : Finset (Sym2 V)} {Reg : Set (Sym2 V)}
    (hno_loop : ∀ e ∈ E_rep, ¬ e.IsDiag)
    (hmatch : ∀ e₁ ∈ E_rep, ∀ e₂ ∈ E_rep, e₁ ∉ Reg → e₂ ∉ Reg → e₁ ≠ e₂ →
      ∀ x : V, x ∈ e₁ → x ∉ e₂)
    (B : Quot (Relation.ReflTransGen (edgeRel E_rep)))
    (hno_reg : ∀ e ∈ E_rep, e ∈ Reg → ∀ x ∈ e, Quot.mk (Relation.ReflTransGen (edgeRel E_rep)) x ≠ B) :
    (∀ x y : V, Quot.mk (Relation.ReflTransGen (edgeRel E_rep)) x = B →
      Quot.mk (Relation.ReflTransGen (edgeRel E_rep)) y = B → x = y) ∨
    (∃ u v : V, u ≠ v ∧ s(u, v) ∈ E_rep ∧
      (∀ x : V, Quot.mk (Relation.ReflTransGen (edgeRel E_rep)) x = B ↔ x = u ∨ x = v) ∧
      (∀ e ∈ E_rep, (∃ x ∈ e, Quot.mk (Relation.ReflTransGen (edgeRel E_rep)) x = B) → e = s(u, v))) := by
  let π := Quot.mk (Relation.ReflTransGen (edgeRel E_rep))
  by_cases hex : ∃ e ∈ E_rep, ∃ x ∈ e, π x = B
  · right
    rcases hex with ⟨e, he, x₀, hx₀e, hx₀B⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv_ne : u ≠ v := fun heq => hno_loop s(u, v) he (by subst heq; rfl)
      have hπu : π u = B := by
        have hrel : Relation.ReflTransGen (edgeRel E_rep) u x₀ := by
          rcases Sym2.mem_iff.mp hx₀e with rfl | rfl
          · exact Relation.ReflTransGen.refl
          · exact Relation.ReflTransGen.single he
        exact (Quot.sound hrel).trans hx₀B
      have hπv : π v = B := (Quot.sound (Relation.ReflTransGen.single (edgeRel_symm E_rep he))).trans hπu
      have he_nr : s(u, v) ∉ Reg := fun hr => hno_reg s(u, v) he hr u (Sym2.mem_mk_left _ _) hπu
      have hno_reg_uv : ∀ e' ∈ E_rep, e' ∈ Reg → u ∉ e' ∧ v ∉ e' := fun e' he' hr' =>
        ⟨fun hu => hno_reg e' he' hr' u hu hπu, fun hv => hno_reg e' he' hr' v hv hπv⟩
      refine ⟨u, v, huv_ne, he, ?_, ?_⟩
      · intro x
        constructor
        · intro hxB
          have hrel : Relation.ReflTransGen (edgeRel E_rep) u x :=
            (quot_edgeRel_eq_iff E_rep).mp (hπu.trans hxB.symm)
          exact isolated_nonreg_component hmatch he he_nr hno_reg_uv x hrel
        · rintro (rfl | rfl) <;> assumption
      · intro e' he' ⟨y, hye', hyB⟩
        have hy_uv : y = u ∨ y = v :=
          isolated_nonreg_component hmatch he he_nr hno_reg_uv y
            ((quot_edgeRel_eq_iff E_rep).mp (hπu.trans hyB.symm))
        have hy_in : y ∈ s(u, v) := Sym2.mem_iff.mpr hy_uv
        have he'_nr : e' ∉ Reg := fun hr' => hno_reg e' he' hr' y hye' hyB
        by_contra hne
        exact hmatch s(u, v) he e' he' he_nr he'_nr (Ne.symm hne) y hy_in hye'
  · left
    intro x y hxB hyB
    have hxy : Relation.ReflTransGen (edgeRel E_rep) x y :=
      (quot_edgeRel_eq_iff E_rep).mp (hxB.trans hyB.symm)
    cases hxy with
    | refl => rfl
    | tail hxb hbc =>
      rename_i b
      exfalso
      apply hex
      have hπb : π b = B := (Quot.sound (reflTransGen_edgeRel_symm E_rep hxb)).trans hxB
      exact ⟨s(b, y), hbc, b, Sym2.mem_mk_left b y, hπb⟩

/-- The number of non-regular edges in `E_rep` that share a vertex with some regular edge in `E_rep`
is at most `2 * (E_rep ∩ Reg).card`. -/
lemma card_nonreg_meeting_reg_le
    {E_rep : Finset (Sym2 V)} {Reg : Set (Sym2 V)}
    (hmatch : ∀ e₁ ∈ E_rep, ∀ e₂ ∈ E_rep, e₁ ∉ Reg → e₂ ∉ Reg → e₁ ≠ e₂ →
      ∀ x : V, x ∈ e₁ → x ∉ e₂) :
    (E_rep.filter fun e => e ∉ Reg ∧ ∃ e' ∈ E_rep, e' ∈ Reg ∧ ∃ x : V, x ∈ e ∧ x ∈ e').card ≤
      2 * (E_rep.filter fun e => e ∈ Reg).card := by
  let S := E_rep.filter fun e => e ∉ Reg ∧ ∃ e' ∈ E_rep, e' ∈ Reg ∧ ∃ x : V, x ∈ e ∧ x ∈ e'
  let E_reg := E_rep.filter fun e => e ∈ Reg
  let V_reg : Finset V := E_reg.biUnion Sym2.toFinset
  have hVcard : V_reg.card ≤ 2 * E_reg.card := by
    calc V_reg.card ≤ ∑ e ∈ E_reg, e.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ E_reg, 2 := Finset.sum_le_sum fun e _ => sym2_card_toFinset_le e
      _ = 2 * E_reg.card := by simp [mul_comm]
  have hpick : ∀ e : S, ∃ x ∈ V_reg, x ∈ e.val := by
    intro ⟨e, he⟩
    have he' := Finset.mem_filter.mp he
    rcases he'.2.2 with ⟨e', he'', hr', x, hxe, hxe'⟩
    refine ⟨x, Finset.mem_biUnion.mpr ⟨e', Finset.mem_filter.mpr ⟨he'', hr'⟩, Sym2.mem_toFinset.mpr hxe'⟩, hxe⟩
  choose f hf_V hf_e using hpick
  have hfinj : Function.Injective f := by
    intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hEq
    apply Subtype.ext
    by_contra hne
    have h1 := Finset.mem_filter.mp he₁
    have h2 := Finset.mem_filter.mp he₂
    have hx₁ : f ⟨e₁, he₁⟩ ∈ e₁ := hf_e ⟨e₁, he₁⟩
    have hx₂ : f ⟨e₁, he₁⟩ ∈ e₂ := hEq ▸ hf_e ⟨e₂, he₂⟩
    exact hmatch e₁ h1.1 e₂ h2.1 h1.2.1 h2.2.1 hne _ hx₁ hx₂
  have hle : S.card ≤ V_reg.card := by
    calc S.card = Fintype.card S := (Fintype.card_coe S).symm
      _ ≤ Fintype.card V_reg := Fintype.card_le_of_injective (fun e => ⟨f e, hf_V e⟩)
          (fun a b h => hfinj (congrArg Subtype.val h))
      _ = V_reg.card := Fintype.card_coe V_reg
  exact hle.trans hVcard

/-! ### Part 4: Modular 3-Step Proof of Lemma `l:walkshape` -/

/-- Packaged output of Step 1 of Lemma `l:walkshape`: contraction of repeated edges `E_rep`,
suppressed block walk (`q` visits to `B_vis`), transitions `E_trans`, discarded edges `E_disc`,
reduced stamped subgraph `H_red`, and core subgraph `K_core` (`E_rep ∪ E_trans`). -/
structure WalkContraction {m l : ℕ} (W : ForceWalk G l) (H : StampedSubgraph G (Fin m)) where
  E_rep : Finset (Sym2 V)
  E_nonrep : Finset (Sym2 V)
  hE_rep_def : E_rep = (Section2.edgeFinset H).filter fun e =>
      2 ≤ (Finset.univ.filter fun j : Fin l => W.edges j = e).card
  hE_rep_sub : E_rep ⊆ Section2.edgeFinset H
  hE_nonrep_def : E_nonrep = Section2.edgeFinset H \ E_rep
  hnonrep_uniq : ∀ {j₁ j₂ : Fin l}, W.edges j₁ ∈ E_nonrep → W.edges j₁ = W.edges j₂ → j₁ = j₂
  TransIdx : Finset (Fin l)
  transIso : Fin TransIdx.card ≃o TransIdx
  E_trans : Finset (Sym2 V)
  hE_trans_eq : E_trans = Finset.univ.image (fun t : Fin TransIdx.card => W.edges (transIso t).val)
  hE_trans_sub : E_trans ⊆ E_nonrep
  htrans_edge_eq : ∀ t : Fin TransIdx.card,
      W.edges (transIso t).val =
        s(W.verts (transIso t).val.castSucc, W.verts (transIso t).val.succ) ∧
      Quot.mk (Relation.ReflTransGen (edgeRel E_rep)) (W.verts (transIso t).val.castSucc) ≠
        Quot.mk (Relation.ReflTransGen (edgeRel E_rep)) (W.verts (transIso t).val.succ)
  visitBlock : Fin (TransIdx.card + 1) → Quot (Relation.ReflTransGen (edgeRel E_rep))
  visitOfStep : Fin (l + 1) → Fin (TransIdx.card + 1)
  hvisit_step : ∀ j : Fin l,
      (j ∉ TransIdx → visitOfStep j.succ = visitOfStep j.castSucc ∧
        Quot.mk (Relation.ReflTransGen (edgeRel E_rep)) (W.verts j.succ) =
          Quot.mk (Relation.ReflTransGen (edgeRel E_rep)) (W.verts j.castSucc)) ∧
      (∀ t : Fin TransIdx.card, j = (transIso t).val →
        (visitOfStep j.castSucc).val = t.val ∧ (visitOfStep j.succ).val = t.val + 1)
  hb_eq_visit : ∀ i : Fin (l + 1),
      Quot.mk (Relation.ReflTransGen (edgeRel E_rep)) (W.verts i) = visitBlock (visitOfStep i)
  hb_trans_cast : ∀ t : Fin TransIdx.card,
      Quot.mk (Relation.ReflTransGen (edgeRel E_rep)) (W.verts (transIso t).val.castSucc) =
        visitBlock ⟨t.val, by omega⟩
  hb_trans_succ : ∀ t : Fin TransIdx.card,
      Quot.mk (Relation.ReflTransGen (edgeRel E_rep)) (W.verts (transIso t).val.succ) =
        visitBlock ⟨t.val + 1, by omega⟩
  hvisit_lt_iff : ∀ (j : Fin l) (t : Fin TransIdx.card),
      (visitOfStep j.castSucc).val ≤ t.val ↔ j.val ≤ (transIso t).val.val
  B_vis : Finset (Quot (Relation.ReflTransGen (edgeRel E_rep)))
  hB_vis_def : B_vis = Finset.univ.image visitBlock
  a : ℕ
  H_red : StampedSubgraph G (Fin m)
  hH_red_le : H_red ≤ H
  hE_core_sub_red : E_rep ∪ E_trans ⊆ Section2.edgeFinset H_red
  K_core : G.Subgraph
  hK_core_verts : K_core.verts =
      {v : V | v ∈ W.support.verts ∧ Quot.mk (Relation.ReflTransGen (edgeRel E_rep)) v ∈ B_vis}
  hK_core_adj : ∀ u v : V, K_core.Adj u v ↔ s(u, v) ∈ E_rep ∪ E_trans
  hprune_le_core : pruneOnce H_red.sub ≤ K_core
  hjoin_bound : stampVariation H ≤ stampVariation H_red + 138 * (a : ℝ)

/-- **Step 1 of Lemma `l:walkshape`**: Contract `E_rep`, suppress consecutive duplicate blocks,
keep one attachment edge per unvisited singleton block, discard `a` edges with
`(q - |B_vis|) + a ≤ R`, restore via `lemma_2_8_join`, and show `pruneOnce H_red.sub ≤ K_core`. -/
lemma walkContraction_step1
    {m l R : ℕ} (hl : 0 < l)
    (W : ForceWalk G l) (H : StampedSubgraph G (Fin m)) (hsub : H.sub = W.support)
    (hR : (Section2.edgeFinset H).card + 1 ≤ (Set.toFinite W.support.verts).toFinset.card + R) :
    ∃ C : WalkContraction W H, (C.TransIdx.card + 1 - C.B_vis.card) + C.a ≤ R := by
  set D_verts : Finset V := (Set.toFinite W.support.verts).toFinset
  set D_edges : Finset (Sym2 V) := Section2.edgeFinset H
  have hmem_De : ∀ e : Sym2 V, e ∈ D_edges ↔ e ∈ W.support.edgeSet := fun e => by
    rw [Section2.mem_edgeFinset, hsub]
  have hmem_Dv : ∀ x : V, x ∈ D_verts ↔ x ∈ W.support.verts := fun x => Set.Finite.mem_toFinset _
  let mult : Sym2 V → ℕ := fun e => (Finset.univ.filter fun j : Fin l => W.edges j = e).card
  set E_rep : Finset (Sym2 V) := D_edges.filter fun e => 2 ≤ mult e
  set E_nonrep : Finset (Sym2 V) := D_edges \ E_rep
  have hE_rep_sub : E_rep ⊆ D_edges := Finset.filter_subset _ _
  have hD_card_split : D_edges.card = E_rep.card + E_nonrep.card := by
    rw [add_comm]
    exact (Finset.card_sdiff_add_card_eq_card hE_rep_sub).symm
  have hnonrep_uniq : ∀ {j₁ j₂ : Fin l}, W.edges j₁ ∈ E_nonrep → W.edges j₁ = W.edges j₂ → j₁ = j₂ := by
    intro j₁ j₂ hnr hEq
    by_contra hne
    have hD : W.edges j₁ ∈ D_edges := (hmem_De _).mpr (by rw [W.support_edgeSet]; exact ⟨j₁, rfl⟩)
    have h2 : 2 ≤ mult (W.edges j₁) := by
      have hpair : ({j₁, j₂} : Finset (Fin l)) ⊆ Finset.univ.filter fun j => W.edges j = W.edges j₁ := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hj with rfl | rfl
        · rfl
        · exact hEq.symm
      calc 2 = ({j₁, j₂} : Finset (Fin l)).card := (Finset.card_pair hne).symm
        _ ≤ mult (W.edges j₁) := Finset.card_le_card hpair
    exact (Finset.mem_sdiff.mp hnr).2 (Finset.mem_filter.mpr ⟨hD, h2⟩)
  let Block := Quot (Relation.ReflTransGen (edgeRel E_rep))
  let π : V → Block := Quot.mk (Relation.ReflTransGen (edgeRel E_rep))
  set B_all : Finset Block := D_verts.image π
  have hcontr : D_verts.card ≤ E_rep.card + B_all.card :=
    card_verts_le_card_edges_add_card_quot D_verts E_rep
  have hnonrep_rank : E_nonrep.card + 1 ≤ B_all.card + R := by omega
  let b : Fin (l + 1) → Block := fun i => π (W.verts i)
  set TransIdx : Finset (Fin l) := Finset.univ.filter fun j : Fin l => b j.castSucc ≠ b j.succ
  set q : ℕ := TransIdx.card + 1
  let transIso : Fin TransIdx.card ≃o TransIdx := Finset.orderIsoOfFin TransIdx rfl
  let transIdx : Fin TransIdx.card → Fin l := fun t => (transIso t).val
  have htransIdx_strict : StrictMono transIdx := fun _ _ hab => transIso.strictMono hab
  have htransIdx_mem : ∀ t, transIdx t ∈ TransIdx := fun t => (transIso t).2
  have htrans_edge_eq : ∀ {j : Fin l}, j ∈ TransIdx →
      W.edges j = s(W.verts j.castSucc, W.verts j.succ) ∧ W.edges j ∈ E_nonrep := by
    intro j hj
    simp only [TransIdx, Finset.mem_filter, Finset.mem_univ, true_and, b] at hj
    have hne_v : W.verts j.castSucc ≠ W.verts j.succ := fun h => hj (congrArg π h)
    have hpair : W.edges j = s(W.verts j.castSucc, W.verts j.succ) := by
      have hs := W.hstart j
      have he := W.hend j
      cases h : W.edges j using Sym2.ind with
      | _ a c =>
        rw [h, Sym2.mem_iff] at hs he
        rcases hs with h1 | h1 <;> rcases he with h2 | h2
        · exact absurd (h1.trans h2.symm) hne_v
        · rw [h1, h2]
        · rw [h1, h2, Sym2.eq_swap]
        · exact absurd (h1.trans h2.symm) hne_v
    have hD : W.edges j ∈ D_edges := (hmem_De _).mpr (by rw [W.support_edgeSet]; exact ⟨j, rfl⟩)
    have hnot_rep : W.edges j ∉ E_rep := fun hrep =>
      hj (Quot.sound (Relation.ReflTransGen.single (by unfold edgeRel; rwa [← hpair])))
    exact ⟨hpair, Finset.mem_sdiff.mpr ⟨hD, hnot_rep⟩⟩
  let transEdge : Fin TransIdx.card → Sym2 V := fun t => W.edges (transIdx t)
  have htransEdge_mem : ∀ t, transEdge t ∈ E_nonrep := fun t => (htrans_edge_eq (htransIdx_mem t)).2
  have htransEdge_inj : Function.Injective transEdge := fun t₁ t₂ hEq =>
    transIso.injective (Subtype.ext (hnonrep_uniq (htransEdge_mem t₁) hEq))
  set E_trans : Finset (Sym2 V) := Finset.univ.image transEdge
  have hE_trans_sub : E_trans ⊆ E_nonrep := fun e he => by
    rcases Finset.mem_image.mp he with ⟨t, _, rfl⟩; exact htransEdge_mem t
  have hE_trans_card : E_trans.card = TransIdx.card := by
    rw [Finset.card_image_of_injective _ htransEdge_inj, Finset.card_univ, Fintype.card_fin]
  let visitBlock : Fin q → Block := fun t =>
    if h0 : t.val = 0 then b 0 else b (transIdx ⟨t.val - 1, by omega⟩).succ
  let visitOfStep : Fin (l + 1) → Fin q := fun i =>
    ⟨(TransIdx.filter fun j : Fin l => j.val < i.val).card, by
      have hle : (TransIdx.filter fun j : Fin l => j.val < i.val).card ≤ TransIdx.card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      omega⟩
  have hvisit_step : ∀ j : Fin l,
      (j ∉ TransIdx → visitOfStep j.succ = visitOfStep j.castSucc ∧ b j.succ = b j.castSucc) ∧
      (∀ t : Fin TransIdx.card, j = transIdx t →
        (visitOfStep j.castSucc).val = t.val ∧ (visitOfStep j.succ).val = t.val + 1) := by
    intro j
    constructor
    · intro hnot
      have hflt : (TransIdx.filter fun k : Fin l => k.val < j.succ.val) =
          (TransIdx.filter fun k : Fin l => k.val < j.castSucc.val) := by
        ext k
        simp only [Finset.mem_filter, Fin.val_succ, Fin.val_castSucc]
        constructor
        · rintro ⟨hkT, hklt⟩
          refine ⟨hkT, ?_⟩
          have hnev : k.val ≠ j.val := fun h => hnot (Fin.ext h ▸ hkT)
          omega
        · rintro ⟨hkT, hklt⟩; exact ⟨hkT, by omega⟩
      have hb_eq : b j.succ = b j.castSucc := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, Ne.symm hne⟩)
      exact ⟨Fin.ext (congrArg Finset.card hflt), hb_eq⟩
    · intro t hj_eq
      subst hj_eq
      have hlt_eq : (TransIdx.filter fun k : Fin l => k.val < (transIdx t).val) =
          (Finset.univ.filter fun s : Fin TransIdx.card => s < t).image transIdx := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hkT, hklt⟩
          refine ⟨transIso.symm ⟨k, hkT⟩, ?_, by simp [transIdx]⟩
          have hlt_sub : (⟨k, hkT⟩ : TransIdx) < transIso t := hklt
          simpa using (transIso.symm.lt_iff_lt).mpr hlt_sub
        · rintro ⟨s, hst, rfl⟩; exact ⟨htransIdx_mem s, htransIdx_strict hst⟩
      have hcard_lt : (TransIdx.filter fun k : Fin l => k.val < (transIdx t).val).card = t.val := by
        rw [hlt_eq, Finset.card_image_of_injective _ htransIdx_strict.injective]
        have : (Finset.univ.filter fun s : Fin TransIdx.card => s < t) = Finset.Iio t := by ext s; simp
        rw [this, Fin.card_Iio]
      have hle_eq : (TransIdx.filter fun k : Fin l => k.val < (transIdx t).succ.val) =
          insert (transIdx t) (TransIdx.filter fun k : Fin l => k.val < (transIdx t).val) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_insert, Fin.val_succ]
        constructor
        · rintro ⟨hkT, hklt⟩
          by_cases heq : k = transIdx t
          · exact Or.inl heq
          · have hnev : k.val ≠ (transIdx t).val := fun h => heq (Fin.ext h)
            exact Or.inr ⟨hkT, by omega⟩
        · rintro (rfl | ⟨hkT, hklt⟩)
          · exact ⟨htransIdx_mem t, Nat.lt_succ_self _⟩
          · exact ⟨hkT, by omega⟩
      have hnot_mem : transIdx t ∉ TransIdx.filter fun k : Fin l => k.val < (transIdx t).val := by simp
      refine ⟨hcard_lt, ?_⟩
      change (TransIdx.filter fun k : Fin l => k.val < (transIdx t).succ.val).card = t.val + 1
      rw [hle_eq, Finset.card_insert_of_notMem hnot_mem, hcard_lt]
  have hb_eq_visit : ∀ i : Fin (l + 1), b i = visitBlock (visitOfStep i) := by
    intro i
    rcases i with ⟨k, hk⟩
    induction k with
    | zero =>
      have h0 : visitOfStep ⟨0, hk⟩ = ⟨0, by omega⟩ := Fin.ext (by
        change (TransIdx.filter fun j : Fin l => j.val < 0).card = 0; simp)
      rw [h0]
      simp [visitBlock]
    | succ k ih =>
      let j : Fin l := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      have hjc : j.castSucc = ⟨k, Nat.lt_of_succ_lt hk⟩ := rfl
      have hjs : j.succ = ⟨k + 1, hk⟩ := rfl
      rw [← hjs]
      by_cases hjT : j ∈ TransIdx
      · let t : Fin TransIdx.card := transIso.symm ⟨j, hjT⟩
        have hjt : j = transIdx t := by simp [transIdx, t]
        have hvs := (hvisit_step j).2 t hjt
        dsimp only [visitBlock]
        have hne0 : (visitOfStep j.succ).val ≠ 0 := by omega
        simp only [hne0, ↓reduceDIte]
        have hteq : (⟨(visitOfStep j.succ).val - 1, by omega⟩ : Fin TransIdx.card) = t :=
          Fin.ext (by simp; omega)
        rw [hteq, ← hjt]
      · have hns := (hvisit_step j).1 hjT
        rw [hns.1, hns.2, hjc]
        exact ih (Nat.lt_of_succ_lt hk)
  have hb_trans_cast : ∀ t : Fin TransIdx.card,
      b (transIdx t).castSucc = visitBlock ⟨t.val, by omega⟩ := fun t => by
    rw [hb_eq_visit]; congr 1; exact Fin.ext ((hvisit_step (transIdx t)).2 t rfl).1
  have hb_trans_succ : ∀ t : Fin TransIdx.card,
      b (transIdx t).succ = visitBlock ⟨t.val + 1, by omega⟩ := fun t => by
    dsimp only [visitBlock]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
  have hvisit_lt_iff : ∀ (j : Fin l) (t : Fin TransIdx.card),
      (visitOfStep j.castSucc).val ≤ t.val ↔ j.val ≤ (transIdx t).val := by
    intro j t
    have ht_val := ((hvisit_step (transIdx t)).2 t rfl).1
    have hts_val := ((hvisit_step (transIdx t)).2 t rfl).2
    constructor
    · intro hle
      by_contra hgt; push Not at hgt
      have hsub_f : (TransIdx.filter fun k : Fin l => k.val < (transIdx t).succ.val) ⊆
          (TransIdx.filter fun k : Fin l => k.val < j.val) := by
        intro k hk; simp only [Finset.mem_filter, Fin.val_succ] at hk ⊢; exact ⟨hk.1, by omega⟩
      have hc : (visitOfStep (transIdx t).succ).val ≤ (visitOfStep j.castSucc).val :=
        Finset.card_le_card hsub_f
      omega
    · intro hle
      have hsub_f : (TransIdx.filter fun k : Fin l => k.val < j.val) ⊆
          (TransIdx.filter fun k : Fin l => k.val < (transIdx t).val) := by
        intro k hk; simp only [Finset.mem_filter] at hk ⊢; exact ⟨hk.1, lt_of_lt_of_le hk.2 hle⟩
      have hc : (visitOfStep j.castSucc).val ≤ (visitOfStep (transIdx t).castSucc).val :=
        Finset.card_le_card hsub_f
      omega
  set B_vis : Finset Block := Finset.univ.image visitBlock
  have hB_vis_sub : B_vis ⊆ B_all := by
    intro B hB
    rcases Finset.mem_image.mp hB with ⟨t, _, rfl⟩
    dsimp only [visitBlock]
    split_ifs
    · exact Finset.mem_image.mpr ⟨W.verts 0, (hmem_Dv _).mpr (W.mem_support_verts_of_vert hl 0), rfl⟩
    · exact Finset.mem_image.mpr ⟨W.verts _, (hmem_Dv _).mpr (W.mem_support_verts_of_vert hl _), rfl⟩
  have hb_mem_vis : ∀ i : Fin (l + 1), b i ∈ B_vis := fun i => by
    rw [hb_eq_visit i]; exact Finset.mem_image_of_mem visitBlock (Finset.mem_univ _)
  set B_unvis : Finset Block := B_all \ B_vis
  have hB_all_split : B_all.card = B_vis.card + B_unvis.card := by
    rw [add_comm]
    exact (Finset.card_sdiff_add_card_eq_card hB_vis_sub).symm
  -- Unvisited singleton blocks and stay attachments
  have hunvis_prop : ∀ B ∈ B_unvis,
      (∀ x ∈ D_verts, π x = B → ∀ e ∈ E_rep, x ∉ e) ∧
      (∀ x ∈ D_verts, π x = B → ∀ e ∈ E_trans, x ∉ e) ∧
      (∀ x ∈ D_verts, π x = B → ∀ e ∈ D_edges, x ∈ e → ∃ u ∈ D_verts, e = s(u, x) ∧ π u ∈ B_vis) ∧
      (∃ e ∈ E_nonrep \ E_trans, ∃ x ∈ D_verts, π x = B ∧ x ∈ e) := by
    intro B hB
    have hB_all := (Finset.mem_sdiff.mp hB).1
    have hB_nvis := (Finset.mem_sdiff.mp hB).2
    have hstep_stay : ∀ {x : V} {j : Fin l}, π x = B → x ∈ W.edges j →
        W.edges j = s(W.verts j.castSucc, x) ∧ W.edges j ∈ E_nonrep \ E_trans := by
      intro x j hxB hxe
      have hstart_ne : W.verts j.castSucc ≠ x := fun h => hB_nvis (by rw [← hxB, ← h]; exact hb_mem_vis j.castSucc)
      have hend_ne : W.verts j.succ ≠ x := fun h => hB_nvis (by rw [← hxB, ← h]; exact hb_mem_vis j.succ)
      have hpair : W.edges j = s(W.verts j.castSucc, x) := by
        have hs := W.hstart j
        cases h : W.edges j using Sym2.ind with
        | _ a c =>
          rw [h, Sym2.mem_iff] at hs hxe
          rcases hs with h1 | h1 <;> rcases hxe with h2 | h2
          · exact absurd (h1.trans h2.symm) hstart_ne
          · rw [h1, h2]
          · rw [h1, h2, Sym2.eq_swap]
          · exact absurd (h1.trans h2.symm) hstart_ne
      have hstay : W.verts j.succ = W.verts j.castSucc := by
        have he := W.hend j; rw [hpair, Sym2.mem_iff] at he; exact he.resolve_right hend_ne
      have hD : W.edges j ∈ D_edges := (hmem_De _).mpr (by rw [W.support_edgeSet]; exact ⟨j, rfl⟩)
      have hnot_rep : W.edges j ∉ E_rep := fun hrep => by
        have hπeq : π (W.verts j.castSucc) = π x :=
          Quot.sound (Relation.ReflTransGen.single (by unfold edgeRel; rwa [← hpair]))
        exact hB_nvis (by rw [← hxB, ← hπeq]; exact hb_mem_vis j.castSucc)
      have hnr : W.edges j ∈ E_nonrep := Finset.mem_sdiff.mpr ⟨hD, hnot_rep⟩
      have hnot_tr : W.edges j ∉ E_trans := by
        intro htr
        rcases Finset.mem_image.mp htr with ⟨t, _, htEq⟩
        have hj_eq : transIdx t = j := hnonrep_uniq (htransEdge_mem t) htEq
        have hne_b : b j.castSucc ≠ b j.succ := by
          have := (Finset.mem_filter.mp (htransIdx_mem t)).2; rwa [hj_eq] at this
        exact hne_b (congrArg π hstay.symm)
      exact ⟨hpair, Finset.mem_sdiff.mpr ⟨hnr, hnot_tr⟩⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x _ hxB e he hxe
      rcases (by rw [← W.support_edgeSet]; exact (hmem_De e).mp (hE_rep_sub he) : e ∈ Set.range W.edges) with ⟨j, rfl⟩
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hstep_stay hxB hxe).2).1).2 he
    · intro x _ hxB e he hxe
      rcases (by rw [← W.support_edgeSet]; exact (hmem_De e).mp (Finset.mem_sdiff.mp (hE_trans_sub he)).1 :
        e ∈ Set.range W.edges) with ⟨j, rfl⟩
      exact (Finset.mem_sdiff.mp (hstep_stay hxB hxe).2).2 he
    · intro x _ hxB e he hxe
      rcases (by rw [← W.support_edgeSet]; exact (hmem_De e).mp he : e ∈ Set.range W.edges) with ⟨j, rfl⟩
      exact ⟨W.verts j.castSucc, (hmem_Dv _).mpr (W.mem_support_verts_of_vert hl _),
        (hstep_stay hxB hxe).1, hb_mem_vis j.castSucc⟩
    · rcases Finset.mem_image.mp hB_all with ⟨x, hxD, hxB⟩
      rcases (hmem_Dv x).mp hxD with ⟨j, hxe⟩
      exact ⟨W.edges j, (hstep_stay hxB hxe).2, x, hxD, hxB, hxe⟩
  choose attEdge hatt_mem hatt_vert using fun B : B_unvis => (hunvis_prop B.val B.2).2.2.2
  have hatt_inj : Function.Injective attEdge := by
    intro B₁ B₂ hEq
    apply Subtype.ext
    rcases hatt_vert B₁ with ⟨x₁, hx₁D, hx₁B, hx₁e⟩
    rcases hatt_vert B₂ with ⟨x₂, hx₂D, hx₂B, hx₂e⟩
    rw [← hEq] at hx₂e
    have heD : attEdge B₁ ∈ D_edges := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hatt_mem B₁)).1).1
    rcases (hunvis_prop B₁.val B₁.2).2.2.1 x₁ hx₁D hx₁B (attEdge B₁) heD hx₁e with ⟨u, _, he_eq, hu_vis⟩
    rw [he_eq, Sym2.mem_iff] at hx₂e
    rcases hx₂e with rfl | rfl
    · exact absurd (hx₂B ▸ hu_vis) (Finset.mem_sdiff.mp B₂.2).2
    · exact hx₁B.symm.trans hx₂B
  set E_att : Finset (Sym2 V) := Finset.univ.image attEdge
  have hE_att_sub : E_att ⊆ E_nonrep \ E_trans := fun e he => by
    rcases Finset.mem_image.mp he with ⟨B, _, rfl⟩; exact hatt_mem B
  have hE_att_card : E_att.card = B_unvis.card := by
    rw [Finset.card_image_of_injective _ hatt_inj, Finset.card_univ, Fintype.card_coe]
  have hdisj_tr_att : Disjoint E_trans E_att := by
    rw [Finset.disjoint_left]; intro e h1 h2; exact (Finset.mem_sdiff.mp (hE_att_sub h2)).2 h1
  set E_disc : Finset (Sym2 V) := E_nonrep \ (E_trans ∪ E_att)
  set a : ℕ := E_disc.card
  have htr_att_sub : E_trans ∪ E_att ⊆ E_nonrep :=
    Finset.union_subset hE_trans_sub (hE_att_sub.trans Finset.sdiff_subset)
  have hnonrep_split : E_nonrep.card = TransIdx.card + B_unvis.card + a := by
    have h1 := Finset.card_sdiff_add_card_eq_card htr_att_sub
    have ha_def : a = (E_nonrep \ (E_trans ∪ E_att)).card := rfl
    rw [Finset.card_union_of_disjoint hdisj_tr_att, hE_trans_card, hE_att_card] at h1
    omega
  have hv_le_q : B_vis.card ≤ q := by
    calc B_vis.card ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_image_le
      _ = q := by simp
  have hqv_a_le_R : (q - B_vis.card) + a ≤ R := by omega
  -- Construct `H_red` and `H_disc` and apply `lemma_2_8_join`
  set E_red : Finset (Sym2 V) := D_edges \ E_disc
  have hE_disc_sub : E_disc ⊆ D_edges := Finset.sdiff_subset.trans Finset.sdiff_subset
  have hE_red_eq : E_red = E_rep ∪ (E_trans ∪ E_att) := by
    ext e
    simp only [E_red, E_disc, E_nonrep, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨heD, hnd⟩
      by_cases hr : e ∈ E_rep
      · exact Or.inl hr
      · right; by_contra hnt; exact hnd ⟨⟨heD, hr⟩, hnt⟩
    · rintro (hr | hta)
      · exact ⟨hE_rep_sub hr, fun h => h.1.2 hr⟩
      · exact ⟨(Finset.mem_sdiff.mp (htr_att_sub (Finset.mem_union.mpr hta))).1, fun h => h.2 hta⟩
  let subRed : G.Subgraph :=
    { verts := W.support.verts
      Adj := fun u v => s(u, v) ∈ E_red
      adj_sub := fun {u v} h => W.support.adj_sub ((hmem_De s(u, v)).mp (Finset.mem_sdiff.mp h).1)
      edge_vert := fun {u v} h => W.support.edge_vert ((hmem_De s(u, v)).mp (Finset.mem_sdiff.mp h).1)
      symm := ⟨fun u v h => by rwa [Sym2.eq_swap]⟩ }
  let subDisc : G.Subgraph :=
    { verts := {v : V | ∃ e ∈ E_disc, v ∈ e}
      Adj := fun u v => s(u, v) ∈ E_disc
      adj_sub := fun {u v} h => W.support.adj_sub ((hmem_De s(u, v)).mp (hE_disc_sub h))
      edge_vert := fun {u v} h => ⟨s(u, v), h, Sym2.mem_mk_left u v⟩
      symm := ⟨fun u v h => by rwa [Sym2.eq_swap]⟩ }
  have hsubRed_edges : subRed.edgeSet = (E_red : Set (Sym2 V)) := by
    ext e; induction e using Sym2.ind with | _ u v => rfl
  have hsubDisc_edges : subDisc.edgeSet = (E_disc : Set (Sym2 V)) := by
    ext e; induction e using Sym2.ind with | _ u v => rfl
  let H_red : StampedSubgraph G (Fin m) :=
    { sub := subRed
      stamp := fun e => if e ∈ E_red then H.stamp e else none
      stamp_support := fun e => by
        rw [hsubRed_edges, Finset.mem_coe]
        by_cases h : e ∈ E_red
        · simp only [h, ↓reduceIte, iff_true]
          exact (H.stamp_support e).mpr (by rw [hsub]; exact (hmem_De e).mp (Finset.mem_sdiff.mp h).1)
        · simp [h] }
  let H_disc : StampedSubgraph G (Fin m) :=
    { sub := subDisc
      stamp := fun e => if e ∈ E_disc then H.stamp e else none
      stamp_support := fun e => by
        rw [hsubDisc_edges, Finset.mem_coe]
        by_cases h : e ∈ E_disc
        · simp only [h, ↓reduceIte, iff_true]
          exact (H.stamp_support e).mpr (by rw [hsub]; exact (hmem_De e).mp (hE_disc_sub h))
        · simp [h] }
  have hHred_le : H_red ≤ H := by
    refine ⟨⟨by rw [hsub], fun {u v} h => by rw [hsub]; exact (hmem_De s(u, v)).mp (Finset.mem_sdiff.mp h).1⟩,
      fun e he => ?_⟩
    have he_mem : e ∈ E_red := by
      have := (H_red.stamp_support e).mp he; rwa [hsubRed_edges, Finset.mem_coe] at this
    simp [H_red, he_mem]
  have hHdisc_le : H_disc ≤ H := by
    refine ⟨⟨?_, fun {u v} h => by rw [hsub]; exact (hmem_De s(u, v)).mp (hE_disc_sub h)⟩, fun e he => ?_⟩
    · intro v ⟨e, he, hve⟩
      rw [hsub]
      have heS : e ∈ W.support.edgeSet := (hmem_De e).mp (hE_disc_sub he)
      induction e using Sym2.ind with
      | _ x y =>
        rcases Sym2.mem_iff.mp hve with rfl | rfl
        · exact W.support.edge_vert heS
        · exact W.support.edge_vert heS.symm
    · have he_mem : e ∈ E_disc := by
        have := (H_disc.stamp_support e).mp he; rwa [hsubDisc_edges, Finset.mem_coe] at this
      simp [H_disc, he_mem]
  have hHred_ef : Section2.edgeFinset H_red = E_red := by
    ext e; simp [Section2.mem_edgeFinset, H_red, hsubRed_edges]
  have hHdisc_ef : Section2.edgeFinset H_disc = E_disc := by
    ext e; simp [Section2.mem_edgeFinset, H_disc, hsubDisc_edges]
  have hdisj_ef : Disjoint (Section2.edgeFinset H_red) (Section2.edgeFinset H_disc) := by
    rw [hHred_ef, hHdisc_ef]; exact disjoint_sdiff_self_left
  have hunion_ef : Section2.edgeFinset H = Section2.edgeFinset H_red ∪ Section2.edgeFinset H_disc := by
    rw [hHred_ef, hHdisc_ef]; exact (Finset.sdiff_union_of_subset hE_disc_sub).symm
  have hshared_card : (Set.toFinite (H_red.sub.verts ∩ H_disc.sub.verts)).toFinset.card ≤ 2 * a := by
    have hsub_v : (Set.toFinite (H_red.sub.verts ∩ H_disc.sub.verts)).toFinset ⊆
        E_disc.biUnion Sym2.toFinset := by
      intro v hv
      rw [Set.Finite.mem_toFinset] at hv
      rcases hv.2 with ⟨e, he, hve⟩
      exact Finset.mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.mpr hve⟩
    calc (Set.toFinite (H_red.sub.verts ∩ H_disc.sub.verts)).toFinset.card
        ≤ (E_disc.biUnion Sym2.toFinset).card := Finset.card_le_card hsub_v
      _ ≤ ∑ e ∈ E_disc, e.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ E_disc, 2 := Finset.sum_le_sum fun e _ => sym2_card_toFinset_le e
      _ = 2 * a := by simp [a, mul_comm]
  have hstep1_join : stampVariation H ≤ stampVariation H_red + 138 * (a : ℝ) := by
    obtain ⟨_, _, _, _, _, _, hdisc_gap⟩ :=
      lemma_2_8_join H H_red H_disc (2 * a) hHred_le hHdisc_le hdisj_ef hunion_ef hshared_card
    obtain ⟨a_d, ha_d_bd, _, ha_d_sum, _⟩ := stampVariation_edge_allocation H_disc
    have hdisc_u : stampVariation H_disc ≤ 2 * (a : ℝ) := by
      rw [← ha_d_sum, hHdisc_ef]
      calc ∑ e ∈ E_disc, a_d e ≤ ∑ _e ∈ E_disc, (2 : ℝ) := Finset.sum_le_sum fun e _ => (ha_d_bd e).2
        _ = 2 * (a : ℝ) := by simp [a, mul_comm]
    have hgap := (abs_le.mp hdisc_gap).2
    push_cast at hgap
    linarith
  -- Construct `K_core` and show `pruneOnce H_red.sub ≤ K_core`
  let K_core : G.Subgraph :=
    { verts := {v : V | v ∈ W.support.verts ∧ π v ∈ B_vis}
      Adj := fun u v => s(u, v) ∈ E_rep ∪ E_trans
      adj_sub := fun {u v} h => by
        have hD : s(u, v) ∈ D_edges := by
          rcases Finset.mem_union.mp h with hr | ht
          · exact hE_rep_sub hr
          · exact (Finset.mem_sdiff.mp (hE_trans_sub ht)).1
        exact W.support.adj_sub ((hmem_De s(u, v)).mp hD)
      edge_vert := fun {u v} h => by
        have hD : s(u, v) ∈ D_edges := by
          rcases Finset.mem_union.mp h with hr | ht
          · exact hE_rep_sub hr
          · exact (Finset.mem_sdiff.mp (hE_trans_sub ht)).1
        have huD : u ∈ W.support.verts := W.support.edge_vert ((hmem_De s(u, v)).mp hD)
        refine ⟨huD, ?_⟩
        by_contra hnv
        have hBu : π u ∈ B_unvis := Finset.mem_sdiff.mpr
          ⟨Finset.mem_image_of_mem π ((hmem_Dv u).mpr huD), hnv⟩
        rcases Finset.mem_union.mp h with hr | ht
        · exact (hunvis_prop (π u) hBu).1 u ((hmem_Dv u).mpr huD) rfl _ hr (Sym2.mem_mk_left u v)
        · exact (hunvis_prop (π u) hBu).2.1 u ((hmem_Dv u).mpr huD) rfl _ ht (Sym2.mem_mk_left u v)
      symm := ⟨fun u v h => by rwa [Sym2.eq_swap]⟩ }
  have hprune_le_core : pruneOnce H_red.sub ≤ K_core := by
    have hunvis_deg : ∀ x : V, x ∈ W.support.verts → π x ∉ B_vis → subDeg H_red.sub x ≤ 1 := by
      intro x hxD hnv
      have hBx : π x ∈ B_unvis := Finset.mem_sdiff.mpr
        ⟨Finset.mem_image_of_mem π ((hmem_Dv x).mpr hxD), hnv⟩
      have hnhd_sub : subNhd H_red.sub x ⊆ (attEdge ⟨π x, hBx⟩).toFinset.erase x := by
        intro w hw
        simp only [subNhd, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        have hxw_red : s(x, w) ∈ E_red := hw
        rw [hE_red_eq, Finset.mem_union, Finset.mem_union] at hxw_red
        have hxw_att : s(x, w) ∈ E_att := by
          rcases hxw_red with hr | (ht | ha)
          · exact absurd (Sym2.mem_mk_left x w) ((hunvis_prop _ hBx).1 x ((hmem_Dv x).mpr hxD) rfl _ hr)
          · exact absurd (Sym2.mem_mk_left x w) ((hunvis_prop _ hBx).2.1 x ((hmem_Dv x).mpr hxD) rfl _ ht)
          · exact ha
        rcases Finset.mem_image.mp hxw_att with ⟨B', _, hB'eq⟩
        have hB'_eq_x : B' = ⟨π x, hBx⟩ := by
          apply Subtype.ext
          rcases hatt_vert B' with ⟨x', _, hx'B, hx'e⟩
          rw [hB'eq] at hx'e
          have heD : s(x, w) ∈ D_edges := (Finset.mem_sdiff.mp hw).1
          rcases (hunvis_prop _ hBx).2.2.1 x ((hmem_Dv x).mpr hxD) rfl s(x, w) heD (Sym2.mem_mk_left x w) with
            ⟨u, _, heq_ux, hu_vis⟩
          rw [heq_ux, Sym2.mem_iff] at hx'e
          rcases hx'e with rfl | rfl
          · exact absurd (hx'B ▸ hu_vis) (Finset.mem_sdiff.mp B'.2).2
          · exact hx'B.symm
        have hne_wx : w ≠ x := (G.ne_of_adj (H_red.sub.adj_sub hw)).symm
        rw [Finset.mem_erase, Sym2.mem_toFinset, ← hB'_eq_x, hB'eq]
        exact ⟨hne_wx, Sym2.mem_mk_right x w⟩
      have hcard_erase : ((attEdge ⟨π x, hBx⟩).toFinset.erase x).card ≤ 1 := by
        have hx_in : x ∈ (attEdge ⟨π x, hBx⟩).toFinset := by
          rcases hatt_vert ⟨π x, hBx⟩ with ⟨x', _, hx'B, hx'e⟩
          have hx'_eq : x' = x := by
            have hrel := (quot_edgeRel_eq_iff E_rep).mp hx'B
            cases hrel with
            | refl => rfl
            | tail _ hbc =>
              rename_i b _
              exfalso
              exact (hunvis_prop _ hBx).1 x ((hmem_Dv x).mpr hxD) rfl s(b, x) hbc (Sym2.mem_mk_right b x)
          exact Sym2.mem_toFinset.mpr (hx'_eq ▸ hx'e)
        have h2 := sym2_card_toFinset_le (attEdge ⟨π x, hBx⟩)
        rw [Finset.card_erase_of_mem hx_in]
        omega
      rw [← card_subNhd]
      exact (Finset.card_le_card hnhd_sub).trans hcard_erase
    refine ⟨?_, ?_⟩
    · intro v ⟨hvD, hv2⟩
      refine ⟨hvD, ?_⟩
      by_contra hnv; have := hunvis_deg v hvD hnv; omega
    · intro u v ⟨⟨huD, hu2⟩, ⟨hvD, hv2⟩, huv_red⟩
      have hu_vis : π u ∈ B_vis := by by_contra hnv; have := hunvis_deg u huD hnv; omega
      have hv_vis : π v ∈ B_vis := by by_contra hnv; have := hunvis_deg v hvD hnv; omega
      have huv_mem : s(u, v) ∈ E_red := huv_red
      rw [hE_red_eq, Finset.mem_union, Finset.mem_union] at huv_mem
      rcases huv_mem with hr | (ht | ha)
      · exact Finset.mem_union_left _ hr
      · exact Finset.mem_union_right _ ht
      · exfalso
        rcases Finset.mem_image.mp ha with ⟨B', _, hB'eq⟩
        rcases hatt_vert B' with ⟨x', _, hx'B, hx'e⟩
        rw [hB'eq, Sym2.mem_iff] at hx'e
        rcases hx'e with rfl | rfl
        · exact (Finset.mem_sdiff.mp B'.2).2 (hx'B ▸ hu_vis)
        · exact (Finset.mem_sdiff.mp B'.2).2 (hx'B ▸ hv_vis)
  refine ⟨{
    E_rep := E_rep
    E_nonrep := E_nonrep
    hE_rep_def := rfl
    hE_rep_sub := hE_rep_sub
    hE_nonrep_def := rfl
    hnonrep_uniq := hnonrep_uniq
    TransIdx := TransIdx
    transIso := transIso
    E_trans := E_trans
    hE_trans_eq := rfl
    hE_trans_sub := hE_trans_sub
    htrans_edge_eq := fun t => ⟨(htrans_edge_eq (htransIdx_mem t)).1, (Finset.mem_filter.mp (htransIdx_mem t)).2⟩
    visitBlock := visitBlock
    visitOfStep := visitOfStep
    hvisit_step := hvisit_step
    hb_eq_visit := hb_eq_visit
    hb_trans_cast := hb_trans_cast
    hb_trans_succ := hb_trans_succ
    hvisit_lt_iff := hvisit_lt_iff
    B_vis := B_vis
    hB_vis_def := rfl
    a := a
    H_red := H_red
    hH_red_le := hHred_le
    hE_core_sub_red := by
      rw [hHred_ef, hE_red_eq]
      exact Finset.union_subset Finset.subset_union_left
        (Finset.subset_union_left.trans Finset.subset_union_right)
    K_core := K_core
    hK_core_verts := rfl
    hK_core_adj := fun _ _ => Iff.rfl
    hprune_le_core := hprune_le_core
    hjoin_bound := hstep1_join
  }, hqv_a_le_R⟩

/-- **Step 2 of Lemma `l:walkshape`**: Bounding the total `vertexVariation H_red` over all vertices
belonging to marked blocks (end blocks, revisited blocks, and blocks containing a repeated regular
edge) by `8 + 6 * R + 8 * M`. -/
lemma walkContraction_step2_marked
    {m l R M : ℕ}
    (W : ForceWalk G l) (H : StampedSubgraph G (Fin m)) (hsub : H.sub = W.support)
    (C : WalkContraction W H) (hqv_R : C.TransIdx.card + 1 - C.B_vis.card ≤ R)
    (Reg : Set (Sym2 V))
    (hmatch_rep : ∀ e₁ ∈ C.E_rep, ∀ e₂ ∈ C.E_rep, e₁ ∉ Reg → e₂ ∉ Reg → e₁ ≠ e₂ →
      ∀ x : V, x ∈ e₁ → x ∉ e₂)
    (hM : (C.E_rep.filter fun e => e ∈ Reg).card ≤ M) :
    let π := Quot.mk (Relation.ReflTransGen (edgeRel C.E_rep))
    let q := C.TransIdx.card + 1
    let visits := fun B => (Finset.univ.filter fun t : Fin q => C.visitBlock t = B).card
    let Marked := C.B_vis.filter fun B =>
      B = C.visitBlock ⟨0, Nat.succ_pos _⟩ ∨
      B = C.visitBlock ⟨q - 1, Nat.sub_lt (Nat.succ_pos _) Nat.one_pos⟩ ∨
      2 ≤ visits B ∨
      ∃ e ∈ C.E_rep, e ∈ Reg ∧ ∃ x ∈ e, π x = B
    ∑ x ∈ Finset.univ.filter (fun x : V => π x ∈ Marked), vertexVariation C.H_red x ≤
      8 + 6 * (R : ℝ) + 8 * (M : ℝ) := by
  intro π q visits Marked
  have hq_pos : 0 < q := Nat.succ_pos _
  have hMarked_sub : Marked ⊆ C.B_vis := Finset.filter_subset _ _
  have hdouble_le_core : doublePrune C.H_red.sub ≤ C.K_core := (pruneOnce_le _).trans C.hprune_le_core
  have hno_loop_rep : ∀ e ∈ C.E_rep, ¬ e.IsDiag := fun e he =>
    G.not_isDiag_of_mem_edgeSet (W.support.edgeSet_subset (by
      have := (Section2.mem_edgeFinset (H := H)).mp (C.hE_rep_sub he); rwa [hsub] at this))
  have hvis_pos : ∀ B ∈ C.B_vis, 1 ≤ visits B := fun B hB => by
    rw [C.hB_vis_def] at hB
    rcases Finset.mem_image.mp hB with ⟨t, _, rfl⟩
    exact Finset.card_pos.mpr ⟨t, by simp⟩
  have hvis_sum_q : ∑ B ∈ C.B_vis, visits B = q := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := C.visitBlock) (s := Finset.univ) (t := C.B_vis)
      (fun t _ => by rw [C.hB_vis_def]; exact Finset.mem_image_of_mem C.visitBlock (Finset.mem_univ t))
    simpa [visits, q] using hfib.symm
  have hsum_sub1 : (∑ B ∈ C.B_vis, (visits B - 1)) + C.B_vis.card = q := by
    have hadd : ∑ B ∈ C.B_vis, ((visits B - 1) + 1) = ∑ B ∈ C.B_vis, visits B :=
      Finset.sum_congr rfl fun B hB => Nat.sub_add_cancel (hvis_pos B hB)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hvis_sum_q] at hadd
    exact hadd
  -- Bound `∑ B ∈ Marked, visits B ≤ 2 * (q - C.B_vis.card) + 2 + M`
  have hmarked_visits : ∑ B ∈ Marked, visits B ≤ 2 * (q - C.B_vis.card) + 2 + M := by
    let M_rev := Marked.filter fun B => 2 ≤ visits B
    let M_once := Marked \ M_rev
    have hsplit : ∑ B ∈ Marked, visits B = (∑ B ∈ M_rev, visits B) + ∑ B ∈ M_once, visits B := by
      rw [add_comm, Finset.sum_sdiff (Finset.filter_subset _ _)]
    have hrev_sum : ∑ B ∈ M_rev, visits B ≤ 2 * (q - C.B_vis.card) := by
      have h1 : ∑ B ∈ M_rev, visits B ≤ ∑ B ∈ M_rev, 2 * (visits B - 1) :=
        Finset.sum_le_sum fun B hB => by have h2 := (Finset.mem_filter.mp hB).2; omega
      have h2 : ∑ B ∈ M_rev, 2 * (visits B - 1) ≤ ∑ B ∈ C.B_vis, 2 * (visits B - 1) :=
        Finset.sum_le_sum_of_subset ((Finset.filter_subset _ _).trans hMarked_sub)
      rw [← Finset.mul_sum] at h1
      rw [← Finset.mul_sum, ← Finset.mul_sum] at h2
      omega
    have honce_sum : ∑ B ∈ M_once, visits B ≤ 2 + M := by
      have hval1 : ∀ B ∈ M_once, visits B = 1 := fun B hB => by
        have hge := hvis_pos B (hMarked_sub (Finset.mem_sdiff.mp hB).1)
        have hnot2 : ¬ (2 ≤ visits B) := fun h2 =>
          (Finset.mem_sdiff.mp hB).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hB).1, h2⟩)
        omega
      rw [Finset.sum_congr rfl hval1, Finset.sum_const, smul_eq_mul, mul_one]
      let E_repreg := C.E_rep.filter fun e => e ∈ Reg
      have hE_repreg_le : E_repreg.card ≤ M := hM
      let B_ends : Finset _ := {C.visitBlock ⟨0, hq_pos⟩, C.visitBlock ⟨q - 1, Nat.sub_lt hq_pos Nat.one_pos⟩}
      have hedge_blk : ∀ e : E_repreg, ∃ x : V, x ∈ e.val := fun ⟨e, _⟩ => by
        induction e using Sym2.ind with | _ u v => exact ⟨u, Sym2.mem_mk_left u v⟩
      choose repVert hrepVert using hedge_blk
      let B_reg : Finset _ := Finset.univ.image fun e : E_repreg => π (repVert e)
      have hsub_once : M_once ⊆ B_ends ∪ B_reg := by
        intro B hB
        have hM_B := (Finset.mem_sdiff.mp hB).1
        have hnot_rev : ¬ (2 ≤ visits B) := fun h2 =>
          (Finset.mem_sdiff.mp hB).2 (Finset.mem_filter.mpr ⟨hM_B, h2⟩)
        rcases (Finset.mem_filter.mp hM_B).2 with h0 | hlast | hrev | ⟨e, he, hr, x, hxe, hxB⟩
        · exact Finset.mem_union_left _ (by simp [B_ends, h0])
        · exact Finset.mem_union_left _ (by simp [B_ends, hlast])
        · exact absurd hrev hnot_rev
        · refine Finset.mem_union_right _ ?_
          let e' : E_repreg := ⟨e, Finset.mem_filter.mpr ⟨he, hr⟩⟩
          refine Finset.mem_image.mpr ⟨e', Finset.mem_univ _, ?_⟩
          have hrel : Relation.ReflTransGen (edgeRel C.E_rep) (repVert e') x := by
            have h1 : repVert e' ∈ e := hrepVert e'
            by_cases hEq : repVert e' = x
            · rw [hEq]
            · have he_eq : e = s(repVert e', x) := by
                cases he_ind : e using Sym2.ind with
                | _ a c =>
                  rw [he_ind, Sym2.mem_iff] at h1 hxe
                  rcases h1 with ha | ha <;> rcases hxe with hc | hc
                  · exact absurd (ha.trans hc.symm) hEq
                  · rw [ha, hc]
                  · rw [ha, hc, Sym2.eq_swap]
                  · exact absurd (ha.trans hc.symm) hEq
              exact Relation.ReflTransGen.single (by unfold edgeRel; rwa [← he_eq])
          exact (Quot.sound hrel).trans hxB
      calc M_once.card ≤ (B_ends ∪ B_reg).card := Finset.card_le_card hsub_once
        _ ≤ B_ends.card + B_reg.card := Finset.card_union_le _ _
        _ ≤ 2 + E_repreg.card := by
            have h1 : B_ends.card ≤ 2 := Finset.card_le_two
            have h2 : B_reg.card ≤ E_repreg.card := by
              calc B_reg.card ≤ (Finset.univ : Finset E_repreg).card := Finset.card_image_le
                _ = E_repreg.card := by simp
            omega
        _ ≤ 2 + M := by omega
    omega
  -- Split `subDeg K_core x` into `E_rep` + `E_trans` incidences over `V_mark`
  let V_mark : Finset V := Finset.univ.filter fun x : V => π x ∈ Marked
  have hdeg_split : ∀ x : V, subDeg C.K_core x ≤
      (Finset.univ.filter fun w : V => s(x, w) ∈ C.E_rep).card +
      (Finset.univ.filter fun w : V => s(x, w) ∈ C.E_trans).card := fun x => by
    unfold subDeg
    calc (Finset.univ.filter fun w : V => C.K_core.Adj x w).card
        ≤ ((Finset.univ.filter fun w : V => s(x, w) ∈ C.E_rep) ∪
            (Finset.univ.filter fun w : V => s(x, w) ∈ C.E_trans)).card := by
          refine Finset.card_le_card fun w hw => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hw ⊢
          exact Finset.mem_union.mp ((C.hK_core_adj x w).mp hw)
      _ ≤ _ := Finset.card_union_le _ _
  -- Term 2A: `E_trans` incidences at `V_mark` ≤ `2 * ∑ B ∈ Marked, visits B`
  have htrans_inc : ∑ x ∈ V_mark, (Finset.univ.filter fun w : V => s(x, w) ∈ C.E_trans).card ≤
      2 * ∑ B ∈ Marked, visits B := by
    let P_tr : Finset (V × V) := (V_mark ×ˢ Finset.univ).filter fun p => s(p.1, p.2) ∈ C.E_trans
    have hlhs_eq : (∑ x ∈ V_mark, (Finset.univ.filter fun w : V => s(x, w) ∈ C.E_trans).card) = P_tr.card := by
      rw [Finset.card_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun x _ => by rw [Finset.card_filter]
    rw [hlhs_eq]
    let T_mark : Finset (Fin q) := Finset.univ.filter fun s : Fin q => C.visitBlock s ∈ Marked
    have hT_card : T_mark.card = ∑ B ∈ Marked, visits B := by
      have hfib := Finset.card_eq_sum_card_fiberwise (f := C.visitBlock) (s := T_mark) (t := Marked)
        (fun s hs => (Finset.mem_filter.mp hs).2)
      rw [hfib]
      refine Finset.sum_congr rfl fun B hB => ?_
      congr 1; ext s
      simp only [T_mark, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hB, h⟩⟩
    have hpick_t : ∀ p : P_tr, ∃ t : Fin C.TransIdx.card, W.edges (C.transIso t).val = s(p.val.1, p.val.2) := by
      intro ⟨⟨x, w⟩, hp⟩
      have hmem := (Finset.mem_filter.mp hp).2
      rw [C.hE_trans_eq] at hmem
      rcases Finset.mem_image.mp hmem with ⟨t, _, htEq⟩
      exact ⟨t, htEq⟩
    choose tOf htOf using hpick_t
    let phi : P_tr → T_mark ⊕ T_mark := fun p =>
      if h : p.val.1 = W.verts (C.transIso (tOf p)).val.castSucc then
        Sum.inl ⟨⟨(tOf p).val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [← C.hb_trans_cast (tOf p), ← h]
          exact (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp p.2).1).1).2⟩⟩
      else
        Sum.inr ⟨⟨(tOf p).val + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hedge := (C.htrans_edge_eq (tOf p)).1
          have hmem : p.val.1 ∈ s(W.verts (C.transIso (tOf p)).val.castSucc, W.verts (C.transIso (tOf p)).val.succ) := by
            rw [← hedge, htOf p]; exact Sym2.mem_mk_left _ _
          have hx_eq : p.val.1 = W.verts (C.transIso (tOf p)).val.succ := (Sym2.mem_iff.mp hmem).resolve_left h
          rw [← C.hb_trans_succ (tOf p), ← hx_eq]
          exact (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp p.2).1).1).2⟩⟩
    have hphi_inj : Function.Injective phi := by
      intro p₁ p₂ hEq
      apply Subtype.ext
      have h_t_and_x : tOf p₁ = tOf p₂ ∧ p₁.val.1 = p₂.val.1 := by
        dsimp only [phi] at hEq
        by_cases h1 : p₁.val.1 = W.verts (C.transIso (tOf p₁)).val.castSucc <;>
        by_cases h2 : p₂.val.1 = W.verts (C.transIso (tOf p₂)).val.castSucc <;>
        simp only [h1, h2, ↓reduceDIte] at hEq
        · have hv : (tOf p₁).val = (tOf p₂).val := by
            simpa [Fin.ext_iff] using congrArg (fun z : T_mark => z.val.val) (Sum.inl.inj hEq)
          have ht : tOf p₁ = tOf p₂ := Fin.ext hv
          exact ⟨ht, by rw [h1, h2, ht]⟩
        · exact absurd hEq Sum.inl_ne_inr
        · exact absurd hEq Sum.inr_ne_inl
        · have hv : (tOf p₁).val + 1 = (tOf p₂).val + 1 := by
            simpa [Fin.ext_iff] using congrArg (fun z : T_mark => z.val.val) (Sum.inr.inj hEq)
          have ht : tOf p₁ = tOf p₂ := Fin.ext (by omega)
          have hx1 : p₁.val.1 = W.verts (C.transIso (tOf p₁)).val.succ := by
            have hmem : p₁.val.1 ∈ s(W.verts (C.transIso (tOf p₁)).val.castSucc, W.verts (C.transIso (tOf p₁)).val.succ) := by
              rw [← (C.htrans_edge_eq (tOf p₁)).1, htOf p₁]; exact Sym2.mem_mk_left _ _
            exact (Sym2.mem_iff.mp hmem).resolve_left h1
          have hx2 : p₂.val.1 = W.verts (C.transIso (tOf p₂)).val.succ := by
            have hmem : p₂.val.1 ∈ s(W.verts (C.transIso (tOf p₂)).val.castSucc, W.verts (C.transIso (tOf p₂)).val.succ) := by
              rw [← (C.htrans_edge_eq (tOf p₂)).1, htOf p₂]; exact Sym2.mem_mk_left _ _
            exact (Sym2.mem_iff.mp hmem).resolve_left h2
          exact ⟨ht, by rw [hx1, hx2, ht]⟩
      rcases h_t_and_x with ⟨ht, hx⟩
      have hsEq : s(p₁.val.1, p₁.val.2) = s(p₂.val.1, p₂.val.2) := by rw [← htOf p₁, ← htOf p₂, ht]
      rw [hx, Sym2.eq_iff] at hsEq
      have hw : p₁.val.2 = p₂.val.2 := by rcases hsEq with ⟨_, h⟩ | ⟨h1, h2⟩ <;> [exact h; exact h2.trans h1]
      exact Prod.ext hx hw
    calc P_tr.card = Fintype.card P_tr := (Fintype.card_coe P_tr).symm
      _ ≤ Fintype.card (T_mark ⊕ T_mark) := Fintype.card_le_of_injective phi hphi_inj
      _ = 2 * T_mark.card := by simp [Fintype.card_sum, two_mul]
      _ = 2 * ∑ B ∈ Marked, visits B := by rw [hT_card]
  -- Term 2B: `E_rep` incidences at `V_mark` ≤ `2 * (3 * M + (q - B_vis.card) + 2)`
  have hrep_inc : ∑ x ∈ V_mark, (Finset.univ.filter fun w : V => s(x, w) ∈ C.E_rep).card ≤
      2 * (3 * M + (q - C.B_vis.card) + 2) := by
    let E_rep_mark : Finset (Sym2 V) := C.E_rep.filter fun e => ∃ x ∈ e, π x ∈ Marked
    have hinc_le : ∑ x ∈ V_mark, (Finset.univ.filter fun w : V => s(x, w) ∈ C.E_rep).card ≤
        2 * E_rep_mark.card := by
      let P_rep : Finset (V × V) := (V_mark ×ˢ Finset.univ).filter fun p => s(p.1, p.2) ∈ C.E_rep
      have hlhs : (∑ x ∈ V_mark, (Finset.univ.filter fun w : V => s(x, w) ∈ C.E_rep).card) = P_rep.card := by
        rw [Finset.card_filter, Finset.sum_product]
        exact Finset.sum_congr rfl fun x _ => by rw [Finset.card_filter]
      rw [hlhs]
      have hmaps : ∀ p ∈ P_rep, s(p.1, p.2) ∈ E_rep_mark := fun ⟨x, w⟩ hp => by
        simp only [P_rep, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true, V_mark] at hp
        exact Finset.mem_filter.mpr ⟨hp.2, x, Sym2.mem_mk_left x w, hp.1.2⟩
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      calc ∑ e ∈ E_rep_mark, (P_rep.filter fun p => s(p.1, p.2) = e).card
          ≤ ∑ _e ∈ E_rep_mark, 2 := by
            refine Finset.sum_le_sum fun e _ => ?_
            induction e using Sym2.ind with
            | _ u v =>
              have hsub : (P_rep.filter fun p => s(p.1, p.2) = s(u, v)) ⊆ {(u, v), (v, u)} := by
                intro ⟨a, c⟩ hp
                have heq := (Finset.mem_filter.mp hp).2
                rw [Sym2.eq_iff] at heq
                simpa [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] using heq
              exact (Finset.card_le_card hsub).trans Finset.card_le_two
        _ = 2 * E_rep_mark.card := by simp [mul_comm]
    let E1 := C.E_rep.filter fun e => e ∈ Reg
    have hE1_le : E1.card ≤ M := hM
    let E2 := C.E_rep.filter fun e => e ∉ Reg ∧ ∃ e' ∈ C.E_rep, e' ∈ Reg ∧ ∃ x : V, x ∈ e ∧ x ∈ e'
    let E3 := E_rep_mark \ (E1 ∪ E2)
    have hsub_part : E_rep_mark ⊆ E1 ∪ E2 ∪ E3 := fun e he => by
      by_cases h12 : e ∈ E1 ∪ E2
      · exact Finset.mem_union_left _ h12
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨he, h12⟩)
    have hE2_le : E2.card ≤ 2 * M :=
      (card_nonreg_meeting_reg_le hmatch_rep).trans (Nat.mul_le_mul_left 2 hM)
    have hE3_le : E3.card ≤ 2 + (q - C.B_vis.card) := by
      let B_end_rev : Finset _ :=
        {C.visitBlock ⟨0, hq_pos⟩, C.visitBlock ⟨q - 1, Nat.sub_lt hq_pos Nat.one_pos⟩} ∪
        C.B_vis.filter fun B => 2 ≤ visits B
      have hBer_card : B_end_rev.card ≤ 2 + (q - C.B_vis.card) := by
        have hrev_cnt : (C.B_vis.filter fun B => 2 ≤ visits B).card ≤ q - C.B_vis.card := by
          have h1 : (C.B_vis.filter fun B => 2 ≤ visits B).card ≤
              ∑ B ∈ C.B_vis.filter fun B => 2 ≤ visits B, (visits B - 1) := by
            rw [Finset.card_eq_sum_ones]
            exact Finset.sum_le_sum fun B hB => by have := (Finset.mem_filter.mp hB).2; omega
          have h2 : ∑ B ∈ C.B_vis.filter fun B => 2 ≤ visits B, (visits B - 1) ≤
              ∑ B ∈ C.B_vis, (visits B - 1) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          omega
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_le_two hrev_cnt)
      have hE3_pick : ∀ e : E3, ∃ x : V, x ∈ e.val ∧ π x ∈ B_end_rev ∧
          ∀ e' ∈ C.E_rep, (∃ y ∈ e', π y = π x) → e' = e.val := by
        intro ⟨e, he3⟩
        have he_m := (Finset.mem_sdiff.mp he3).1
        have he_not12 := (Finset.mem_sdiff.mp he3).2
        have he_rep := (Finset.mem_filter.mp he_m).1
        rcases (Finset.mem_filter.mp he_m).2 with ⟨x₀, hx₀e, hx₀M⟩
        have he_nr : e ∉ Reg := fun hr =>
          he_not12 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he_rep, hr⟩))
        induction e using Sym2.ind with
        | _ u v =>
          have hno_reg_uv : ∀ e' ∈ C.E_rep, e' ∈ Reg → u ∉ e' ∧ v ∉ e' := fun e' he' hr' =>
            ⟨fun hu => he_not12 (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨he_rep, he_nr, e', he', hr', u, Sym2.mem_mk_left u v, hu⟩)),
             fun hv => he_not12 (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨he_rep, he_nr, e', he', hr', v, Sym2.mem_mk_right u v, hv⟩))⟩
          have hπu_eq : π u = π x₀ := by
            rcases Sym2.mem_iff.mp hx₀e with rfl | rfl
            · rfl
            · exact Quot.sound (Relation.ReflTransGen.single he_rep)
          have hcomp := isolated_nonreg_component hmatch_rep he_rep he_nr hno_reg_uv
          have hno_reg_blk : ¬ ∃ e' ∈ C.E_rep, e' ∈ Reg ∧ ∃ y ∈ e', π y = π u := by
            rintro ⟨e', he', hr', y, hye', hyu⟩
            rcases hcomp y ((quot_edgeRel_eq_iff C.E_rep).mp hyu.symm) with rfl | rfl
            · exact (hno_reg_uv e' he' hr').1 hye'
            · exact (hno_reg_uv e' he' hr').2 hye'
          have hπu_ber : π u ∈ B_end_rev := by
            have hM_u : π u ∈ Marked := hπu_eq ▸ hx₀M
            have hBvis_u : π u ∈ C.B_vis := hMarked_sub hM_u
            rcases (Finset.mem_filter.mp hM_u).2 with h0 | hlast | hrev | hreg
            · exact Finset.mem_union_left _ (by simp [h0])
            · exact Finset.mem_union_left _ (by simp [hlast])
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hBvis_u, hrev⟩)
            · exact absurd hreg hno_reg_blk
          refine ⟨u, Sym2.mem_mk_left u v, hπu_ber, fun e' he' ⟨y, hye', hyu⟩ => ?_⟩
          have hy_uv : y = u ∨ y = v := hcomp y ((quot_edgeRel_eq_iff C.E_rep).mp hyu.symm)
          have he'_nr : e' ∉ Reg := fun hr' => hno_reg_blk ⟨e', he', hr', y, hye', hyu⟩
          by_contra hne
          exact hmatch_rep s(u, v) he_rep e' he' he_nr he'_nr (Ne.symm hne) y (Sym2.mem_iff.mpr hy_uv) hye'
      choose vOf hv_in hv_ber hv_uniq using hE3_pick
      have hinj : Function.Injective (fun e : E3 => (⟨π (vOf e), hv_ber e⟩ : B_end_rev)) := fun e₁ e₂ hEq =>
        Subtype.ext (hv_uniq e₂ e₁.val (Finset.mem_filter.mp (Finset.mem_sdiff.mp e₁.2).1).1
          ⟨vOf e₁, hv_in e₁, congrArg Subtype.val hEq⟩)
      calc E3.card = Fintype.card E3 := (Fintype.card_coe E3).symm
        _ ≤ Fintype.card B_end_rev := Fintype.card_le_of_injective _ hinj
        _ = B_end_rev.card := Fintype.card_coe B_end_rev
        _ ≤ 2 + (q - C.B_vis.card) := hBer_card
    have hcard_mark : E_rep_mark.card ≤ 3 * M + (q - C.B_vis.card) + 2 := by
      have h1 : E_rep_mark.card ≤ (E1 ∪ E2 ∪ E3).card := Finset.card_le_card hsub_part
      have h2 : (E1 ∪ E2 ∪ E3).card ≤ E1.card + E2.card + E3.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      omega
    exact hinc_le.trans (Nat.mul_le_mul_left 2 hcard_mark)
  have hnat_tot : ∑ x ∈ V_mark, subDeg C.K_core x ≤ 8 + 6 * R + 8 * M := by
    calc ∑ x ∈ V_mark, subDeg C.K_core x
        ≤ ∑ x ∈ V_mark, ((Finset.univ.filter fun w : V => s(x, w) ∈ C.E_rep).card +
            (Finset.univ.filter fun w : V => s(x, w) ∈ C.E_trans).card) :=
          Finset.sum_le_sum fun x _ => hdeg_split x
      _ = (∑ x ∈ V_mark, (Finset.univ.filter fun w : V => s(x, w) ∈ C.E_rep).card) +
            ∑ x ∈ V_mark, (Finset.univ.filter fun w : V => s(x, w) ∈ C.E_trans).card :=
          Finset.sum_add_distrib
      _ ≤ 2 * (3 * M + (q - C.B_vis.card) + 2) + 2 * (2 * (q - C.B_vis.card) + 2 + M) :=
          Nat.add_le_add hrep_inc (htrans_inc.trans (Nat.mul_le_mul_left 2 hmarked_visits))
      _ ≤ 8 + 6 * R + 8 * M := by omega
  calc ∑ x ∈ V_mark, vertexVariation C.H_red x
      ≤ ∑ x ∈ V_mark, (subDeg C.K_core x : ℝ) :=
        Finset.sum_le_sum fun x _ =>
          (vertexVariation_le_subDeg C.H_red x).trans (Nat.cast_le.mpr (subDeg_mono hdouble_le_core x))
    _ = ((∑ x ∈ V_mark, subDeg C.K_core x : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ((8 + 6 * R + 8 * M : ℕ) : ℝ) := Nat.cast_le.mpr hnat_tot
    _ = 8 + 6 * (R : ℝ) + 8 * (M : ℝ) := by push_cast; ring

set_option maxHeartbeats 1200000
/-- **Step 3 of Lemma `l:walkshape`**: Bounding the total `vertexVariation H_red` over all vertices
belonging to unmarked visited blocks by `1 + 2 * |E(D)| / m`. -/
lemma walkContraction_step3_unmarked
    {m l : ℕ} (hm : 0 < m)
    (W : ForceWalk G l) (H : StampedSubgraph G (Fin m)) (hsub : H.sub = W.support)
    (C : WalkContraction W H) (Reg : Set (Sym2 V))
    (hmatch_rep : ∀ e₁ ∈ C.E_rep, ∀ e₂ ∈ C.E_rep, e₁ ∉ Reg → e₂ ∉ Reg → e₁ ≠ e₂ →
      ∀ x : V, x ∈ e₁ → x ∉ e₂)
    (kept : Sym2 V → Fin l) (hkept : ∀ e ∈ W.support.edgeSet, W.edges (kept e) = e)
    (rawStamp : Fin l → Fin m) (hraw : Monotone rawStamp ∨ Antitone rawStamp)
    (hshift : ∀ e ∈ W.support.edgeSet, ∀ s_e : Fin m, H.stamp e = some s_e →
        |((s_e : ℕ) : ℝ) - (rawStamp (kept e) : ℕ)| ≤ 1) :
    let π := Quot.mk (Relation.ReflTransGen (edgeRel C.E_rep))
    let q := C.TransIdx.card + 1
    let visits := fun B => (Finset.univ.filter fun t : Fin q => C.visitBlock t = B).card
    let Marked := C.B_vis.filter fun B =>
      B = C.visitBlock ⟨0, Nat.succ_pos _⟩ ∨
      B = C.visitBlock ⟨q - 1, Nat.sub_lt (Nat.succ_pos _) Nat.one_pos⟩ ∨
      2 ≤ visits B ∨
      ∃ e ∈ C.E_rep, e ∈ Reg ∧ ∃ x ∈ e, π x = B
    let Unmarked := C.B_vis \ Marked
    ∑ x ∈ Finset.univ.filter (fun x : V => π x ∈ Unmarked), vertexVariation C.H_red x ≤
      1 + 2 * ((Section2.edgeFinset H).card : ℝ) / (m : ℝ) := by
  intro π q visits Marked Unmarked
  set D_edges := Section2.edgeFinset H
  have hmem_De : ∀ e : Sym2 V, e ∈ D_edges ↔ e ∈ W.support.edgeSet := fun e => by
    rw [Section2.mem_edgeFinset, hsub]
  have hno_loop_D : ∀ e ∈ D_edges, ¬ e.IsDiag := fun e he =>
    G.not_isDiag_of_mem_edgeSet (W.support.edgeSet_subset ((hmem_De e).mp he))
  have hno_loop_rep : ∀ e ∈ C.E_rep, ¬ e.IsDiag := fun e he => hno_loop_D e (C.hE_rep_sub he)
  have hdouble_le_core : doublePrune C.H_red.sub ≤ C.K_core := (pruneOnce_le _).trans C.hprune_le_core
  let transIdx : Fin C.TransIdx.card → Fin l := fun t => (C.transIso t).val
  let transEdge : Fin C.TransIdx.card → Sym2 V := fun t => W.edges (transIdx t)
  have htransIdx_strict : StrictMono transIdx := fun _ _ hab => C.transIso.strictMono hab
  have htransEdge_mem : ∀ t, transEdge t ∈ C.E_nonrep := fun t =>
    C.hE_trans_sub (by rw [C.hE_trans_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ t))
  have htransEdge_inj : Function.Injective transEdge := fun t₁ t₂ hEq =>
    C.transIso.injective (Subtype.ext (C.hnonrep_uniq (htransEdge_mem t₁) hEq))
  have hkept_nonrep : ∀ {j : Fin l}, W.edges j ∈ C.E_nonrep → kept (W.edges j) = j := fun {j} hj => by
    have hmem : W.edges j ∈ W.support.edgeSet := by
      have : W.edges j ∈ D_edges := by rw [C.hE_nonrep_def] at hj; exact (Finset.mem_sdiff.mp hj).1
      exact (hmem_De _).mp this
    exact (C.hnonrep_uniq hj (hkept (W.edges j) hmem).symm).symm
  -- Unique interior visit `tUnm B` for every `B : Unmarked`
  have hunm_visit : ∀ B ∈ Unmarked,
      ∃ t : Fin q, 0 < t.val ∧ t.val + 1 < q ∧ C.visitBlock t = B ∧
        ∀ s : Fin q, C.visitBlock s = B → s = t := by
    intro B hB
    have hBvis : B ∈ C.B_vis := (Finset.mem_sdiff.mp hB).1
    have hnotM : ¬ (B = C.visitBlock ⟨0, Nat.succ_pos _⟩ ∨
        B = C.visitBlock ⟨q - 1, Nat.sub_lt (Nat.succ_pos _) Nat.one_pos⟩ ∨
        2 ≤ visits B ∨ ∃ e ∈ C.E_rep, e ∈ Reg ∧ ∃ x ∈ e, π x = B) := fun hm' =>
      (Finset.mem_sdiff.mp hB).2 (Finset.mem_filter.mpr ⟨hBvis, hm'⟩)
    rw [C.hB_vis_def] at hBvis
    rcases Finset.mem_image.mp hBvis with ⟨t, _, htB⟩
    have h0 : t.val ≠ 0 := fun h => hnotM (Or.inl (by rw [← htB]; congr 1; exact Fin.ext h))
    have hlast : t.val ≠ q - 1 := fun h =>
      hnotM (Or.inr (Or.inl (by rw [← htB]; congr 1; exact Fin.ext h)))
    have huniq : ∀ s : Fin q, C.visitBlock s = B → s = t := by
      intro s hsB
      by_contra hne
      have h2 : 2 ≤ visits B := by
        have hsub' : ({s, t} : Finset (Fin q)) ⊆ Finset.univ.filter fun u : Fin q => C.visitBlock u = B := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hu with rfl | rfl <;> assumption
        calc 2 = ({s, t} : Finset (Fin q)).card := (Finset.card_pair hne).symm
          _ ≤ visits B := Finset.card_le_card hsub'
      exact hnotM (Or.inr (Or.inr (Or.inl h2)))
    exact ⟨t, by omega, by omega, htB, huniq⟩
  choose tUnm htUnm_pos htUnm_lt htUnm_eq htUnm_uniq using fun B : Unmarked => hunm_visit B.val B.2
  let tIn : Unmarked → Fin C.TransIdx.card := fun B => ⟨(tUnm B).val - 1, by have := htUnm_lt B; omega⟩
  let tOut : Unmarked → Fin C.TransIdx.card := fun B => ⟨(tUnm B).val, by have := htUnm_lt B; omega⟩
  let uIn : Unmarked → V := fun B => W.verts (transIdx (tIn B)).succ
  let uOut : Unmarked → V := fun B => W.verts (transIdx (tOut B)).castSucc
  have huIn_blk : ∀ B : Unmarked, π (uIn B) = B.val := fun B => by
    dsimp only [π, uIn, transIdx]
    rw [C.hb_trans_succ]
    have hEq : (⟨(tIn B).val + 1, by omega⟩ : Fin q) = tUnm B := Fin.ext (by dsimp [tIn]; have := htUnm_pos B; omega)
    rw [hEq, htUnm_eq B]
  have huOut_blk : ∀ B : Unmarked, π (uOut B) = B.val := fun B => by
    dsimp only [π, uOut, transIdx]
    rw [C.hb_trans_cast]
    exact htUnm_eq B
  have hunm_trans_only : ∀ (B : Unmarked) (x : V), π x = B.val →
      ∀ (t : Fin C.TransIdx.card), x ∈ transEdge t →
        (t = tIn B ∧ x = uIn B) ∨ (t = tOut B ∧ x = uOut B) := by
    intro B x hxB t hxe
    have hedge := (C.htrans_edge_eq t).1
    rw [show transEdge t = W.edges (transIdx t) from rfl, hedge, Sym2.mem_iff] at hxe
    rcases hxe with hx_cast | hx_succ
    · right
      have hvb : C.visitBlock ⟨t.val, by omega⟩ = B.val := by
        rw [← C.hb_trans_cast t]; rwa [← hx_cast]
      have ht_eq : (⟨t.val, by omega⟩ : Fin q) = tUnm B := htUnm_uniq B _ hvb
      have htOut : t = tOut B := Fin.ext (by simpa [tOut] using congrArg Fin.val ht_eq)
      exact ⟨htOut, by rw [hx_cast, htOut]⟩
    · left
      have hvb : C.visitBlock ⟨t.val + 1, by omega⟩ = B.val := by
        rw [← C.hb_trans_succ t]; rwa [← hx_succ]
      have ht_eq : (⟨t.val + 1, by omega⟩ : Fin q) = tUnm B := htUnm_uniq B _ hvb
      have htIn : t = tIn B := Fin.ext (by
        have h := congrArg Fin.val ht_eq
        simp only [Fin.val_mk] at h
        dsimp only [tIn]; omega)
      exact ⟨htIn, by rw [hx_succ, htIn]⟩
  have hunm_join_prop : ∀ (B : Unmarked), uIn B ≠ uOut B →
      s(uIn B, uOut B) ∈ C.E_rep ∧
      (∀ x : V, π x = B.val ↔ x = uIn B ∨ x = uOut B) ∧
      (∀ e ∈ C.E_rep, (∃ x ∈ e, π x = B.val) → e = s(uIn B, uOut B)) ∧
      transIdx (tIn B) < kept s(uIn B, uOut B) ∧ kept s(uIn B, uOut B) < transIdx (tOut B) := by
    intro B hne
    have hno_reg : ∀ e ∈ C.E_rep, e ∈ Reg → ∀ x ∈ e, π x ≠ B.val := fun e he hr x hxe hxB =>
      (Finset.mem_sdiff.mp B.2).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp B.2).1,
        Or.inr (Or.inr (Or.inr ⟨e, he, hr, x, hxe, hxB⟩))⟩)
    rcases nonreg_block_structure hno_loop_rep hmatch_rep B.val hno_reg with
      hsing | ⟨u, v, _, he_uv, hverts, hedge_uniq⟩
    · exact absurd (hsing (uIn B) (uOut B) (huIn_blk B) (huOut_blk B)) hne
    · have huIn_mem : uIn B = u ∨ uIn B = v := (hverts (uIn B)).mp (huIn_blk B)
      have huOut_mem : uOut B = u ∨ uOut B = v := (hverts (uOut B)).mp (huOut_blk B)
      have hpair_eq : s(uIn B, uOut B) = s(u, v) := by
        rcases huIn_mem with h1 | h1 <;> rcases huOut_mem with h2 | h2
        · exact absurd (h1.trans h2.symm) hne
        · rw [h1, h2]
        · rw [h1, h2, Sym2.eq_swap]
        · exact absurd (h1.trans h2.symm) hne
      have he_mem : s(uIn B, uOut B) ∈ C.E_rep := hpair_eq.symm ▸ he_uv
      have hverts' : ∀ x : V, π x = B.val ↔ x = uIn B ∨ x = uOut B := fun x => by
        rw [hverts x]
        rcases huIn_mem with h1 | h1 <;> rcases huOut_mem with h2 | h2
        · exact absurd (h1.trans h2.symm) hne
        · rw [h1, h2]
        · rw [h1, h2]; exact or_comm
        · exact absurd (h1.trans h2.symm) hne
      have hedge_uniq' : ∀ e ∈ C.E_rep, (∃ x ∈ e, π x = B.val) → e = s(uIn B, uOut B) :=
        fun e he hx => by rw [hpair_eq]; exact hedge_uniq e he hx
      let j₀ : Fin l := kept s(uIn B, uOut B)
      have hj₀_edge : W.edges j₀ = s(uIn B, uOut B) := hkept _ ((hmem_De _).mp (C.hE_rep_sub he_mem))
      have hj₀_blk : π (W.verts j₀.castSucc) = B.val :=
        (hverts' _).mpr (Sym2.mem_iff.mp (hj₀_edge ▸ W.hstart j₀))
      have hj₀_vis : C.visitOfStep j₀.castSucc = tUnm B :=
        htUnm_uniq B (C.visitOfStep j₀.castSucc) (by rw [← C.hb_eq_visit]; exact hj₀_blk)
      have hj₀_gt : transIdx (tIn B) < j₀ := by
        by_contra hle; push Not at hle
        have h1 := (C.hvisit_lt_iff j₀ (tIn B)).mpr hle
        have h2 := congrArg Fin.val hj₀_vis
        dsimp [tIn] at h1; have := htUnm_pos B; omega
      have hj₀_lt : j₀ < transIdx (tOut B) := by
        have hle : j₀.val ≤ (transIdx (tOut B)).val := (C.hvisit_lt_iff j₀ (tOut B)).mp (by rw [hj₀_vis])
        refine lt_of_le_of_ne (show j₀ ≤ transIdx (tOut B) from hle) fun heq => ?_
        have hnr := htransEdge_mem (tOut B)
        rw [C.hE_nonrep_def] at hnr
        have hteq : transEdge (tOut B) = s(uIn B, uOut B) := by
          change W.edges (transIdx (tOut B)) = _
          rw [← heq, hj₀_edge]
        exact (Finset.mem_sdiff.mp hnr).2 (hteq ▸ he_mem)
      exact ⟨he_mem, hverts', hedge_uniq', hj₀_gt, hj₀_lt⟩
  -- Build the chronological edge list `E_chrono = E_trans ∪ E_join ⊆ D_edges`
  let E_join : Finset (Sym2 V) :=
    (Finset.univ.filter fun B : Unmarked => uIn B ≠ uOut B).image fun B => s(uIn B, uOut B)
  have hE_join_sub_rep : E_join ⊆ C.E_rep := fun e he => by
    rcases Finset.mem_image.mp he with ⟨B, hB, rfl⟩
    exact (hunm_join_prop B (Finset.mem_filter.mp hB).2).1
  let E_chrono : Finset (Sym2 V) := C.E_trans ∪ E_join
  have hE_chrono_sub : E_chrono ⊆ D_edges :=
    Finset.union_subset (C.hE_trans_sub.trans (by rw [C.hE_nonrep_def]; exact Finset.sdiff_subset))
      (hE_join_sub_rep.trans C.hE_rep_sub)
  have hkept_inj_chrono : Set.InjOn kept (E_chrono : Set (Sym2 V)) := fun e₁ he₁ e₂ he₂ hEq => by
    rw [← hkept e₁ ((hmem_De e₁).mp (hE_chrono_sub he₁)), ← hkept e₂ ((hmem_De e₂).mp (hE_chrono_sub he₂)), hEq]
  let KeptChrono : Finset (Fin l) := E_chrono.image kept
  have hKeptChrono_card : KeptChrono.card = E_chrono.card := Finset.card_image_of_injOn hkept_inj_chrono
  let ordChrono : Fin E_chrono.card ≃o KeptChrono := Finset.orderIsoOfFin KeptChrono hKeptChrono_card
  let fChrono : Fin E_chrono.card → Sym2 V := fun i => W.edges (ordChrono i).val
  have hfChrono_mem : ∀ i, fChrono i ∈ E_chrono := fun i => by
    rcases Finset.mem_image.mp (ordChrono i).2 with ⟨e, he, hke⟩
    have h1 : fChrono i = e := by dsimp only [fChrono]; rw [← hke]; exact hkept e ((hmem_De e).mp (hE_chrono_sub he))
    rwa [h1]
  have hfChrono_kept : ∀ i, kept (fChrono i) = (ordChrono i).val := fun i => by
    rcases Finset.mem_image.mp (ordChrono i).2 with ⟨e, he, hke⟩
    have h1 : fChrono i = e := by dsimp only [fChrono]; rw [← hke]; exact hkept e ((hmem_De e).mp (hE_chrono_sub he))
    rw [h1, hke]
  have hfChrono_kept_strict : StrictMono (fun i => kept (fChrono i)) := fun _ _ hab => by
    simp only [hfChrono_kept]; exact ordChrono.strictMono hab
  let idxOf : ∀ e ∈ E_chrono, Fin E_chrono.card := fun e he =>
    ordChrono.symm ⟨kept e, Finset.mem_image_of_mem kept he⟩
  have hfChrono_idxOf : ∀ e (he : e ∈ E_chrono), fChrono (idxOf e he) = e := fun e he => by
    dsimp only [fChrono, idxOf]
    rw [show (ordChrono (ordChrono.symm ⟨kept e, Finset.mem_image_of_mem kept he⟩)).val = kept e from
      congrArg Subtype.val (ordChrono.apply_symm_apply _)]
    exact hkept e ((hmem_De e).mp (hE_chrono_sub he))
  have hkept_idxOf : ∀ e (he : e ∈ E_chrono), kept (fChrono (idxOf e he)) = kept e := fun e he => by
    rw [hfChrono_idxOf e he]
  have hbetween_only_join : ∀ (B : Unmarked) (e : Sym2 V), e ∈ E_chrono →
      transIdx (tIn B) < kept e → kept e < transIdx (tOut B) →
      uIn B ≠ uOut B ∧ e = s(uIn B, uOut B) := by
    intro B e he hgt hlt
    rcases Finset.mem_union.mp he with htr | hjn
    · exfalso
      rw [C.hE_trans_eq] at htr
      rcases Finset.mem_image.mp htr with ⟨t, _, rfl⟩
      have hkt : kept (transEdge t) = transIdx t := hkept_nonrep (htransEdge_mem t)
      rw [show W.edges (C.transIso t).val = transEdge t from rfl, hkt] at hgt hlt
      have ht1 : (tIn B).val < t.val := htransIdx_strict.lt_iff_lt.mp hgt
      have ht2 : t.val < (tOut B).val := htransIdx_strict.lt_iff_lt.mp hlt
      dsimp [tIn, tOut] at ht1 ht2; have := htUnm_pos B; omega
    · rcases Finset.mem_image.mp hjn with ⟨B', hB', rfl⟩
      have hne' : uIn B' ≠ uOut B' := (Finset.mem_filter.mp hB').2
      have hp' := hunm_join_prop B' hne'
      have hBB' : B' = B := by
        apply Subtype.ext
        by_contra hneB
        have ht_ne : (tUnm B').val ≠ (tUnm B).val := fun h =>
          hneB (by rw [← htUnm_eq B', ← htUnm_eq B, Fin.ext h])
        rcases lt_or_gt_of_ne ht_ne with hlt_t | hgt_t
        · have hle : tOut B' ≤ tIn B := by change (tOut B').val ≤ (tIn B).val; dsimp [tOut, tIn]; omega
          exact not_lt.mpr (le_trans (le_of_lt hp'.2.2.2.2) (htransIdx_strict.monotone hle)) hgt
        · have hle : tOut B ≤ tIn B' := by change (tOut B).val ≤ (tIn B').val; dsimp [tOut, tIn]; omega
          exact not_lt.mpr (le_trans (le_of_lt hlt) (htransIdx_strict.monotone hle)) hp'.2.2.2.1
      subst hBB'
      exact ⟨hne', rfl⟩
  -- Group unmarked vertices by block
  let V_unm : Finset V := Finset.univ.filter fun x : V => π x ∈ Unmarked
  have hgroup : ∑ x ∈ V_unm, vertexVariation C.H_red x =
      ∑ B : Unmarked, ∑ x ∈ Finset.univ.filter (fun x : V => π x = B.val), vertexVariation C.H_red x := by
    rw [Finset.sum_coe_sort Unmarked
      (fun B => ∑ x ∈ Finset.univ.filter (fun x : V => π x = B), vertexVariation C.H_red x)]
    rw [← Finset.sum_fiberwise_of_maps_to (g := π) (s := V_unm) (t := Unmarked)
      (fun x hx => (Finset.mem_filter.mp hx).2)]
    refine Finset.sum_congr rfl fun B hB => Finset.sum_congr ?_ fun _ _ => rfl
    ext x; simp only [V_unm, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hB, h⟩⟩
  rw [hgroup]
  by_cases hUnm_empty : Unmarked = ∅
  · have : IsEmpty Unmarked := ⟨fun B => by rw [hUnm_empty] at B; exact Finset.notMem_empty _ B.2⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    positivity
  · obtain ⟨B₀, hB₀⟩ := Finset.nonempty_iff_ne_empty.mpr hUnm_empty
    have htr_in_chrono : ∀ t : Fin C.TransIdx.card, transEdge t ∈ E_chrono := fun t =>
      Finset.mem_union_left _ (by rw [C.hE_trans_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ t))
    have hChrono_ge2 : 2 ≤ E_chrono.card := by
      let B₀' : Unmarked := ⟨B₀, hB₀⟩
      have hne : transEdge (tIn B₀') ≠ transEdge (tOut B₀') := fun hEq => by
        have hv := congrArg Fin.val (htransEdge_inj hEq); dsimp [tIn, tOut] at hv; have := htUnm_pos B₀'; omega
      calc 2 = ({transEdge (tIn B₀'), transEdge (tOut B₀')} : Finset (Sym2 V)).card := (Finset.card_pair hne).symm
        _ ≤ E_chrono.card := Finset.card_le_card fun e he => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl <;> exact htr_in_chrono _
    set q' : ℕ := E_chrono.card - 1
    let delta : Fin q' → ℝ := fun i =>
      |normStamp C.H_red (fChrono ⟨i.val + 1, by omega⟩) - normStamp C.H_red (fChrono ⟨i.val, by omega⟩)|
    let iIn : Unmarked → Fin E_chrono.card := fun B => idxOf (transEdge (tIn B)) (htr_in_chrono _)
    let iOut : Unmarked → Fin E_chrono.card := fun B => idxOf (transEdge (tOut B)) (htr_in_chrono _)
    have hktAll : ∀ t, kept (transEdge t) = transIdx t := fun t => hkept_nonrep (htransEdge_mem t)
    have hi_lt : ∀ B : Unmarked, (iIn B).val < (iOut B).val := fun B => by
      have hlt_k : kept (fChrono (iIn B)) < kept (fChrono (iOut B)) := by
        simp only [iIn,iOut,hkept_idxOf,hktAll]
        refine htransIdx_strict ?_
        change (tIn B).val < (tOut B).val; dsimp [tIn, tOut]; have := htUnm_pos B; omega
      exact hfChrono_kept_strict.lt_iff_lt.mp hlt_k
    let pairs : Unmarked → Finset (Fin q') := fun B =>
      Finset.univ.filter fun i : Fin q' => (iIn B).val ≤ i.val ∧ i.val < (iOut B).val
    have hpairs_disj : ∀ B₁ B₂ : Unmarked, B₁ ≠ B₂ → Disjoint (pairs B₁) (pairs B₂) := by
      intro B₁ B₂ hne
      rw [Finset.disjoint_left]; intro i hi₁ hi₂
      simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have ht_ne : (tUnm B₁).val ≠ (tUnm B₂).val := fun h =>
        hne (Subtype.ext (by rw [← htUnm_eq B₁, ← htUnm_eq B₂, Fin.ext h]))
      rcases lt_or_gt_of_ne ht_ne with hlt | hgt
      · have hle_t : tOut B₁ ≤ tIn B₂ := by change (tOut B₁).val ≤ (tIn B₂).val; dsimp [tOut, tIn]; omega
        have hle_k : kept (fChrono (iOut B₁)) ≤ kept (fChrono (iIn B₂)) := by
          simp only [iIn,iOut,hkept_idxOf,hktAll]
          exact htransIdx_strict.monotone hle_t
        have hle_i : (iOut B₁).val ≤ (iIn B₂).val := hfChrono_kept_strict.le_iff_le.mp hle_k
        omega
      · have hle_t : tOut B₂ ≤ tIn B₁ := by change (tOut B₂).val ≤ (tIn B₁).val; dsimp [tOut, tIn]; omega
        have hle_k : kept (fChrono (iOut B₂)) ≤ kept (fChrono (iIn B₁)) := by
          simp only [iIn,iOut,hkept_idxOf,hktAll]
          exact htransIdx_strict.monotone hle_t
        have hle_i : (iOut B₂).val ≤ (iIn B₁).val := hfChrono_kept_strict.le_iff_le.mp hle_k
        omega
    have hother_vert : ∀ (t : Fin C.TransIdx.card) (x : V),
        x ∈ transEdge t → ∃ w : V, w ≠ x ∧ transEdge t = s(x, w) := by
      intro t x hxe
      have hno_d : ¬ (transEdge t).IsDiag := by
        have hmem := htransEdge_mem t; rw [C.hE_nonrep_def] at hmem
        exact hno_loop_D _ (Finset.mem_sdiff.mp hmem).1
      cases heq : transEdge t using Sym2.ind with
      | _ a c =>
        rw [heq] at hxe hno_d
        have hac : a ≠ c := fun h => hno_d (by subst h; rfl)
        rcases Sym2.mem_iff.mp hxe with rfl | rfl
        · exact ⟨c, hac.symm, rfl⟩
        · exact ⟨a, hac, Sym2.eq_swap⟩
    have hblock_bound : ∀ B : Unmarked,
        ∑ x ∈ Finset.univ.filter (fun x : V => π x = B.val), vertexVariation C.H_red x ≤
          ∑ i ∈ pairs B, delta i := by
      intro B
      have htrIn_mem : uIn B ∈ transEdge (tIn B) := by
        rw [show transEdge (tIn B) = W.edges (transIdx (tIn B)) from rfl, (C.htrans_edge_eq (tIn B)).1]
        exact Sym2.mem_mk_right _ _
      have htrOut_mem : uOut B ∈ transEdge (tOut B) := by
        rw [show transEdge (tOut B) = W.edges (transIdx (tOut B)) from rfl, (C.htrans_edge_eq (tOut B)).1]
        exact Sym2.mem_mk_left _ _
      obtain ⟨wIn, _, hwIn_eq⟩ := hother_vert (tIn B) (uIn B) htrIn_mem
      obtain ⟨wOut, _, hwOut_eq⟩ := hother_vert (tOut B) (uOut B) htrOut_mem
      have hno_reg : ∀ e ∈ C.E_rep, e ∈ Reg → ∀ x ∈ e, π x ≠ B.val := fun e he hr x hxe hxB =>
        (Finset.mem_sdiff.mp B.2).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp B.2).1,
          Or.inr (Or.inr (Or.inr ⟨e, he, hr, x, hxe, hxB⟩))⟩)
      by_cases hsame : uIn B = uOut B
      · have hi_succ : (iIn B).val + 1 = (iOut B).val := by
          have hlt := hi_lt B
          by_contra hne
          let jMid : Fin E_chrono.card := ⟨(iIn B).val + 1, by omega⟩
          have h1 : transIdx (tIn B) < kept (fChrono jMid) := by
            have hlt1 := hfChrono_kept_strict (show iIn B < jMid by change (iIn B).val < (iIn B).val + 1; omega)
            simpa only [iIn, iOut, hkept_idxOf, hktAll] using hlt1
          have h2 : kept (fChrono jMid) < transIdx (tOut B) := by
            have hlt2 := hfChrono_kept_strict (show jMid < iOut B by change (iIn B).val + 1 < (iOut B).val; omega)
            simpa only [iIn, iOut, hkept_idxOf, hktAll] using hlt2
          exact (hbetween_only_join B (fChrono jMid) (hfChrono_mem jMid) h1 h2).1 hsame
        let idx0 : Fin q' := ⟨(iIn B).val, by have := hi_lt B; omega⟩
        have hpairs_eq : pairs B = {idx0} := by
          ext i; simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff, idx0]; omega
        have hdelta0 : delta idx0 = |normStamp C.H_red (transEdge (tIn B)) - normStamp C.H_red (transEdge (tOut B))| := by
          dsimp only [delta, idx0]
          have hfi1 : (⟨(iIn B).val + 1, by omega⟩ : Fin E_chrono.card) = iOut B := Fin.ext hi_succ
          have hfi0 : (⟨(iIn B).val, by omega⟩ : Fin E_chrono.card) = iIn B := Fin.ext rfl
          dsimp only [iIn,iOut]; rw [hfi1, hfi0, abs_sub_comm]; simp only [iIn,iOut,hfChrono_idxOf]
        rw [hpairs_eq, Finset.sum_singleton, hdelta0]
        have hother_zero : ∀ x : V, π x = B.val → x ≠ uIn B →
            x ∉ (doublePrune C.H_red.sub).verts ∧ vertexVariation C.H_red x = 0 := by
          intro x hxB hx_ne
          have hdeg_core : subDeg C.K_core x ≤ 1 := by
            rcases nonreg_block_structure hno_loop_rep hmatch_rep B.val hno_reg with
              hsing | ⟨u, v, _, _, hverts, hedge_uniq⟩
            · exact absurd (hsing x (uIn B) hxB (huIn_blk B)) hx_ne
            · have hnhd_sub : subNhd C.K_core x ⊆ {uIn B} := by
                intro w hw
                simp only [subNhd, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hw ⊢
                rcases Finset.mem_union.mp ((C.hK_core_adj x w).mp hw) with hrep | htr
                · have heq := hedge_uniq s(x, w) hrep ⟨x, Sym2.mem_mk_left x w, hxB⟩
                  have hx_uv := (hverts x).mp hxB
                  have huIn_uv := (hverts (uIn B)).mp (huIn_blk B)
                  have hw_in : w ∈ s(u, v) := by rw [← heq]; exact Sym2.mem_mk_right x w
                  have hw_ne_x : w ≠ x := (G.ne_of_adj (C.K_core.adj_sub hw)).symm
                  rcases hx_uv with rfl | rfl <;> rcases huIn_uv with h1 | h1
                  · exact absurd h1.symm hx_ne
                  · rw [h1]; exact (Sym2.mem_iff.mp hw_in).resolve_left hw_ne_x
                  · rw [h1]; exact (Sym2.mem_iff.mp hw_in).resolve_right hw_ne_x
                  · exact absurd h1.symm hx_ne
                · exfalso
                  rw [C.hE_trans_eq] at htr
                  rcases Finset.mem_image.mp htr with ⟨t, _, htEq⟩
                  have hxe : x ∈ transEdge t := by rw [show transEdge t = W.edges (C.transIso t).val from rfl, htEq]; exact Sym2.mem_mk_left x w
                  rcases hunm_trans_only B x hxB t hxe with ⟨_, hx_in⟩ | ⟨_, hx_out⟩
                  · exact hx_ne hx_in
                  · exact hx_ne (hx_out.trans hsame.symm)
              rw [← card_subNhd]
              exact (Finset.card_le_card hnhd_sub).trans (by simp)
          have hdeg_p1 : subDeg (pruneOnce C.H_red.sub) x ≤ 1 := (subDeg_mono C.hprune_le_core x).trans hdeg_core
          have hx_not_dp : x ∉ (doublePrune C.H_red.sub).verts := fun hx_dp => by have := hx_dp.2; omega
          exact ⟨hx_not_dp, vertexVariation_eq_zero_of_deg_le_one C.H_red
            (by rw [subDeg_eq_zero_of_not_mem _ hx_not_dp]; exact Nat.zero_le 1)⟩
        have huIn_nhd : subNhd (doublePrune C.H_red.sub) (uIn B) ⊆ {wIn, wOut} := by
          intro w hw
          simp only [subNhd, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton] at hw ⊢
          have hw_dp : w ∈ (doublePrune C.H_red.sub).verts := (doublePrune C.H_red.sub).edge_vert hw.symm
          have hcore_adj : C.K_core.Adj (uIn B) w := hdouble_le_core.2 hw
          rcases Finset.mem_union.mp ((C.hK_core_adj _ _).mp hcore_adj) with hrep | htr
          · exfalso
            have hπw : π w = B.val :=
              (Quot.sound (Relation.ReflTransGen.single (edgeRel_symm C.E_rep hrep))).trans (huIn_blk B)
            exact (hother_zero w hπw (G.ne_of_adj (C.K_core.adj_sub hcore_adj)).symm).1 hw_dp
          · rw [C.hE_trans_eq] at htr
            rcases Finset.mem_image.mp htr with ⟨t, _, htEq⟩
            have hxe : uIn B ∈ transEdge t := by rw [show transEdge t = W.edges (C.transIso t).val from rfl, htEq]; exact Sym2.mem_mk_left _ _
            rcases hunm_trans_only B (uIn B) (huIn_blk B) t hxe with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · left
              have hEq : s(uIn B, w) = s(uIn B, wIn) := htEq.symm.trans hwIn_eq
              rw [Sym2.eq_iff] at hEq; exact hEq.elim (fun h => h.2) (fun h => h.2.trans h.1)
            · right
              have hEq : s(uIn B, w) = s(uIn B, wOut) := by rw [← htEq, show W.edges (C.transIso (tOut B)).val = transEdge (tOut B) from rfl, hwOut_eq, ← hsame]
              rw [Sym2.eq_iff] at hEq; exact hEq.elim (fun h => h.2) (fun h => h.2.trans h.1)
        have hw_ne : wIn ≠ wOut := fun hEq => by
          have htrEq : transEdge (tIn B) = transEdge (tOut B) := by rw [hwIn_eq, hsame, hEq, ← hwOut_eq]
          have hv := congrArg Fin.val (htransEdge_inj htrEq); dsimp [tIn, tOut] at hv; have := htUnm_pos B; omega
        have hsum_single : ∑ x ∈ Finset.univ.filter (fun x : V => π x = B.val), vertexVariation C.H_red x =
            vertexVariation C.H_red (uIn B) :=
          Finset.sum_eq_single (uIn B) (fun x hx hne => (hother_zero x (Finset.mem_filter.mp hx).2 hne).2)
            (fun hnot => (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huIn_blk B⟩)).elim)
        rw [hsum_single]
        have hvle := vertexVariation_le_abs_of_subNhd_subset_pair C.H_red hw_ne huIn_nhd
        rw [← hwIn_eq, hsame, ← hwOut_eq] at hvle; rwa [hsame]
      · have hjp := hunm_join_prop B hsame
        let eInt : Sym2 V := s(uIn B, uOut B)
        have heInt_chrono : eInt ∈ E_chrono :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsame⟩, rfl⟩)
        let iMid : Fin E_chrono.card := idxOf eInt heInt_chrono
        have hi1_lt : (iIn B).val < iMid.val := hfChrono_kept_strict.lt_iff_lt.mp (by
          simp only [iIn,iOut,iMid,hkept_idxOf,hktAll]; exact hjp.2.2.2.1)
        have hi2_lt : iMid.val < (iOut B).val := hfChrono_kept_strict.lt_iff_lt.mp (by
          simp only [iIn,iOut,iMid,hkept_idxOf,hktAll]; exact hjp.2.2.2.2)
        have hi_mid_eq : (iIn B).val + 1 = iMid.val := by
          by_contra hne
          let j1 : Fin E_chrono.card := ⟨(iIn B).val + 1, by omega⟩
          have h1 : transIdx (tIn B) < kept (fChrono j1) := by
            have hlt1 := hfChrono_kept_strict (show iIn B < j1 by change (iIn B).val < (iIn B).val + 1; omega)
            simpa only [iIn, iOut, hkept_idxOf, hktAll] using hlt1
          have h2 : kept (fChrono j1) < transIdx (tOut B) := by
            have hlt2 := hfChrono_kept_strict (show j1 < iOut B by change (iIn B).val + 1 < (iOut B).val; omega)
            simpa only [iIn, iOut, hkept_idxOf, hktAll] using hlt2
          have heq_f := (hbetween_only_join B (fChrono j1) (hfChrono_mem j1) h1 h2).2
          have hv := congrArg Fin.val (hfChrono_kept_strict.injective (a₁ := j1) (a₂ := iMid) (by simp only [iMid, hfChrono_idxOf, heq_f, eInt]))
          dsimp [j1] at hv; omega
        have hi_out_eq : iMid.val + 1 = (iOut B).val := by
          by_contra hne
          let j2 : Fin E_chrono.card := ⟨iMid.val + 1, by omega⟩
          have h1 : transIdx (tIn B) < kept (fChrono j2) := by
            have hlt1 := hfChrono_kept_strict (show iIn B < j2 by change (iIn B).val < iMid.val + 1; omega)
            simpa only [iIn, iOut, hkept_idxOf, hktAll] using hlt1
          have h2 : kept (fChrono j2) < transIdx (tOut B) := by
            have hlt2 := hfChrono_kept_strict (show j2 < iOut B by change iMid.val + 1 < (iOut B).val; omega)
            simpa only [iIn, iOut, hkept_idxOf, hktAll] using hlt2
          have heq_f := (hbetween_only_join B (fChrono j2) (hfChrono_mem j2) h1 h2).2
          have hv := congrArg Fin.val (hfChrono_kept_strict.injective (a₁ := j2) (a₂ := iMid) (by simp only [iMid, hfChrono_idxOf, heq_f, eInt]))
          dsimp [j2] at hv; omega
        let idx1 : Fin q' := ⟨(iIn B).val, by omega⟩
        let idx2 : Fin q' := ⟨iMid.val, by omega⟩
        have hidx_ne : idx1 ≠ idx2 := fun h => by have := congrArg Fin.val h; dsimp [idx1, idx2] at this; omega
        have hpairs_eq : pairs B = {idx1, idx2} := by
          ext i; simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff, idx1, idx2]; omega
        have hdelta1 : delta idx1 = |normStamp C.H_red (transEdge (tIn B)) - normStamp C.H_red eInt| := by
          dsimp only [delta, idx1]
          have h1 : (⟨(iIn B).val + 1, by omega⟩ : Fin E_chrono.card) = iMid := Fin.ext hi_mid_eq
          have h0 : (⟨(iIn B).val, by omega⟩ : Fin E_chrono.card) = iIn B := Fin.ext rfl
          dsimp only [iIn,iOut,iMid]; rw [h1, h0, abs_sub_comm]; simp only [iIn,iOut,iMid,hfChrono_idxOf]
        have hdelta2 : delta idx2 = |normStamp C.H_red eInt - normStamp C.H_red (transEdge (tOut B))| := by
          dsimp only [delta, idx2]
          have h1 : (⟨iMid.val + 1, by omega⟩ : Fin E_chrono.card) = iOut B := Fin.ext hi_out_eq
          have h0 : (⟨iMid.val, by omega⟩ : Fin E_chrono.card) = iMid := Fin.ext rfl
          dsimp only [iIn,iOut,iMid]; rw [h1, h0, abs_sub_comm]; simp only [iIn,iOut,iMid,hfChrono_idxOf]
        rw [hpairs_eq, Finset.sum_pair hidx_ne, hdelta1, hdelta2]
        have hblk_verts : (Finset.univ.filter fun x : V => π x = B.val) = {uIn B, uOut B} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          exact hjp.2.1 x
        rw [hblk_verts, Finset.sum_pair hsame]
        have huIn_nhd : subNhd (doublePrune C.H_red.sub) (uIn B) ⊆ {wIn, uOut B} := by
          intro w hw
          simp only [subNhd, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
          rcases Finset.mem_union.mp ((C.hK_core_adj _ _).mp (hdouble_le_core.2 hw)) with hrep | htr
          · right
            have heq := hjp.2.2.1 s(uIn B, w) hrep ⟨uIn B, Sym2.mem_mk_left _ _, huIn_blk B⟩
            rw [Sym2.eq_iff] at heq; exact heq.elim (fun h => h.2) (fun h => h.2.trans h.1)
          · left
            rw [C.hE_trans_eq] at htr
            rcases Finset.mem_image.mp htr with ⟨t, _, htEq⟩
            have hxe : uIn B ∈ transEdge t := by rw [show transEdge t = W.edges (C.transIso t).val from rfl, htEq]; exact Sym2.mem_mk_left _ _
            rcases hunm_trans_only B (uIn B) (huIn_blk B) t hxe with ⟨rfl, _⟩ | ⟨_, hcontra⟩
            · have hEq : s(uIn B, w) = s(uIn B, wIn) := htEq.symm.trans hwIn_eq
              rw [Sym2.eq_iff] at hEq; exact hEq.elim (fun h => h.2) (fun h => h.2.trans h.1)
            · exact absurd hcontra hsame
        have huOut_nhd : subNhd (doublePrune C.H_red.sub) (uOut B) ⊆ {uIn B, wOut} := by
          intro w hw
          simp only [subNhd, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
          rcases Finset.mem_union.mp ((C.hK_core_adj _ _).mp (hdouble_le_core.2 hw)) with hrep | htr
          · left
            have heq := hjp.2.2.1 s(uOut B, w) hrep ⟨uOut B, Sym2.mem_mk_left _ _, huOut_blk B⟩
            rw [Sym2.eq_iff] at heq
            exact heq.elim (fun h => h.2.trans h.1) (fun h => h.2)
          · right
            rw [C.hE_trans_eq] at htr
            rcases Finset.mem_image.mp htr with ⟨t, _, htEq⟩
            have hxe : uOut B ∈ transEdge t := by rw [show transEdge t = W.edges (C.transIso t).val from rfl, htEq]; exact Sym2.mem_mk_left _ _
            rcases hunm_trans_only B (uOut B) (huOut_blk B) t hxe with ⟨_, hcontra⟩ | ⟨rfl, _⟩
            · exact absurd hcontra.symm hsame
            · have hEq : s(uOut B, w) = s(uOut B, wOut) := htEq.symm.trans hwOut_eq
              rw [Sym2.eq_iff] at hEq; exact hEq.elim (fun h => h.2) (fun h => h.2.trans h.1)
        have hwIn_ne_uOut : wIn ≠ uOut B := fun hEq => by
          have hne_b := (C.htrans_edge_eq (tIn B)).2
          have hsym : s(W.verts (transIdx (tIn B)).castSucc, uIn B) = s(uIn B, wIn) :=
            (C.htrans_edge_eq (tIn B)).1.symm.trans hwIn_eq
          rw [Sym2.eq_iff] at hsym
          have hvw : W.verts (transIdx (tIn B)).castSucc = wIn := by
            exact hsym.elim (fun h => h.1.trans h.2) (fun h => h.1)
          exact hne_b (by rw [hvw,hEq]; exact (huOut_blk B).trans (huIn_blk B).symm)
        have huIn_ne_wOut : uIn B ≠ wOut := fun hEq => by
          have hne_b := (C.htrans_edge_eq (tOut B)).2
          have hsym : s(uOut B, W.verts (transIdx (tOut B)).succ) = s(uOut B, wOut) :=
            (C.htrans_edge_eq (tOut B)).1.symm.trans hwOut_eq
          rw [Sym2.eq_iff] at hsym
          have hvw : W.verts (transIdx (tOut B)).succ = wOut := by
            exact hsym.elim (fun h => h.2) (fun h => h.2.trans h.1)
          exact hne_b (by rw [hvw,← hEq]; exact (huOut_blk B).trans (huIn_blk B).symm)
        have h1 := vertexVariation_le_abs_of_subNhd_subset_pair C.H_red hwIn_ne_uOut huIn_nhd
        have h2 := vertexVariation_le_abs_of_subNhd_subset_pair C.H_red huIn_ne_wOut huOut_nhd
        rw [← hwIn_eq] at h1
        rw [show s(uOut B,uIn B) = s(uIn B,uOut B) from Sym2.eq_swap, ← hwOut_eq] at h2
        exact add_le_add h1 h2
    have hsum_le_delta : ∑ B : Unmarked, ∑ x ∈ Finset.univ.filter (fun x : V => π x = B.val), vertexVariation C.H_red x ≤
        ∑ i : Fin q', delta i := by
      calc ∑ B : Unmarked, ∑ x ∈ Finset.univ.filter (fun x : V => π x = B.val), vertexVariation C.H_red x
          ≤ ∑ B : Unmarked, ∑ i ∈ pairs B, delta i := Finset.sum_le_sum fun B _ => hblock_bound B
        _ = ∑ i ∈ (Finset.univ.biUnion pairs), delta i :=
            (Finset.sum_biUnion fun B₁ _ B₂ _ hne => hpairs_disj B₁ B₂ hne).symm
        _ ≤ ∑ i : Fin q', delta i :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _
    let sRaw : Fin (q' + 1) → Fin m := fun i => rawStamp (kept (fChrono ⟨i.val, by omega⟩))
    have hsShift_ex : ∀ i : Fin (q' + 1), ∃ s_i : Fin m, C.H_red.stamp (fChrono ⟨i.val, by omega⟩) = some s_i := by
      intro i
      have hmem_c := hfChrono_mem ⟨i.val, by omega⟩
      have hmem_core : fChrono ⟨i.val, by omega⟩ ∈ C.E_rep ∪ C.E_trans := by
        rcases Finset.mem_union.mp hmem_c with htr | hjn
        · exact Finset.mem_union_right _ htr
        · exact Finset.mem_union_left _ (hE_join_sub_rep hjn)
      have hne_none : C.H_red.stamp (fChrono ⟨i.val, by omega⟩) ≠ none :=
        (C.H_red.stamp_support _).mpr ((Section2.mem_edgeFinset (H := C.H_red)).mp (C.hE_core_sub_red hmem_core))
      exact Option.ne_none_iff_exists'.mp hne_none
    choose sShift hsShift using hsShift_ex
    have hshift_bd : ∀ i : Fin (q' + 1), |((sShift i : ℕ) : ℝ) - (sRaw i : ℕ)| ≤ 1 := fun i => by
      have hmem_D : fChrono ⟨i.val, by omega⟩ ∈ W.support.edgeSet := (hmem_De _).mp (hE_chrono_sub (hfChrono_mem _))
      have hH_st : H.stamp (fChrono ⟨i.val, by omega⟩) = some (sShift i) := by
        rw [C.hH_red_le.2 _ (by simp [hsShift i]), hsShift i]
      exact hshift _ hmem_D (sShift i) hH_st
    have hdelta_eq : ∀ i : Fin q',
        delta i = |((sShift i.succ : ℕ) : ℝ) - (sShift i.castSucc : ℕ)| / (m : ℝ) := fun i => by
      dsimp only [delta, normStamp]
      have x := hsShift i.succ; have y := hsShift i.castSucc; simp only [Fin.val_succ, Fin.val_castSucc] at x y; rw [x,y]; simp only [← sub_div, abs_div, abs_of_pos (show 0 < (m : ℝ) by exact_mod_cast hm)]
    have hchrono_bd : ∑ i : Fin q', delta i ≤ 1 + 2 * (q' : ℝ) / (m : ℝ) := by
      simp_rw [hdelta_eq]
      rcases hraw with hmono | hanti
      · exact chronological_stamp_variation_le hm sRaw sShift (fun a b hab =>
          hmono (hfChrono_kept_strict.monotone (show (⟨a.val, by omega⟩ : Fin E_chrono.card) ≤ ⟨b.val, by omega⟩ from hab)))
          hshift_bd
      · exact chronological_stamp_variation_le_antitone hm sRaw sShift (fun a b hab =>
          hanti (hfChrono_kept_strict.monotone (show (⟨a.val, by omega⟩ : Fin E_chrono.card) ≤ ⟨b.val, by omega⟩ from hab)))
          hshift_bd
    have hq'_le_n : (q' : ℝ) ≤ (D_edges.card : ℝ) := by
      have h1 : q' ≤ D_edges.card := (Nat.sub_le _ 1).trans (Finset.card_le_card hE_chrono_sub)
      exact_mod_cast h1
    have hdiv_le : 2 * (q' : ℝ) / (m : ℝ) ≤ 2 * (D_edges.card : ℝ) / (m : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg m)
    linarith

/-- **Lemma `l:walkshape`** (`Coulomb_R3_readable.tex`, lines 3111–3124):
For any nonempty force walk `W : ForceWalk G l` with support `D = W.support`, stamped subgraph
`H : StampedSubgraph G (Fin m)` with `H.sub = D`, regular edges `Reg` whose complement in `D`
forms a matching, cycle rank `|E(D)| - |V(D)| + 1 ≤ R`, at most `M` repeated regular edges, and
stamps within 1 bin of the monotone (or antitone) kept-occurrence order:
`stampVariation H ≤ 9 + 144 * R + 8 * M + 2 * |E(D)| / m`. -/
theorem lemma_3_1_walkshape
    {m l R M : ℕ} (hm : 0 < m) (hl : 0 < l)
    (W : ForceWalk G l) (H : StampedSubgraph G (Fin m)) (hsub : H.sub = W.support)
    (Reg : Set (Sym2 V))
    (hmatch_set : IsMatching (fun e₁ e₂ : Sym2 V => e₁ ≠ e₂ ∧ ∃ v : V, v ∈ e₁ ∧ v ∈ e₂)
      (W.support.edgeSet \ Reg))
    (hR : (Section2.edgeFinset H).card + 1 ≤ (Set.toFinite W.support.verts).toFinset.card + R)
    (hM : ((Section2.edgeFinset H).filter fun e => e ∈ Reg ∧
        2 ≤ (Finset.univ.filter fun j : Fin l => W.edges j = e).card).card ≤ M)
    (kept : Sym2 V → Fin l) (hkept : ∀ e ∈ W.support.edgeSet, W.edges (kept e) = e)
    (rawStamp : Fin l → Fin m) (hraw : Monotone rawStamp ∨ Antitone rawStamp)
    (hshift : ∀ e ∈ W.support.edgeSet, ∀ s_e : Fin m, H.stamp e = some s_e →
        |((s_e : ℕ) : ℝ) - (rawStamp (kept e) : ℕ)| ≤ 1) :
    stampVariation H ≤
      9 + 144 * (R : ℝ) + 8 * (M : ℝ) + 2 * ((Section2.edgeFinset H).card : ℝ) / (m : ℝ) := by
  -- Step 1: Build the contraction `C`
  obtain ⟨C, hqv_a_R⟩ := walkContraction_step1 hl W H hsub hR
  have hmatch_rep : ∀ e₁ ∈ C.E_rep, ∀ e₂ ∈ C.E_rep, e₁ ∉ Reg → e₂ ∉ Reg → e₁ ≠ e₂ →
      ∀ x : V, x ∈ e₁ → x ∉ e₂ := fun e₁ he₁ e₂ he₂ hnr₁ hnr₂ hne x hx₁ hx₂ => by
    have h1 : e₁ ∈ W.support.edgeSet := hsub ▸ (Section2.mem_edgeFinset (H := H)).mp (C.hE_rep_sub he₁)
    have h2 : e₂ ∈ W.support.edgeSet := hsub ▸ (Section2.mem_edgeFinset (H := H)).mp (C.hE_rep_sub he₂)
    exact hmatch_set e₁ ⟨h1, hnr₁⟩ e₂ ⟨h2, hnr₂⟩ ⟨hne, x, hx₁, hx₂⟩
  have hM_rep : (C.E_rep.filter fun e => e ∈ Reg).card ≤ M := by
    have hEq : C.E_rep.filter (fun e => e ∈ Reg) =
        (Section2.edgeFinset H).filter (fun e => e ∈ Reg ∧ 2 ≤ (Finset.univ.filter fun j : Fin l => W.edges j = e).card) := by
      rw [C.hE_rep_def]; ext e; simp only [Finset.mem_filter]; tauto
    rw [hEq]; exact hM
  -- Step 2: Marked blocks
  have hstep2 := walkContraction_step2_marked (R := R) W H hsub C (by omega) Reg hmatch_rep hM_rep
  -- Step 3: Unmarked visited blocks
  have hstep3 := walkContraction_step3_unmarked hm W H hsub C Reg hmatch_rep kept hkept rawStamp hraw hshift
  -- Combine `stampVariation H_red = marked + unmarked` (outside `B_vis` vanishes under `pruneOnce ≤ K_core`)
  let π := Quot.mk (Relation.ReflTransGen (edgeRel C.E_rep))
  let q := C.TransIdx.card + 1
  let visits := fun B => (Finset.univ.filter fun t : Fin q => C.visitBlock t = B).card
  let Marked := C.B_vis.filter fun B =>
    B = C.visitBlock ⟨0, Nat.succ_pos _⟩ ∨
    B = C.visitBlock ⟨q - 1, Nat.sub_lt (Nat.succ_pos _) Nat.one_pos⟩ ∨
    2 ≤ visits B ∨
    ∃ e ∈ C.E_rep, e ∈ Reg ∧ ∃ x ∈ e, π x = B
  let Unmarked := C.B_vis \ Marked
  have hvar_zero : ∀ v : V, π v ∉ C.B_vis → vertexVariation C.H_red v = 0 := fun v hnv => by
    refine vertexVariation_eq_zero_of_deg_le_one C.H_red ?_
    have hv_not : v ∉ (doublePrune C.H_red.sub).verts := fun hv => by
      have hv_core := ((pruneOnce_le _).trans C.hprune_le_core).1 hv
      rw [C.hK_core_verts] at hv_core
      exact hnv hv_core.2
    rw [subDeg_eq_zero_of_not_mem _ hv_not]
    exact Nat.zero_le 1
  have hHred_split : stampVariation C.H_red =
      (∑ x ∈ Finset.univ.filter (fun x : V => π x ∈ Marked), vertexVariation C.H_red x) +
      (∑ x ∈ Finset.univ.filter (fun x : V => π x ∈ Unmarked), vertexVariation C.H_red x) := by
    unfold stampVariation
    have hdisj_v : Disjoint (Finset.univ.filter fun x : V => π x ∈ Marked)
        (Finset.univ.filter fun x : V => π x ∈ Unmarked) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx2).2).2 (Finset.mem_filter.mp hx1).2
    rw [← Finset.sum_union hdisj_v]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx_not =>
      hvar_zero x fun hvis => hx_not ?_
    by_cases hm' : π x ∈ Marked
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hvis, hm'⟩⟩)
  have ha_le_R : (C.a : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : C.a ≤ R)
  have hjoin := C.hjoin_bound
  linarith

/-- Corollary of Lemma `l:walkshape` when `n = |E(D)| ≤ 200 * m`:
`stampVariation H ≤ 409 + 144 * R + 8 * M`. -/
theorem lemma_3_1_walkshape_bounded
    {m l R M : ℕ} (hm : 0 < m) (hl : 0 < l)
    (W : ForceWalk G l) (H : StampedSubgraph G (Fin m)) (hsub : H.sub = W.support)
    (Reg : Set (Sym2 V))
    (hmatch_set : IsMatching (fun e₁ e₂ : Sym2 V => e₁ ≠ e₂ ∧ ∃ v : V, v ∈ e₁ ∧ v ∈ e₂)
      (W.support.edgeSet \ Reg))
    (hR : (Section2.edgeFinset H).card + 1 ≤ (Set.toFinite W.support.verts).toFinset.card + R)
    (hM : ((Section2.edgeFinset H).filter fun e => e ∈ Reg ∧
        2 ≤ (Finset.univ.filter fun j : Fin l => W.edges j = e).card).card ≤ M)
    (hn : (Section2.edgeFinset H).card ≤ 200 * m)
    (kept : Sym2 V → Fin l) (hkept : ∀ e ∈ W.support.edgeSet, W.edges (kept e) = e)
    (rawStamp : Fin l → Fin m) (hraw : Monotone rawStamp ∨ Antitone rawStamp)
    (hshift : ∀ e ∈ W.support.edgeSet, ∀ s_e : Fin m, H.stamp e = some s_e →
        |((s_e : ℕ) : ℝ) - (rawStamp (kept e) : ℕ)| ≤ 1) :
    stampVariation H ≤ 409 + 144 * (R : ℝ) + 8 * (M : ℝ) := by
  have h1 := lemma_3_1_walkshape hm hl W H hsub Reg hmatch_set hR hM kept hkept rawStamp hraw hshift
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h2 : 2 * ((Section2.edgeFinset H).card : ℝ) / (m : ℝ) ≤ 400 := by
    rw [div_le_iff₀ hm_pos]
    have hcast : ((Section2.edgeFinset H).card : ℝ) ≤ 200 * (m : ℝ) := by exact_mod_cast hn
    linarith
  linarith

end Section3
end CoulombR3

