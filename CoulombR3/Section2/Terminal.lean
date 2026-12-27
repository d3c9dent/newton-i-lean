import Mathlib
import CoulombR3.Section2.WeightedGraph
import CoulombR3.Section2.Rank
import CoulombR3.Section2.Remainder

/-!
# Section 2.8: Weights and rank thresholds for the particle system (`s:pressure` / `s:terminal`)

This file formalizes Section 2.8 of
*The mean-field limit for the three-dimensional Coulomb system with independent initial data*:
- Double pruning `H^{(2)}` and stamp variation `u(H)` (`eq:complex`),
- Lemma `l:join` (edge allocation, monotonicity, and edge-disjoint union discrepancy for `u`),
- Cycle-capping factor `b(H)` (`eq:cap`), integral representation (`eq:capintegral`),
  exact-cover allocation, and deletion inequality (`eq:capdeletion`),
- Penalized weights `S(H)`, `P(H)`, `Z_g`, `d(H)` (`eq:sums`),
- Lemma `l:tails` (tail sum bound for `d(H) ≥ D`),
- Rank threshold exponents `t_j` (`eq:threshold`) and Proposition `p:terminal`
  via Theorem B (`rank_propagation`).
-/

open scoped BigOperators Classical
open Set SimpleGraph

namespace CoulombR3
namespace Section2

variable {V : Type*} [Fintype V]
variable {G : SimpleGraph V}

/-! ### Part 1: Double pruning `H^{(2)}` and stamp variation `u(H)` -/

/-- Degree of a vertex `v` in a subgraph `H` (0 if `v ∉ H.verts`). -/
noncomputable def subDeg (H : G.Subgraph) (v : V) : ℕ :=
  (Finset.univ.filter fun w => H.Adj v w).card

lemma subDeg_eq_zero_of_not_mem (H : G.Subgraph) {v : V} (hv : v ∉ H.verts) :
    subDeg H v = 0 := by
  unfold subDeg
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w _ hvw
  exact hv (H.edge_vert hvw)

lemma subDeg_mono {H₁ H₂ : G.Subgraph} (h : H₁ ≤ H₂) (v : V) :
    subDeg H₁ v ≤ subDeg H₂ v := by
  unfold subDeg
  apply Finset.card_le_card
  intro w hw
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  exact h.2 hw

/-- One round of simultaneous pruning: delete all vertices of degree at most 1 and induce on the
remaining vertices. -/
noncomputable def pruneOnce (H : G.Subgraph) : G.Subgraph :=
  H.induce {v ∈ H.verts | 2 ≤ subDeg H v}

/-- Double-pruned core `H^{(2)}`: apply `pruneOnce` twice. -/
noncomputable def doublePrune (H : G.Subgraph) : G.Subgraph :=
  pruneOnce (pruneOnce H)

lemma pruneOnce_le (H : G.Subgraph) : pruneOnce H ≤ H := by
  refine ⟨fun v hv => hv.1, fun {u v} huv => huv.2.2⟩

lemma doublePrune_le (H : G.Subgraph) : doublePrune H ≤ H :=
  (pruneOnce_le _).trans (pruneOnce_le H)

lemma pruneOnce_mono {H₁ H₂ : G.Subgraph} (h : H₁ ≤ H₂) :
    pruneOnce H₁ ≤ pruneOnce H₂ := by
  refine ⟨?_, ?_⟩
  · intro v hv
    exact ⟨h.1 hv.1, le_trans hv.2 (subDeg_mono h v)⟩
  · intro u v huv
    exact ⟨⟨h.1 huv.1.1, le_trans huv.1.2 (subDeg_mono h u)⟩,
      ⟨h.1 huv.2.1.1, le_trans huv.2.1.2 (subDeg_mono h v)⟩,
      h.2 huv.2.2⟩

lemma doublePrune_mono {H₁ H₂ : G.Subgraph} (h : H₁ ≤ H₂) :
    doublePrune H₁ ≤ doublePrune H₂ :=
  pruneOnce_mono (pruneOnce_mono h)

/-- Normalized stamp `s(e) = l_e / m ∈ [0, 1]` for a stamped subgraph with stamps in `Fin m`. -/
noncomputable def normStamp {m : ℕ} (H : StampedSubgraph G (Fin m)) (e : Sym2 V) : ℝ :=
  match H.stamp e with
  | none => 0
  | some l => (l.val : ℝ) / (m : ℝ)

omit [Fintype V] in
lemma normStamp_nonneg {m : ℕ} (H : StampedSubgraph G (Fin m)) (e : Sym2 V) :
    0 ≤ normStamp H e := by
  unfold normStamp
  cases H.stamp e with
  | none => exact le_rfl
  | some l => positivity

omit [Fintype V] in
lemma normStamp_le_one {m : ℕ} (H : StampedSubgraph G (Fin m)) (e : Sym2 V) :
    normStamp H e ≤ 1 := by
  unfold normStamp
  cases h : H.stamp e with
  | none => exact zero_le_one
  | some l =>
    have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by
      intro hm0; subst hm0; exact Fin.elim0 l))
    rw [div_le_one hm]
    exact_mod_cast l.isLt.le

omit [Fintype V] in
lemma normStamp_eq_of_le {m : ℕ} {J H : StampedSubgraph G (Fin m)} (hJH : J ≤ H)
    {e : Sym2 V} (he : e ∈ J.sub.edgeSet) :
    normStamp J e = normStamp H e := by
  unfold normStamp
  have hne : J.stamp e ≠ none := (J.stamp_support e).mpr he
  rw [hJH.2 e hne]

/-- The neighborhood finset of `v` in a subgraph `K`. -/
noncomputable def subNhd (K : G.Subgraph) (v : V) : Finset V :=
  Finset.univ.filter fun w => K.Adj v w

lemma card_subNhd (K : G.Subgraph) (v : V) : (subNhd K v).card = subDeg K v := rfl

lemma subNhd_subset_of_le {K₁ K₂ : G.Subgraph} (h : K₁ ≤ K₂) (v : V) :
    subNhd K₁ v ⊆ subNhd K₂ v := by
  intro w hw
  simp only [subNhd, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  exact h.2 hw

/-- Local vertex contribution to `u(H)` at vertex `v` in `H^{(2)}`:
`(d_v - 2)_+ + 1_{d_v = 2} |s(e) - s(f)|`, where `d_v = subDeg (doublePrune H.sub) v`.
For `d_v = 2`, we express `|s(e) - s(f)|` symmetrically as `(1/2) ∑_{w₁, w₂ ∈ N(v)} |s(v,w₁) - s(v,w₂)|`. -/
noncomputable def vertexVariation {m : ℕ} (H : StampedSubgraph G (Fin m)) (v : V) : ℝ :=
  if (subNhd (doublePrune H.sub) v).card ≥ 3 then ((subNhd (doublePrune H.sub) v).card : ℝ) - 2
  else if (subNhd (doublePrune H.sub) v).card = 2 then
    (1 / 2 : ℝ) * ∑ w₁ ∈ subNhd (doublePrune H.sub) v,
      ∑ w₂ ∈ subNhd (doublePrune H.sub) v, |normStamp H s(v, w₁) - normStamp H s(v, w₂)|
  else 0

lemma vertexVariation_eq_pair {m : ℕ} (H : StampedSubgraph G (Fin m)) {v w₁ w₂ : V}
    (hne : w₁ ≠ w₂) (hN : subNhd (doublePrune H.sub) v = {w₁, w₂}) :
    vertexVariation H v = |normStamp H s(v, w₁) - normStamp H s(v, w₂)| := by
  unfold vertexVariation
  have hcard : (subNhd (doublePrune H.sub) v).card = 2 := by
    rw [hN, Finset.card_pair hne]
  simp only [hcard, show ¬(2 ≥ 3) by omega, ↓reduceIte]
  rw [hN, Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne]
  simp only [sub_self, abs_zero, zero_add, add_zero, abs_sub_comm (normStamp H s(v, w₂))]
  ring

lemma vertexVariation_nonneg {m : ℕ} (H : StampedSubgraph G (Fin m)) (v : V) :
    0 ≤ vertexVariation H v := by
  unfold vertexVariation
  split_ifs with h3 h2
  · have : (3 : ℝ) ≤ ((subNhd (doublePrune H.sub) v).card : ℝ) := by exact_mod_cast h3
    linarith
  · apply mul_nonneg (by norm_num)
    apply Finset.sum_nonneg
    intro w₁ _
    apply Finset.sum_nonneg
    intro w₂ _
    exact abs_nonneg _
  · exact le_rfl

/-- The stamp variation `u(H)` of equation `(eq:complex)`. -/
noncomputable def stampVariation {m : ℕ} (H : StampedSubgraph G (Fin m)) : ℝ :=
  ∑ v : V, vertexVariation H v

lemma stampVariation_nonneg {m : ℕ} (H : StampedSubgraph G (Fin m)) :
    0 ≤ stampVariation H :=
  Finset.sum_nonneg fun v _ => vertexVariation_nonneg H v

lemma list_map_sum_eq_sum_fin {α : Type*} (L : List α) (g : α → ℝ) :
    (L.map g).sum = ∑ i : Fin L.length, g L[i.val] := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
      Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    rw [ih]

lemma sym2_card_toFinset_le {α : Type*} [DecidableEq α] (e : Sym2 α) :
    e.toFinset.card ≤ 2 := by
  induction e using Sym2.ind with
  | _ a b =>
    refine (Finset.card_le_card (t := ({a, b} : Finset α)) ?_).trans Finset.card_le_two
    intro x hx
    simp only [Sym2.mem_toFinset, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    exact hx

/-- Helper: given `f : α → ℝ` with values in `[0, 1]` on a finite set `S` of cardinality `q ≥ 1`,
there exists a median `a ∈ [0, 1]` such that `∑_{x ∈ S} |f x - a| ≤ ⌊q / 2⌋`. -/
lemma exists_median_abs_sum_le {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℝ)
    (hf0 : ∀ x ∈ S, 0 ≤ f x) (hf1 : ∀ x ∈ S, f x ≤ 1) :
    ∃ a ∈ Set.Icc (0 : ℝ) 1, ∑ x ∈ S, |f x - a| ≤ (S.card / 2 : ℕ) := by
  let le : α → α → Bool := fun x y => decide (f x ≤ f y)
  let L : List α := S.toList.mergeSort le
  have hperm : L.Perm S.toList := List.mergeSort_perm S.toList le
  have hLlen : L.length = S.card := by
    rw [hperm.length_eq, Finset.length_toList]
  have hLmem : ∀ x, x ∈ L ↔ x ∈ S := fun x => by
    rw [hperm.mem_iff, Finset.mem_toList]
  have hLsort : L.Pairwise (fun x y => le x y = true) :=
    List.pairwise_mergeSort (le := le)
      (fun a b c hab hbc => by
        simp only [le, decide_eq_true_eq] at hab hbc ⊢
        exact hab.trans hbc)
      (fun a b => by
        simp only [le, Bool.or_eq_true, decide_eq_true_eq]
        exact le_total (f a) (f b))
      S.toList
  by_cases h0 : S.card = 0
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [Finset.card_eq_zero.mp h0]
    simp
  · have hLpos : 0 < L.length := by omega
    have hmid_lt : L.length / 2 < L.length := Nat.div_lt_self hLpos (by norm_num)
    let a : ℝ := f L[L.length / 2]
    have ha_mem : L[L.length / 2] ∈ S := (hLmem _).mp (List.getElem_mem hmid_lt)
    refine ⟨a, ⟨hf0 _ ha_mem, hf1 _ ha_mem⟩, ?_⟩
    have hsum_fin : ∑ x ∈ S, |f x - a| = ∑ i : Fin L.length, |f L[i.val] - a| := by
      have h1 : ∑ x ∈ S, |f x - a| = (L.map (fun x => |f x - a|)).sum := by
        have hS : ∑ x ∈ S, |f x - a| = (S.toList.map (fun x => |f x - a|)).sum := by
          rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
          rfl
        rw [hS]
        exact (hperm.map _).sum_eq.symm
      rw [h1, list_map_sum_eq_sum_fin]
    have hmono : ∀ i j : Fin L.length, i.val ≤ j.val → f L[i.val] ≤ f L[j.val] := by
      intro i j hij
      rcases eq_or_lt_of_le hij with heq | hlt
      · simp [heq]
      · have h := List.pairwise_iff_getElem.mp hLsort i.val j.val i.isLt j.isLt hlt
        simpa [le] using h
    let m := L.length / 2
    have hmid_zero : |f L[m] - a| = 0 := by simp [a, m]
    let term : ℕ → ℝ := fun i => if h : i < L.length then |f L[i] - a| else 0
    have hsplit : ∑ i : Fin L.length, |f L[i.val] - a| =
        ∑ k ∈ Finset.range m, (term k + term (L.length - 1 - k)) := by
      have hterm : (∑ i : Fin L.length, |f L[i.val] - a|) = ∑ i : Fin L.length, term i.val :=
        Finset.sum_congr rfl fun i _ => by simp [term, i.isLt]
      rw [hterm, Fin.sum_univ_eq_sum_range term]
      have hlen_cases : L.length = m + m ∨ L.length = m + 1 + m := by omega
      rcases hlen_cases with heven | hodd
      · rw [heven, Finset.sum_range_add, Finset.sum_add_distrib]
        congr 1
        rw [← Finset.sum_range_reflect]
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        congr 1; omega
      · rw [hodd, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_one]
        have hmid_eq : term (m + 0) = 0 := by
          simp [term, hmid_zero]
        rw [hmid_eq, add_zero, Finset.sum_add_distrib]
        congr 1
        rw [← Finset.sum_range_reflect]
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        congr 1; omega
    rw [hsum_fin, hsplit, ← hLlen]
    calc
      ∑ k ∈ Finset.range m, (term k + term (L.length - 1 - k))
          ≤ ∑ _k ∈ Finset.range m, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [Finset.mem_range] at hk
        have hk1 : k < L.length := by omega
        have hk2 : L.length - 1 - k < L.length := by omega
        simp only [term, hk1, hk2, ↓reduceDIte]
        have hlo : f L[k] ≤ a := hmono ⟨k, hk1⟩ ⟨m, hmid_lt⟩ (by show k ≤ m; omega)
        have hhi : a ≤ f L[L.length - 1 - k] :=
          hmono ⟨m, hmid_lt⟩ ⟨L.length - 1 - k, hk2⟩ (by show m ≤ L.length - 1 - k; omega)
        have hlo0 : 0 ≤ f L[k] := hf0 _ ((hLmem _).mp (List.getElem_mem hk1))
        have hhi1 : f L[L.length - 1 - k] ≤ 1 := hf1 _ ((hLmem _).mp (List.getElem_mem hk2))
        rw [abs_of_nonpos (sub_nonpos.mpr hlo), abs_of_nonneg (sub_nonneg.mpr hhi)]
        linarith
      _ = (m : ℝ) := by simp

/-- Helper: given `init : α → ℝ` on `S` with `0 ≤ init x ≤ 1` and `∑ x ∈ S, init x ≤ T ≤ S.card`,
we can raise `init` to `mass : α → ℝ` with `init x ≤ mass x ≤ 1` and `∑ x ∈ S, mass x = T`. -/
lemma exists_raised_weights {α : Type*} [DecidableEq α] (S : Finset α) (init : α → ℝ) (T : ℝ)
    (_h0 : ∀ x ∈ S, 0 ≤ init x) (h1 : ∀ x ∈ S, init x ≤ 1)
    (hlo : ∑ x ∈ S, init x ≤ T) (hhi : T ≤ (S.card : ℝ)) :
    ∃ mass : α → ℝ,
      (∀ x ∈ S, init x ≤ mass x ∧ mass x ≤ 1) ∧
      (∀ x ∉ S, mass x = 0) ∧
      ∑ x ∈ S, mass x = T := by
  by_cases hcap : ∑ x ∈ S, (1 - init x) = 0
  · -- Then init x = 1 for all x ∈ S, so ∑ init = S.card = T
    have hsum1 : ∑ x ∈ S, init x = (S.card : ℝ) := by
      have : ∑ x ∈ S, (1 : ℝ) - ∑ x ∈ S, init x = 0 := by
        rw [← Finset.sum_sub_distrib]; exact hcap
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
      linarith
    have hT : T = ∑ x ∈ S, init x := le_antisymm (hhi.trans_eq hsum1.symm) hlo
    refine ⟨fun x => if x ∈ S then init x else 0, ?_, ?_, ?_⟩
    · intro x hx; simp [hx, h1 x hx]
    · intro x hx; simp [hx]
    · refine (Finset.sum_congr rfl fun x hx => by simp [hx]).trans hT.symm
  · have hcap_nonneg : 0 ≤ ∑ x ∈ S, (1 - init x) :=
      Finset.sum_nonneg fun x hx => sub_nonneg.mpr (h1 x hx)
    have hcap_pos : 0 < ∑ x ∈ S, (1 - init x) := lt_of_le_of_ne hcap_nonneg (Ne.symm hcap)
    have hcap_eq : ∑ x ∈ S, (1 - init x) = (S.card : ℝ) - ∑ x ∈ S, init x := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    let θ : ℝ := (T - ∑ x ∈ S, init x) / ∑ x ∈ S, (1 - init x)
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hlo) hcap_pos.le
    have hθ1 : θ ≤ 1 := by
      rw [div_le_one hcap_pos, hcap_eq]
      linarith
    refine ⟨fun x => if x ∈ S then init x + θ * (1 - init x) else 0, ?_, ?_, ?_⟩
    · intro x hx
      simp only [hx, ↓reduceIte]
      have h1x : 0 ≤ 1 - init x := sub_nonneg.mpr (h1 x hx)
      constructor
      · linarith [mul_nonneg hθ0 h1x]
      · nlinarith
    · intro x hx; simp [hx]
    · rw [Finset.sum_congr rfl (fun x hx => by simp [hx] : ∀ x ∈ S,
          (if x ∈ S then init x + θ * (1 - init x) else 0) = init x + θ * (1 - init x))]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      change ∑ x ∈ S, init x +
          (T - ∑ x ∈ S, init x) / (∑ x ∈ S, (1 - init x)) * ∑ x ∈ S, (1 - init x) = T
      rw [div_mul_cancel₀ _ hcap_pos.ne']
      ring

/-- Step 1 of Lemma `l:join`: local vertex-incidence allocation of `u(H)`.
At each vertex `v`, we obtain `incMass v w ∈ [0, 1]` supported on `w ∈ subNhd (doublePrune H.sub) v`
whose sum over `w` equals `vertexVariation H v`, and such that any subset `I` of neighbors of `v`
in `H^{(2)}` carries mass at least `(|I| - 2)_+` (if `|I| ≥ 3`) and at least `|s(v,w₁) - s(v,w₂)|`
(if `I = {w₁, w₂}`). -/
lemma exists_local_stamp_allocation {m : ℕ} (H : StampedSubgraph G (Fin m)) (v : V) :
    ∃ μ : V → ℝ,
      (∀ w, 0 ≤ μ w ∧ μ w ≤ 1) ∧
      (∀ w, w ∉ subNhd (doublePrune H.sub) v → μ w = 0) ∧
      (∑ w ∈ subNhd (doublePrune H.sub) v, μ w = vertexVariation H v) ∧
      (∀ I : Finset V, I ⊆ subNhd (doublePrune H.sub) v →
        (3 ≤ I.card → ((I.card : ℝ) - 2) ≤ ∑ w ∈ I, μ w) ∧
        (∀ w₁ w₂, w₁ ∈ I → w₂ ∈ I → w₁ ≠ w₂ →
          |normStamp H s(v, w₁) - normStamp H s(v, w₂)| ≤ ∑ w ∈ I, μ w)) := by
  set N := subNhd (doublePrune H.sub) v with hN_def
  by_cases h3 : 3 ≤ N.card
  · obtain ⟨a, ha, hmed⟩ := exists_median_abs_sum_le N (fun w => normStamp H s(v, w))
      (fun w _ => normStamp_nonneg H _) (fun w _ => normStamp_le_one H _)
    let init : V → ℝ := fun w => |normStamp H s(v, w) - a|
    have hinit0 : ∀ w ∈ N, 0 ≤ init w := fun w _ => abs_nonneg _
    have hinit1 : ∀ w ∈ N, init w ≤ 1 := by
      intro w _
      dsimp [init]
      have h0 := normStamp_nonneg H s(v, w)
      have h1 := normStamp_le_one H s(v, w)
      rw [abs_le]
      exact ⟨by linarith [ha.1, ha.2], by linarith [ha.1, ha.2]⟩
    have hhalf : ((N.card / 2 : ℕ) : ℝ) ≤ (N.card : ℝ) - 2 := by
      have hnat : N.card / 2 + 2 ≤ N.card := by omega
      have hcast : ((N.card / 2 + 2 : ℕ) : ℝ) ≤ (N.card : ℝ) := by exact_mod_cast hnat
      push_cast at hcast
      linarith
    have hlo : ∑ w ∈ N, init w ≤ (N.card : ℝ) - 2 := hmed.trans hhalf
    have hhi : (N.card : ℝ) - 2 ≤ (N.card : ℝ) := by linarith
    obtain ⟨μ, hμ_in, hμ_out, hμ_sum⟩ :=
      exists_raised_weights N init ((N.card : ℝ) - 2) hinit0 hinit1 hlo hhi
    refine ⟨μ, ?_, hμ_out, ?_, ?_⟩
    · intro w
      by_cases hw : w ∈ N
      · exact ⟨(hinit0 w hw).trans (hμ_in w hw).1, (hμ_in w hw).2⟩
      · rw [hμ_out w hw]; exact ⟨le_rfl, zero_le_one⟩
    · rw [hμ_sum]
      unfold vertexVariation
      rw [← hN_def]
      simp only [h3, ↓reduceIte]
    · intro I hIN
      constructor
      · intro _
        -- Deficit of I from |I| is at most deficit of N from |N|, which is 2
        have hdef_le : ∑ w ∈ I, (1 - μ w) ≤ ∑ w ∈ N, (1 - μ w) :=
          Finset.sum_le_sum_of_subset_of_nonneg hIN (fun w hw _ => sub_nonneg.mpr (hμ_in w hw).2)
        have hdefN : ∑ w ∈ N, (1 - μ w) = 2 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hμ_sum]
          ring
        have hdefI : ∑ w ∈ I, (1 - μ w) = (I.card : ℝ) - ∑ w ∈ I, μ w := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        linarith
      · intro w₁ w₂ hw₁ hw₂ hne
        have hpair : ({w₁, w₂} : Finset V) ⊆ I := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> assumption
        have hsum_ge : μ w₁ + μ w₂ ≤ ∑ w ∈ I, μ w := by
          calc
            μ w₁ + μ w₂ = ∑ w ∈ ({w₁, w₂} : Finset V), μ w := (Finset.sum_pair hne).symm
            _ ≤ ∑ w ∈ I, μ w :=
              Finset.sum_le_sum_of_subset_of_nonneg hpair
                (fun w hw _ => (hinit0 w (hIN hw)).trans (hμ_in w (hIN hw)).1)
        have htri : |normStamp H s(v, w₁) - normStamp H s(v, w₂)| ≤ init w₁ + init w₂ := by
          dsimp [init]
          calc
            |normStamp H s(v, w₁) - normStamp H s(v, w₂)|
                = |(normStamp H s(v, w₁) - a) + (a - normStamp H s(v, w₂))| := by ring_nf
            _ ≤ |normStamp H s(v, w₁) - a| + |a - normStamp H s(v, w₂)| := abs_add_le _ _
            _ = |normStamp H s(v, w₁) - a| + |normStamp H s(v, w₂) - a| := by rw [abs_sub_comm a]
        linarith [(hμ_in w₁ (hIN hw₁)).1, (hμ_in w₂ (hIN hw₂)).1]
  · by_cases h2 : N.card = 2
    · obtain ⟨w₁, w₂, hne, hNpair⟩ := Finset.card_eq_two.mp h2
      let a : ℝ := (normStamp H s(v, w₁) + normStamp H s(v, w₂)) / 2
      let μ : V → ℝ := fun w => if w ∈ N then |normStamp H s(v, w) - a| else 0
      have hμ_val : ∀ w ∈ N, μ w = |normStamp H s(v, w₁) - normStamp H s(v, w₂)| / 2 := by
        intro w hw
        dsimp [μ, a]
        simp only [hw, ↓reduceIte]
        rw [hNpair, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with hw1 | hw2
        · rw [hw1, show normStamp H s(v, w₁) - (normStamp H s(v, w₁) + normStamp H s(v, w₂)) / 2 =
              (normStamp H s(v, w₁) - normStamp H s(v, w₂)) / 2 by ring, abs_div,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        · rw [hw2, show normStamp H s(v, w₂) - (normStamp H s(v, w₁) + normStamp H s(v, w₂)) / 2 =
              -(normStamp H s(v, w₁) - normStamp H s(v, w₂)) / 2 by ring,
            neg_div, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine ⟨μ, ?_, ?_, ?_, ?_⟩
      · intro w
        by_cases hw : w ∈ N
        · rw [hμ_val w hw]
          have h01 := normStamp_nonneg H s(v, w₁)
          have h11 := normStamp_le_one H s(v, w₁)
          have h02 := normStamp_nonneg H s(v, w₂)
          have h12 := normStamp_le_one H s(v, w₂)
          have habs : |normStamp H s(v, w₁) - normStamp H s(v, w₂)| ≤ 1 := by
            rw [abs_le]; exact ⟨by linarith, by linarith⟩
          exact ⟨by positivity, by linarith⟩
        · simp [μ, hw]
      · intro w hw; simp [μ, hw]
      · rw [vertexVariation_eq_pair H hne hNpair]
        rw [hNpair, Finset.sum_pair hne]
        rw [hμ_val w₁ (by rw [hNpair]; simp), hμ_val w₂ (by rw [hNpair]; simp)]
        ring
      · intro I hIN
        constructor
        · intro hI3
          have := Finset.card_le_card hIN
          omega
        · intro u₁ u₂ hu₁ hu₂ hune
          have hIeq : I = N := by
            apply Finset.eq_of_subset_of_card_le hIN
            have h2I : 2 ≤ I.card := by
              calc
                2 = ({u₁, u₂} : Finset V).card := (Finset.card_pair hune).symm
                _ ≤ I.card := Finset.card_le_card (by
                  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl <;> assumption)
            omega
          rw [hIeq, hNpair, Finset.sum_pair hne,
            hμ_val w₁ (by rw [hNpair]; simp), hμ_val w₂ (by rw [hNpair]; simp)]
          have hu1' : u₁ = w₁ ∨ u₁ = w₂ := by
            have := hIN hu₁; rw [hNpair, Finset.mem_insert, Finset.mem_singleton] at this; exact this
          have hu2' : u₂ = w₁ ∨ u₂ = w₂ := by
            have := hIN hu₂; rw [hNpair, Finset.mem_insert, Finset.mem_singleton] at this; exact this
          rcases hu1' with rfl | rfl <;> rcases hu2' with rfl | rfl
          · exact absurd rfl hune
          · linarith
          · rw [abs_sub_comm]; linarith
          · exact absurd rfl hune
    · refine ⟨fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, fun _ _ => rfl, ?_, ?_⟩
      · unfold vertexVariation
        rw [← hN_def]
        simp only [h3, h2, ↓reduceIte, Finset.sum_const_zero]
      · intro I hIN
        have hIcard : I.card ≤ 1 := by
          have := Finset.card_le_card hIN
          omega
        constructor
        · intro hI3; omega
        · intro u₁ u₂ hu₁ hu₂ hune
          have h2I : 2 ≤ I.card := by
            calc
              2 = ({u₁, u₂} : Finset V).card := (Finset.card_pair hune).symm
              _ ≤ I.card := Finset.card_le_card (by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption)
          omega

/-- Helper: summing a symmetric vertex-neighbor function over `v ∈ V, w ∈ subNhd K v` equals
summing over edges `e = s(u, v) ∈ K.edgeSet` of `g u v + g v u`. -/
lemma sum_subNhd_eq_sum_edgeFinset (K : G.Subgraph) (g : V → V → ℝ) :
    (∑ v : V, ∑ w ∈ subNhd K v, g v w) =
      ∑ e ∈ (Set.toFinite K.edgeSet).toFinset,
        (Sym2.lift ⟨fun u w => g u w + g w u, fun _ _ => add_comm _ _⟩ e) := by
  -- Both sides equal `∑ e ∈ K.edgeFinset, ...`; prove by summing over ordered pairs `(v, w)` with `K.Adj v w`
  -- and grouping by `s(v, w)`.
  let E : Finset (Sym2 V) := (Set.toFinite K.edgeSet).toFinset
  let P : Finset (V × V) := Finset.univ.filter fun p => K.Adj p.1 p.2
  have hL : (∑ v : V, ∑ w ∈ subNhd K v, g v w) = ∑ p ∈ P, g p.1 p.2 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [subNhd, Finset.sum_filter]
  rw [hL]
  -- Partition `P` by the map `p ↦ s(p.1, p.2)` onto `E`
  have hmaps : ∀ p ∈ P, s(p.1, p.2) ∈ E := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [E, Set.Finite.mem_toFinset]
    exact hp
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro e he
  simp only [E, Set.Finite.mem_toFinset] at he
  induction e using Sym2.ind with
  | _ u w =>
    have huv : K.Adj u w := he
    have hne : u ≠ w := G.ne_of_adj (K.adj_sub huv)
    have hfib : P.filter (fun p => s(p.1, p.2) = s(u, w)) = {(u, w), (w, u)} := by
      ext ⟨a, b⟩
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk]
      constructor
      · rintro ⟨_, h | h⟩
        · exact Or.inl h
        · exact Or.inr h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨huv, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨huv.symm, Or.inr ⟨rfl, rfl⟩⟩
    rw [hfib, Finset.sum_pair (by intro h; exact hne (Prod.mk.inj h).1)]
    rfl

/-- Step 1 of Lemma `l:join`: edge allocation for `stampVariation` and monotonicity under
stamped subgraph inclusion. -/
theorem stampVariation_edge_allocation {m : ℕ} (H : StampedSubgraph G (Fin m)) :
    ∃ a : Sym2 V → ℝ,
      (∀ e, 0 ≤ a e ∧ a e ≤ 2) ∧
      (∀ e, e ∉ (doublePrune H.sub).edgeSet → a e = 0) ∧
      (∑ e ∈ edgeFinset H, a e = stampVariation H) ∧
      (∀ J : StampedSubgraph G (Fin m), J ≤ H →
        stampVariation J ≤ ∑ e ∈ edgeFinset J, a e) := by
  -- Choose local vertex-incidence allocations `μ v` for every vertex `v`
  choose μ hμ_bd hμ_out hμ_sum hμ_sub using exists_local_stamp_allocation H
  let a : Sym2 V → ℝ := fun e =>
    if e ∈ (doublePrune H.sub).edgeSet then
      Sym2.lift ⟨fun u w => μ u w + μ w u, fun _ _ => add_comm _ _⟩ e
    else 0
  have ha_bd : ∀ e, 0 ≤ a e ∧ a e ≤ 2 := by
    intro e
    dsimp [a]
    split_ifs
    · induction e using Sym2.ind with
      | _ u w =>
        simp only [Sym2.lift_mk]
        exact ⟨add_nonneg (hμ_bd u w).1 (hμ_bd w u).1,
          by linarith [(hμ_bd u w).2, (hμ_bd w u).2]⟩
    · exact ⟨le_rfl, by norm_num⟩
  have ha_out : ∀ e, e ∉ (doublePrune H.sub).edgeSet → a e = 0 := by
    intro e he; simp [a, he]
  -- Sum of `a` over `E(H)` equals `u(H)`
  have hsum_core : ∑ e ∈ (Set.toFinite (doublePrune H.sub).edgeSet).toFinset, a e =
      stampVariation H := by
    have hcongr : ∑ e ∈ (Set.toFinite (doublePrune H.sub).edgeSet).toFinset, a e =
        ∑ e ∈ (Set.toFinite (doublePrune H.sub).edgeSet).toFinset,
          Sym2.lift ⟨fun u w => μ u w + μ w u, fun _ _ => add_comm _ _⟩ e := by
      apply Finset.sum_congr rfl
      intro e he
      rw [Set.Finite.mem_toFinset] at he
      simp [a, he]
    rw [hcongr, ← sum_subNhd_eq_sum_edgeFinset (doublePrune H.sub) μ]
    unfold stampVariation
    exact Finset.sum_congr rfl fun v _ => hμ_sum v
  have hsum_H : ∑ e ∈ edgeFinset H, a e = stampVariation H := by
    rw [← hsum_core]
    symm
    apply Finset.sum_subset
    · intro e he
      rw [Set.Finite.mem_toFinset] at he
      rw [mem_edgeFinset]
      exact SimpleGraph.Subgraph.edgeSet_mono (doublePrune_le H.sub) he
    · intro e _ he
      rw [Set.Finite.mem_toFinset] at he
      exact ha_out e he
  refine ⟨a, ha_bd, ha_out, hsum_H, ?_⟩
  -- For any `J ≤ H`, `u(J) ≤ ∑_{e ∈ E(J)} a e`
  intro J hJH
  have hdp : doublePrune J.sub ≤ doublePrune H.sub := doublePrune_mono hJH.1
  have hsumJ_ge : ∑ e ∈ (Set.toFinite (doublePrune J.sub).edgeSet).toFinset, a e ≤
      ∑ e ∈ edgeFinset J, a e := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro e he
      rw [Set.Finite.mem_toFinset] at he
      rw [mem_edgeFinset]
      exact SimpleGraph.Subgraph.edgeSet_mono (doublePrune_le J.sub) he
    · intro e _ _; exact (ha_bd e).1
  have hsumJ_eq : ∑ e ∈ (Set.toFinite (doublePrune J.sub).edgeSet).toFinset, a e =
      ∑ v : V, ∑ w ∈ subNhd (doublePrune J.sub) v, μ v w := by
    rw [sum_subNhd_eq_sum_edgeFinset (doublePrune J.sub) μ]
    apply Finset.sum_congr rfl
    intro e he
    rw [Set.Finite.mem_toFinset] at he
    have heH : e ∈ (doublePrune H.sub).edgeSet := SimpleGraph.Subgraph.edgeSet_mono hdp he
    simp [a, heH]
  refine le_trans ?_ hsumJ_ge
  rw [hsumJ_eq]
  unfold stampVariation
  apply Finset.sum_le_sum
  intro v _
  have hsubN : subNhd (doublePrune J.sub) v ⊆ subNhd (doublePrune H.sub) v :=
    subNhd_subset_of_le hdp v
  obtain ⟨hge3, hge2⟩ := hμ_sub v (subNhd (doublePrune J.sub) v) hsubN
  unfold vertexVariation
  split_ifs with h3 h2
  · exact hge3 h3
  · obtain ⟨w₁, w₂, hne, hpair⟩ := Finset.card_eq_two.mp h2
    have hvw₁ : s(v, w₁) ∈ J.sub.edgeSet := by
      have hw₁ : w₁ ∈ subNhd (doublePrune J.sub) v := by rw [hpair]; simp
      simp only [subNhd, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁
      exact SimpleGraph.Subgraph.edgeSet_mono (doublePrune_le J.sub) hw₁
    have hvw₂ : s(v, w₂) ∈ J.sub.edgeSet := by
      have hw₂ : w₂ ∈ subNhd (doublePrune J.sub) v := by rw [hpair]; simp
      simp only [subNhd, Finset.mem_filter, Finset.mem_univ, true_and] at hw₂
      exact SimpleGraph.Subgraph.edgeSet_mono (doublePrune_le J.sub) hw₂
    have hpair_eq : (1 / 2 : ℝ) * ∑ u₁ ∈ subNhd (doublePrune J.sub) v,
        ∑ u₂ ∈ subNhd (doublePrune J.sub) v,
          |normStamp J s(v, u₁) - normStamp J s(v, u₂)| =
        |normStamp H s(v, w₁) - normStamp H s(v, w₂)| := by
      rw [hpair, Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne]
      simp only [sub_self, abs_zero, zero_add, add_zero, abs_sub_comm (normStamp J s(v, w₂))]
      rw [normStamp_eq_of_le hJH hvw₁, normStamp_eq_of_le hJH hvw₂]
      ring
    rw [hpair_eq]
    exact hge2 w₁ w₂ (by rw [hpair]; simp) (by rw [hpair]; simp) hne
  · exact Finset.sum_nonneg fun w _ => (hμ_bd v w).1

/-- Monotonicity of `u(H)` under stamped subgraph inclusion (part of Lemma `l:join`). -/
theorem stampVariation_mono {m : ℕ} {J H : StampedSubgraph G (Fin m)} (hJH : J ≤ H) :
    stampVariation J ≤ stampVariation H := by
  obtain ⟨a, ha_bd, _, hsumH, hsub⟩ := stampVariation_edge_allocation H
  calc
    stampVariation J ≤ ∑ e ∈ edgeFinset J, a e := hsub J hJH
    _ ≤ ∑ e ∈ edgeFinset H, a e :=
      Finset.sum_le_sum_of_subset_of_nonneg (edgeFinset_subset_of_le hJH) (fun e _ _ => (ha_bd e).1)
    _ = stampVariation H := hsumH

/-- Step 2 of Lemma `l:join`: discrepancy under edge-disjoint union.
If `H` is the edge-disjoint union of `H₁` and `H₂` sharing at most `d` vertices, then the edge
allocation `a` of `u(H)` satisfies `|∑_{e ∈ H_i} a_e - u(H_i)| ≤ 34 * d` for `i = 1, 2`,
and consequently `|u(H) - u(H₁) - u(H₂)| ≤ 68 * d`. -/
theorem lemma_2_8_join {m : ℕ} (H H₁ H₂ : StampedSubgraph G (Fin m)) (d : ℕ)
    (h₁ : H₁ ≤ H) (h₂ : H₂ ≤ H)
    (hdisj : Disjoint (edgeFinset H₁) (edgeFinset H₂))
    (hunion : edgeFinset H = edgeFinset H₁ ∪ edgeFinset H₂)
    (hshared : (Set.toFinite (H₁.sub.verts ∩ H₂.sub.verts)).toFinset.card ≤ d) :
    ∃ a : Sym2 V → ℝ,
      (∀ e, 0 ≤ a e ∧ a e ≤ 2) ∧
      (∑ e ∈ edgeFinset H, a e = stampVariation H) ∧
      (∀ J : StampedSubgraph G (Fin m), J ≤ H →
        stampVariation J ≤ ∑ e ∈ edgeFinset J, a e) ∧
      |∑ e ∈ edgeFinset H₁, a e - stampVariation H₁| ≤ 34 * (d : ℝ) ∧
      |∑ e ∈ edgeFinset H₂, a e - stampVariation H₂| ≤ 34 * (d : ℝ) ∧
      |stampVariation H - stampVariation H₁ - stampVariation H₂| ≤ 68 * (d : ℝ) := by
  -- Use the local allocation `μ` from `exists_local_stamp_allocation H`
  choose μ hμ_bd hμ_out hμ_sum hμ_sub using exists_local_stamp_allocation H
  let a : Sym2 V → ℝ := fun e =>
    if e ∈ (doublePrune H.sub).edgeSet then
      Sym2.lift ⟨fun u w => μ u w + μ w u, fun _ _ => add_comm _ _⟩ e
    else 0
  have ha_bd : ∀ e, 0 ≤ a e ∧ a e ≤ 2 := by
    intro e; dsimp [a]; split_ifs
    · induction e using Sym2.ind with
      | _ u w =>
        simp only [Sym2.lift_mk]
        exact ⟨add_nonneg (hμ_bd u w).1 (hμ_bd w u).1,
          by linarith [(hμ_bd u w).2, (hμ_bd w u).2]⟩
    · exact ⟨le_rfl, by norm_num⟩
  have ha_out : ∀ e, e ∉ (doublePrune H.sub).edgeSet → a e = 0 := fun e he => by simp [a, he]
  have hsumH : ∑ e ∈ edgeFinset H, a e = stampVariation H := by
    have hcore : ∑ e ∈ (Set.toFinite (doublePrune H.sub).edgeSet).toFinset, a e =
        stampVariation H := by
      have hcongr : ∑ e ∈ (Set.toFinite (doublePrune H.sub).edgeSet).toFinset, a e =
          ∑ e ∈ (Set.toFinite (doublePrune H.sub).edgeSet).toFinset,
            Sym2.lift ⟨fun u w => μ u w + μ w u, fun _ _ => add_comm _ _⟩ e := by
        apply Finset.sum_congr rfl
        intro e he; rw [Set.Finite.mem_toFinset] at he; simp [a, he]
      rw [hcongr, ← sum_subNhd_eq_sum_edgeFinset (doublePrune H.sub) μ]
      exact Finset.sum_congr rfl fun v _ => hμ_sum v
    rw [← hcore]
    symm
    apply Finset.sum_subset
    · intro e he; rw [Set.Finite.mem_toFinset] at he; rw [mem_edgeFinset]
      exact SimpleGraph.Subgraph.edgeSet_mono (doublePrune_le H.sub) he
    · intro e _ he; rw [Set.Finite.mem_toFinset] at he; exact ha_out e he
  have hmono_alloc : ∀ J : StampedSubgraph G (Fin m), J ≤ H →
      stampVariation J ≤ ∑ e ∈ edgeFinset J, a e := by
    intro J hJH
    have hdp : doublePrune J.sub ≤ doublePrune H.sub := doublePrune_mono hJH.1
    have hsumJ_ge : ∑ e ∈ (Set.toFinite (doublePrune J.sub).edgeSet).toFinset, a e ≤
        ∑ e ∈ edgeFinset J, a e := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro e he; rw [Set.Finite.mem_toFinset] at he; rw [mem_edgeFinset]
        exact SimpleGraph.Subgraph.edgeSet_mono (doublePrune_le J.sub) he
      · intro e _ _; exact (ha_bd e).1
    have hsumJ_eq : ∑ e ∈ (Set.toFinite (doublePrune J.sub).edgeSet).toFinset, a e =
        ∑ v : V, ∑ w ∈ subNhd (doublePrune J.sub) v, μ v w := by
      rw [sum_subNhd_eq_sum_edgeFinset (doublePrune J.sub) μ]
      apply Finset.sum_congr rfl
      intro e he; rw [Set.Finite.mem_toFinset] at he
      simp [a, SimpleGraph.Subgraph.edgeSet_mono hdp he]
    refine le_trans ?_ hsumJ_ge
    rw [hsumJ_eq]
    apply Finset.sum_le_sum
    intro v _
    have hsubN := subNhd_subset_of_le hdp v
    obtain ⟨hge3, hge2⟩ := hμ_sub v (subNhd (doublePrune J.sub) v) hsubN
    unfold vertexVariation
    split_ifs with h3 h2
    · exact hge3 h3
    · obtain ⟨w₁, w₂, hne, hpair⟩ := Finset.card_eq_two.mp h2
      have hvw₁ : s(v, w₁) ∈ J.sub.edgeSet := by
        have hw₁ : w₁ ∈ subNhd (doublePrune J.sub) v := by rw [hpair]; simp
        simp only [subNhd, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁
        exact SimpleGraph.Subgraph.edgeSet_mono (doublePrune_le J.sub) hw₁
      have hvw₂ : s(v, w₂) ∈ J.sub.edgeSet := by
        have hw₂ : w₂ ∈ subNhd (doublePrune J.sub) v := by rw [hpair]; simp
        simp only [subNhd, Finset.mem_filter, Finset.mem_univ, true_and] at hw₂
        exact SimpleGraph.Subgraph.edgeSet_mono (doublePrune_le J.sub) hw₂
      have hpair_eq : (1 / 2 : ℝ) * ∑ u₁ ∈ subNhd (doublePrune J.sub) v,
          ∑ u₂ ∈ subNhd (doublePrune J.sub) v,
            |normStamp J s(v, u₁) - normStamp J s(v, u₂)| =
          |normStamp H s(v, w₁) - normStamp H s(v, w₂)| := by
        rw [hpair, Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne]
        simp only [sub_self, abs_zero, zero_add, add_zero, abs_sub_comm (normStamp J s(v, w₂))]
        rw [normStamp_eq_of_le hJH hvw₁, normStamp_eq_of_le hJH hvw₂]
        ring
      rw [hpair_eq]
      exact hge2 w₁ w₂ (by rw [hpair]; simp) (by rw [hpair]; simp) hne
    · exact Finset.sum_nonneg fun w _ => (hμ_bd v w).1
  -- Discrepancy helper for either part `(P, Q)` of the edge-disjoint decomposition
  have hpart : ∀ (P Q : StampedSubgraph G (Fin m)),
      P ≤ H → Q ≤ H →
      Disjoint (edgeFinset P) (edgeFinset Q) →
      edgeFinset H = edgeFinset P ∪ edgeFinset Q →
      (Set.toFinite (P.sub.verts ∩ Q.sub.verts)).toFinset.card ≤ d →
      |∑ e ∈ edgeFinset P, a e - stampVariation P| ≤ 34 * (d : ℝ) := by
    intro P Q hPH hQH hPQ_disj hPQ_union hPQ_shared
    let S : Finset V := (Set.toFinite (P.sub.verts ∩ Q.sub.verts)).toFinset
    -- Bound extra surviving edges of `P` in `doublePrune H` after 2 rounds: ≤ 4 * |S| ≤ 4 * d
    have h_sub_aux : ∀ (K₁ K : G.Subgraph), K₁ ≤ K → K ≤ H.sub →
        ∀ e ∈ (Set.toFinite (K.edgeSet \ K₁.edgeSet)).toFinset,
          e ∉ edgeFinset P → ∀ v ∈ e, v ∈ S ∨ v ∉ P.sub.verts := by
      intro K₁ K _ hKH e he heP v hv
      rw [Set.Finite.mem_toFinset] at he
      have heH : e ∈ edgeFinset H := mem_edgeFinset.mpr (SimpleGraph.Subgraph.edgeSet_mono hKH he.1)
      rw [hPQ_union, Finset.mem_union] at heH
      have heQ : e ∈ Q.sub.edgeSet := mem_edgeFinset.mp (heH.resolve_left heP)
      have hvQ : v ∈ Q.sub.verts := by
        obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hv
        rw [hw] at heQ
        exact Q.sub.edge_vert heQ
      by_cases hvP : v ∈ P.sub.verts
      · exact Or.inl ((Set.Finite.mem_toFinset _).mpr ⟨hvP, hvQ⟩)
      · exact Or.inr hvP
    -- Direct 2-round bound on extra surviving edges of `P`:
    have hstep : ∀ (K₁ K : G.Subgraph), K₁ ≤ K → K ≤ H.sub → K₁ ≤ P.sub →
        ((Set.toFinite (((pruneOnce K).edgeSet ∩ (edgeFinset P : Set (Sym2 V))) \
          (pruneOnce K₁).edgeSet)).toFinset).card ≤
          3 * ((Set.toFinite ((K.edgeSet ∩ (edgeFinset P : Set (Sym2 V))) \ K₁.edgeSet)).toFinset).card +
            S.card := by
      intro K₁ K hKK hKH hK1P
      let A_old := (Set.toFinite ((K.edgeSet ∩ (edgeFinset P : Set (Sym2 V))) \ K₁.edgeSet)).toFinset
      let A_new := (Set.toFinite (((pruneOnce K).edgeSet ∩ (edgeFinset P : Set (Sym2 V))) \
        (pruneOnce K₁).edgeSet)).toFinset
      let saved := A_new \ A_old
      have hsplit : A_new.card ≤ A_old.card + saved.card := by
        have hsub' : A_new ⊆ A_old ∪ saved := by
          intro e he
          by_cases h : e ∈ A_old
          · exact Finset.mem_union_left _ h
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨he, h⟩)
        exact (Finset.card_le_card hsub').trans (Finset.card_union_le _ _)
      let endpoints : Finset V := A_old.biUnion (fun e => e.toFinset)
      have hend_card : endpoints.card ≤ 2 * A_old.card := by
        calc
          endpoints.card ≤ ∑ e ∈ A_old, e.toFinset.card := Finset.card_biUnion_le
          _ ≤ ∑ _e ∈ A_old, 2 := Finset.sum_le_sum fun e _ => sym2_card_toFinset_le e
          _ = 2 * A_old.card := by simp [mul_comm]
      let B : Finset V := S ∪ endpoints
      have hB_card : B.card ≤ S.card + 2 * A_old.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left hend_card _)
      have hsaved_witness : ∀ e ∈ saved, ∃ v ∈ B, v ∈ e ∧ subDeg K₁ v = 1 ∧ e ∈ K₁.edgeSet := by
        intro e he
        rw [Finset.mem_sdiff] at he
        have he_new := (Set.Finite.mem_toFinset _).mp he.1
        have heK : e ∈ K.edgeSet := SimpleGraph.Subgraph.edgeSet_mono (pruneOnce_le K) he_new.1.1
        have heP : e ∈ (edgeFinset P : Set (Sym2 V)) := he_new.1.2
        have heK1 : e ∈ K₁.edgeSet := by
          by_contra hnot
          exact he.2 ((Set.Finite.mem_toFinset _).mpr ⟨⟨heK, heP⟩, hnot⟩)
        induction e using Sym2.ind with
        | _ u w =>
          have huw : K₁.Adj u w := heK1
          have hdeg_pos_u : 1 ≤ subDeg K₁ u := Finset.card_pos.mpr ⟨w, by simp [huw]⟩
          have hdeg_pos_w : 1 ≤ subDeg K₁ w := Finset.card_pos.mpr ⟨u, by simp [huw.symm]⟩
          have hnot_both : ¬(2 ≤ subDeg K₁ u ∧ 2 ≤ subDeg K₁ w) := by
            intro ⟨hu2, hw2⟩
            exact he_new.2 ⟨⟨K₁.edge_vert huw, hu2⟩, ⟨K₁.edge_vert huw.symm, hw2⟩, huw⟩
          have hprK : (pruneOnce K).Adj u w := he_new.1.1
          have hmemB : ∀ v, v ∈ P.sub.verts → subDeg K₁ v = 1 → 2 ≤ subDeg K v → v ∈ B := by
            intro v hvP hv1 hv2
            have hex : ∃ z, K.Adj v z ∧ ¬ K₁.Adj v z := by
              by_contra hall
              push Not at hall
              have hsubN : subNhd K v ⊆ subNhd K₁ v := by
                intro z hz
                simp only [subNhd, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
                exact hall z hz
              have hcard := Finset.card_le_card hsubN
              rw [card_subNhd, card_subNhd] at hcard
              omega
            obtain ⟨z, hKz, hK1z⟩ := hex
            by_cases hPz : s(v, z) ∈ edgeFinset P
            · apply Finset.mem_union_right
              rw [Finset.mem_biUnion]
              refine ⟨s(v, z), ?_, by simp⟩
              rw [Set.Finite.mem_toFinset]
              exact ⟨⟨hKz, hPz⟩, hK1z⟩
            · have hez : s(v, z) ∈ (Set.toFinite (K.edgeSet \ K₁.edgeSet)).toFinset := by
                rw [Set.Finite.mem_toFinset]; exact ⟨hKz, hK1z⟩
              rcases h_sub_aux K₁ K hKK hKH s(v, z) hez hPz v (by simp) with hvS | hvnP
              · exact Finset.mem_union_left _ hvS
              · exact absurd hvP hvnP
          have huP : u ∈ P.sub.verts := hK1P.1 (K₁.edge_vert huw)
          have hwP : w ∈ P.sub.verts := hK1P.1 (K₁.edge_vert huw.symm)
          by_cases hu2 : 2 ≤ subDeg K₁ u
          · have hw1 : subDeg K₁ w = 1 := by omega
            exact ⟨w, hmemB w hwP hw1 hprK.2.1.2, by simp, hw1, heK1⟩
          · have hu1 : subDeg K₁ u = 1 := by omega
            exact ⟨u, hmemB u huP hu1 hprK.1.2, by simp, hu1, heK1⟩
      have hsaved_le : saved.card ≤ B.card := by
        by_cases hne : saved.Nonempty
        · obtain ⟨e0, he0⟩ := hne
          let v0 := (hsaved_witness e0 he0).choose
          let f : Sym2 V → V := fun e =>
            if h : e ∈ saved then (hsaved_witness e h).choose else v0
          refine Finset.card_le_card_of_injOn f ?_ ?_
          · intro e he
            have he' : e ∈ saved := he
            show f e ∈ B
            simp only [f, he', ↓reduceDIte]
            exact (hsaved_witness e he').choose_spec.1
          · intro e₁ he₁ e₂ he₂ heq
            have he₁' : e₁ ∈ saved := he₁
            have he₂' : e₂ ∈ saved := he₂
            simp only [f, he₁', he₂', ↓reduceDIte] at heq
            have hv1 := (hsaved_witness e₁ he₁').choose_spec
            have hv2 := (hsaved_witness e₂ he₂').choose_spec
            set v := (hsaved_witness e₁ he₁').choose
            rw [← heq] at hv2
            obtain ⟨w₁, hw₁⟩ := Sym2.mem_iff_exists.mp hv1.2.1
            obtain ⟨w₂, hw₂⟩ := Sym2.mem_iff_exists.mp hv2.2.1
            have hadj1 : K₁.Adj v w₁ := by have := hv1.2.2.2; rw [hw₁] at this; exact this
            have hadj2 : K₁.Adj v w₂ := by have := hv2.2.2.2; rw [hw₂] at this; exact this
            obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hv1.2.2.1
            have h1 : w₁ ∈ ({w} : Finset V) := by
              rw [← hw]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj1⟩
            have h2 : w₂ ∈ ({w} : Finset V) := by
              rw [← hw]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj2⟩
            simp only [Finset.mem_singleton] at h1 h2
            rw [hw₁, hw₂, h1.trans h2.symm]
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
      change A_new.card ≤ 3 * A_old.card + S.card
      omega
    -- Round 0: 0 extra edges
    have hround0 : ((Set.toFinite ((H.sub.edgeSet ∩ (edgeFinset P : Set (Sym2 V))) \
        P.sub.edgeSet)).toFinset).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      rw [Set.Finite.mem_toFinset] at he
      exact he.2 (mem_edgeFinset.mp he.1.2)
    have hround1 := hstep P.sub H.sub hPH.1 le_rfl le_rfl
    rw [hround0] at hround1
    have hround2 := hstep (pruneOnce P.sub) (pruneOnce H.sub)
      (pruneOnce_mono hPH.1) (pruneOnce_le H.sub) (pruneOnce_le P.sub)
    let E_extra : Finset (Sym2 V) :=
      (Set.toFinite (((doublePrune H.sub).edgeSet ∩ (edgeFinset P : Set (Sym2 V))) \
        (doublePrune P.sub).edgeSet)).toFinset
    have hS_card : S.card ≤ d := hPQ_shared
    have hE_extra_card : E_extra.card ≤ 4 * d := by
      have hr2 : E_extra.card ≤ 3 * ((Set.toFinite (((pruneOnce H.sub).edgeSet ∩
          (edgeFinset P : Set (Sym2 V))) \ (pruneOnce P.sub).edgeSet)).toFinset).card + S.card :=
        hround2
      omega
    -- Now compare `∑_{e ∈ E(P)} a e` and `u(P)`!
    -- Since `u(P) ≤ ∑_{e ∈ E(P)} a e` (by `hmono_alloc`), we only need the upper bound:
    -- `∑_{e ∈ E(P)} a e - u(P) ≤ 34 * d`.
    have hlo_P : stampVariation P ≤ ∑ e ∈ edgeFinset P, a e := hmono_alloc P hPH
    -- Write `∑_{e ∈ E(P)} a e = ∑_{e ∈ E(H^(2)) ∩ E(P)} a e`
    have hsumP_core : ∑ e ∈ edgeFinset P, a e =
        ∑ e ∈ (Set.toFinite ((doublePrune H.sub).edgeSet ∩ (edgeFinset P : Set (Sym2 V)))).toFinset,
          a e := by
      symm
      apply Finset.sum_subset
      · intro e he; rw [Set.Finite.mem_toFinset] at he; exact he.2
      · intro e heP hnot
        rw [Set.Finite.mem_toFinset] at hnot
        exact ha_out e (fun h => hnot ⟨h, heP⟩)
    -- Split `E(H^(2)) ∩ E(P)` into `E(P^(2))` and `E_extra`
    let E_P2 : Finset (Sym2 V) := (Set.toFinite (doublePrune P.sub).edgeSet).toFinset
    have hsplit_E : (Set.toFinite ((doublePrune H.sub).edgeSet ∩
        (edgeFinset P : Set (Sym2 V)))).toFinset = E_P2 ∪ E_extra := by
      ext e
      simp only [E_P2, E_extra, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_inter_iff,
        Set.mem_sdiff, Finset.mem_coe]
      constructor
      · intro ⟨hH2, hP⟩
        by_cases hP2 : e ∈ (doublePrune P.sub).edgeSet
        · exact Or.inl hP2
        · exact Or.inr ⟨⟨hH2, hP⟩, hP2⟩
      · rintro (hP2 | ⟨⟨hH2, hP⟩, _⟩)
        · exact ⟨SimpleGraph.Subgraph.edgeSet_mono (doublePrune_mono hPH.1) hP2,
            mem_edgeFinset.mpr (SimpleGraph.Subgraph.edgeSet_mono (doublePrune_le P.sub) hP2)⟩
        · exact ⟨hH2, hP⟩
    have hdisj_E : Disjoint E_P2 E_extra := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      rw [Set.Finite.mem_toFinset] at h1 h2
      exact h2.2 h1
    rw [hsumP_core, hsplit_E, Finset.sum_union hdisj_E]
    -- Bound `∑_{e ∈ E_extra} a e ≤ 2 * |E_extra| ≤ 8 * d`
    have hExtra_bound : ∑ e ∈ E_extra, a e ≤ 8 * (d : ℝ) := by
      calc
        ∑ e ∈ E_extra, a e ≤ ∑ _e ∈ E_extra, (2 : ℝ) :=
          Finset.sum_le_sum fun e _ => (ha_bd e).2
        _ = 2 * (E_extra.card : ℝ) := by simp [mul_comm]
        _ ≤ 2 * (4 * (d : ℝ)) := by
          have : (E_extra.card : ℝ) ≤ 4 * (d : ℝ) := by exact_mod_cast hE_extra_card
          linarith
        _ = 8 * (d : ℝ) := by ring
    -- Rewrite `∑_{e ∈ E_P2} a e = ∑ v, ∑_{w ∈ subNhd P^(2) v} μ v w`
    have hEP2_eq : ∑ e ∈ E_P2, a e =
        ∑ v : V, ∑ w ∈ subNhd (doublePrune P.sub) v, μ v w := by
      rw [sum_subNhd_eq_sum_edgeFinset (doublePrune P.sub) μ]
      apply Finset.sum_congr rfl
      intro e he
      rw [Set.Finite.mem_toFinset] at he
      simp [a, SimpleGraph.Subgraph.edgeSet_mono (doublePrune_mono hPH.1) he]
    -- Compare vertex-by-vertex: outside `Aff = S ∪ endpoints(E_extra)` (size ≤ 9d),
    -- `subNhd H^(2) v = subNhd P^(2) v` so `∑_{w ∈ subNhd P^(2) v} μ v w = vertexVariation P v`!
    -- Inside `Aff`, `∑_{w ∈ subNhd P^(2) v} μ v w - vertexVariation P v ≤ 2`.
    let Aff : Finset V := S ∪ E_extra.biUnion (fun e => e.toFinset)
    have hAff_card : Aff.card ≤ 9 * d := by
      have hend : (E_extra.biUnion (fun e => e.toFinset)).card ≤ 2 * E_extra.card := by
        calc
          (E_extra.biUnion (fun e => e.toFinset)).card ≤
              ∑ e ∈ E_extra, e.toFinset.card := Finset.card_biUnion_le
          _ ≤ ∑ _e ∈ E_extra, 2 := Finset.sum_le_sum fun e _ => sym2_card_toFinset_le e
          _ = 2 * E_extra.card := by simp [mul_comm]
      have hun : Aff.card ≤ S.card + (E_extra.biUnion (fun e => e.toFinset)).card :=
        Finset.card_union_le S (E_extra.biUnion (fun e => e.toFinset))
      omega
    have hv_diff : ∀ v : V,
        (∑ w ∈ subNhd (doublePrune P.sub) v, μ v w) - vertexVariation P v ≤
          if v ∈ Aff then (2 : ℝ) else 0 := by
      intro v
      by_cases hv : v ∈ Aff
      · simp only [hv, ↓reduceIte]
        have hsum_le : ∑ w ∈ subNhd (doublePrune P.sub) v, μ v w ≤
            ((subNhd (doublePrune P.sub) v).card : ℝ) := by
          calc
            ∑ w ∈ subNhd (doublePrune P.sub) v, μ v w
                ≤ ∑ _w ∈ subNhd (doublePrune P.sub) v, (1 : ℝ) :=
                  Finset.sum_le_sum fun w _ => (hμ_bd v w).2
            _ = ((subNhd (doublePrune P.sub) v).card : ℝ) := by simp
        have hvv_ge : ((subNhd (doublePrune P.sub) v).card : ℝ) - 2 ≤ vertexVariation P v := by
          unfold vertexVariation
          split_ifs with h3 h2
          · exact le_rfl
          · have : ((subNhd (doublePrune P.sub) v).card : ℝ) = 2 := by exact_mod_cast h2
            rw [this, sub_self]
            apply mul_nonneg (by norm_num)
            exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
          · have : (subNhd (doublePrune P.sub) v).card ≤ 1 := by omega
            have : ((subNhd (doublePrune P.sub) v).card : ℝ) ≤ 1 := by exact_mod_cast this
            linarith
        linarith
      · simp only [hv, ↓reduceIte]
        by_cases hemp : subNhd (doublePrune P.sub) v = ∅
        · simp only [hemp, Finset.sum_empty, zero_sub, neg_nonpos]
          exact vertexVariation_nonneg P v
        · obtain ⟨w0, hw0⟩ := Finset.ne_empty_iff_nonempty.mp hemp
          simp only [subNhd, Finset.mem_filter, Finset.mem_univ, true_and] at hw0
          have hvP : v ∈ P.sub.verts :=
            (doublePrune_le P.sub).1 ((doublePrune P.sub).edge_vert hw0)
          have hN_eq : subNhd (doublePrune P.sub) v = subNhd (doublePrune H.sub) v := by
            apply Finset.Subset.antisymm (subNhd_subset_of_le (doublePrune_mono hPH.1) v)
            intro w hw
            simp only [subNhd, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
            have heH2 : s(v, w) ∈ (doublePrune H.sub).edgeSet := hw
            have heH : s(v, w) ∈ edgeFinset H :=
              mem_edgeFinset.mpr (SimpleGraph.Subgraph.edgeSet_mono (doublePrune_le H.sub) heH2)
            rw [hPQ_union, Finset.mem_union] at heH
            have heP : s(v, w) ∈ edgeFinset P := by
              rcases heH with h | h
              · exact h
              · exfalso
                have hvQ : v ∈ Q.sub.verts := Q.sub.edge_vert (mem_edgeFinset.mp h)
                exact hv (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr ⟨hvP, hvQ⟩))
            by_contra hnot
            have he_ex : s(v, w) ∈ E_extra :=
              (Set.Finite.mem_toFinset _).mpr ⟨⟨heH2, heP⟩, hnot⟩
            exact hv (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s(v, w), he_ex, by simp⟩))
          rw [hN_eq, hμ_sum v]
          -- And `vertexVariation H v = vertexVariation P v` since `subNhd` and stamps agree!
          have hvv_eq : vertexVariation H v = vertexVariation P v := by
            unfold vertexVariation
            rw [← hN_eq]
            split_ifs with h3 h2
            · rfl
            · congr 1
              apply Finset.sum_congr rfl
              intro u₁ hu₁
              apply Finset.sum_congr rfl
              intro u₂ hu₂
              simp only [subNhd, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
              have he1 : s(v, u₁) ∈ P.sub.edgeSet :=
                SimpleGraph.Subgraph.edgeSet_mono (doublePrune_le P.sub) hu₁
              have he2 : s(v, u₂) ∈ P.sub.edgeSet :=
                SimpleGraph.Subgraph.edgeSet_mono (doublePrune_le P.sub) hu₂
              rw [normStamp_eq_of_le hPH he1, normStamp_eq_of_le hPH he2]
            · rfl
          linarith
    have hEP2_diff : ∑ e ∈ E_P2, a e - stampVariation P ≤ 18 * (d : ℝ) := by
      rw [hEP2_eq]
      unfold stampVariation
      rw [← Finset.sum_sub_distrib]
      calc
        ∑ v : V, ((∑ w ∈ subNhd (doublePrune P.sub) v, μ v w) - vertexVariation P v)
            ≤ ∑ v : V, if v ∈ Aff then (2 : ℝ) else 0 := Finset.sum_le_sum fun v _ => hv_diff v
        _ = 2 * (Aff.card : ℝ) := by simp [mul_comm]
        _ ≤ 2 * (9 * (d : ℝ)) := by
          have : (Aff.card : ℝ) ≤ 9 * (d : ℝ) := by exact_mod_cast hAff_card
          linarith
        _ = 18 * (d : ℝ) := by ring
    have hlo_P' : stampVariation P ≤ ∑ e ∈ E_P2, a e + ∑ e ∈ E_extra, a e := by
      rw [hsumP_core, hsplit_E, Finset.sum_union hdisj_E] at hlo_P
      exact hlo_P
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hd1 := hpart H₁ H₂ h₁ h₂ hdisj hunion hshared
  have hd2 := hpart H₂ H₁ h₂ h₁ hdisj.symm (by rw [hunion, Finset.union_comm])
    (by convert hshared using 2; ext v; simp [Set.mem_inter_iff, and_comm])
  have hsum_split : stampVariation H = ∑ e ∈ edgeFinset H₁, a e + ∑ e ∈ edgeFinset H₂, a e := by
    rw [← hsumH, hunion, Finset.sum_union hdisj]
  refine ⟨a, ha_bd, hsumH, hmono_alloc, hd1, hd2, ?_⟩
  rw [hsum_split]
  have hrew : (∑ e ∈ edgeFinset H₁, a e + ∑ e ∈ edgeFinset H₂, a e) -
      stampVariation H₁ - stampVariation H₂ =
      (∑ e ∈ edgeFinset H₁, a e - stampVariation H₁) +
      (∑ e ∈ edgeFinset H₂, a e - stampVariation H₂) := by ring
  rw [hrew]
  calc
    |(∑ e ∈ edgeFinset H₁, a e - stampVariation H₁) +
        (∑ e ∈ edgeFinset H₂, a e - stampVariation H₂)|
        ≤ |∑ e ∈ edgeFinset H₁, a e - stampVariation H₁| +
          |∑ e ∈ edgeFinset H₂, a e - stampVariation H₂| := abs_add_le _ _
    _ ≤ 34 * (d : ℝ) + 34 * (d : ℝ) := add_le_add hd1 hd2
    _ = 68 * (d : ℝ) := by ring

/-! ### Part 2: Cycle-capping factor `b(H)` via Kruskal maximum spanning forest -/

/-- Nullity (cycle rank summed over connected components) of a finite simple graph:
`|E(K)| + c(K) - |V(K)|`. -/
noncomputable def graphNullity {W : Type*} [Fintype W] (K : SimpleGraph W) : ℕ :=
  K.edgeSet.ncard + Nat.card K.ConnectedComponent - Nat.card W

/-- Subgraph of `H` keeping the same vertex set `H.verts` and all edges with `x < w e`. -/
def subgraphAbove (w : Sym2 V → ℝ) (H : G.Subgraph) (x : ℝ) : G.Subgraph where
  verts := H.verts
  Adj u v := H.Adj u v ∧ x < w s(u, v)
  adj_sub h := H.adj_sub h.1
  edge_vert h := H.edge_vert h.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩

omit [Fintype V] in
lemma subgraphAbove_le (w : Sym2 V → ℝ) (H : G.Subgraph) (x : ℝ) :
    subgraphAbove w H x ≤ H :=
  ⟨le_rfl, fun {_ _} h => h.1⟩

omit [Fintype V] in
lemma mem_edgeSet_subgraphAbove_iff (w : Sym2 V → ℝ) (H : G.Subgraph) (x : ℝ) (e : Sym2 V) :
    e ∈ (subgraphAbove w H x).edgeSet ↔ e ∈ H.edgeSet ∧ x < w e := by
  induction e using Sym2.ind with
  | _ u v => rfl

/-- Cycle rank `r_x(H)` of the subgraph `{e ∈ E(H) : w_e > x}`, summed over connected components. -/
noncomputable def cycleRankAbove (w : Sym2 V → ℝ) (H : G.Subgraph) (x : ℝ) : ℕ :=
  graphNullity (subgraphAbove w H x).coe

/-- Helper: adding a single edge `s(u, v)` between two vertices in distinct connected components
of an acyclic simple graph preserves acyclicity. -/
lemma isAcyclic_sup_edge_of_not_reachable {W : Type*} {K : SimpleGraph W}
    (hK : K.IsAcyclic) {u v : W} (huv : ¬ K.Reachable u v) :
    (K ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).IsAcyclic := by
  have hne : u ≠ v := fun h => huv (h ▸ SimpleGraph.Reachable.refl u)
  intro w c hc
  -- If `c` uses no edge outside `K`, contradict `hK`.
  by_cases hmem : s(u, v) ∈ c.edges
  · -- Rotate `c` to start at an occurrence of `s(u, v)` and peel off that single edge,
    -- giving a walk in `K` from `u` to `v` (or `v` to `u`), contradicting `huv`!
    -- Even simpler: since `c` is a cycle, every edge of `c` appears once (`c.edges_nodup`).
    -- Take `c' := c.rotate ...` or use `SimpleGraph.Walk.IsCycle.edges_nodup`.
    -- Actually, we can build a walk in `K` directly from `c` by `SimpleGraph.Walk.IsCycle.reachable_deleteEdges`:
    -- In `c`, removing the single edge `s(u, v)` leaves a walk between `u` and `v` avoiding `s(u, v)`.
    have hc_nodup : c.edges.Nodup := hc.edges_nodup
    -- Split `c` at the edge `s(u, v)`: since `s(u, v) ∈ c.edges`, `c` visits `u` and `v` consecutively.
    -- Use `Walk.exists_isPath_of_mem_edges`? Better: prove directly by induction on `c`!
    have hpath : ∀ {a b : W} (p : (K ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Walk a b),
        p.edges.Nodup → s(u, v) ∈ p.edges →
        (K.Reachable a u ∧ K.Reachable v b) ∨ (K.Reachable a v ∧ K.Reachable u b) := by
      intro a b p
      induction p with
      | nil => intro _ h; simp at h
      | @cons x y z hxy q ih =>
        intro hnodup hmem'
        simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnodup hmem'
        -- Helper: a walk avoiding `s(u, v)` lifts to `K`
        have hlift : ∀ {a₁ b₁ : W} (r : (K ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Walk a₁ b₁),
            s(u, v) ∉ r.edges → K.Reachable a₁ b₁ := by
          intro a₁ b₁ r
          induction r with
          | nil => intro _; exact SimpleGraph.Reachable.refl _
          | @cons r₁ r₂ r₃ hr₁₂ rs ihs =>
            intro hnot
            simp only [Walk.edges_cons, List.mem_cons, not_or] at hnot
            have hrK : K.Adj r₁ r₂ := by
              rcases hr₁₂ with hKadj | hFadj
              · exact hKadj
              · simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hFadj
                exact absurd hFadj.1.symm hnot.1
            exact (SimpleGraph.Adj.reachable hrK).trans (ihs hnot.2)
        rcases hmem' with heq | hmemq
        · have hnotq : s(u, v) ∉ q.edges := by
            have hmem_tr : ∀ (e₁ e₂ : Sym2 W) (L : List (Sym2 W)), e₁ = e₂ → e₂ ∉ L → e₁ ∉ L := by
              rintro _ _ _ rfl h; exact h
            exact hmem_tr s(u, v) s(x, y) q.edges heq hnodup.1
          have hqK : K.Reachable y z := hlift q hnotq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨SimpleGraph.Reachable.refl _, hqK⟩
          · exact Or.inr ⟨SimpleGraph.Reachable.refl _, hqK⟩
        · have hxy_ne : s(x, y) ≠ s(u, v) := fun h => hnodup.1 (by rw [h]; exact hmemq)
          have hxyK : K.Adj x y := by
            rcases hxy with hKadj | hFadj
            · exact hKadj
            · simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hFadj
              exact absurd hFadj.1 hxy_ne
          rcases ih hnodup.2 hmemq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨(SimpleGraph.Adj.reachable hxyK).trans h1, h2⟩
          · exact Or.inr ⟨(SimpleGraph.Adj.reachable hxyK).trans h1, h2⟩
    rcases hpath c hc_nodup hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact huv (h1.symm.trans h2.symm)
    · exact huv (h2.trans h1)
  · -- `c` avoids `s(u, v)`, so it lifts to a cycle in `K`!
    have hlift_walk : ∀ {a b : W} (p : (K ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Walk a b),
        s(u, v) ∉ p.edges → ∃ p' : K.Walk a b, p'.edges = p.edges ∧ p'.support = p.support := by
      intro a b p
      induction p with
      | nil => intro _; exact ⟨Walk.nil, rfl, rfl⟩
      | @cons x y z hxy q ih =>
        intro hnot
        simp only [Walk.edges_cons, List.mem_cons, not_or] at hnot
        have hxyK : K.Adj x y := by
          rcases hxy with hKadj | hFadj
          · exact hKadj
          · simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hFadj
            exact absurd hFadj.1.symm hnot.1
        obtain ⟨q', hqe, hqs⟩ := ih hnot.2
        exact ⟨Walk.cons hxyK q', by simp [hqe], by simp [hqs]⟩
    obtain ⟨c', hce, hcs⟩ := hlift_walk c hmem
    have hc' : c'.IsCycle := by
      rw [SimpleGraph.Walk.isCycle_def]
      refine ⟨⟨by rw [hce]; exact hc.edges_nodup⟩, ?_, ?_⟩
      · intro hnil
        have hce0 : c.edges = [] := by rw [← hce, hnil]; rfl
        cases c with
        | nil => exact hc.ne_nil rfl
        | cons _ _ => simp at hce0
      · rw [hcs]; exact hc.support_nodup
    exact hK c' hc'

/-- Helper: if `K₁ ≤ K₂` are simple graphs on the same finite vertex type `W` with the same
reachability relation, then `Nat.card K₁.ConnectedComponent = Nat.card K₂.ConnectedComponent`. -/
lemma card_connectedComponent_eq_of_reachable_iff {W : Type*} [Fintype W]
    {K₁ K₂ : SimpleGraph W} (h : ∀ u v, K₁.Reachable u v ↔ K₂.Reachable u v) :
    Nat.card K₁.ConnectedComponent = Nat.card K₂.ConnectedComponent := by
  refine Nat.card_congr ?_
  refine
    { toFun := Quot.lift K₂.connectedComponentMk (fun u v huv =>
        SimpleGraph.ConnectedComponent.eq.mpr ((h u v).mp huv))
      invFun := Quot.lift K₁.connectedComponentMk (fun u v huv =>
        SimpleGraph.ConnectedComponent.eq.mpr ((h u v).mpr huv))
      left_inv := by
        intro c; induction c using Quot.ind with | _ u => rfl
      right_inv := by
        intro c; induction c using Quot.ind with | _ u => rfl }

/-- Helper: if `K₁ ≤ K₂` on the same finite vertex type `W`, then
`Nat.card K₂.ConnectedComponent ≤ Nat.card K₁.ConnectedComponent`. -/
lemma card_connectedComponent_le_of_le {W : Type*} [Fintype W]
    {K₁ K₂ : SimpleGraph W} (h : K₁ ≤ K₂) :
    Nat.card K₂.ConnectedComponent ≤ Nat.card K₁.ConnectedComponent := by
  let f : K₁.ConnectedComponent → K₂.ConnectedComponent :=
    Quot.lift K₂.connectedComponentMk (fun u v huv =>
      SimpleGraph.ConnectedComponent.eq.mpr (huv.mono h))
  have hf : Function.Surjective f := by
    intro c
    induction c using Quot.ind with
    | _ u => exact ⟨K₁.connectedComponentMk u, rfl⟩
  exact Nat.card_le_card_of_surjective f hf

/-- One Kruskal greedy step on a subgraph `K` with vertex set `H.verts`: add edge `e = s(u, v)`
iff `u, v ∈ K.verts`, `G.Adj u v`, and `u` is not yet reachable from `v` in `K.coe`. -/
noncomputable def kruskalStep (K : G.Subgraph) (e : Sym2 V) : G.Subgraph :=
  if h : ∃ (u v : K.verts), e = s(u.1, v.1) ∧ G.Adj u.1 v.1 ∧ ¬ K.coe.Reachable u v then
    { verts := K.verts
      Adj := fun a b => K.Adj a b ∨ (s(a, b) = e ∧ G.Adj a b)
      adj_sub := fun hab => by rcases hab with h1 | h2; exact K.adj_sub h1; exact h2.2
      edge_vert := fun {a b} hab => by
        rcases hab with h1 | ⟨h2, _⟩
        · exact K.edge_vert h1
        · obtain ⟨u, v, heq, _, _⟩ := h
          rw [heq, Sym2.eq_iff] at h2
          rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact u.2
          · exact v.2
      symm := ⟨fun a b hab => by
        rcases hab with h1 | ⟨h2, h3⟩
        · exact Or.inl h1.symm
        · exact Or.inr ⟨by rw [Sym2.eq_swap]; exact h2, h3.symm⟩⟩ }
  else K

/-- Starting edgeless subgraph on `H.verts`. -/
def edgelessSubgraph (H : G.Subgraph) : G.Subgraph where
  verts := H.verts
  Adj _ _ := False
  adj_sub h := h.elim
  edge_vert h := h.elim
  symm := ⟨fun _ _ h => h.elim⟩

/-- Fold Kruskal steps over a list of edges. -/
noncomputable def kruskalFold (H : G.Subgraph) (L : List (Sym2 V)) : G.Subgraph :=
  L.foldl kruskalStep (edgelessSubgraph H)

/-- Subgraph of `H` formed by the edges in a list `L` (with vertex set `H.verts`). -/
def subgraphOfEdgeList (H : G.Subgraph) (L : List (Sym2 V)) : G.Subgraph where
  verts := H.verts
  Adj u v := H.Adj u v ∧ s(u, v) ∈ L
  adj_sub h := H.adj_sub h.1
  edge_vert h := H.edge_vert h.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩

lemma kruskalStep_verts (K : G.Subgraph) (e : Sym2 V) :
    (kruskalStep K e).verts = K.verts := by
  unfold kruskalStep
  split_ifs <;> rfl

lemma kruskalFold_verts (H : G.Subgraph) (L : List (Sym2 V)) :
    (kruskalFold H L).verts = H.verts := by
  unfold kruskalFold
  suffices ∀ K : G.Subgraph, (L.foldl kruskalStep K).verts = K.verts by exact this _
  induction L with
  | nil => intro K; rfl
  | cons e es ih =>
    intro K
    simp only [List.foldl_cons]
    rw [ih, kruskalStep_verts]

lemma kruskalStep_le_of_mem {K H : G.Subgraph} (hKH : K ≤ H) {e : Sym2 V} (he : e ∈ H.edgeSet) :
    kruskalStep K e ≤ H := by
  unfold kruskalStep
  split_ifs with h
  · refine ⟨hKH.1, fun {a b} hab => ?_⟩
    rcases hab with h1 | ⟨h2, _⟩
    · exact hKH.2 h1
    · change s(a, b) ∈ H.edgeSet; rw [h2]; exact he
  · exact hKH

lemma kruskalStep_ge (K : G.Subgraph) (e : Sym2 V) : K ≤ kruskalStep K e := by
  unfold kruskalStep
  split_ifs with h
  · exact ⟨le_rfl, fun {_ _} hab => Or.inl hab⟩
  · exact le_rfl

lemma kruskalStep_edgeSet_subset (K : G.Subgraph) (e : Sym2 V) :
    (kruskalStep K e).edgeSet ⊆ K.edgeSet ∪ {e} := by
  intro e' he'
  unfold kruskalStep at he'
  split_ifs at he' with h
  · induction e' using Sym2.ind with
    | _ a b =>
      rcases he' with h1 | ⟨h2, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
  · exact Or.inl he'

lemma kruskalStep_isAcyclic {K : G.Subgraph} (hK : K.coe.IsAcyclic) (e : Sym2 V) :
    (kruskalStep K e).coe.IsAcyclic := by
  by_cases h : ∃ (u v : K.verts), e = s(u.1, v.1) ∧ G.Adj u.1 v.1 ∧ ¬ K.coe.Reachable u v
  · obtain ⟨u, v, heq, huv, hnr⟩ := h
    let K' : G.Subgraph :=
      { verts := K.verts
        Adj := fun a b => K.Adj a b ∨ (s(a, b) = e ∧ G.Adj a b)
        adj_sub := fun hab => by rcases hab with h1 | h2; exact K.adj_sub h1; exact h2.2
        edge_vert := fun {a b} hab => by
          rcases hab with h1 | ⟨h2, _⟩
          · exact K.edge_vert h1
          · rw [heq, Sym2.eq_iff] at h2
            rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact u.2
            · exact v.2
        symm := ⟨fun a b hab => by
          rcases hab with h1 | ⟨h2, h3⟩
          · exact Or.inl h1.symm
          · exact Or.inr ⟨by rw [Sym2.eq_swap]; exact h2, h3.symm⟩⟩ }
    have hstep_eq : kruskalStep K e = K' := by
      unfold kruskalStep
      simp only [show ∃ (u v : K.verts), e = s(u.1, v.1) ∧ G.Adj u.1 v.1 ∧ ¬ K.coe.Reachable u v
        from ⟨u, v, heq, huv, hnr⟩, ↓reduceDIte]
      rfl
    have hcoe : K'.coe = K.coe ⊔ SimpleGraph.fromEdgeSet {s(u, v)} := by
      ext ⟨a, ha⟩ ⟨b, hb⟩
      simp only [K', SimpleGraph.Subgraph.coe_adj, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj,
        Set.mem_singleton_iff, ne_eq, Subtype.mk.injEq]
      constructor
      · rintro (h1 | ⟨h2, h3⟩)
        · exact Or.inl h1
        · right
          rw [heq, Sym2.eq_iff] at h2
          refine ⟨?_, G.ne_of_adj h3⟩
          rw [Sym2.eq_iff]
          rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
      · rintro (h1 | ⟨h2, _⟩)
        · exact Or.inl h1
        · right
          rw [Sym2.eq_iff] at h2
          rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
          · have ha' : a = u.1 := congrArg Subtype.val h2a
            have hb' : b = v.1 := congrArg Subtype.val h2b
            subst ha'; subst hb'; exact ⟨heq.symm, huv⟩
          · have ha' : a = v.1 := congrArg Subtype.val h2a
            have hb' : b = u.1 := congrArg Subtype.val h2b
            subst ha'; subst hb'; exact ⟨by rw [Sym2.eq_swap]; exact heq.symm, huv.symm⟩
    rw [hstep_eq, hcoe]
    exact isAcyclic_sup_edge_of_not_reachable hK hnr
  · have hstep_eq : kruskalStep K e = K := by unfold kruskalStep; simp only [h, ↓reduceDIte]
    rw [hstep_eq]
    exact hK

/-- Reachability invariant of Kruskal fold: `kruskalFold H L` is acyclic, is a subgraph of
`subgraphOfEdgeList H L`, and has the exact same reachability relation on `H.verts` as
`subgraphOfEdgeList H L`. -/
lemma kruskalFold_spec (H : G.Subgraph) (L : List (Sym2 V)) (hL : ∀ e ∈ L, e ∈ H.edgeSet) :
    (kruskalFold H L).coe.IsAcyclic ∧
    kruskalFold H L ≤ subgraphOfEdgeList H L ∧
    ∀ u v : H.verts,
      (kruskalFold H L).coe.Reachable ⟨u.1, by rw [kruskalFold_verts]; exact u.2⟩
        ⟨v.1, by rw [kruskalFold_verts]; exact v.2⟩ ↔
      (subgraphOfEdgeList H L).coe.Reachable u v := by
  induction L using List.reverseRecOn with
  | nil =>
    refine ⟨?_, ?_, ?_⟩
    · intro w c hc
      cases c with
      | nil => exact hc.ne_nil rfl
      | cons h _ => exact h.elim
    · exact ⟨le_rfl, fun {_ _} h => h.elim⟩
    · intro u v
      constructor
      · intro hr; obtain ⟨p⟩ := hr
        have hlen : ∀ {a b : (kruskalFold H []).verts},
            (kruskalFold H []).coe.Walk a b → a.1 = b.1 := by
          intro a b p; cases p with | nil => rfl | cons h _ => exact h.elim
        have heq : u = v := Subtype.ext (hlen p)
        subst heq; exact SimpleGraph.Reachable.refl _
      · intro hr; obtain ⟨p⟩ := hr
        have hlen : ∀ {a b : (subgraphOfEdgeList H []).verts},
            (subgraphOfEdgeList H []).coe.Walk a b → a.1 = b.1 := by
          intro a b p; cases p with | nil => rfl | cons h _ => exact absurd h.2 (by simp)
        have heq : u = v := Subtype.ext (hlen p)
        subst heq; exact SimpleGraph.Reachable.refl _
  | append_singleton L e ih =>
    have hL' : ∀ e' ∈ L, e' ∈ H.edgeSet := fun e' he' => hL e' (List.mem_append_left _ he')
    have heH : e ∈ H.edgeSet := hL e (List.mem_append_right _ (List.mem_singleton_self e))
    obtain ⟨hacyc, hle, hreach⟩ := ih hL'
    have hfold : kruskalFold H (L ++ [e]) = kruskalStep (kruskalFold H L) e := by
      simp [kruskalFold, List.foldl_append]
    have hstep_acyc : (kruskalFold H (L ++ [e])).coe.IsAcyclic := by
      rw [hfold]; exact kruskalStep_isAcyclic hacyc e
    have hstep_le : kruskalFold H (L ++ [e]) ≤ subgraphOfEdgeList H (L ++ [e]) := by
      rw [hfold]
      have hsubL : subgraphOfEdgeList H L ≤ subgraphOfEdgeList H (L ++ [e]) :=
        ⟨le_rfl, fun {_ _} h => ⟨h.1, List.mem_append_left _ h.2⟩⟩
      refine kruskalStep_le_of_mem (hle.trans hsubL) ?_
      induction e using Sym2.ind with
      | _ u v => exact ⟨heH, List.mem_append_right _ (List.mem_singleton_self _)⟩
    refine ⟨hstep_acyc, hstep_le, ?_⟩
    intro u v
    constructor
    · intro hr
      obtain ⟨p⟩ := hr
      have hwalk : ∀ {a b : (kruskalFold H (L ++ [e])).verts},
          (kruskalFold H (L ++ [e])).coe.Walk a b →
          (subgraphOfEdgeList H (L ++ [e])).coe.Reachable
            ⟨a.1, hstep_le.1 a.2⟩ ⟨b.1, hstep_le.1 b.2⟩ := by
        intro a b p
        induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | cons hxy _ ihw => exact (SimpleGraph.Adj.reachable (hstep_le.2 hxy)).trans ihw
      exact hwalk p
    · intro hr
      -- Transport goal to `kruskalStep (kruskalFold H L) e` via `hfold`
      suffices hgoal : (kruskalStep (kruskalFold H L) e).coe.Reachable
          ⟨u.1, by rw [kruskalStep_verts, kruskalFold_verts]; exact u.2⟩
          ⟨v.1, by rw [kruskalStep_verts, kruskalFold_verts]; exact v.2⟩ by
        have : ∀ (K₁ K₂ : G.Subgraph) (hEq : K₁ = K₂) (hu₁ : u.1 ∈ K₁.verts) (hv₁ : v.1 ∈ K₁.verts)
            (hu₂ : u.1 ∈ K₂.verts) (hv₂ : v.1 ∈ K₂.verts),
            K₁.coe.Reachable ⟨u.1, hu₁⟩ ⟨v.1, hv₁⟩ → K₂.coe.Reachable ⟨u.1, hu₂⟩ ⟨v.1, hv₂⟩ := by
          intro K₁ K₂ hEq; subst hEq; intro _ _ _ _ h; exact h
        exact this _ _ hfold.symm _ _ _ _ hgoal
      obtain ⟨p⟩ := hr
      have hge := kruskalStep_ge (kruskalFold H L) e
      have hmono_reach : ∀ {a b : H.verts},
          (kruskalFold H L).coe.Reachable ⟨a.1, by rw [kruskalFold_verts]; exact a.2⟩
            ⟨b.1, by rw [kruskalFold_verts]; exact b.2⟩ →
          (kruskalStep (kruskalFold H L) e).coe.Reachable
            ⟨a.1, by rw [kruskalStep_verts, kruskalFold_verts]; exact a.2⟩
            ⟨b.1, by rw [kruskalStep_verts, kruskalFold_verts]; exact b.2⟩ := by
        intro a b hr'
        obtain ⟨q⟩ := hr'
        have hq : ∀ {x y : (kruskalFold H L).verts},
            (kruskalFold H L).coe.Walk x y →
            (kruskalStep (kruskalFold H L) e).coe.Reachable
              ⟨x.1, hge.1 x.2⟩ ⟨y.1, hge.1 y.2⟩ := by
          intro x y q
          induction q with
          | nil => exact SimpleGraph.Reachable.refl _
          | cons hxy _ ihq => exact (SimpleGraph.Adj.reachable (hge.2 hxy)).trans ihq
        exact hq q
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hxy _ ihp =>
        refine SimpleGraph.Reachable.trans ?_ ihp
        have hxy' : H.Adj x.1 y.1 ∧ s(x.1, y.1) ∈ L ++ [e] := hxy
        rw [List.mem_append, List.mem_singleton] at hxy'
        rcases hxy'.2 with hinL | heqe
        · exact hmono_reach ((hreach x y).mpr (SimpleGraph.Adj.reachable ⟨hxy'.1, hinL⟩))
        · by_cases hrx : (kruskalFold H L).coe.Reachable
              ⟨x.1, by rw [kruskalFold_verts]; exact x.2⟩
              ⟨y.1, by rw [kruskalFold_verts]; exact y.2⟩
          · exact hmono_reach hrx
          · have hex : ∃ (a b : (kruskalFold H L).verts), e = s(a.1, b.1) ∧
                G.Adj a.1 b.1 ∧ ¬ (kruskalFold H L).coe.Reachable a b :=
              ⟨⟨x.1, by rw [kruskalFold_verts]; exact x.2⟩,
                ⟨y.1, by rw [kruskalFold_verts]; exact y.2⟩,
                heqe.symm, H.adj_sub hxy'.1, hrx⟩
            apply SimpleGraph.Adj.reachable
            change (kruskalStep (kruskalFold H L) e).Adj x.1 y.1
            unfold kruskalStep
            simp only [hex, ↓reduceDIte]
            exact Or.inr ⟨heqe, H.adj_sub hxy'.1⟩

/-- Sorted list of edges of `H` in decreasing order of weight `w`. -/
noncomputable def sortedEdgesDesc (w : Sym2 V → ℝ) (H : G.Subgraph) : List (Sym2 V) :=
  (Set.toFinite H.edgeSet).toFinset.toList.mergeSort (fun e₁ e₂ => decide (w e₂ ≤ w e₁))

/-- Maximum spanning forest of `H` with respect to `w`, constructed by Kruskal's algorithm. -/
noncomputable def kruskalForest (w : Sym2 V → ℝ) (H : G.Subgraph) : G.Subgraph :=
  kruskalFold H (sortedEdgesDesc w H)

lemma sortedEdgesDesc_perm (w : Sym2 V → ℝ) (H : G.Subgraph) :
    (sortedEdgesDesc w H).Perm (Set.toFinite H.edgeSet).toFinset.toList :=
  List.mergeSort_perm _ _

lemma mem_sortedEdgesDesc_iff (w : Sym2 V → ℝ) (H : G.Subgraph) (e : Sym2 V) :
    e ∈ sortedEdgesDesc w H ↔ e ∈ H.edgeSet := by
  rw [(sortedEdgesDesc_perm w H).mem_iff, Finset.mem_toList, Set.Finite.mem_toFinset]

lemma sortedEdgesDesc_pairwise (w : Sym2 V → ℝ) (H : G.Subgraph) :
    (sortedEdgesDesc w H).Pairwise (fun e₁ e₂ => w e₂ ≤ w e₁) := by
  have h := List.pairwise_mergeSort (le := fun e₁ e₂ => decide (w e₂ ≤ w e₁))
    (fun a b c hab hbc => by
      simp only [decide_eq_true_eq] at hab hbc ⊢; exact hbc.trans hab)
    (fun a b => by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total (w b) (w a))
    (Set.toFinite H.edgeSet).toFinset.toList
  exact h.imp (fun {a b} hab => by simpa using hab)

/-- Because `sortedEdgesDesc w H` is sorted in decreasing order of `w`, filtering for `x < w e`
splits `sortedEdgesDesc w H` into `L_hi ++ L_lo` where every edge in `L_hi` has `x < w e` and
every edge in `L_lo` has `w e ≤ x`. -/
lemma list_split_of_pairwise_ge {α : Type*} (w : α → ℝ) (x : ℝ) :
    ∀ L : List α, L.Pairwise (fun a b => w b ≤ w a) →
      ∃ L₁ L₂ : List α, L = L₁ ++ L₂ ∧
        (∀ a ∈ L₁, x < w a) ∧ (∀ b ∈ L₂, w b ≤ x) := by
  intro L
  induction L with
  | nil => intro _; exact ⟨[], [], rfl, fun _ h => by simp at h, fun _ h => by simp at h⟩
  | cons a as ih =>
    intro hpair
    rw [List.pairwise_cons] at hpair
    by_cases ha : x < w a
    · obtain ⟨L₁, L₂, hEq, h1, h2⟩ := ih hpair.2
      refine ⟨a :: L₁, L₂, by simp [hEq], ?_, h2⟩
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy'
      · exact ha
      · exact h1 y hy'
    · refine ⟨[], a :: as, rfl, fun _ h => by simp at h, ?_⟩
      intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb'
      · exact not_lt.mp ha
      · exact (hpair.1 b hb').trans (not_lt.mp ha)

lemma kruskalForest_le (w : Sym2 V → ℝ) (H : G.Subgraph) :
    kruskalForest w H ≤ H := by
  have hspec := kruskalFold_spec H (sortedEdgesDesc w H)
    (fun e he => (mem_sortedEdgesDesc_iff w H e).mp he)
  exact hspec.2.1.trans ⟨le_rfl, fun {_ _} h => h.1⟩

lemma kruskalForest_isAcyclic (w : Sym2 V → ℝ) (H : G.Subgraph) :
    (kruskalForest w H).coe.IsAcyclic :=
  (kruskalFold_spec H (sortedEdgesDesc w H)
    (fun e he => (mem_sortedEdgesDesc_iff w H e).mp he)).1

/-- Key Kruskal exchange identity: for every threshold `x : ℝ`, the number of chords of
`kruskalForest w H` with weight strictly above `x` equals `cycleRankAbove w H x`! -/
lemma kruskalForest_chords_above_ncard (w : Sym2 V → ℝ) (H : G.Subgraph) (x : ℝ) :
    ((subgraphAbove w H x).edgeSet \ (kruskalForest w H).edgeSet).ncard =
      cycleRankAbove w H x := by
  obtain ⟨L₁, L₂, hEq, h1, h2⟩ :=
    list_split_of_pairwise_ge w x (sortedEdgesDesc w H) (sortedEdgesDesc_pairwise w H)
  have hL1_mem : ∀ e ∈ L₁, e ∈ H.edgeSet := fun e he =>
    (mem_sortedEdgesDesc_iff w H e).mp (by rw [hEq]; exact List.mem_append_left _ he)
  have hsub_eq : subgraphOfEdgeList H L₁ = subgraphAbove w H x := by
    refine SimpleGraph.Subgraph.ext rfl ?_
    funext u v
    apply propext
    change (H.Adj u v ∧ s(u, v) ∈ L₁) ↔ (H.Adj u v ∧ x < w s(u, v))
    constructor
    · intro ⟨huv, hin⟩; exact ⟨huv, h1 _ hin⟩
    · intro ⟨huv, hgt⟩
      refine ⟨huv, ?_⟩
      have hin : s(u, v) ∈ sortedEdgesDesc w H := (mem_sortedEdgesDesc_iff w H _).mpr huv
      rw [hEq, List.mem_append] at hin
      exact hin.resolve_right (fun h => (h2 _ h).not_gt hgt)
  have hD_edges : (subgraphAbove w H x).edgeSet ∩ (kruskalForest w H).edgeSet =
      (kruskalFold H L₁).edgeSet := by
    have hfold_split : kruskalForest w H = L₂.foldl kruskalStep (kruskalFold H L₁) := by
      unfold kruskalForest kruskalFold
      rw [hEq, List.foldl_append]
    have hfold_ge : ∀ (K : G.Subgraph) (M : List (Sym2 V)), K ≤ M.foldl kruskalStep K := by
      intro K M
      induction M generalizing K with
      | nil => exact le_rfl
      | cons e ms ih =>
        simp only [List.foldl_cons]
        exact (kruskalStep_ge K e).trans (ih _)
    have hfold_sub : ∀ (K : G.Subgraph) (M : List (Sym2 V)),
        (M.foldl kruskalStep K).edgeSet ⊆ K.edgeSet ∪ {e | e ∈ M} := by
      intro K M
      induction M generalizing K with
      | nil => simp
      | cons e ms ih =>
        simp only [List.foldl_cons]
        intro e' he'
        have h1' := ih (kruskalStep K e) he'
        rcases h1' with hstep | hms
        · rcases kruskalStep_edgeSet_subset K e hstep with hK | rfl
          · exact Or.inl hK
          · exact Or.inr (List.mem_cons_self)
        · exact Or.inr (List.mem_cons_of_mem _ hms)
    ext e
    simp only [Set.mem_inter_iff]
    constructor
    · intro ⟨habove, hD⟩
      rw [hfold_split] at hD
      rcases hfold_sub (kruskalFold H L₁) L₂ hD with hK1 | hinL2
      · exact hK1
      · exfalso
        have hgt : x < w e := ((mem_edgeSet_subgraphAbove_iff w H x e).mp habove).2
        exact (h2 e hinL2).not_gt hgt
    · intro hK1
      refine ⟨?_, ?_⟩
      · rw [← hsub_eq]
        exact SimpleGraph.Subgraph.edgeSet_mono (kruskalFold_spec H L₁ hL1_mem).2.1 hK1
      · rw [hfold_split]
        exact SimpleGraph.Subgraph.edgeSet_mono (hfold_ge _ L₂) hK1
  obtain ⟨hK1_acyc, hK1_le, hK1_reach⟩ := kruskalFold_spec H L₁ hL1_mem
  have hK1_eq := hK1_acyc.ncard_edgeSet_add_card_connectedComponent
  have hverts_eq : (kruskalFold H L₁).verts = (subgraphAbove w H x).verts := by
    rw [kruskalFold_verts]; rfl
  let eVerts : (kruskalFold H L₁).verts ≃ (subgraphAbove w H x).verts :=
    { toFun := fun u => ⟨u.1, by rw [← hverts_eq]; exact u.2⟩
      invFun := fun u => ⟨u.1, by rw [hverts_eq]; exact u.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard_verts : Nat.card (kruskalFold H L₁).verts = Nat.card (subgraphAbove w H x).verts :=
    Nat.card_congr eVerts
  have hcard_cc : Nat.card (kruskalFold H L₁).coe.ConnectedComponent =
      Nat.card (subgraphAbove w H x).coe.ConnectedComponent := by
    refine Nat.card_congr ?_
    refine
      { toFun := Quot.lift
          (fun u => (subgraphAbove w H x).coe.connectedComponentMk (eVerts u))
          (fun u v huv => by
            apply SimpleGraph.ConnectedComponent.eq.mpr
            have huH : u.1 ∈ H.verts := (eVerts u).2
            have hvH : v.1 ∈ H.verts := (eVerts v).2
            have hr := (hK1_reach ⟨u.1, huH⟩ ⟨v.1, hvH⟩).mp huv
            have htrans : ∀ (K₁ K₂ : G.Subgraph) (hE : K₁ = K₂)
                (a b : H.verts) (ha₁ : a.1 ∈ K₁.verts) (hb₁ : b.1 ∈ K₁.verts)
                (ha₂ : a.1 ∈ K₂.verts) (hb₂ : b.1 ∈ K₂.verts),
                K₁.coe.Reachable ⟨a.1, ha₁⟩ ⟨b.1, hb₁⟩ → K₂.coe.Reachable ⟨a.1, ha₂⟩ ⟨b.1, hb₂⟩ := by
              intro K₁ K₂ hE; subst hE; intro _ _ _ _ _ _ h; exact h
            exact htrans _ _ hsub_eq ⟨u.1, huH⟩ ⟨v.1, hvH⟩ _ _ _ _ hr)
        invFun := Quot.lift
          (fun u => (kruskalFold H L₁).coe.connectedComponentMk (eVerts.symm u))
          (fun u v huv => by
            apply SimpleGraph.ConnectedComponent.eq.mpr
            have htrans : ∀ (K₁ K₂ : G.Subgraph) (hE : K₁ = K₂)
                (a b : H.verts) (ha₁ : a.1 ∈ K₁.verts) (hb₁ : b.1 ∈ K₁.verts)
                (ha₂ : a.1 ∈ K₂.verts) (hb₂ : b.1 ∈ K₂.verts),
                K₁.coe.Reachable ⟨a.1, ha₁⟩ ⟨b.1, hb₁⟩ → K₂.coe.Reachable ⟨a.1, ha₂⟩ ⟨b.1, hb₂⟩ := by
              intro K₁ K₂ hE; subst hE; intro _ _ _ _ _ _ h; exact h
            have hr := htrans _ _ hsub_eq.symm ⟨u.1, u.2⟩ ⟨v.1, v.2⟩ u.2 v.2 u.2 v.2 huv
            exact (hK1_reach ⟨u.1, u.2⟩ ⟨v.1, v.2⟩).mpr hr)
        left_inv := fun c => by
          induction c using Quot.ind with
          | _ u => rfl
        right_inv := fun c => by
          induction c using Quot.ind with
          | _ u => rfl }
  have hK1_edge_ncard : (kruskalFold H L₁).coe.edgeSet.ncard = (kruskalFold H L₁).edgeSet.ncard :=
    coe_edgeSet_ncard _
  have hAb_edge_ncard : (subgraphAbove w H x).coe.edgeSet.ncard = (subgraphAbove w H x).edgeSet.ncard :=
    coe_edgeSet_ncard _
  have hsub_edges : (kruskalFold H L₁).edgeSet ⊆ (subgraphAbove w H x).edgeSet := by
    rw [← hsub_eq]; exact SimpleGraph.Subgraph.edgeSet_mono hK1_le
  have hsdiff : ((subgraphAbove w H x).edgeSet \ (kruskalForest w H).edgeSet).ncard =
      (subgraphAbove w H x).edgeSet.ncard - (kruskalFold H L₁).edgeSet.ncard := by
    have hset : (subgraphAbove w H x).edgeSet \ (kruskalForest w H).edgeSet =
        (subgraphAbove w H x).edgeSet \ (kruskalFold H L₁).edgeSet := by
      rw [← hD_edges]; ext e; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto
    rw [hset, Set.ncard_sdiff hsub_edges (Set.toFinite _)]
  have hle_edge : (kruskalFold H L₁).edgeSet.ncard ≤ (subgraphAbove w H x).edgeSet.ncard :=
    Set.ncard_le_ncard hsub_edges (Set.toFinite _)
  unfold cycleRankAbove graphNullity
  rw [hsdiff, hAb_edge_ncard, ← hcard_cc, ← hcard_verts]
  rw [hK1_edge_ncard] at hK1_eq
  omega

lemma cycleRankAbove_le_forest (w : Sym2 V → ℝ) {J D : G.Subgraph}
    (hJD : J.verts ⊆ D.verts) (hD_acyc : D.coe.IsAcyclic) (x : ℝ) :
    cycleRankAbove w J x ≤
      ((subgraphAbove w J x).edgeSet \ D.edgeSet).ncard := by
  let F : G.Subgraph :=
    { verts := J.verts
      Adj := fun u v => (subgraphAbove w J x).Adj u v ∧ D.Adj u v
      adj_sub := fun h => J.adj_sub h.1.1
      edge_vert := fun h => J.edge_vert h.1.1
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩ }
  have hF_le_J : F ≤ subgraphAbove w J x := ⟨le_rfl, fun {_ _} h => h.1⟩
  have hF_le_D : F ≤ D := ⟨hJD,
    fun {_ _} h => h.2⟩
  -- `F.coe` is acyclic because it injects into `D.coe`
  have hF_acyc : F.coe.IsAcyclic := by
    intro v c hc
    let f : F.coe →g D.coe :=
      { toFun := fun u => ⟨u.1, hF_le_D.1 u.2⟩
        map_rel' := fun huv => hF_le_D.2 huv }
    have hfinj : Function.Injective f := fun a b hab => Subtype.ext (Subtype.mk.inj hab)
    exact hD_acyc (c.map f) (hc.map hfinj)
  have hF_eq := hF_acyc.ncard_edgeSet_add_card_connectedComponent
  have hcc_le : Nat.card (subgraphAbove w J x).coe.ConnectedComponent ≤
      Nat.card F.coe.ConnectedComponent := by
    have hcoe_le : F.coe ≤ (subgraphAbove w J x).coe := fun u v huv => hF_le_J.2 huv
    exact card_connectedComponent_le_of_le hcoe_le
  have hF_edge : F.coe.edgeSet.ncard = F.edgeSet.ncard := coe_edgeSet_ncard F
  have hJ_edge : (subgraphAbove w J x).coe.edgeSet.ncard = (subgraphAbove w J x).edgeSet.ncard :=
    coe_edgeSet_ncard _
  have hF_sub : F.edgeSet ⊆ (subgraphAbove w J x).edgeSet :=
    SimpleGraph.Subgraph.edgeSet_mono hF_le_J
  have hsdiff : ((subgraphAbove w J x).edgeSet \ D.edgeSet).ncard =
      (subgraphAbove w J x).edgeSet.ncard - F.edgeSet.ncard := by
    have hset : (subgraphAbove w J x).edgeSet \ D.edgeSet =
        (subgraphAbove w J x).edgeSet \ F.edgeSet := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Set.mem_sdiff, SimpleGraph.Subgraph.mem_edgeSet]
        change ((subgraphAbove w J x).Adj u v ∧ ¬ D.Adj u v) ↔
          ((subgraphAbove w J x).Adj u v ∧ ¬ ((subgraphAbove w J x).Adj u v ∧ D.Adj u v))
        tauto
    rw [hset, Set.ncard_sdiff hF_sub (Set.toFinite _)]
  have hle_edge : F.edgeSet.ncard ≤ (subgraphAbove w J x).edgeSet.ncard :=
    Set.ncard_le_ncard hF_sub (Set.toFinite _)
  unfold cycleRankAbove graphNullity
  rw [hsdiff, hJ_edge]
  rw [hF_edge] at hF_eq
  change (subgraphAbove w J x).edgeSet.ncard +
      Nat.card (subgraphAbove w J x).coe.ConnectedComponent - Nat.card J.verts ≤ _
  change F.edgeSet.ncard + Nat.card F.coe.ConnectedComponent = Nat.card J.verts at hF_eq
  omega

/-- For any subgraph `J ≤ H` and threshold `x`, `cycleRankAbove w J x` is bounded above by the
number of edges of `J` above `x` that are NOT in `kruskalForest w H`. -/
lemma cycleRankAbove_le_chords_of_le (w : Sym2 V → ℝ) {J H : G.Subgraph} (hJH : J ≤ H) (x : ℝ) :
    cycleRankAbove w J x ≤
      ((subgraphAbove w J x).edgeSet \ (kruskalForest w H).edgeSet).ncard := by
  exact cycleRankAbove_le_forest w (D := kruskalForest w H)
    (hJH.1.trans (by rw [kruskalForest, kruskalFold_verts])) (kruskalForest_isAcyclic w H) x

/-- `-log b(H)` defined as the sum over chords of `kruskalForest w H` of `max 0 (log (w e / M))`. -/
noncomputable def negLogCap (M : ℝ) (w : Sym2 V → ℝ) (H : G.Subgraph) : ℝ :=
  ∑ e ∈ (Set.toFinite (H.edgeSet \ (kruskalForest w H).edgeSet)).toFinset,
    max 0 (Real.log (w e / M))

/-- The cycle-capping factor `b(H) = exp(-negLogCap M w H)` of equation `(eq:cap)`. -/
noncomputable def capFactor (M : ℝ) (w : Sym2 V → ℝ) (H : G.Subgraph) : ℝ :=
  Real.exp (- negLogCap M w H)

lemma negLogCap_nonneg (M : ℝ) (w : Sym2 V → ℝ) (H : G.Subgraph) :
    0 ≤ negLogCap M w H :=
  Finset.sum_nonneg fun _ _ => le_max_left _ _

lemma capFactor_pos (M : ℝ) (w : Sym2 V → ℝ) (H : G.Subgraph) :
    0 < capFactor M w H :=
  Real.exp_pos _

lemma capFactor_le_one (M : ℝ) (w : Sym2 V → ℝ) (H : G.Subgraph) :
    capFactor M w H ≤ 1 := by
  unfold capFactor
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (negLogCap_nonneg M w H))

/-- Equation `(eq:cap)`: `b(H) = ∏_{e ∈ E(H) \ E(D)} min(1, M / w_e)`. -/
theorem capFactor_eq_prod (M : ℝ) (hM : 0 < M) (w : Sym2 V → ℝ) (H : G.Subgraph)
    (hw : ∀ e ∈ H.edgeSet, 0 < w e) :
    capFactor M w H =
      ∏ e ∈ (Set.toFinite (H.edgeSet \ (kruskalForest w H).edgeSet)).toFinset,
        min 1 (M / w e) := by
  unfold capFactor negLogCap
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro e he
  rw [Set.Finite.mem_toFinset] at he
  have hwe : 0 < w e := hw e he.1
  by_cases hgt : M < w e
  · have h1 : 1 < w e / M := (one_lt_div hM).mpr hgt
    have hlog : 0 < Real.log (w e / M) := Real.log_pos h1
    rw [max_eq_right hlog.le, Real.exp_neg, Real.exp_log (div_pos hwe hM), inv_div]
    symm; exact min_eq_right ((div_le_one hwe).mpr hgt.le)
  · have hle : w e / M ≤ 1 := (div_le_one hM).mpr (not_lt.mp hgt)
    have hlog : Real.log (w e / M) ≤ 0 := Real.log_nonpos (div_pos hwe hM).le hle
    rw [max_eq_left hlog, neg_zero, Real.exp_zero]
    symm; exact min_eq_left ((one_le_div hwe).mpr (not_lt.mp hgt))

/-- Helper: `∫ x in Ioi M, (if x < a then 1 else 0) / x = max 0 (log (a / M))` for `M > 0, a ≥ 0`. -/
lemma integral_indicator_inv_Ioi {M a : ℝ} (hM : 0 < M) (ha : 0 ≤ a) :
    ∫ x in Set.Ioi M, (if x < a then (1 : ℝ) else 0) / x = max 0 (Real.log (a / M)) := by
  by_cases hMa : M < a
  · have hfun : ∀ x ∈ Set.Ioi M,
        (if x < a then (1 : ℝ) else 0) / x = (Set.Ioo M a).indicator (fun x => x⁻¹) x := by
      intro x hx
      by_cases hxa : x < a
      · simp [hxa, Set.indicator_of_mem (show x ∈ Set.Ioo M a from ⟨hx, hxa⟩), one_div]
      · simp [hxa]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hfun]
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioo]
    rw [Set.Ioi_inter_Ioo, max_eq_right le_rfl]
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hMa.le]
    rw [integral_inv_of_pos hM (hM.trans hMa)]
    rw [max_eq_right (Real.log_pos ((one_lt_div hM).mpr hMa)).le]
  · have hfun : ∀ x ∈ Set.Ioi M, (if x < a then (1 : ℝ) else 0) / x = 0 := by
      intro x hx
      have : ¬ x < a := by linarith [Set.mem_Ioi.mp hx]
      simp [this]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hfun, MeasureTheory.integral_zero]
    symm
    apply max_eq_left
    exact Real.log_nonpos (div_nonneg ha hM.le) ((div_le_one hM).mpr (not_lt.mp hMa))

/-- Helper: `x ↦ (if x < a then 1 else 0) / x` is integrable on `Ioi M` for `M > 0`. -/
lemma integrableOn_indicator_inv_Ioi {M a : ℝ} (hM : 0 < M) :
    MeasureTheory.IntegrableOn (fun x => (if x < a then (1 : ℝ) else 0) / x) (Set.Ioi M) := by
  by_cases hMa : M < a
  · have hfun : Set.EqOn (fun x => (if x < a then (1 : ℝ) else 0) / x)
        ((Set.Ioo M a).indicator (fun x => x⁻¹)) (Set.Ioi M) := by
      intro x hx
      by_cases hxa : x < a
      · simp [hxa, Set.indicator_of_mem (show x ∈ Set.Ioo M a from ⟨hx, hxa⟩), one_div]
      · simp [hxa]
    rw [MeasureTheory.integrableOn_congr_fun hfun measurableSet_Ioi]
    refine (MeasureTheory.integrableOn_indicator_iff (s := Set.Ioo M a)
      (μ := MeasureTheory.volume) measurableSet_Ioo.nullMeasurableSet).mpr ?_
    rw [Set.inter_comm, Set.Ioi_inter_Ioo, max_eq_right le_rfl]
    have hcont : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc M a) :=
      continuousOn_inv₀.mono (fun x hx => (lt_of_lt_of_le hM hx.1).ne')
    exact (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  · have hfun : Set.EqOn (fun x => (if x < a then (1 : ℝ) else 0) / x) (fun _ => 0) (Set.Ioi M) := by
      intro x hx
      have : ¬ x < a := by linarith [Set.mem_Ioi.mp hx]
      simp [this]
    rw [MeasureTheory.integrableOn_congr_fun hfun measurableSet_Ioi]
    exact MeasureTheory.integrableOn_zero

lemma integrableOn_finset_sum_Ioi {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (M : ℝ)
    (hf : ∀ i ∈ s, MeasureTheory.IntegrableOn (f i) (Set.Ioi M)) :
    MeasureTheory.IntegrableOn (fun x => ∑ i ∈ s, f i x) (Set.Ioi M) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma setIntegral_finset_sum_Ioi {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (M : ℝ)
    (hf : ∀ i ∈ s, MeasureTheory.IntegrableOn (f i) (Set.Ioi M)) :
    ∫ x in Set.Ioi M, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in Set.Ioi M, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun, MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
      (integrableOn_finset_sum_Ioi s f M (fun i hi => hf i (Finset.mem_insert_of_mem hi)))]
    rw [ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-- Equation `(eq:capintegral)`: `-log b(H) = ∫_{M}^{∞} r_x(H) dx / x`. -/
theorem negLogCap_eq_integral (M : ℝ) (hM : 0 < M) (w : Sym2 V → ℝ) (H : G.Subgraph)
    (hw : ∀ e ∈ H.edgeSet, 0 ≤ w e) :
    negLogCap M w H = ∫ x in Set.Ioi M, (cycleRankAbove w H x : ℝ) / x := by
  let chords : Finset (Sym2 V) := (Set.toFinite (H.edgeSet \ (kruskalForest w H).edgeSet)).toFinset
  have hpoint : ∀ x : ℝ, (cycleRankAbove w H x : ℝ) / x =
      ∑ e ∈ chords, (if x < w e then (1 : ℝ) else 0) / x := by
    intro x
    rw [← Finset.sum_div]
    congr 1
    rw [← kruskalForest_chords_above_ncard w H x]
    have hcard : ((subgraphAbove w H x).edgeSet \ (kruskalForest w H).edgeSet).ncard =
        (chords.filter fun e => x < w e).card := by
      rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      congr 1
      ext e
      simp only [chords, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_sdiff,
        mem_edgeSet_subgraphAbove_iff]
      tauto
    rw [hcard, Finset.sum_boole]
  calc
    negLogCap M w H = ∑ e ∈ chords, ∫ x in Set.Ioi M, (if x < w e then (1 : ℝ) else 0) / x := by
      unfold negLogCap
      refine Finset.sum_congr rfl fun e he => ?_
      rw [Set.Finite.mem_toFinset] at he
      exact (integral_indicator_inv_Ioi hM (hw e he.1)).symm
    _ = ∫ x in Set.Ioi M, ∑ e ∈ chords, (if x < w e then (1 : ℝ) else 0) / x :=
      (setIntegral_finset_sum_Ioi chords _ M (fun e _ => integrableOn_indicator_inv_Ioi hM)).symm
    _ = ∫ x in Set.Ioi M, (cycleRankAbove w H x : ℝ) / x := by
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x _ => (hpoint x).symm)

/-- Edge allocation for `-log b(H)` (verifying `(eq:allocation)` for `-log b`). -/
theorem negLogCap_allocation (M : ℝ) (hM : 0 < M) (w : Sym2 V → ℝ) (H : G.Subgraph)
    (hw : ∀ e ∈ H.edgeSet, 0 ≤ w e) :
    ∃ c : Sym2 V → ℝ,
      (∀ e, 0 ≤ c e) ∧
      (∑ e ∈ (Set.toFinite H.edgeSet).toFinset, c e = negLogCap M w H) ∧
      (∀ J : G.Subgraph, J ≤ H →
        negLogCap M w J ≤ ∑ e ∈ (Set.toFinite J.edgeSet).toFinset, c e) := by
  let c : Sym2 V → ℝ := fun e =>
    if e ∈ H.edgeSet \ (kruskalForest w H).edgeSet then max 0 (Real.log (w e / M)) else 0
  have hc0 : ∀ e, 0 ≤ c e := by
    intro e; dsimp [c]; split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  refine ⟨c, hc0, ?_, ?_⟩
  · unfold negLogCap
    have hcongr : ∑ e ∈ (Set.toFinite (H.edgeSet \ (kruskalForest w H).edgeSet)).toFinset,
        max 0 (Real.log (w e / M)) =
        ∑ e ∈ (Set.toFinite (H.edgeSet \ (kruskalForest w H).edgeSet)).toFinset, c e := by
      apply Finset.sum_congr rfl
      intro e he; rw [Set.Finite.mem_toFinset] at he; simp only [c, he, ↓reduceIte]
    rw [hcongr]
    symm
    apply Finset.sum_subset
    · intro e he; rw [Set.Finite.mem_toFinset] at he ⊢; exact he.1
    · intro e _ he; rw [Set.Finite.mem_toFinset] at he; simp only [c, he, ↓reduceIte]
  · intro J hJH
    have hwJ : ∀ e ∈ J.edgeSet, 0 ≤ w e := fun e he => hw e (SimpleGraph.Subgraph.edgeSet_mono hJH he)
    rw [negLogCap_eq_integral M hM w J hwJ]
    let EJ : Finset (Sym2 V) := (Set.toFinite J.edgeSet).toFinset
    let EJch : Finset (Sym2 V) := (Set.toFinite (J.edgeSet \ (kruskalForest w H).edgeSet)).toFinset
    have hsum_eq : ∑ e ∈ EJ, c e = ∑ e ∈ EJch, max 0 (Real.log (w e / M)) := by
      have hcongr : ∑ e ∈ EJch, max 0 (Real.log (w e / M)) = ∑ e ∈ EJch, c e := by
        apply Finset.sum_congr rfl
        intro e he; rw [Set.Finite.mem_toFinset] at he
        have heH : e ∈ H.edgeSet \ (kruskalForest w H).edgeSet :=
          ⟨SimpleGraph.Subgraph.edgeSet_mono hJH he.1, he.2⟩
        simp only [c, heH, ↓reduceIte]
      rw [hcongr]
      symm
      apply Finset.sum_subset
      · intro e he; rw [Set.Finite.mem_toFinset] at he ⊢; exact he.1
      · intro e heJ henot
        rw [Set.Finite.mem_toFinset] at heJ henot
        have hmemD : e ∈ (kruskalForest w H).edgeSet := by
          by_contra hnot; exact henot ⟨heJ, hnot⟩
        simp [c, hmemD]
    rw [hsum_eq]
    have hrhs_int : ∑ e ∈ EJch, max 0 (Real.log (w e / M)) =
        ∫ x in Set.Ioi M, ∑ e ∈ EJch, (if x < w e then (1 : ℝ) else 0) / x := by
      rw [setIntegral_finset_sum_Ioi EJch _ M (fun e _ => integrableOn_indicator_inv_Ioi hM)]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [Set.Finite.mem_toFinset] at he
      exact (integral_indicator_inv_Ioi hM (hwJ e he.1)).symm
    rw [hrhs_int]
    have hJ_int : MeasureTheory.IntegrableOn (fun x => (cycleRankAbove w J x : ℝ) / x) (Set.Ioi M) := by
      let chJ : Finset (Sym2 V) := (Set.toFinite (J.edgeSet \ (kruskalForest w J).edgeSet)).toFinset
      have hEq : Set.EqOn (fun x => (cycleRankAbove w J x : ℝ) / x)
          (fun x => ∑ e ∈ chJ, (if x < w e then (1 : ℝ) else 0) / x) (Set.Ioi M) := by
        intro x _
        change (cycleRankAbove w J x : ℝ) / x = ∑ e ∈ chJ, (if x < w e then (1 : ℝ) else 0) / x
        rw [← Finset.sum_div]
        congr 1
        rw [← kruskalForest_chords_above_ncard w J x]
        have hcard : ((subgraphAbove w J x).edgeSet \ (kruskalForest w J).edgeSet).ncard =
            (chJ.filter fun e => x < w e).card := by
          rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
          congr 1; ext e
          simp only [chJ, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_sdiff,
            mem_edgeSet_subgraphAbove_iff]
          tauto
        rw [hcard, Finset.sum_boole]
      rw [MeasureTheory.integrableOn_congr_fun hEq measurableSet_Ioi]
      exact integrableOn_finset_sum_Ioi chJ _ M (fun e _ => integrableOn_indicator_inv_Ioi hM)
    apply MeasureTheory.setIntegral_mono_on hJ_int
      (integrableOn_finset_sum_Ioi EJch _ M (fun e _ => integrableOn_indicator_inv_Ioi hM))
      measurableSet_Ioi
    intro x hx
    have hxpos : 0 < x := lt_trans hM hx
    rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ hxpos.le
    have hcard : ((subgraphAbove w J x).edgeSet \ (kruskalForest w H).edgeSet).ncard =
        (EJch.filter fun e => x < w e).card := by
      rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      congr 1; ext e
      simp only [EJch, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_sdiff,
        mem_edgeSet_subgraphAbove_iff]
      tauto
    have hle := cycleRankAbove_le_chords_of_le w hJH x
    rw [hcard] at hle
    simpa [Finset.sum_boole] using (Nat.cast_le (α := ℝ).mpr hle)

/-- Monotonicity of `-log b(H)` (and antitonicity of `b(H)`). -/
theorem negLogCap_mono {M : ℝ} (hM : 0 < M) (w : Sym2 V → ℝ) {J H : G.Subgraph} (hJH : J ≤ H)
    (hw : ∀ e ∈ H.edgeSet, 0 ≤ w e) :
    negLogCap M w J ≤ negLogCap M w H := by
  obtain ⟨c, hc0, hsumH, hsub⟩ := negLogCap_allocation M hM w H hw
  refine (hsub J hJH).trans ?_
  rw [← hsumH]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun e he => by rw [Set.Finite.mem_toFinset] at he ⊢; exact SimpleGraph.Subgraph.edgeSet_mono hJH he)
    (fun e _ _ => hc0 e)

theorem capFactor_anti {M : ℝ} (hM : 0 < M) (w : Sym2 V → ℝ) {J H : G.Subgraph} (hJH : J ≤ H)
    (hw : ∀ e ∈ H.edgeSet, 0 ≤ w e) :
    capFactor M w H ≤ capFactor M w J := by
  unfold capFactor
  exact Real.exp_le_exp.mpr (neg_le_neg (negLogCap_mono hM w hJH hw))

/-- Equation `(eq:capdeletion)`: for pairwise disjoint edge sets `P_j ⊆ E(H)`,
`∑ j, (log b(H) - log b(H \ P_j)) ≤ log b(⋃_j P_j)`. -/
theorem capFactor_deletion {ι : Type*} [Fintype ι] {M : ℝ} (hM : 0 < M) (w : Sym2 V → ℝ)
    (H : G.Subgraph) (hw : ∀ e ∈ H.edgeSet, 0 ≤ w e) (P : ι → Finset (Sym2 V))
    (hPsub : ∀ j, (P j : Set (Sym2 V)) ⊆ H.edgeSet)
    (hPdisj : Pairwise fun i j => Disjoint (P i) (P j))
    (U : G.Subgraph) (hUH : U ≤ H)
    (hUedges : U.edgeSet = ⋃ j, (P j : Set (Sym2 V))) :
    ∑ j : ι, (Real.log (capFactor M w H) - Real.log (capFactor M w (H.deleteEdges (P j : Set (Sym2 V)))))
      ≤ Real.log (capFactor M w U) := by
  obtain ⟨c, hc0, hsumH, hsub⟩ := negLogCap_allocation M hM w H hw
  have hlog : ∀ K : G.Subgraph, Real.log (capFactor M w K) = - negLogCap M w K :=
    fun K => Real.log_exp _
  simp only [hlog]
  -- Goal reduces to: `negLogCap M w U ≤ ∑ j, (negLogCap M w H - negLogCap M w (H \ P j))`
  suffices h : negLogCap M w U ≤
      ∑ j : ι, (negLogCap M w H - negLogCap M w (H.deleteEdges (P j : Set (Sym2 V)))) by
    have : ∑ j : ι, (-negLogCap M w H - -negLogCap M w (H.deleteEdges (P j : Set (Sym2 V)))) =
        -(∑ j : ι, (negLogCap M w H - negLogCap M w (H.deleteEdges (P j : Set (Sym2 V))))) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    linarith
  have hU_le : negLogCap M w U ≤ ∑ j : ι, ∑ e ∈ P j, c e := by
    refine (hsub U hUH).trans ?_
    have hfin : (Set.toFinite U.edgeSet).toFinset = Finset.univ.biUnion P := by
      ext e
      simp only [Set.Finite.mem_toFinset, hUedges, Set.mem_iUnion, Finset.mem_coe,
        Finset.mem_biUnion, Finset.mem_univ, true_and]
    rw [hfin, Finset.sum_biUnion (fun i _ j _ hij => hPdisj hij)]
  refine hU_le.trans (Finset.sum_le_sum fun j _ => ?_)
  have hdel_le : negLogCap M w (H.deleteEdges (P j : Set (Sym2 V))) ≤
      ∑ e ∈ (Set.toFinite H.edgeSet).toFinset \ P j, c e := by
    have h1 := hsub (H.deleteEdges (P j : Set (Sym2 V))) (SimpleGraph.Subgraph.deleteEdges_le _)
    have hset : (Set.toFinite (H.deleteEdges (P j : Set (Sym2 V))).edgeSet).toFinset =
        (Set.toFinite H.edgeSet).toFinset \ P j := by
      ext e
      simp only [Set.Finite.mem_toFinset, Finset.mem_sdiff]
      induction e using Sym2.ind with
      | _ u v =>
        simp [SimpleGraph.Subgraph.deleteEdges_adj]
    rwa [hset] at h1
  have hsubP : P j ⊆ (Set.toFinite H.edgeSet).toFinset := fun e he =>
    (Set.Finite.mem_toFinset _).mpr (hPsub j he)
  have hsplit := Finset.sum_sdiff hsubP (f := c)
  linarith

/-! ### Part 3: Penalized weights `S(H)`, `P(H)`, `d(H)` and exact-cover submultiplicativity -/

/-- Penalty exponent `S(H) = k(H)^2 / (c^2 L) + L u(H)^2 / B^2` of equation `(eq:sums)`. -/
noncomputable def penaltyS (c B L : ℝ) {m : ℕ} (H : StampedSubgraph G (Fin m)) : ℝ :=
  (edgeCount H : ℝ) ^ 2 / (c ^ 2 * L) + L * (stampVariation H) ^ 2 / B ^ 2

/-- Product of stamped edge weights `∏_{e ∈ E(H)} w_{e, l_e}`. -/
noncomputable def edgeWeightProd {m : ℕ} (wl : Sym2 V → Fin m → ℝ)
    (H : StampedSubgraph G (Fin m)) : ℝ :=
  ∏ e ∈ edgeFinset H, match H.stamp e with
    | none => 1
    | some l => wl e l

lemma edgeWeightProd_nonneg {m : ℕ} (wl : Sym2 V → Fin m → ℝ)
    (hwl : ∀ e l, 0 ≤ wl e l) (H : StampedSubgraph G (Fin m)) :
    0 ≤ edgeWeightProd wl H := by
  unfold edgeWeightProd
  apply Finset.prod_nonneg
  intro e _
  cases H.stamp e with
  | none => exact zero_le_one
  | some l => exact hwl e l

/-- Graph weight `P(H) = exp(-S(H)) b(H) ∏_{e ∈ E(H)} w_{e, l_e}` of equation `(eq:sums)`. -/
noncomputable def weightP (M c B L : ℝ) (w : Sym2 V → ℝ) {m : ℕ}
    (wl : Sym2 V → Fin m → ℝ) (H : ConnStampedSubgraph G (Fin m)) : ℝ :=
  Real.exp (- penaltyS c B L (H : StampedSubgraph G (Fin m))) *
    capFactor M w H.1.sub *
    edgeWeightProd wl (H : StampedSubgraph G (Fin m))

lemma weightP_nonneg (M c B L : ℝ) (w : Sym2 V → ℝ) {m : ℕ}
    (wl : Sym2 V → Fin m → ℝ) (hwl : ∀ e l, 0 ≤ wl e l)
    (H : ConnStampedSubgraph G (Fin m)) :
    0 ≤ weightP M c B L w wl H := by
  unfold weightP
  exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) (capFactor_pos M w _).le)
    (edgeWeightProd_nonneg wl hwl _)

/-- Size parameter `d(H) = max(k(H) / (c L), u(H) / B)`. -/
noncomputable def graphSizeD (c B L : ℝ) {m : ℕ} (H : StampedSubgraph G (Fin m)) : ℝ :=
  max ((edgeCount H : ℝ) / (c * L)) (stampVariation H / B)

/-- Helper: double counting for an exact `p`-fold cover `IsExactCover H p J`:
for any edge function `f : Sym2 V → ℝ`, `∑ i, ∑ e ∈ edgeFinset (J i), f e = p * ∑ e ∈ edgeFinset H, f e`. -/
lemma sum_exactCover_eq {ι : Type*} [Fintype ι] {S : Type*} [Fintype S]
    {H : ConnStampedSubgraph G S} {p : ℕ} {J : ι → ConnStampedSubgraph G S}
    (hcov : IsExactCover H p J) (f : Sym2 V → ℝ) :
    (∑ i : ι, ∑ e ∈ edgeFinset (J i : StampedSubgraph G S), f e) =
      (p : ℝ) * ∑ e ∈ edgeFinset (H : StampedSubgraph G S), f e := by
  have hsub : ∀ i, edgeFinset (J i : StampedSubgraph G S) ⊆ edgeFinset (H : StampedSubgraph G S) :=
    fun i => edgeFinset_subset_of_le (hcov.1 i)
  have h1 : ∀ i : ι, ∑ e ∈ edgeFinset (J i : StampedSubgraph G S), f e =
      ∑ e ∈ edgeFinset (H : StampedSubgraph G S),
        if e ∈ edgeFinset (J i : StampedSubgraph G S) then f e else 0 := fun i => by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (hsub i)]
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have heH : e ∈ H.1.sub.edgeSet := mem_edgeFinset.mp he
  have hcard : (Finset.univ.filter fun i : ι => e ∈ edgeFinset (J i : StampedSubgraph G S)).card = p := by
    have hnat := hcov.2.2 e heH
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hnat
    convert hnat using 2
    ext i
    simp
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard]

/-- Helper: product version of double counting for an exact `p`-fold cover:
`(edgeWeightProd wl H)^p = ∏ i, edgeWeightProd wl (J i)`. -/
lemma prod_exactCover_eq {ι : Type*} [Fintype ι] {m : ℕ}
    {H : ConnStampedSubgraph G (Fin m)} {p : ℕ} {J : ι → ConnStampedSubgraph G (Fin m)}
    (hcov : IsExactCover H p J) (wl : Sym2 V → Fin m → ℝ) :
    (edgeWeightProd wl (H : StampedSubgraph G (Fin m))) ^ p =
      ∏ i : ι, edgeWeightProd wl (J i : StampedSubgraph G (Fin m)) := by
  let g : Sym2 V → ℝ := fun e => match H.1.stamp e with | none => 1 | some l => wl e l
  have hgJ : ∀ i, edgeWeightProd wl (J i : StampedSubgraph G (Fin m)) =
      ∏ e ∈ edgeFinset (J i : StampedSubgraph G (Fin m)), g e := by
    intro i
    unfold edgeWeightProd
    apply Finset.prod_congr rfl
    intro e he
    have heJ : e ∈ (J i).1.sub.edgeSet := mem_edgeFinset.mp he
    have hne : (J i).1.stamp e ≠ none := ((J i).1.stamp_support e).mpr heJ
    have hst : H.1.stamp e = (J i).1.stamp e := (hcov.1 i).2 e hne
    simp [g, hst]
  simp_rw [hgJ]
  have hsub : ∀ i, edgeFinset (J i : StampedSubgraph G (Fin m)) ⊆ edgeFinset (H : StampedSubgraph G (Fin m)) :=
    fun i => edgeFinset_subset_of_le (hcov.1 i)
  have h1 : ∀ i : ι, ∏ e ∈ edgeFinset (J i : StampedSubgraph G (Fin m)), g e =
      ∏ e ∈ edgeFinset (H : StampedSubgraph G (Fin m)),
        if e ∈ edgeFinset (J i : StampedSubgraph G (Fin m)) then g e else 1 := fun i => by
    rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr (hsub i)]
  simp_rw [h1]
  rw [Finset.prod_comm]
  unfold edgeWeightProd
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro e he
  have heH : e ∈ H.1.sub.edgeSet := mem_edgeFinset.mp he
  have hcard : (Finset.univ.filter fun i : ι => e ∈ edgeFinset (J i : StampedSubgraph G (Fin m))).card = p := by
    have hnat := hcov.2.2 e heH
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hnat
    convert hnat using 2
    ext i
    simp [mem_edgeFinset]
  rw [← Finset.prod_filter, Finset.prod_const, hcard]

/-- Exact-cover submultiplicativity `(eq:exactcover)` for `e^{λ₀ k²} P` with `λ₀ = 1 / (c² L)`. -/
theorem weightP_satisfiesExactCover {M c B L : ℝ} (hM : 0 < M) (_hc : c ≠ 0) (hB : B ≠ 0)
    (hL : 0 < L) (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e) {m : ℕ}
    (wl : Sym2 V → Fin m → ℝ) (hwl : ∀ e l, 0 ≤ wl e l) :
    SatisfiesExactCover
      (penalizedWeight (G := G) (S := Fin m) (1 / (c ^ 2 * L)) (weightP M c B L w wl)) := by
  intro ι _ H p J _ hcov
  have hQ_eq : ∀ K : ConnStampedSubgraph G (Fin m),
      penalizedWeight (G := G) (S := Fin m) (1 / (c ^ 2 * L)) (weightP M c B L w wl) K =
        Real.exp (- (L * (stampVariation (K : StampedSubgraph G (Fin m))) ^ 2 / B ^ 2 +
          negLogCap M w K.1.sub)) *
        edgeWeightProd wl (K : StampedSubgraph G (Fin m)) := by
    intro K
    unfold penalizedWeight weightP penaltyS capFactor
    rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  simp_rw [hQ_eq]
  rw [mul_pow, Finset.prod_mul_distrib, prod_exactCover_eq hcov wl]
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun i _ => edgeWeightProd_nonneg wl hwl _)
  rw [← Real.exp_natCast_mul, ← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  rw [Finset.sum_neg_distrib, mul_neg, neg_le_neg_iff]
  have hu2 : ∑ i : ι, stampVariation (J i : StampedSubgraph G (Fin m)) ^ 2 ≤
      (p : ℝ) * stampVariation (H : StampedSubgraph G (Fin m)) ^ 2 := by
    obtain ⟨a, _, _, hsumH, halloc⟩ := stampVariation_edge_allocation (H : StampedSubgraph G (Fin m))
    calc
      ∑ i : ι, stampVariation (J i : StampedSubgraph G (Fin m)) ^ 2
          ≤ ∑ i : ι, stampVariation (H : StampedSubgraph G (Fin m)) *
              stampVariation (J i : StampedSubgraph G (Fin m)) := by
        apply Finset.sum_le_sum
        intro i _
        rw [sq]
        exact mul_le_mul_of_nonneg_right (stampVariation_mono (hcov.1 i)) (stampVariation_nonneg _)
      _ ≤ ∑ i : ι, stampVariation (H : StampedSubgraph G (Fin m)) *
              ∑ e ∈ edgeFinset (J i : StampedSubgraph G (Fin m)), a e := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (halloc _ (hcov.1 i)) (stampVariation_nonneg _)
      _ = stampVariation (H : StampedSubgraph G (Fin m)) *
              ∑ i : ι, ∑ e ∈ edgeFinset (J i : StampedSubgraph G (Fin m)), a e := by
        rw [← Finset.mul_sum]
      _ = (p : ℝ) * stampVariation (H : StampedSubgraph G (Fin m)) ^ 2 := by
        rw [sum_exactCover_eq hcov a, hsumH]; ring
  have hb : ∑ i : ι, negLogCap M w (J i).1.sub ≤ (p : ℝ) * negLogCap M w H.1.sub := by
    obtain ⟨c_cap, _, hsumH, halloc⟩ :=
      negLogCap_allocation M hM w H.1.sub (fun e _ => hw e)
    calc
      ∑ i : ι, negLogCap M w (J i).1.sub
          ≤ ∑ i : ι, ∑ e ∈ edgeFinset (J i : StampedSubgraph G (Fin m)), c_cap e := by
        apply Finset.sum_le_sum
        intro i _
        exact halloc (J i).1.sub (hcov.1 i).1
      _ = (p : ℝ) * ∑ e ∈ edgeFinset (H : StampedSubgraph G (Fin m)), c_cap e :=
        sum_exactCover_eq hcov c_cap
      _ = (p : ℝ) * negLogCap M w H.1.sub := congrArg ((p : ℝ) * ·) hsumH
  have hLB : 0 ≤ L / B ^ 2 := by positivity
  have hscaled : ∑ i : ι, L * stampVariation (J i : StampedSubgraph G (Fin m)) ^ 2 / B ^ 2 ≤
      (p : ℝ) * (L * stampVariation (H : StampedSubgraph G (Fin m)) ^ 2 / B ^ 2) := by
    have h1 : ∀ i : ι, L * stampVariation (J i : StampedSubgraph G (Fin m)) ^ 2 / B ^ 2 =
        (L / B ^ 2) * stampVariation (J i : StampedSubgraph G (Fin m)) ^ 2 := fun _ => by ring
    simp_rw [h1, ← Finset.mul_sum]
    have hmul := mul_le_mul_of_nonneg_left hu2 hLB
    have hrhs : L / B ^ 2 * ((p : ℝ) * stampVariation (H : StampedSubgraph G (Fin m)) ^ 2) =
        (p : ℝ) * (L * stampVariation (H : StampedSubgraph G (Fin m)) ^ 2 / B ^ 2) := by ring
    linarith
  rw [Finset.sum_add_distrib]
  linarith

/-! ### Part 4: Rank thresholds `t_j` and Proposition `p:terminal` -/

/-- The rank threshold exponents `t_j` of equation `(eq:threshold)`. -/
noncomputable def rankThreshold (Kstar : ℕ) (δ : ℝ) (j : ℕ) : ℝ :=
  if j ≤ Kstar then
    1 + δ - (1 + δ + 1 / 20) * (j : ℝ) / (Kstar : ℝ)
  else
    -(1 / 20 : ℝ) - rankXi * Real.log ((j : ℝ) / (Kstar : ℝ))

lemma rankThreshold_eq_top (Kstar : ℕ) (hK : 1 ≤ Kstar) (δ : ℝ) (j : ℕ) (hj : Kstar ≤ j) :
    rankThreshold Kstar δ j = -(1 / 20 : ℝ) - rankXi * Real.log ((j : ℝ) / (Kstar : ℝ)) := by
  unfold rankThreshold
  split_ifs with hle
  · have heq : j = Kstar := le_antisymm hle hj
    rw [heq]
    have hKpos : (0 : ℝ) < (Kstar : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_self hKpos.ne', Real.log_one, mul_zero, sub_zero, mul_div_cancel_right₀ _ hKpos.ne']
    ring
  · rfl

lemma rankThreshold_at_Kstar (Kstar : ℕ) (hK : 1 ≤ Kstar) (δ : ℝ) :
    rankThreshold Kstar δ Kstar = -(1 / 20 : ℝ) := by
  rw [rankThreshold_eq_top Kstar hK δ Kstar le_rfl]
  have hKpos : (0 : ℝ) < (Kstar : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_self hKpos.ne', Real.log_one, mul_zero, sub_zero]

lemma rankThreshold_strictAnti_ge (Kstar : ℕ) (hK : 1 ≤ Kstar) (δ : ℝ)
    {j k : ℕ} (hj : Kstar ≤ j) (hjk : j < k) :
    rankThreshold Kstar δ k < rankThreshold Kstar δ j := by
  rw [rankThreshold_eq_top Kstar hK δ j hj,
    rankThreshold_eq_top Kstar hK δ k (le_trans hj hjk.le)]
  have hKpos : (0 : ℝ) < (Kstar : ℝ) := Nat.cast_pos.mpr (by omega)
  have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt : (j : ℝ) / (Kstar : ℝ) < (k : ℝ) / (Kstar : ℝ) :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hjk) hKpos
  have hlog : Real.log ((j : ℝ) / (Kstar : ℝ)) < Real.log ((k : ℝ) / (Kstar : ℝ)) :=
    Real.log_lt_log (div_pos hjpos hKpos) hlt
  have hξpos : 0 < rankXi := by unfold rankXi; positivity
  nlinarith

/-- On `[1, ∞)`, `x ↦ (1/20 + ξ log x) / x^{1/3}` is antitone (using `rank_slope_negative`
from `Remainder.lean`). -/
lemma rankProfile_antitoneOn :
    AntitoneOn (fun x : ℝ => (1 / 20 + rankXi * Real.log x) / x ^ (1 / 3 : ℝ)) (Set.Ici 1) := by
  let F : ℝ → ℝ := fun x => (1 / 20 + rankXi * Real.log x) * x ^ (-(1 / 3 : ℝ))
  have hFeq : ∀ x ∈ Set.Ici (1 : ℝ),
      (1 / 20 + rankXi * Real.log x) / x ^ (1 / 3 : ℝ) = F x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    dsimp [F]
    rw [div_eq_mul_inv, Real.rpow_neg hxpos.le]
  have hFanti : AntitoneOn F (Set.Ici 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 1)
    · apply ContinuousOn.mul
      · exact continuousOn_const.add (continuousOn_const.mul
          (Real.continuousOn_log.mono (fun x hx => (lt_of_lt_of_le zero_lt_one hx).ne')))
      · exact ContinuousOn.rpow_const continuousOn_id
          (fun x hx => Or.inl (lt_of_lt_of_le zero_lt_one hx).ne')
    · intro x hx
      rw [interior_Ici] at hx
      have hxpos : 0 < x := lt_trans zero_lt_one hx
      have h1 : HasDerivAt (fun y => 1 / 20 + rankXi * Real.log y) (rankXi * x⁻¹) x :=
        ((Real.hasDerivAt_log hxpos.ne').const_mul rankXi).const_add (1 / 20 : ℝ)
      have h2 : HasDerivAt (fun y => y ^ (-(1 / 3 : ℝ))) (-(1 / 3 : ℝ) * x ^ (-(1 / 3 : ℝ) - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl hxpos.ne')
      exact (h1.mul h2).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hxpos : 0 < x := lt_trans zero_lt_one hx
      have h1 : HasDerivAt (fun y => 1 / 20 + rankXi * Real.log y) (rankXi * x⁻¹) x :=
        ((Real.hasDerivAt_log hxpos.ne').const_mul rankXi).const_add (1 / 20 : ℝ)
      have h2 : HasDerivAt (fun y => y ^ (-(1 / 3 : ℝ))) (-(1 / 3 : ℝ) * x ^ (-(1 / 3 : ℝ) - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl hxpos.ne')
      have hFderiv : HasDerivAt F
          (rankXi * x⁻¹ * x ^ (-(1 / 3 : ℝ)) +
            (1 / 20 + rankXi * Real.log x) * (-(1 / 3 : ℝ) * x ^ (-(1 / 3 : ℝ) - 1))) x :=
        h1.mul h2
      rw [hFderiv.deriv]
      have hpow1 : x⁻¹ * x ^ (-(1 / 3 : ℝ)) = x ^ (-(4 / 3 : ℝ)) := by
        rw [← Real.rpow_neg_one x, ← Real.rpow_add hxpos]
        congr 1; norm_num
      have hpow2 : x ^ (-(1 / 3 : ℝ) - 1) = x ^ (-(4 / 3 : ℝ)) := by congr 1; norm_num
      have hrew : rankXi * x⁻¹ * x ^ (-(1 / 3 : ℝ)) +
          (1 / 20 + rankXi * Real.log x) * (-(1 / 3 : ℝ) * x ^ (-(1 / 3 : ℝ) - 1)) =
          x ^ (-(4 / 3 : ℝ)) * (rankXi - (1 / 3 : ℝ) * (1 / 20 + rankXi * Real.log x)) := by
        rw [mul_assoc rankXi, hpow1, hpow2]; ring
      rw [hrew]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hxpos.le _)
        (rank_slope_negative hx.le).le
  intro x hx y hy hxy
  dsimp only
  rw [hFeq x hx, hFeq y hy]
  exact hFanti hx hy hxy

section
open Filter
theorem terminal_log_budget {C : ℝ} (hc : 0 < C) :
    ∀ᶠ N : ℝ in atTop, C * Real.log (2 + Real.log N) ≤ Real.log N / 20 := by
  have h := Real.isLittleO_log_id_atTop.bound (show 0 < 1/(40*C) by positivity)
  have ht : Tendsto (fun N => 2 + Real.log N) atTop atTop :=
    tendsto_atTop_mono (fun N => by linarith) Real.tendsto_log_atTop
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop 2),ht.eventually h] with N hn hh
  simp only [id_eq,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ 2 + Real.log N)] at hh
  have H := (le_abs_self _).trans hh
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at H
  linarith

theorem terminal_uniform (R : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ {V : Type} [Fintype V] {G : SimpleGraph V}
      (F : Finset (Sym2 V)) {M c B : ℝ}, 0 < M → 0 < c → c ≤ 1 → 0 < B →
      ∀ (w : Sym2 V → ℝ), (∀ e, 0 ≤ w e) → ∀ {m : ℕ} (wl : Sym2 V → Fin m → ℝ),
      (∀ e l, 0 ≤ wl e l) → ∀ Kstar G_rank : ℕ, 10 ≤ Kstar → G_rank ≤ R →
      ∀ δ : ℝ, 0 < δ → rankThreshold Kstar δ G_rank ≤ -30 →
      (∀ j ≤ R, rankSum F (weightP (G := G) M c B (Real.log N) w wl) j ≤
        N ^ rankThreshold Kstar δ j) →
      ∀ j, G_rank ≤ j → j ≤ R →
      rankSum F (weightP (G := G) M c B (Real.log N) w wl) j <
        N ^ rankThreshold Kstar δ j := by
  obtain ⟨C,η,hCpos,hηpos,uniform⟩ := rank_propagation_uniform.{0,0} R
  filter_upwards [terminal_log_budget hCpos,eventually_ge_atTop (Real.exp 1)] with N hClog hN
  intro V _ G F M c B hM hc hc1 hB w hw m wl hwl Kstar G_rank hK hGR δ hδ0 hG_le hZ
  let L := Real.log N
  have hNpos : 0 < N := lt_of_lt_of_le (Real.exp_pos 1) hN
  have hL1 : 1 ≤ L := by
    dsimp [L]
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hN
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  let W := weightP (G := G) M c B L w wl
  have hW : ∀ H, 0 ≤ W H := fun H => weightP_nonneg M c B L w wl hwl H
  have hprop := uniform F W hW
  have h5K_lt_G : 5 * Kstar < G_rank := by
    by_contra hge
    have hG_le_5K : G_rank ≤ 5 * Kstar := not_lt.mp hge
    have h5K_val : rankThreshold Kstar δ (5 * Kstar) = -(1 / 20 : ℝ) - rankXi * Real.log 5 := by
      rw [rankThreshold_eq_top Kstar (by omega) δ (5 * Kstar) (by omega)]
      have hKpos : (0 : ℝ) < (Kstar : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ hKpos.ne']
    have h5K_gt : -(30 : ℝ) < rankThreshold Kstar δ (5 * Kstar) := by
      rw [h5K_val]; linarith [fiveK_above_minus_ten]
    by_cases hGK : Kstar ≤ G_rank
    · rcases eq_or_lt_of_le hG_le_5K with rfl | hlt
      · linarith [hG_le, h5K_gt]
      · have := rankThreshold_strictAnti_ge Kstar (by omega) δ hGK hlt
        linarith [hG_le, h5K_gt]
    · have hG_le_K : G_rank ≤ Kstar := le_of_not_ge hGK
      have hGt : -(1 / 20 : ℝ) ≤ rankThreshold Kstar δ G_rank := by
        unfold rankThreshold
        simp only [hG_le_K, ↓reduceIte]
        have hKpos : (0 : ℝ) < (Kstar : ℝ) := Nat.cast_pos.mpr (by omega)
        have hjK : (G_rank : ℝ) / (Kstar : ℝ) ≤ 1 :=
          (div_le_one hKpos).mpr (by exact_mod_cast hG_le_K)
        have hpos : 0 ≤ 1 + δ + 1 / 20 := by linarith
        nlinarith [mul_div_assoc (1 + δ + 1 / 20) (G_rank : ℝ) (Kstar : ℝ)]
      linarith [hG_le, hGt]
  let φ : ℕ → ℝ := fun j => -(rankThreshold Kstar δ j) * L
  have hφ_eq : ∀ j, Kstar ≤ j → φ j = (1 / 20 + rankXi * Real.log ((j : ℝ) / (Kstar : ℝ))) * L := by
    intro j hj
    dsimp [φ]
    rw [rankThreshold_eq_top Kstar (by omega) δ j hj]
    ring
  have hφpos : ∀ j, Kstar ≤ j → j ≤ R → 0 < φ j := by
    intro j hj _
    rw [hφ_eq j hj]
    have hKpos : (0 : ℝ) < (Kstar : ℝ) := Nat.cast_pos.mpr (by omega)
    have hge1 : 1 ≤ (j : ℝ) / (Kstar : ℝ) := (one_le_div hKpos).mpr (by exact_mod_cast hj)
    have hlog : 0 ≤ Real.log ((j : ℝ) / (Kstar : ℝ)) := Real.log_nonneg hge1
    have hξ0 : 0 ≤ rankXi := by unfold rankXi; positivity
    exact mul_pos (by nlinarith) hLpos
  have hφmono : ∀ j k, Kstar ≤ j → j ≤ k → k ≤ R → φ j ≤ φ k := by
    intro j k hj hjk _
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · exact le_rfl
    · have hlt' := rankThreshold_strictAnti_ge Kstar (by omega) δ hj hlt
      dsimp [φ]
      nlinarith
  have hφscale : ∀ j k, Kstar ≤ j → j ≤ k → k ≤ R →
      φ k / (k : ℝ) ^ (1 / 3 : ℝ) ≤ φ j / (j : ℝ) ^ (1 / 3 : ℝ) := by
    intro j k hj hjk _
    rw [hφ_eq j hj, hφ_eq k (le_trans hj hjk)]
    have hKpos : (0 : ℝ) < (Kstar : ℝ) := Nat.cast_pos.mpr (by omega)
    have hKcbrt : 0 < (Kstar : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hKpos _
    have hrew : ∀ n : ℕ, Kstar ≤ n →
        (1 / 20 + rankXi * Real.log ((n : ℝ) / (Kstar : ℝ))) * L / (n : ℝ) ^ (1 / 3 : ℝ) =
        (L / (Kstar : ℝ) ^ (1 / 3 : ℝ)) *
          ((1 / 20 + rankXi * Real.log ((n : ℝ) / (Kstar : ℝ))) /
            ((n : ℝ) / (Kstar : ℝ)) ^ (1 / 3 : ℝ)) := by
      intro n hn
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      rw [Real.div_rpow hn0 hKpos.le]
      field_simp [hKcbrt.ne']
    rw [hrew j hj, hrew k (le_trans hj hjk)]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg hLpos.le hKcbrt.le)
    have hj1 : (1 : ℝ) ≤ (j : ℝ) / (Kstar : ℝ) := (one_le_div hKpos).mpr (by exact_mod_cast hj)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) / (Kstar : ℝ) :=
      (one_le_div hKpos).mpr (by exact_mod_cast le_trans hj hjk)
    have hle : (j : ℝ) / (Kstar : ℝ) ≤ (k : ℝ) / (Kstar : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hjk) hKpos.le
    exact rankProfile_antitoneOn hj1 hk1 hle
  have hφK : C * Real.log (2 + L) ≤ φ Kstar := by
    have : φ Kstar = L / 20 := by
      dsimp [φ]; rw [rankThreshold_at_Kstar Kstar (by omega) δ]; ring
    rw [this]; exact hClog
  have hbase : ∀ j, Kstar ≤ j → j < 5 * Kstar → rankSum F W j ≤ Real.exp (-φ j) := by
    intro j _ hj5
    have hleR : j ≤ R := by omega
    have h1 := hZ j hleR
    have hexp : Real.exp (-φ j) = N ^ (rankThreshold Kstar δ j) := by
      dsimp [φ, L]
      rw [Real.rpow_def_of_pos hNpos]
      congr 1; ring
    rwa [hexp]
  have hlam0_ge : 1 / L ≤ 1 / (c ^ 2 * L) := by
    have hc2 : c ^ 2 ≤ 1 := by nlinarith
    have h1 : c ^ 2 * L ≤ L := by nlinarith
    exact one_div_le_one_div_of_le (by positivity) h1
  have hres := hprop Kstar (by omega) (by omega) L (1 / (c ^ 2 * L)) hL1 (by positivity)
    (weightP_satisfiesExactCover hM hc.ne' hB.ne' hLpos w hw wl hwl)
    (Or.inl hlam0_ge) φ hφpos hφmono hφscale hφK hbase
  intro j hjG hjR
  have hj5K : 5 * Kstar ≤ j := by omega
  have hbound := hres j hj5K hjR
  have hφj_pos : 0 < φ j := hφpos j (by omega) hjR
  have hstrict : Real.exp (-(1 + η) * φ j) < Real.exp (-φ j) := by
    apply Real.exp_lt_exp.mpr
    nlinarith
  have hexp : Real.exp (-φ j) = N ^ (rankThreshold Kstar δ j) := by
    dsimp [φ, L]
    rw [Real.rpow_def_of_pos hNpos]
    congr 1; ring
  exact lt_of_le_of_lt hbound (hexp ▸ hstrict)


theorem threshold_reached {K : ℕ} (hk : 1 ≤ K) (δ y : ℝ) :
    ∃ j, rankThreshold K δ j ≤ y := by
  have hK : 0 < (K : ℝ) := by exact_mod_cast hk
  have hx : 0 < rankXi := by unfold rankXi; positivity
  obtain ⟨j,hj⟩ := exists_nat_gt (max (K:ℝ) (K * Real.exp ((-y-1/20)/rankXi)))
  have hjk : K ≤ j := by exact_mod_cast ((le_max_left ..).trans hj.le : (K:ℝ) ≤ j)
  refine ⟨j,?_⟩
  rw [rankThreshold_eq_top K hk δ j hjk]
  have l : Real.exp ((-y-1/20)/rankXi) ≤ j / (K:ℝ) :=
    (le_div_iff₀ hK).mpr (by rw [mul_comm]; exact (le_max_right ..).trans hj.le)
  have a := Real.log_le_log (Real.exp_pos _) l
  rw [Real.log_exp,div_le_iff₀ hx] at a
  linarith

noncomputable def firstRank {K : ℕ} (hk : 1 ≤ K) (δ y : ℝ) :=
  Nat.find (threshold_reached hk δ y)

theorem first_spec {K : ℕ} (hk : 1 ≤ K) (δ y : ℝ) :
    rankThreshold K δ (firstRank hk δ y) ≤ y ∧
    ∀ i < firstRank hk δ y, y < rankThreshold K δ i :=
  ⟨Nat.find_spec (threshold_reached hk δ y),
    fun _ h => not_le.mp (Nat.find_min (threshold_reached hk δ y) h)⟩

theorem proposition_2_8_terminal {K : ℕ} (hk : 10 ≤ K) {δ : ℝ} (hδ : 0 < δ) :
    let g := firstRank (K:=K) (by omega) δ (-30)
    let r := firstRank (K:=K) (by omega) δ (-64)
    ∀ᶠ N : ℝ in atTop, ∀ {V : Type} [Fintype V] {G : SimpleGraph V}
      (F : Finset (Sym2 V)) {M c B : ℝ}, 0 < M → 0 < c → c ≤ 1 → 0 < B →
      ∀ (w : Sym2 V → ℝ), (∀ e, 0 ≤ w e) → ∀ {m : ℕ} (wl : Sym2 V → Fin m → ℝ),
      (∀ e l, 0 ≤ wl e l) →
      (∀ j ≤ r, rankSum F (weightP (G := G) M c B (Real.log N) w wl) j ≤
        N ^ rankThreshold K δ j) →
      ∀ j, g ≤ j → j ≤ r →
      rankSum F (weightP (G := G) M c B (Real.log N) w wl) j <
        N ^ rankThreshold K δ j := by
  intro g r
  have hg : rankThreshold K δ g ≤ -30 := (first_spec _ _ _).1
  have hgr : g ≤ r := Nat.find_min' (threshold_reached (K:=K) (by omega) δ (-30))
    ((first_spec (K:=K) (by omega) δ (-64)).1.trans (by norm_num))
  filter_upwards [terminal_uniform r] with N h
  intro V _ G F M c B hM hc hc1 hB w hw m wl hwl
  exact h (G:=G) F hM hc hc1 hB w hw wl hwl K g hk hgr δ hδ hg


end
/-! ### Part 5: Lemma `l:tails` (tail sum bound for `d(H) ≥ D`) -/

/-- For connected stamped subgraphs, `J ≤ H` implies `stampedRank F J ≤ stampedRank F H`. -/
lemma stampedRank_le_of_le {S : Type*} [Fintype S] (F : Finset (Sym2 V))
    {J H : ConnStampedSubgraph G S}
    (hJH : (J : StampedSubgraph G S) ≤ (H : StampedSubgraph G S)) :
    stampedRank F (J : StampedSubgraph G S) ≤ stampedRank F (H : StampedSubgraph G S) := by
  have hdist : distinguishedCount F (J : StampedSubgraph G S) ≤
      distinguishedCount F (H : StampedSubgraph G S) := by
    unfold distinguishedCount
    exact Set.ncard_le_ncard
      (Set.inter_subset_inter_left _ (SimpleGraph.Subgraph.edgeSet_mono hJH.1))
      (Set.toFinite _)
  have hcyc : cycleRank (J : StampedSubgraph G S) ≤ cycleRank (H : StampedSubgraph G S) := by
    have hsub_eq : ∀ K : ConnStampedSubgraph G S,
        subgraphAbove (fun _ => (1 : ℝ)) K.1.sub 0 = K.1.sub := fun K => by
      refine SimpleGraph.Subgraph.ext rfl ?_
      funext u v; apply propext
      change (K.1.sub.Adj u v ∧ (0 : ℝ) < 1) ↔ K.1.sub.Adj u v
      simp
    have hcr_eq : ∀ K : ConnStampedSubgraph G S,
        cycleRank (K : StampedSubgraph G S) =
          cycleRankAbove (fun _ => (1 : ℝ)) K.1.sub 0 := fun K => by
      unfold cycleRank cycleRankAbove graphNullity
      rw [hsub_eq K, coe_edgeSet_ncard,
        (SimpleGraph.card_connectedComponent_eq_one_iff).mpr K.2.coe,
        edgeCount_eq_ncard, vertexCount_eq_natCard]
    rw [hcr_eq J, hcr_eq H]
    have h1 := cycleRankAbove_le_chords_of_le (fun _ => (1 : ℝ)) hJH.1 0
    have h2 := kruskalForest_chords_above_ncard (fun _ => (1 : ℝ)) H.1.sub 0
    rw [← h2]
    refine h1.trans (Set.ncard_le_ncard ?_ (Set.toFinite _))
    rw [hsub_eq J, hsub_eq H]
    exact Set.sdiff_subset_sdiff_left (SimpleGraph.Subgraph.edgeSet_mono hJH.1)
  rw [stampedRank_eq_cycleRank_add F J, stampedRank_eq_cycleRank_add F H]
  exact Nat.add_le_add hcyc hdist

set_option maxHeartbeats 800000 in
/-- Tree-splitting step of Lemma `l:tails`: given a connected stamped subgraph `H` and edge masses
`μ : Sym2 V → ℝ` with `0 ≤ μ e ≤ 1` and total mass `d = ∑ e ∈ E(H), μ e ≥ 100`, there exist two
edge-disjoint connected stamped subgraphs `H₁, H₂ ≤ H` partitioning `E(H)` such that each carries
mass at least `d / 4`. -/
lemma exists_connected_edge_split {S : Type*} [Fintype S]
    (H : ConnStampedSubgraph G S) (μ : Sym2 V → ℝ)
    (hμ0 : ∀ e ∈ edgeFinset (H : StampedSubgraph G S), 0 ≤ μ e)
    (hμ1 : ∀ e ∈ edgeFinset (H : StampedSubgraph G S), μ e ≤ 1)
    (hd : 100 ≤ ∑ e ∈ edgeFinset (H : StampedSubgraph G S), μ e) :
    ∃ H₁ H₂ : ConnStampedSubgraph G S,
      (H₁ : StampedSubgraph G S) ≤ H ∧
      (H₂ : StampedSubgraph G S) ≤ H ∧
      Disjoint (edgeFinset (H₁ : StampedSubgraph G S)) (edgeFinset (H₂ : StampedSubgraph G S)) ∧
      edgeFinset (H : StampedSubgraph G S) =
        edgeFinset (H₁ : StampedSubgraph G S) ∪ edgeFinset (H₂ : StampedSubgraph G S) ∧
      (∑ e ∈ edgeFinset (H : StampedSubgraph G S), μ e) / 4 ≤
        ∑ e ∈ edgeFinset (H₁ : StampedSubgraph G S), μ e ∧
      (∑ e ∈ edgeFinset (H : StampedSubgraph G S), μ e) / 4 ≤
        ∑ e ∈ edgeFinset (H₂ : StampedSubgraph G S), μ e := by
  let d : ℝ := ∑ e ∈ edgeFinset (H : StampedSubgraph G S), μ e
  -- Step A: Build spanning tree `T` of `H.1.sub` via `kruskalForest (fun _ => 1)`
  let T : G.Subgraph := kruskalForest (fun _ => (1 : ℝ)) H.1.sub
  have hT_le : T ≤ H.1.sub := kruskalForest_le _ _
  have hT_verts : T.verts = H.1.sub.verts := kruskalFold_verts _ _
  have hT_acyc : T.coe.IsAcyclic := kruskalForest_isAcyclic _ _
  have hT_conn : T.coe.Connected := by
    have hspec := kruskalFold_spec H.1.sub (sortedEdgesDesc (fun _ => (1 : ℝ)) H.1.sub)
      (fun e he => (mem_sortedEdgesDesc_iff _ _ e).mp he)
    have hsub_all : subgraphOfEdgeList H.1.sub (sortedEdgesDesc (fun _ => (1 : ℝ)) H.1.sub) = H.1.sub := by
      refine SimpleGraph.Subgraph.ext rfl ?_
      funext u v; apply propext
      change (H.1.sub.Adj u v ∧ s(u, v) ∈ sortedEdgesDesc (fun _ => (1 : ℝ)) H.1.sub) ↔ H.1.sub.Adj u v
      exact ⟨fun h => h.1, fun h => ⟨h, (mem_sortedEdgesDesc_iff _ _ _).mpr h⟩⟩
    have hTne : Nonempty T.verts := by
      obtain ⟨v, hv⟩ := H.2.nonempty
      exact ⟨⟨v, by rw [hT_verts]; exact hv⟩⟩
    exact ⟨fun u v => by
      have huH : u.1 ∈ H.1.sub.verts := by rw [← hT_verts]; exact u.2
      have hvH : v.1 ∈ H.1.sub.verts := by rw [← hT_verts]; exact v.2
      have hHreach : H.1.sub.coe.Reachable ⟨u.1, huH⟩ ⟨v.1, hvH⟩ := H.2.coe.preconnected _ _
      have hLreach : (subgraphOfEdgeList H.1.sub (sortedEdgesDesc (fun _ => (1 : ℝ)) H.1.sub)).coe.Reachable
          ⟨u.1, huH⟩ ⟨v.1, hvH⟩ := by
        have htr : ∀ (K₁ K₂ : G.Subgraph) (hE : K₁ = K₂)
            (ha₁ : u.1 ∈ K₁.verts) (hb₁ : v.1 ∈ K₁.verts)
            (ha₂ : u.1 ∈ K₂.verts) (hb₂ : v.1 ∈ K₂.verts),
            K₁.coe.Reachable ⟨u.1, ha₁⟩ ⟨v.1, hb₁⟩ → K₂.coe.Reachable ⟨u.1, ha₂⟩ ⟨v.1, hb₂⟩ := by
          intro K₁ K₂ hE; subst hE; intro _ _ _ _ h; exact h
        exact htr _ _ hsub_all.symm huH hvH huH hvH hHreach
      exact (hspec.2.2 ⟨u.1, huH⟩ ⟨v.1, hvH⟩).mpr hLreach⟩
  -- Step B: Detach one endpoint of each chord `c ∈ E(H) \ E(T)` to a fresh leaf
  let chords : Finset (Sym2 V) := (Set.toFinite (H.1.sub.edgeSet \ T.edgeSet)).toFinset
  have hchord_ep : ∀ c : chords, ∃ u : T.verts, u.1 ∈ c.1 := by
    intro c
    have hcH : c.1 ∈ H.1.sub.edgeSet := ((Set.Finite.mem_toFinset _).mp c.2).1
    induction heq : c.1 using Sym2.ind with
    | _ a b =>
      rw [heq] at hcH
      exact ⟨⟨a, by rw [hT_verts]; exact H.1.sub.edge_vert hcH⟩, by simp⟩
  let anchor : chords → T.verts := fun c => (hchord_ep c).choose
  have hanchor_mem : ∀ c : chords, (anchor c).1 ∈ c.1 := fun c => (hchord_ep c).choose_spec
  let W := T.verts ⊕ chords
  let T' : SimpleGraph W :=
    { Adj := fun x y => match x, y with
        | Sum.inl u, Sum.inl v => T.coe.Adj u v
        | Sum.inl u, Sum.inr c => u = anchor c
        | Sum.inr c, Sum.inl u => u = anchor c
        | Sum.inr _, Sum.inr _ => False
      symm := ⟨fun x y h => by cases x <;> cases y <;> simp_all [SimpleGraph.adj_comm]⟩
      loopless := ⟨fun x h => by cases x with | inl u => exact T.coe.loopless.irrefl u h | inr c => exact h⟩ }
  have hT'_tree : T'.IsTree := by
    have hWne : Nonempty W := ⟨Sum.inl (Classical.choice hT_conn.nonempty)⟩
    refine ⟨⟨fun x y => ?_⟩, ?_⟩
    · have h_inl : ∀ u v : T.verts, T'.Reachable (Sum.inl u) (Sum.inl v) := by
        intro u v
        obtain ⟨p⟩ := hT_conn.preconnected u v
        induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | cons hxy _ ih =>
          exact (SimpleGraph.Adj.reachable (show T'.Adj (Sum.inl _) (Sum.inl _) from hxy)).trans ih
      cases x with
      | inl u =>
        cases y with
        | inl v => exact h_inl u v
        | inr c => exact (h_inl u (anchor c)).trans (SimpleGraph.Adj.reachable (show T'.Adj (Sum.inl (anchor c)) (Sum.inr c) from rfl))
      | inr c₁ =>
        cases y with
        | inl v => exact (SimpleGraph.Adj.reachable (show T'.Adj (Sum.inr c₁) (Sum.inl (anchor c₁)) from rfl)).trans (h_inl (anchor c₁) v)
        | inr c₂ =>
          exact (SimpleGraph.Adj.reachable (show T'.Adj (Sum.inr c₁) (Sum.inl (anchor c₁)) from rfl)).trans
            ((h_inl (anchor c₁) (anchor c₂)).trans (SimpleGraph.Adj.reachable (show T'.Adj (Sum.inl (anchor c₂)) (Sum.inr c₂) from rfl)))
    · intro x p hp
      have hno_inr : ∀ c : chords, Sum.inr c ∉ p.support := by
        intro c hmem
        let q := p.rotate (Sum.inr c) hmem
        have hq : q.IsCycle := SimpleGraph.Walk.IsCycle.rotate hmem hp
        cases hq_eq : q with
        | nil => exact hq.ne_nil hq_eq
        | @cons _ y _ h₁ r =>
          rw [hq_eq] at hq
          cases y with
          | inr _ => exact h₁.elim
          | inl u =>
            have hu : u = anchor c := h₁
            cases r with
            | @cons _ z _ h₂ r' =>
              have hfirst_eq : s(Sum.inr c, Sum.inl u) ∈ (Walk.cons h₂ r').edges := by
                have hlast : ∀ {a b : W} (w : T'.Walk a b), b = Sum.inr c → 1 ≤ w.length →
                    s(Sum.inr c, Sum.inl (anchor c)) ∈ w.edges := by
                  intro a b w
                  induction w with
                  | nil => intro _ h; simp at h
                  | @cons a₁ a₂ b' ha₁₂ ws ihw =>
                    intro hb _
                    cases ws with
                    | nil =>
                      subst hb
                      cases a₁ with
                      | inr _ => exact ha₁₂.elim
                      | inl u₁ =>
                        have hu1 : u₁ = anchor c := ha₁₂
                        simp [hu1, Sym2.eq_swap]
                    | cons h' ws' =>
                      exact List.mem_cons_of_mem _ (ihw hb (by simp))
                have := hlast (Walk.cons h₂ r') rfl (by simp)
                rwa [← hu] at this
              have hnod := hq.edges_nodup
              simp only [Walk.edges_cons, List.nodup_cons] at hnod
              exact hnod.1 hfirst_eq
      cases x with
      | inr c => exact hno_inr c p.start_mem_support
      | inl u =>
        have hlift : ∀ {x y : W} (w : T'.Walk x y) (a b : T.verts),
            x = Sum.inl a → y = Sum.inl b →
            (∀ c : chords, Sum.inr c ∉ w.support) →
            ∃ w' : T.coe.Walk a b,
              w'.support.map Sum.inl = w.support ∧
              w'.edges.map (Sym2.map Sum.inl) = w.edges := by
          intro x y w
          induction w with
          | nil =>
            intro a b hx hy _
            have hab : a = b := Sum.inl.inj (hx.symm.trans hy)
            subst hab; subst hx
            exact ⟨Walk.nil, rfl, rfl⟩
          | @cons x y z hxy q ih =>
            intro a b hx hz hno
            cases y with
            | inr c =>
              exfalso
              have : Sum.inr c ∈ (Walk.cons hxy q).support := by
                rw [Walk.support_cons, List.mem_cons]
                exact Or.inr q.start_mem_support
              exact hno c this
            | inl v =>
              have hxy' : T.coe.Adj a v := by rw [hx] at hxy; exact hxy
              obtain ⟨q', hqs, hqe⟩ := ih v b rfl hz (fun c hc => hno c (by simp [hc]))
              refine ⟨Walk.cons hxy' q', ?_, ?_⟩
              · simp [hx, hqs]
              · simp [hx, hqe]
        obtain ⟨p', hps, hpe⟩ := hlift p u u rfl rfl hno_inr
        have hp' : p'.IsCycle := by
          rw [SimpleGraph.Walk.isCycle_def]
          refine ⟨⟨?_⟩, ?_, ?_⟩
          · have hnod : (p'.edges.map (Sym2.map Sum.inl)).Nodup := hpe ▸ hp.edges_nodup
            exact List.Nodup.of_map _ hnod
          · intro hnil
            have h0 : p.edges.length = 0 := by rw [← hpe, hnil]; rfl
            have h3 := hp.three_le_length
            rw [← Walk.length_edges] at h3
            omega
          · have htail : p'.support.tail.map Sum.inl = p.support.tail := by
              rw [List.map_tail, hps]
            have hnod : (p'.support.tail.map Sum.inl).Nodup := htail ▸ hp.support_nodup
            exact List.Nodup.of_map _ hnod
        exact hT_acyc p' hp'
  -- Step C: Bijection between `T'.edgeFinset` and `edgeFinset H`
  let dummyEdge : Sym2 V :=
    s((Classical.choice hT_conn.nonempty).1, (Classical.choice hT_conn.nonempty).1)
  let projEdge : Sym2 W → Sym2 V :=
    Sym2.lift ⟨fun x y => match x, y with
      | Sum.inl u, Sum.inl v => s(u.1, v.1)
      | Sum.inl _, Sum.inr c => c.1
      | Sum.inr c, Sum.inl _ => c.1
      | Sum.inr _, Sum.inr _ => dummyEdge,
      fun x y => by cases x <;> cases y <;> simp [Sym2.eq_swap]⟩
  have hproj_mem : ∀ e' ∈ T'.edgeFinset, projEdge e' ∈ edgeFinset (H : StampedSubgraph G S) := by
    intro e' he'
    rw [SimpleGraph.mem_edgeFinset] at he'
    induction e' using Sym2.ind with
    | _ x y =>
      cases x with
      | inl u =>
        cases y with
        | inl v =>
          have huv : T.Adj u.1 v.1 := he'
          exact mem_edgeFinset.mpr (hT_le.2 huv)
        | inr c =>
          simp only [projEdge, Sym2.lift_mk]
          exact mem_edgeFinset.mpr ((Set.Finite.mem_toFinset _).mp c.2).1
      | inr c =>
        cases y with
        | inl v =>
          simp only [projEdge, Sym2.lift_mk]
          exact mem_edgeFinset.mpr ((Set.Finite.mem_toFinset _).mp c.2).1
        | inr c' => exact False.elim he'
  have hproj_inj : Set.InjOn projEdge (T'.edgeFinset : Set (Sym2 W)) := by
    intro e₁ he₁ e₂ he₂ heq
    rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at he₁ he₂
    induction e₁ using Sym2.ind with
    | _ x₁ y₁ =>
      induction e₂ using Sym2.ind with
      | _ x₂ y₂ =>
        cases x₁ with
        | inl u₁ =>
          cases y₁ with
          | inl v₁ =>
            have hT1 : s(u₁.1, v₁.1) ∈ T.edgeSet := he₁
            cases x₂ with
            | inl u₂ =>
              cases y₂ with
              | inl v₂ =>
                simp only [projEdge, Sym2.lift_mk, Sym2.eq_iff] at heq
                rw [Sym2.eq_iff]
                rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
                · exact Or.inl ⟨congrArg Sum.inl (Subtype.ext ha), congrArg Sum.inl (Subtype.ext hb)⟩
                · exact Or.inr ⟨congrArg Sum.inl (Subtype.ext ha), congrArg Sum.inl (Subtype.ext hb)⟩
              | inr c₂ =>
                simp only [projEdge, Sym2.lift_mk] at heq
                exact absurd (heq ▸ hT1) ((Set.Finite.mem_toFinset _).mp c₂.2).2
            | inr c₂ =>
              cases y₂ with
              | inl v₂ =>
                simp only [projEdge, Sym2.lift_mk] at heq
                exact absurd (heq ▸ hT1) ((Set.Finite.mem_toFinset _).mp c₂.2).2
              | inr _ => exact False.elim he₂
          | inr c₁ =>
            have hu1 : u₁ = anchor c₁ := he₁
            cases x₂ with
            | inl u₂ =>
              cases y₂ with
              | inl v₂ =>
                have hT2 : s(u₂.1, v₂.1) ∈ T.edgeSet := he₂
                simp only [projEdge, Sym2.lift_mk] at heq
                exact absurd (heq.symm ▸ hT2) ((Set.Finite.mem_toFinset _).mp c₁.2).2
              | inr c₂ =>
                have hu2 : u₂ = anchor c₂ := he₂
                simp only [projEdge, Sym2.lift_mk] at heq
                have hc : c₁ = c₂ := Subtype.ext heq
                subst hc; rw [hu1, hu2]
            | inr c₂ =>
              cases y₂ with
              | inl v₂ =>
                have hv2 : v₂ = anchor c₂ := he₂
                simp only [projEdge, Sym2.lift_mk] at heq
                have hc : c₁ = c₂ := Subtype.ext heq
                subst hc; rw [hu1, hv2, Sym2.eq_swap]
              | inr _ => exact False.elim he₂
        | inr c₁ =>
          cases y₁ with
          | inl v₁ =>
            have hv1 : v₁ = anchor c₁ := he₁
            cases x₂ with
            | inl u₂ =>
              cases y₂ with
              | inl v₂ =>
                have hT2 : s(u₂.1, v₂.1) ∈ T.edgeSet := he₂
                simp only [projEdge, Sym2.lift_mk] at heq
                exact absurd (heq.symm ▸ hT2) ((Set.Finite.mem_toFinset _).mp c₁.2).2
              | inr c₂ =>
                have hu2 : u₂ = anchor c₂ := he₂
                simp only [projEdge, Sym2.lift_mk] at heq
                have hc : c₁ = c₂ := Subtype.ext heq
                subst hc; rw [hv1, hu2, Sym2.eq_swap]
            | inr c₂ =>
              cases y₂ with
              | inl v₂ =>
                have hv2 : v₂ = anchor c₂ := he₂
                simp only [projEdge, Sym2.lift_mk] at heq
                have hc : c₁ = c₂ := Subtype.ext heq
                subst hc; rw [hv1, hv2]
              | inr _ => exact False.elim he₂
          | inr _ => exact False.elim he₁
  have hproj_img : T'.edgeFinset.image projEdge = edgeFinset (H : StampedSubgraph G S) := by
    apply Finset.Subset.antisymm
    · intro e he
      rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
      exact hproj_mem e' he'
    · intro e he
      have heH : e ∈ H.1.sub.edgeSet := mem_edgeFinset.mp he
      by_cases hTmem : e ∈ T.edgeSet
      · induction e using Sym2.ind with
        | _ a b =>
          have hab : T.Adj a b := hTmem
          refine Finset.mem_image.mpr ⟨s(Sum.inl ⟨a, T.edge_vert hab⟩, Sum.inl ⟨b, T.edge_vert hab.symm⟩),
            ?_, rfl⟩
          rw [SimpleGraph.mem_edgeFinset]
          exact hab
      · let c : chords := ⟨e, (Set.Finite.mem_toFinset _).mpr ⟨heH, hTmem⟩⟩
        refine Finset.mem_image.mpr ⟨s(Sum.inl (anchor c), Sum.inr c), ?_, rfl⟩
        rw [SimpleGraph.mem_edgeFinset]
        exact rfl
  have hsum_T' : ∑ e' ∈ T'.edgeFinset, μ (projEdge e') = d := by
    rw [← Finset.sum_image (fun a ha b hb h => hproj_inj ha hb h), hproj_img]
  -- Step D: Directed branch masses on `T'`
  let edgeInBranch (v w : W) (e' : Sym2 W) : Prop :=
    e' ∈ T'.edgeFinset ∧ (e' = s(v, w) ∨ ∀ z ∈ e', z ∈ treeBranch T' v w)
  let branchEdges (v w : W) : Finset (Sym2 W) :=
    T'.edgeFinset.filter fun e' => e' = s(v, w) ∨ ∀ z ∈ e', z ∈ treeBranch T' v w
  let m : W → W → ℝ := fun v w => ∑ e' ∈ branchEdges v w, μ (projEdge e')
  have hμ'_0 : ∀ e' ∈ T'.edgeFinset, 0 ≤ μ (projEdge e') := fun e' he' => hμ0 _ (hproj_mem e' he')
  have hμ'_1 : ∀ e' ∈ T'.edgeFinset, μ (projEdge e') ≤ 1 := fun e' he' => hμ1 _ (hproj_mem e' he')
  -- For any edge `e' ∈ T'.edgeFinset` and any adjacent pair `T'.Adj v w`,
  -- `e' ∈ branchEdges v w ∨ e' ∈ branchEdges w v`, and their intersection is `{s(v, w)}`!
  have hbranch_union : ∀ v w, T'.Adj v w →
      branchEdges v w ∪ branchEdges w v = T'.edgeFinset := by
    intro v w hvw
    ext e'
    simp only [branchEdges, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro he'
      by_cases hEq : e' = s(v, w)
      · exact Or.inl ⟨he', Or.inl hEq⟩
      · have hpart := treeBranch_adj_disjoint_and_union T' hT'_tree hvw
        induction e' using Sym2.ind with
        | _ a b =>
          have hab : T'.Adj a b := SimpleGraph.mem_edgeFinset.mp he'
          have hnot_cross : ¬ (a ∈ treeBranch T' v w ∧ b ∈ treeBranch T' w v) := by
            intro ⟨ha, hb⟩
            have hab_del : (T'.deleteEdges {s(v, w)}).Adj a b := by
              rw [SimpleGraph.deleteEdges_adj]
              exact ⟨hab, by simpa using hEq⟩
            have ha' : a ∈ ((T'.deleteEdges {s(v, w)}).connectedComponentMk w).supp := by
              rwa [← treeBranch_eq_edgeCutSide T' hT'_tree hvw]
            have hb' : b ∈ ((T'.deleteEdges {s(v, w)}).connectedComponentMk v).supp := by
              have h := treeBranch_eq_edgeCutSide T' hT'_tree hvw.symm
              rw [Sym2.eq_swap] at h
              rwa [← h]
            have hsame : b ∈ ((T'.deleteEdges {s(v, w)}).connectedComponentMk w).supp := by
              rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at ha' ⊢
              exact (SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable hab_del)).symm.trans ha'
            exact Set.disjoint_left.mp hpart.1
              ((treeBranch_eq_edgeCutSide T' hT'_tree hvw).symm ▸ hsame) hb
          have hnot_cross' : ¬ (b ∈ treeBranch T' v w ∧ a ∈ treeBranch T' w v) := by
            intro ⟨hb, ha⟩
            have hba_del : (T'.deleteEdges {s(v, w)}).Adj b a := by
              rw [SimpleGraph.deleteEdges_adj]
              exact ⟨hab.symm, by rw [Set.mem_singleton_iff, Sym2.eq_swap]; exact fun h => hEq h⟩
            have hb' : b ∈ ((T'.deleteEdges {s(v, w)}).connectedComponentMk w).supp := by
              rwa [← treeBranch_eq_edgeCutSide T' hT'_tree hvw]
            have hsame : a ∈ ((T'.deleteEdges {s(v, w)}).connectedComponentMk w).supp := by
              rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hb' ⊢
              exact (SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable hba_del)).symm.trans hb'
            exact Set.disjoint_left.mp hpart.1
              ((treeBranch_eq_edgeCutSide T' hT'_tree hvw).symm ▸ hsame) ha
          have ha_cov : a ∈ treeBranch T' v w ∨ a ∈ treeBranch T' w v := by
            have : a ∈ treeBranch T' v w ∪ treeBranch T' w v := by rw [hpart.2]; trivial
            exact this
          have hb_cov : b ∈ treeBranch T' v w ∨ b ∈ treeBranch T' w v := by
            have : b ∈ treeBranch T' v w ∪ treeBranch T' w v := by rw [hpart.2]; trivial
            exact this
          rcases ha_cov with ha | ha <;> rcases hb_cov with hb | hb
          · exact Or.inl ⟨he', Or.inr fun z hz => by
              simp only [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption⟩
          · exact absurd ⟨ha, hb⟩ hnot_cross
          · exact absurd ⟨hb, ha⟩ hnot_cross'
          · exact Or.inr ⟨he', Or.inr fun z hz => by
              simp only [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption⟩
  have hbranch_inter : ∀ v w, T'.Adj v w →
      branchEdges v w ∩ branchEdges w v = {s(v, w)} := by
    intro v w hvw
    have hpart := treeBranch_adj_disjoint_and_union T' hT'_tree hvw
    ext e'
    simp only [branchEdges, Finset.mem_inter, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
      rcases h1 with rfl | h1'
      · rfl
      · rcases h2 with heq | h2'
        · rw [heq, Sym2.eq_swap]
        · exfalso
          induction e' using Sym2.ind with
          | _ a b =>
            exact Set.disjoint_left.mp hpart.1 (h1' a (by simp)) (h2' a (by simp))
    · rintro rfl
      exact ⟨⟨SimpleGraph.mem_edgeFinset.mpr hvw, Or.inl rfl⟩,
        ⟨SimpleGraph.mem_edgeFinset.mpr hvw, Or.inl Sym2.eq_swap⟩⟩
  have hm_sum_pair : ∀ v w, T'.Adj v w → m v w + m w v ≤ 6 * (d / 4) := by
    intro v w hvw
    have h := Finset.sum_union_inter (s₁ := branchEdges v w) (s₂ := branchEdges w v)
      (f := fun e' => μ (projEdge e'))
    rw [hbranch_union v w hvw, hbranch_inter v w hvw, Finset.sum_singleton, hsum_T'] at h
    have hle1 : μ (projEdge s(v, w)) ≤ 1 := hμ'_1 s(v, w) (SimpleGraph.mem_edgeFinset.mpr hvw)
    change d + μ (projEdge s(v, w)) = m v w + m w v at h
    linarith
  -- Step E: Find a centroid `v₀` via `tree_no_all_outgoing` (from `Rank.lean`)
  have hno_all := tree_no_all_outgoing (Fintype.card W) T' rfl hT'_tree m (d / 4) hm_sum_pair
  push Not at hno_all
  obtain ⟨v₀, hv₀⟩ := hno_all
  -- Show `∑ w ∈ T'.neighborFinset v₀, m v₀ w = d`
  have hstar_disj : Set.PairwiseDisjoint (T'.neighborFinset v₀ : Set W) (branchEdges v₀) := by
    intro w₁ hw₁ w₂ hw₂ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro e' he₁ he₂
    simp only [branchEdges, Finset.mem_filter] at he₁ he₂
    have hvw₁ : T'.Adj v₀ w₁ := (T'.mem_neighborFinset v₀ w₁).mp hw₁
    have hvw₂ : T'.Adj v₀ w₂ := (T'.mem_neighborFinset v₀ w₂).mp hw₂
    have hdisj := (treeBranch_pairwise_disjoint_and_cover T' hT'_tree v₀).1 hvw₁ hvw₂ hne
    rcases he₁.2 with rfl | h1
    · rcases he₂.2 with heq | h2
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, rfl⟩ | ⟨hvw', _⟩
        · exact hne rfl
        · exact hvw₂.ne hvw'
      · exact not_mem_treeBranch_of_adj T' hvw₂ (h2 v₀ (by simp))
    · rcases he₂.2 with rfl | h2
      · exact not_mem_treeBranch_of_adj T' hvw₁ (h1 v₀ (by simp))
      · induction e' using Sym2.ind with
        | _ a b => exact Set.disjoint_left.mp hdisj (h1 a (by simp)) (h2 a (by simp))
  have hstar_cover : (T'.neighborFinset v₀).biUnion (branchEdges v₀) = T'.edgeFinset := by
    ext e'
    simp only [Finset.mem_biUnion, branchEdges, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, he', _⟩; exact he'
    · intro he'
      induction e' using Sym2.ind with
      | _ a b =>
        have hab : T'.Adj a b := SimpleGraph.mem_edgeFinset.mp he'
        by_cases hav : a = v₀
        · subst hav
          exact ⟨b, (T'.mem_neighborFinset _ _).mpr hab, he', Or.inl rfl⟩
        · by_cases hbv : b = v₀
          · subst hbv
            exact ⟨a, (T'.mem_neighborFinset _ _).mpr hab.symm, he', Or.inl Sym2.eq_swap⟩
          · obtain ⟨w, hvw, haw⟩ := (treeBranch_pairwise_disjoint_and_cover T' hT'_tree v₀).2 a hav
            have hbw : b ∈ treeBranch T' v₀ w := by
              rw [mem_treeBranch_iff] at haw ⊢
              exact haw.trans (SimpleGraph.Adj.reachable
                (SimpleGraph.deleteIncidenceSet_adj.mpr ⟨hab, hav, hbv⟩))
            refine ⟨w, (T'.mem_neighborFinset _ _).mpr hvw, he', Or.inr fun z hz => ?_⟩
            simp only [Sym2.mem_iff] at hz
            rcases hz with rfl | rfl <;> assumption
  have hm_star : ∑ w ∈ T'.neighborFinset v₀, m v₀ w = d := by
    change ∑ w ∈ T'.neighborFinset v₀, ∑ e' ∈ branchEdges v₀ w, μ (projEdge e') = d
    rw [← Finset.sum_biUnion hstar_disj, hstar_cover, hsum_T']
  -- Step F: Select `U ⊆ T'.neighborFinset v₀` via `exists_branch_subset` (from `Rank.lean`)
  have hm_nonneg : ∀ w ∈ T'.neighborFinset v₀, 0 ≤ m v₀ w := fun w _ =>
    Finset.sum_nonneg fun e' he' => hμ'_0 e' (Finset.mem_filter.mp he').1
  have hm_le3 : ∀ w ∈ T'.neighborFinset v₀, m v₀ w ≤ 3 * (d / 4) := fun w hw =>
    hv₀ w ((T'.mem_neighborFinset v₀ w).mp hw)
  obtain ⟨U, hUsub, hU_ge, _, hU_compl_ge⟩ :=
    exists_branch_subset (T'.neighborFinset v₀) (m v₀) (by linarith : (0 : ℝ) < d / 4)
      hm_nonneg (by linarith) hm_le3
  -- Note `v₀` cannot be `Sum.inr c`, because `Sum.inr c` has only 1 neighbor `Sum.inl (anchor c)`
  -- whose branch mass would equal `d > 3 * (d / 4)`!
  have hv₀_inl : ∃ u₀ : T.verts, v₀ = Sum.inl u₀ := by
    cases h : v₀ with
    | inl u₀ => exact ⟨u₀, rfl⟩
    | inr c =>
      exfalso
      have hnb : T'.neighborFinset (Sum.inr c) = {Sum.inl (anchor c)} := by
        ext z
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        cases z with
        | inl u => change u = anchor c ↔ Sum.inl u = Sum.inl (anchor c); simp
        | inr c' => change False ↔ Sum.inr c' = Sum.inl (anchor c); simp
      rw [h] at hm_star hm_le3
      rw [hnb, Finset.sum_singleton] at hm_star
      have hle := hm_le3 (Sum.inl (anchor c)) (by rw [hnb]; simp)
      linarith
  obtain ⟨u₀, hv₀_eq⟩ := hv₀_inl
  subst hv₀_eq
  -- Step G: Build `H₁` and `H₂` from `U` and `T'.neighborFinset (Sum.inl u₀) \ U`
  let mkPart : ∀ (U' : Finset W), U' ⊆ T'.neighborFinset (Sum.inl u₀) →
      ConnStampedSubgraph G S := fun U' hU' =>
    let E' : Finset (Sym2 W) := U'.biUnion (branchEdges (Sum.inl u₀))
    let E : Finset (Sym2 V) := E'.image projEdge
    let sub : G.Subgraph :=
      { verts := {u₀.1} ∪ {v : V | ∃ w : V, s(v, w) ∈ E}
        Adj := fun a b => s(a, b) ∈ E
        adj_sub := fun {a b} hab => by
          have : s(a, b) ∈ edgeFinset (H : StampedSubgraph G S) := by
            rcases Finset.mem_image.mp hab with ⟨e', he', heq⟩
            rw [← heq]
            exact hproj_mem e' (Finset.mem_filter.mp (Finset.mem_biUnion.mp he').choose_spec.2).1
          exact H.1.sub.adj_sub (mem_edgeFinset.mp this)
        edge_vert := fun {a b} hab => Or.inr ⟨b, hab⟩
        symm := ⟨fun _ _ hab => by rwa [Sym2.eq_swap]⟩ }
    let st : StampedSubgraph G S :=
      { sub := sub
        stamp := fun e => if e ∈ E then H.1.stamp e else none
        stamp_support := fun e => by
          have hE_eq : sub.edgeSet = (E : Set (Sym2 V)) := by
            ext e'; induction e' using Sym2.ind with | _ a b => rfl
          rw [hE_eq, Finset.mem_coe]
          by_cases he : e ∈ E
          · simp only [he, ↓reduceIte, iff_true]
            have heH : e ∈ H.1.sub.edgeSet := by
              rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
              exact mem_edgeFinset.mp
                (hproj_mem e' (Finset.mem_filter.mp (Finset.mem_biUnion.mp he').choose_spec.2).1)
            exact (H.1.stamp_support e).mpr heH
          · simp [he] }
    ⟨st, by
      rw [StampedSubgraph.isConnected_iff]
      have hne_sub : Nonempty sub.verts := ⟨⟨u₀.1, Or.inl rfl⟩⟩
      refine ⟨⟨fun x y => ?_⟩⟩
      -- Suffices to show every `v ∈ sub.verts` is reachable from `u₀.1` in `sub.coe`
      have hreach_root : ∀ v (hv : v ∈ sub.verts),
          sub.coe.Reachable ⟨u₀.1, Or.inl rfl⟩ ⟨v, hv⟩ := by
        -- First, every `z ∈ branchSet T' (Sum.inl u₀) U'` of the form `Sum.inl u` is reachable
        -- from `u₀.1` in `sub.coe`!
        have hreach_inl : ∀ u : T.verts, Sum.inl u ∈ branchSet T' (Sum.inl u₀) U' →
            ∃ hu : u.1 ∈ sub.verts, sub.coe.Reachable ⟨u₀.1, Or.inl rfl⟩ ⟨u.1, hu⟩ := by
          intro u huB
          have hconn := branchSet_connected_induce T' hT'_tree (Sum.inl u₀) U' hU'
          obtain ⟨p⟩ := hconn.preconnected ⟨Sum.inl u₀, Or.inl rfl⟩ ⟨Sum.inl u, huB⟩
          -- Every edge of `p` is an edge of `T'` with both endpoints in `branchSet`, hence in `E'`!
          have hp_walk : ∀ {a b : branchSet T' (Sum.inl u₀) U'}
              (q : (T'.induce (branchSet T' (Sum.inl u₀) U')).Walk a b),
              q.IsPath →
              ∀ (ua : T.verts), a.1 = Sum.inl ua →
              ∀ (ub : T.verts), b.1 = Sum.inl ub →
              (∃ hua : ua.1 ∈ sub.verts, sub.coe.Reachable ⟨u₀.1, Or.inl rfl⟩ ⟨ua.1, hua⟩) →
              ∃ hub : ub.1 ∈ sub.verts, sub.coe.Reachable ⟨u₀.1, Or.inl rfl⟩ ⟨ub.1, hub⟩ := by
            intro a b q
            induction q with
            | nil =>
              intro _ ua hua ub hub hreach
              have : ua = ub := Sum.inl.inj (hua.symm.trans hub)
              subst this; exact hreach
            | @cons x y z hxy r ihr =>
              intro hpath ua hua ub hub hreach
              cases hy : y.1 with
              | inl uy =>
                have hxy' : T'.Adj (Sum.inl ua) (Sum.inl uy) := by
                  have : T'.Adj x.1 y.1 := hxy; rwa [hua, hy] at this
                have hmemE' : s(Sum.inl ua, Sum.inl uy) ∈ E' := by
                  have hxB := x.2
                  have hyB := y.2
                  rw [hua] at hxB; rw [hy] at hyB
                  simp only [branchSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion] at hxB hyB
                  rcases hxB with hx0 | ⟨w, hwU', hxw⟩
                  · rcases hyB with hy0 | ⟨w, hwU', hyw⟩
                    · exact absurd (hx0.trans hy0.symm) hxy'.ne
                    · have hvw : T'.Adj (Sum.inl u₀) w := (T'.mem_neighborFinset _ _).mp (hU' hwU')
                      have huy_eq_w : Sum.inl uy = w := by
                        have hxy0 : T'.Adj (Sum.inl u₀) (Sum.inl uy) := hx0 ▸ hxy'
                        by_contra hne
                        have hdisj := (treeBranch_pairwise_disjoint_and_cover T' hT'_tree (Sum.inl u₀)).1
                          hxy0 hvw hne
                        exact Set.disjoint_left.mp hdisj (treeBranch_self T' _ _) hyw
                      refine Finset.mem_biUnion.mpr ⟨w, hwU', Finset.mem_filter.mpr
                        ⟨SimpleGraph.mem_edgeFinset.mpr hxy', Or.inl ?_⟩⟩
                      rw [hx0, huy_eq_w]
                  · rcases hyB with hy0 | ⟨w', hw'U', hyw'⟩
                    · have hvw : T'.Adj (Sum.inl u₀) w := (T'.mem_neighborFinset _ _).mp (hU' hwU')
                      have hua_eq_w : Sum.inl ua = w := by
                        have hyx0 : T'.Adj (Sum.inl u₀) (Sum.inl ua) := (hy0 ▸ hxy').symm
                        by_contra hne
                        have hdisj := (treeBranch_pairwise_disjoint_and_cover T' hT'_tree (Sum.inl u₀)).1
                          hyx0 hvw hne
                        exact Set.disjoint_left.mp hdisj (treeBranch_self T' _ _) hxw
                      refine Finset.mem_biUnion.mpr ⟨w, hwU', Finset.mem_filter.mpr
                        ⟨SimpleGraph.mem_edgeFinset.mpr hxy', Or.inl ?_⟩⟩
                      rw [hy0, hua_eq_w, Sym2.eq_swap]
                    · have hyw : Sum.inl uy ∈ treeBranch T' (Sum.inl u₀) w := by
                        have hne_x : Sum.inl ua ≠ Sum.inl u₀ := fun h =>
                          not_mem_treeBranch_of_adj T' ((T'.mem_neighborFinset _ _).mp (hU' hwU')) (h ▸ hxw)
                        have hne_y : Sum.inl uy ≠ Sum.inl u₀ := fun h =>
                          not_mem_treeBranch_of_adj T' ((T'.mem_neighborFinset _ _).mp (hU' hw'U')) (h ▸ hyw')
                        rw [mem_treeBranch_iff] at hxw ⊢
                        exact hxw.trans (SimpleGraph.Adj.reachable
                          (SimpleGraph.deleteIncidenceSet_adj.mpr ⟨hxy', hne_x, hne_y⟩))
                      refine Finset.mem_biUnion.mpr ⟨w, hwU', Finset.mem_filter.mpr
                        ⟨SimpleGraph.mem_edgeFinset.mpr hxy', Or.inr fun t ht => ?_⟩⟩
                      simp only [Sym2.mem_iff] at ht
                      rcases ht with rfl | rfl <;> assumption
                have hmemE : s(ua.1, uy.1) ∈ E := Finset.mem_image.mpr ⟨s(Sum.inl ua, Sum.inl uy), hmemE', rfl⟩
                obtain ⟨hua_sub, hra⟩ := hreach
                have huy_sub : uy.1 ∈ sub.verts := Or.inr ⟨ua.1, by rwa [Sym2.eq_swap]⟩
                exact ihr hpath.of_cons uy hy ub hub ⟨huy_sub, hra.trans (SimpleGraph.Adj.reachable hmemE)⟩
              | inr c =>
                exfalso
                have hua_anc : ua = anchor c := by
                  have : T'.Adj x.1 y.1 := hxy; rwa [hua, hy] at this
                cases r with
                | nil => exact absurd (hy.symm.trans hub) (by simp)
                | @cons _ y2 _ hy2 r' =>
                  cases hy2' : y2.1 with
                  | inr c2 =>
                    have : T'.Adj y.1 y2.1 := hy2; rw [hy, hy2'] at this; exact this.elim
                  | inl uy2 =>
                    have huy2_anc : uy2 = anchor c := by
                      have : T'.Adj y.1 y2.1 := hy2; rwa [hy, hy2'] at this
                    have hx_eq_y2 : x = y2 := Subtype.ext (by rw [hua, hy2', hua_anc, huy2_anc])
                    have hnod := hpath.support_nodup
                    simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnod
                    exact hnod.1.2 (hx_eq_y2 ▸ r'.start_mem_support)
          exact hp_walk p.bypass p.bypass_isPath u₀ rfl u rfl ⟨Or.inl rfl, SimpleGraph.Reachable.refl _⟩
        intro v hv
        rcases hv with rfl | ⟨w, hvwE⟩
        · exact SimpleGraph.Reachable.refl _
        · rcases Finset.mem_image.mp hvwE with ⟨e', he', hproj⟩
          have he'T : e' ∈ T'.edgeFinset := (Finset.mem_filter.mp (Finset.mem_biUnion.mp he').choose_spec.2).1
          obtain ⟨wb, hwbU', he'wb⟩ := Finset.mem_biUnion.mp he'
          have hwb_in : ∀ z ∈ e', z ∈ branchSet T' (Sum.inl u₀) U' := by
            intro z hz
            rcases (Finset.mem_filter.mp he'wb).2 with rfl | hbr
            · simp only [Sym2.mem_iff] at hz
              rcases hz with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Set.mem_biUnion hwbU' (treeBranch_self T' _ _))
            · exact Or.inr (Set.mem_biUnion hwbU' (hbr z hz))
          induction e' using Sym2.ind with
          | _ a b =>
            cases a with
            | inl ua =>
              cases b with
              | inl ub =>
                simp only [projEdge, Sym2.lift_mk, Sym2.eq_iff] at hproj
                obtain ⟨hua_sub, hra⟩ := hreach_inl ua (hwb_in _ (by simp))
                rcases hproj with ⟨rfl, rfl⟩ | ⟨hv_eq, hw_eq⟩
                · exact hra
                · have hvwE' : s(ub.1, ua.1) ∈ E := by rwa [← hw_eq, ← hv_eq] at hvwE
                  have hadj : sub.coe.Adj ⟨ua.1, hua_sub⟩ ⟨v, Or.inr ⟨w, hvwE⟩⟩ := by
                    show s(ua.1, v) ∈ E; rw [hv_eq, Sym2.eq_swap]; exact hvwE
                  exact hra.trans (SimpleGraph.Adj.reachable hadj)
              | inr c =>
                have hua_anc : ua = anchor c := SimpleGraph.mem_edgeFinset.mp he'T
                simp only [projEdge, Sym2.lift_mk] at hproj
                obtain ⟨hua_sub, hra⟩ := hreach_inl ua (hwb_in _ (by simp))
                have huamem : ua.1 ∈ s(v, w) := by rw [← hproj, hua_anc]; exact hanchor_mem c
                simp only [Sym2.mem_iff] at huamem
                rcases huamem with h1 | h2
                · cases h1; exact hra
                · cases h2
                  exact hra.trans (SimpleGraph.Adj.reachable (show sub.coe.Adj ⟨ua.1, hua_sub⟩ ⟨v, Or.inr ⟨ua.1, hvwE⟩⟩ from by
                    show s(ua.1, v) ∈ E; rwa [Sym2.eq_swap]))
            | inr c =>
              cases b with
              | inl ub =>
                have hub_anc : ub = anchor c := SimpleGraph.mem_edgeFinset.mp he'T
                simp only [projEdge, Sym2.lift_mk] at hproj
                obtain ⟨hub_sub, hrb⟩ := hreach_inl ub (hwb_in _ (by simp))
                have hubmem : ub.1 ∈ s(v, w) := by rw [← hproj, hub_anc]; exact hanchor_mem c
                simp only [Sym2.mem_iff] at hubmem
                rcases hubmem with h1 | h2
                · cases h1; exact hrb
                · cases h2
                  exact hrb.trans (SimpleGraph.Adj.reachable (show sub.coe.Adj ⟨ub.1, hub_sub⟩ ⟨v, Or.inr ⟨ub.1, hvwE⟩⟩ from by
                    show s(ub.1, v) ∈ E; rwa [Sym2.eq_swap]))
              | inr _ => exact False.elim (SimpleGraph.mem_edgeFinset.mp he'T)
      exact (hreach_root x.1 x.2).symm.trans (hreach_root y.1 y.2)⟩
  -- Properties of `mkPart`
  have hmk_edges : ∀ U' (hU' : U' ⊆ T'.neighborFinset (Sum.inl u₀)),
      edgeFinset (mkPart U' hU' : StampedSubgraph G S) =
        (U'.biUnion (branchEdges (Sum.inl u₀))).image projEdge := by
    intro U' hU'
    ext e
    rw [mem_edgeFinset]
    induction e using Sym2.ind with | _ a b => rfl
  have hmk_le : ∀ U' (hU' : U' ⊆ T'.neighborFinset (Sum.inl u₀)),
      (mkPart U' hU' : StampedSubgraph G S) ≤ H := by
    intro U' hU'
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro v hv
      rcases hv with rfl | ⟨w, hvwE⟩
      · rw [← hT_verts]; exact u₀.2
      · rcases Finset.mem_image.mp hvwE with ⟨e', he', hproj⟩
        have heH : s(v, w) ∈ H.1.sub.edgeSet := mem_edgeFinset.mp
          (hproj ▸ hproj_mem e' (Finset.mem_filter.mp (Finset.mem_biUnion.mp he').choose_spec.2).1)
        exact H.1.sub.edge_vert heH
    · intro a b hab
      rcases Finset.mem_image.mp hab with ⟨e', he', hproj⟩
      exact mem_edgeFinset.mp
        (hproj ▸ hproj_mem e' (Finset.mem_filter.mp (Finset.mem_biUnion.mp he').choose_spec.2).1)
    · intro e he
      change (if e ∈ (U'.biUnion (branchEdges (Sum.inl u₀))).image projEdge then H.1.stamp e else none) ≠ none at he
      by_cases hmem : e ∈ (U'.biUnion (branchEdges (Sum.inl u₀))).image projEdge
      · change H.1.stamp e = if e ∈ (U'.biUnion (branchEdges (Sum.inl u₀))).image projEdge then H.1.stamp e else none
        simp [hmem]
      · simp [hmem] at he
  have hmk_mass : ∀ U' (hU' : U' ⊆ T'.neighborFinset (Sum.inl u₀)),
      ∑ e ∈ edgeFinset (mkPart U' hU' : StampedSubgraph G S), μ e = ∑ w ∈ U', m (Sum.inl u₀) w := by
    intro U' hU'
    rw [hmk_edges U' hU']
    have hsubT : U'.biUnion (branchEdges (Sum.inl u₀)) ⊆ T'.edgeFinset := by
      intro e' he'
      obtain ⟨_, _, he'b⟩ := Finset.mem_biUnion.mp he'
      exact (Finset.mem_filter.mp he'b).1
    rw [Finset.sum_image (fun a ha b hb h => hproj_inj (hsubT ha) (hsubT hb) h)]
    rw [Finset.sum_biUnion (fun w₁ hw₁ w₂ hw₂ hne => hstar_disj (hU' hw₁) (hU' hw₂) hne)]
  refine ⟨mkPart U hUsub, mkPart (T'.neighborFinset (Sum.inl u₀) \ U) Finset.sdiff_subset,
    hmk_le U hUsub, hmk_le _ Finset.sdiff_subset, ?_, ?_, ?_, ?_⟩
  · -- Disjoint edge sets
    rw [hmk_edges U hUsub, hmk_edges _ Finset.sdiff_subset, Finset.disjoint_left]
    intro e he₁ he₂
    rcases Finset.mem_image.mp he₁ with ⟨e₁, he₁', rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨e₂, he₂', heq⟩
    obtain ⟨w₁, hw₁, he₁b⟩ := Finset.mem_biUnion.mp he₁'
    obtain ⟨w₂, hw₂, he₂b⟩ := Finset.mem_biUnion.mp he₂'
    have he₁T : e₁ ∈ T'.edgeFinset := (Finset.mem_filter.mp he₁b).1
    have he₂T : e₂ ∈ T'.edgeFinset := (Finset.mem_filter.mp he₂b).1
    have hEq : e₁ = e₂ := hproj_inj he₁T he₂T heq.symm
    subst hEq
    have hne : w₁ ≠ w₂ := fun h => (Finset.mem_sdiff.mp hw₂).2 (h ▸ hw₁)
    exact Finset.disjoint_left.mp (hstar_disj (hUsub hw₁) (Finset.mem_sdiff.mp hw₂).1 hne) he₁b he₂b
  · -- Union of edge sets equals `edgeFinset H`
    rw [hmk_edges U hUsub, hmk_edges _ Finset.sdiff_subset, ← Finset.image_union, ← Finset.union_biUnion,
      Finset.union_sdiff_of_subset hUsub, hstar_cover, hproj_img]
  · rw [hmk_mass U hUsub]; exact hU_ge
  · rw [hmk_mass _ Finset.sdiff_subset]; exact hU_compl_ge

/-- Lemma `l:tails` of Section 2.8:
If `Z_g ≤ N^2` for all `0 ≤ g ≤ R`, `1 / (c * L) ≤ 1`, `2 / B ≤ 1`, `D ≥ 100`, and `N ≥ 1`, then
`∑_{g(H) ≤ R, d(H) ≥ D} P(H) ≤ (R + 1)^2 * N^{4 - D^2 / 100}`. -/
theorem lemma_2_8_tails
    (F : Finset (Sym2 V))
    {M c B N : ℝ} (hM : 0 < M) (hc : 0 < c) (hB : 0 < B) (hN : 1 < N)
    (hcL : 1 / (c * Real.log N) ≤ 1) (hB2 : 2 / B ≤ 1)
    (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e) {m : ℕ}
    (wl : Sym2 V → Fin m → ℝ) (hwl : ∀ e l, 0 ≤ wl e l)
    (R : ℕ) (D : ℝ) (hD : 100 ≤ D)
    (hZ : ∀ j ≤ R,
      rankSum F (weightP (G := G) M c B (Real.log N) w wl) j ≤ N ^ (2 : ℝ)) :
    (∑ H : ConnStampedSubgraph G (Fin m),
      if stampedRank F (H : StampedSubgraph G (Fin m)) ≤ R ∧
         D ≤ graphSizeD c B (Real.log N) (H : StampedSubgraph G (Fin m))
      then weightP (G := G) M c B (Real.log N) w wl H else 0)
      ≤ ((R : ℝ) + 1) ^ 2 * N ^ (4 - D ^ 2 / 100) := by
  let L := Real.log N
  have hNpos : 0 < N := lt_trans zero_lt_one hN
  have hLpos : 0 < L := Real.log_pos hN
  let W := weightP (G := G) M c B L w wl
  have hW0 : ∀ H, 0 ≤ W H := fun H => weightP_nonneg M c B L w wl hwl H
  -- For each `H` in the tail set `Tail`, produce a pair `(H₁, H₂)` in `Low × Low` with
  -- `W H ≤ N^(-D^2 / 8) * W H₁ * W H₂` and `H` uniquely determined by `(H₁, H₂)`.
  let Tail : Finset (ConnStampedSubgraph G (Fin m)) :=
    Finset.univ.filter fun H =>
      stampedRank F (H : StampedSubgraph G (Fin m)) ≤ R ∧
      D ≤ graphSizeD c B L (H : StampedSubgraph G (Fin m))
  let Low : Finset (ConnStampedSubgraph G (Fin m)) :=
    Finset.univ.filter fun H => stampedRank F (H : StampedSubgraph G (Fin m)) ≤ R
  have hsplit_H : ∀ H ∈ Tail, ∃ p : ConnStampedSubgraph G (Fin m) × ConnStampedSubgraph G (Fin m),
      p.1 ∈ Low ∧ p.2 ∈ Low ∧
      (p.1 : StampedSubgraph G (Fin m)) ≤ H ∧ (p.2 : StampedSubgraph G (Fin m)) ≤ H ∧
      edgeFinset (H : StampedSubgraph G (Fin m)) =
        edgeFinset (p.1 : StampedSubgraph G (Fin m)) ∪ edgeFinset (p.2 : StampedSubgraph G (Fin m)) ∧
      W H ≤ N ^ (-(D ^ 2 / 8)) * (W p.1 * W p.2) := by
    intro H hH
    have hH' := (Finset.mem_filter.mp hH).2
    let xH : ℝ := (edgeCount (H : StampedSubgraph G (Fin m)) : ℝ) / (c * L)
    let yH : ℝ := stampVariation (H : StampedSubgraph G (Fin m)) / B
    obtain ⟨a_u, ha_bd, _, hsum_u, halloc_u⟩ :=
      stampVariation_edge_allocation (H : StampedSubgraph G (Fin m))
    let μx : Sym2 V → ℝ := fun _ => 1 / (c * L)
    let μy : Sym2 V → ℝ := fun e => a_u e / B
    have hsum_x : ∑ e ∈ edgeFinset (H : StampedSubgraph G (Fin m)), μx e = xH := by
      simp only [μx, Finset.sum_const, nsmul_eq_mul, xH, edgeCount_eq_card_edgeFinset]
      ring
    have hsum_y : ∑ e ∈ edgeFinset (H : StampedSubgraph G (Fin m)), μy e = yH := by
      simp only [μy, ← Finset.sum_div, hsum_u, yH]
    -- Choose the coordinate attaining `max xH yH ≥ D ≥ 100`
    have hchosen : ∃ μ : Sym2 V → ℝ,
        (∀ e ∈ edgeFinset (H : StampedSubgraph G (Fin m)), 0 ≤ μ e ∧ μ e ≤ 1) ∧
        100 ≤ ∑ e ∈ edgeFinset (H : StampedSubgraph G (Fin m)), μ e ∧
        (∀ H₁ H₂ : ConnStampedSubgraph G (Fin m),
          (H₁ : StampedSubgraph G (Fin m)) ≤ H → (H₂ : StampedSubgraph G (Fin m)) ≤ H →
          Disjoint (edgeFinset (H₁ : StampedSubgraph G (Fin m))) (edgeFinset (H₂ : StampedSubgraph G (Fin m))) →
          edgeFinset (H : StampedSubgraph G (Fin m)) =
            edgeFinset (H₁ : StampedSubgraph G (Fin m)) ∪ edgeFinset (H₂ : StampedSubgraph G (Fin m)) →
          (∑ e ∈ edgeFinset (H : StampedSubgraph G (Fin m)), μ e) / 4 ≤
            ∑ e ∈ edgeFinset (H₁ : StampedSubgraph G (Fin m)), μ e →
          (∑ e ∈ edgeFinset (H : StampedSubgraph G (Fin m)), μ e) / 4 ≤
            ∑ e ∈ edgeFinset (H₂ : StampedSubgraph G (Fin m)), μ e →
          L * D ^ 2 / 8 ≤
            penaltyS c B L (H : StampedSubgraph G (Fin m)) -
              penaltyS c B L (H₁ : StampedSubgraph G (Fin m)) -
              penaltyS c B L (H₂ : StampedSubgraph G (Fin m))) := by
      have hpen_eq : ∀ K : StampedSubgraph G (Fin m),
          penaltyS c B L K = L * (((edgeCount K : ℝ) / (c * L)) ^ 2 + (stampVariation K / B) ^ 2) := by
        intro K; unfold penaltyS; field_simp [hc.ne', hB.ne', hLpos.ne']
      have hcoord_le : ∀ (H₁ H₂ : ConnStampedSubgraph G (Fin m)),
          (H₁ : StampedSubgraph G (Fin m)) ≤ H → (H₂ : StampedSubgraph G (Fin m)) ≤ H →
          Disjoint (edgeFinset (H₁ : StampedSubgraph G (Fin m))) (edgeFinset (H₂ : StampedSubgraph G (Fin m))) →
          edgeFinset (H : StampedSubgraph G (Fin m)) =
            edgeFinset (H₁ : StampedSubgraph G (Fin m)) ∪ edgeFinset (H₂ : StampedSubgraph G (Fin m)) →
          let x1 := ∑ e ∈ edgeFinset (H₁ : StampedSubgraph G (Fin m)), μx e
          let x2 := ∑ e ∈ edgeFinset (H₂ : StampedSubgraph G (Fin m)), μx e
          let y1 := ∑ e ∈ edgeFinset (H₁ : StampedSubgraph G (Fin m)), μy e
          let y2 := ∑ e ∈ edgeFinset (H₂ : StampedSubgraph G (Fin m)), μy e
          x1 + x2 = xH ∧ y1 + y2 = yH ∧
          0 ≤ x1 ∧ 0 ≤ x2 ∧ 0 ≤ y1 ∧ 0 ≤ y2 ∧
          L * ((xH ^ 2 - x1 ^ 2 - x2 ^ 2) + (yH ^ 2 - y1 ^ 2 - y2 ^ 2)) ≤
            penaltyS c B L (H : StampedSubgraph G (Fin m)) -
              penaltyS c B L (H₁ : StampedSubgraph G (Fin m)) -
              penaltyS c B L (H₂ : StampedSubgraph G (Fin m)) := by
        intro H₁ H₂ h1H h2H hdisj hunion
        dsimp only
        have hxsum : ∑ e ∈ edgeFinset (H₁ : StampedSubgraph G (Fin m)), μx e +
            ∑ e ∈ edgeFinset (H₂ : StampedSubgraph G (Fin m)), μx e = xH := by
          rw [← Finset.sum_union hdisj, ← hunion, hsum_x]
        have hysum : ∑ e ∈ edgeFinset (H₁ : StampedSubgraph G (Fin m)), μy e +
            ∑ e ∈ edgeFinset (H₂ : StampedSubgraph G (Fin m)), μy e = yH := by
          rw [← Finset.sum_union hdisj, ← hunion, hsum_y]
        have hx1_eq : (edgeCount (H₁ : StampedSubgraph G (Fin m)) : ℝ) / (c * L) =
            ∑ e ∈ edgeFinset (H₁ : StampedSubgraph G (Fin m)), μx e := by
          simp only [μx, Finset.sum_const, nsmul_eq_mul, edgeCount_eq_card_edgeFinset]; ring
        have hx2_eq : (edgeCount (H₂ : StampedSubgraph G (Fin m)) : ℝ) / (c * L) =
            ∑ e ∈ edgeFinset (H₂ : StampedSubgraph G (Fin m)), μx e := by
          simp only [μx, Finset.sum_const, nsmul_eq_mul, edgeCount_eq_card_edgeFinset]; ring
        have hy1_le : stampVariation (H₁ : StampedSubgraph G (Fin m)) / B ≤
            ∑ e ∈ edgeFinset (H₁ : StampedSubgraph G (Fin m)), μy e := by
          simp only [μy, ← Finset.sum_div]
          exact div_le_div_of_nonneg_right (halloc_u _ h1H) hB.le
        have hy2_le : stampVariation (H₂ : StampedSubgraph G (Fin m)) / B ≤
            ∑ e ∈ edgeFinset (H₂ : StampedSubgraph G (Fin m)), μy e := by
          simp only [μy, ← Finset.sum_div]
          exact div_le_div_of_nonneg_right (halloc_u _ h2H) hB.le
        have hx1_0 : 0 ≤ ∑ e ∈ edgeFinset (H₁ : StampedSubgraph G (Fin m)), μx e :=
          Finset.sum_nonneg fun _ _ => by positivity
        have hx2_0 : 0 ≤ ∑ e ∈ edgeFinset (H₂ : StampedSubgraph G (Fin m)), μx e :=
          Finset.sum_nonneg fun _ _ => by positivity
        have hy1_0 : 0 ≤ ∑ e ∈ edgeFinset (H₁ : StampedSubgraph G (Fin m)), μy e :=
          Finset.sum_nonneg fun e _ => div_nonneg (ha_bd e).1 hB.le
        have hy2_0 : 0 ≤ ∑ e ∈ edgeFinset (H₂ : StampedSubgraph G (Fin m)), μy e :=
          Finset.sum_nonneg fun e _ => div_nonneg (ha_bd e).1 hB.le
        refine ⟨hxsum, hysum, hx1_0, hx2_0, hy1_0, hy2_0, ?_⟩
        rw [hpen_eq, hpen_eq, hpen_eq, hx1_eq, hx2_eq]
        have hsq1 : (stampVariation (H₁ : StampedSubgraph G (Fin m)) / B) ^ 2 ≤
            (∑ e ∈ edgeFinset (H₁ : StampedSubgraph G (Fin m)), μy e) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg (stampVariation_nonneg _) hB.le) hy1_le 2
        have hsq2 : (stampVariation (H₂ : StampedSubgraph G (Fin m)) / B) ^ 2 ≤
            (∑ e ∈ edgeFinset (H₂ : StampedSubgraph G (Fin m)), μy e) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg (stampVariation_nonneg _) hB.le) hy2_le 2
        have : (xH ^ 2 - (∑ e ∈ edgeFinset (H₁ : StampedSubgraph G (Fin m)), μx e) ^ 2 -
            (∑ e ∈ edgeFinset (H₂ : StampedSubgraph G (Fin m)), μx e) ^ 2) +
            (yH ^ 2 - (∑ e ∈ edgeFinset (H₁ : StampedSubgraph G (Fin m)), μy e) ^ 2 -
            (∑ e ∈ edgeFinset (H₂ : StampedSubgraph G (Fin m)), μy e) ^ 2) ≤
            (xH ^ 2 + yH ^ 2) -
            ((∑ e ∈ edgeFinset (H₁ : StampedSubgraph G (Fin m)), μx e) ^ 2 +
              (stampVariation (H₁ : StampedSubgraph G (Fin m)) / B) ^ 2) -
            ((∑ e ∈ edgeFinset (H₂ : StampedSubgraph G (Fin m)), μx e) ^ 2 +
              (stampVariation (H₂ : StampedSubgraph G (Fin m)) / B) ^ 2) := by linarith
        nlinarith [hLpos]
      by_cases hxy : yH ≤ xH
      · have hxD : D ≤ xH := by
          have : max xH yH = xH := max_eq_left hxy
          exact hH'.2.trans_eq this
        refine ⟨μx, fun _ _ => ⟨by positivity, hcL⟩, by rw [hsum_x]; linarith, ?_⟩
        intro H₁ H₂ h1H h2H hdisj hunion h1ge h2ge
        obtain ⟨hxsum, hysum, _, _, hy1_0, hy2_0, hpen⟩ := hcoord_le H₁ H₂ h1H h2H hdisj hunion
        rw [hsum_x] at h1ge h2ge
        have hgap := split_square_gap (by linarith : (0 : ℝ) ≤ xH) hxsum h1ge h2ge
        have hygap : 0 ≤ yH ^ 2 - (∑ e ∈ edgeFinset (H₁ : StampedSubgraph G (Fin m)), μy e) ^ 2 -
            (∑ e ∈ edgeFinset (H₂ : StampedSubgraph G (Fin m)), μy e) ^ 2 := by
          have : yH ^ 2 - (∑ e ∈ edgeFinset (H₁ : StampedSubgraph G (Fin m)), μy e) ^ 2 -
              (∑ e ∈ edgeFinset (H₂ : StampedSubgraph G (Fin m)), μy e) ^ 2 =
              2 * (∑ e ∈ edgeFinset (H₁ : StampedSubgraph G (Fin m)), μy e) *
                (∑ e ∈ edgeFinset (H₂ : StampedSubgraph G (Fin m)), μy e) := by
            rw [← hysum]; ring
          rw [this]; positivity
        have hDsq : D ^ 2 / 8 ≤ xH ^ 2 / 8 := by nlinarith
        nlinarith [hLpos, hgap, hygap, hpen, hDsq]
      · have hyD : D ≤ yH := by
          have : max xH yH = yH := max_eq_right (le_of_not_ge hxy)
          exact hH'.2.trans_eq this
        refine ⟨μy, fun e _ => ⟨div_nonneg (ha_bd e).1 hB.le,
          (div_le_div_of_nonneg_right (ha_bd e).2 hB.le).trans hB2⟩, by rw [hsum_y]; linarith, ?_⟩
        intro H₁ H₂ h1H h2H hdisj hunion h1ge h2ge
        obtain ⟨hxsum, hysum, hx1_0, hx2_0, _, _, hpen⟩ := hcoord_le H₁ H₂ h1H h2H hdisj hunion
        rw [hsum_y] at h1ge h2ge
        have hgap := split_square_gap (by linarith : (0 : ℝ) ≤ yH) hysum h1ge h2ge
        have hxgap : 0 ≤ xH ^ 2 - (∑ e ∈ edgeFinset (H₁ : StampedSubgraph G (Fin m)), μx e) ^ 2 -
            (∑ e ∈ edgeFinset (H₂ : StampedSubgraph G (Fin m)), μx e) ^ 2 := by
          have : xH ^ 2 - (∑ e ∈ edgeFinset (H₁ : StampedSubgraph G (Fin m)), μx e) ^ 2 -
              (∑ e ∈ edgeFinset (H₂ : StampedSubgraph G (Fin m)), μx e) ^ 2 =
              2 * (∑ e ∈ edgeFinset (H₁ : StampedSubgraph G (Fin m)), μx e) *
                (∑ e ∈ edgeFinset (H₂ : StampedSubgraph G (Fin m)), μx e) := by
            rw [← hxsum]; ring
          rw [this]; positivity
        have hDsq : D ^ 2 / 8 ≤ yH ^ 2 / 8 := by nlinarith
        nlinarith [hLpos, hgap, hxgap, hpen, hDsq]
    obtain ⟨μ, hμ_bd, hμ_d, hpen_gap⟩ := hchosen
    obtain ⟨H₁, H₂, h1H, h2H, hdisj, hunion, h1ge, h2ge⟩ :=
      exists_connected_edge_split H μ (fun e he => (hμ_bd e he).1) (fun e he => (hμ_bd e he).2) hμ_d
    have hpen := hpen_gap H₁ H₂ h1H h2H hdisj hunion h1ge h2ge
    have h1Low : H₁ ∈ Low := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (stampedRank_le_of_le F h1H).trans hH'.1⟩
    have h2Low : H₂ ∈ Low := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (stampedRank_le_of_le F h2H).trans hH'.1⟩
    -- Submultiplicativity of `b(H)` on edge-disjoint union
    have hb_sub : capFactor M w H.1.sub ≤ capFactor M w H₁.1.sub * capFactor M w H₂.1.sub := by
      unfold capFactor
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      obtain ⟨c_cap, _, hsumH, halloc⟩ := negLogCap_allocation M hM w H.1.sub (fun e _ => hw e)
      have h1 := halloc H₁.1.sub h1H.1
      have h2 := halloc H₂.1.sub h2H.1
      have hadd : ∑ e ∈ (Set.toFinite H₁.1.sub.edgeSet).toFinset, c_cap e +
          ∑ e ∈ (Set.toFinite H₂.1.sub.edgeSet).toFinset, c_cap e = negLogCap M w H.1.sub := by
        change ∑ e ∈ edgeFinset (H₁ : StampedSubgraph G (Fin m)), c_cap e +
          ∑ e ∈ edgeFinset (H₂ : StampedSubgraph G (Fin m)), c_cap e = negLogCap M w H.1.sub
        rw [← Finset.sum_union hdisj, ← hunion]
        exact hsumH
      linarith
    -- Multiplicativity of `edgeWeightProd` on edge-disjoint union
    have hprod_eq : edgeWeightProd wl (H : StampedSubgraph G (Fin m)) =
        edgeWeightProd wl (H₁ : StampedSubgraph G (Fin m)) *
        edgeWeightProd wl (H₂ : StampedSubgraph G (Fin m)) := by
      unfold edgeWeightProd
      rw [hunion, Finset.prod_union hdisj]
      congr 1
      · apply Finset.prod_congr rfl
        intro e he
        have he1 : e ∈ H₁.1.sub.edgeSet := mem_edgeFinset.mp he
        rw [h1H.2 e ((H₁.1.stamp_support e).mpr he1)]
      · apply Finset.prod_congr rfl
        intro e he
        have he2 : e ∈ H₂.1.sub.edgeSet := mem_edgeFinset.mp he
        rw [h2H.2 e ((H₂.1.stamp_support e).mpr he2)]
    -- Combine into `W H ≤ N^(-D^2 / 8) * (W H₁ * W H₂)`
    have hW_le : W H ≤ N ^ (-(D ^ 2 / 8)) * (W H₁ * W H₂) := by
      have hexp_N : N ^ (-(D ^ 2 / 8)) = Real.exp (-(L * D ^ 2 / 8)) := by
        rw [Real.rpow_def_of_pos hNpos]; congr 1; dsimp [L]; ring
      have hexp_S : Real.exp (- penaltyS c B L (H : StampedSubgraph G (Fin m))) ≤
          Real.exp (-(L * D ^ 2 / 8)) *
          (Real.exp (- penaltyS c B L (H₁ : StampedSubgraph G (Fin m))) *
            Real.exp (- penaltyS c B L (H₂ : StampedSubgraph G (Fin m)))) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith
      dsimp only [W]
      unfold weightP
      rw [hexp_N, hprod_eq]
      have h1 : Real.exp (- penaltyS c B L (H : StampedSubgraph G (Fin m))) * capFactor M w H.1.sub ≤
          (Real.exp (-(L * D ^ 2 / 8)) *
            (Real.exp (- penaltyS c B L (H₁ : StampedSubgraph G (Fin m))) *
              Real.exp (- penaltyS c B L (H₂ : StampedSubgraph G (Fin m))))) *
          (capFactor M w H₁.1.sub * capFactor M w H₂.1.sub) :=
        mul_le_mul hexp_S hb_sub (capFactor_pos M w _).le (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1
        (mul_nonneg (edgeWeightProd_nonneg wl hwl (H₁ : StampedSubgraph G (Fin m)))
          (edgeWeightProd_nonneg wl hwl (H₂ : StampedSubgraph G (Fin m))))
      linarith
    exact ⟨(H₁, H₂), h1Low, h2Low, h1H, h2H, hunion, hW_le⟩
  -- Injection `f : Tail → Low × Low`
  have hTail_sum : ∑ H ∈ Tail, W H ≤ N ^ (-(D ^ 2 / 8)) * (∑ H ∈ Low, W H) ^ 2 := by
    by_cases hne : Tail.Nonempty
    · obtain ⟨H0, hH0⟩ := hne
      let p0 := (hsplit_H H0 hH0).choose
      let f : ConnStampedSubgraph G (Fin m) →
          ConnStampedSubgraph G (Fin m) × ConnStampedSubgraph G (Fin m) := fun H =>
        if h : H ∈ Tail then (hsplit_H H h).choose else p0
      have hf_maps : ∀ H ∈ Tail, f H ∈ Low ×ˢ Low := by
        intro H hH
        simp only [f, hH, ↓reduceDIte, Finset.mem_product]
        exact ⟨(hsplit_H H hH).choose_spec.1, (hsplit_H H hH).choose_spec.2.1⟩
      have hf_inj : Set.InjOn f (Tail : Set (ConnStampedSubgraph G (Fin m))) := by
        intro A hA B' hB' hEq
        have hA' : A ∈ Tail := hA
        have hB'' : B' ∈ Tail := hB'
        simp only [f, hA', hB'', ↓reduceDIte] at hEq
        set p := (hsplit_H A hA').choose
        have hpA := (hsplit_H A hA').choose_spec
        have hpB := (hsplit_H B' hB'').choose_spec
        rw [← hEq] at hpB
        have hEdge_eq : A.1.sub.edgeSet = B'.1.sub.edgeSet := by
          ext e
          rw [← mem_edgeFinset, ← mem_edgeFinset, hpA.2.2.2.2.1, hpB.2.2.2.2.1]
        have hEdge_ne : A.1.sub.edgeSet.Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          have hk0 : edgeCount (A : StampedSubgraph G (Fin m)) = 0 := by
            rw [edgeCount, hemp]; simp
          have hu0 : stampVariation (A : StampedSubgraph G (Fin m)) = 0 := by
            unfold stampVariation
            apply Finset.sum_eq_zero
            intro v _
            have hN0 : subNhd (doublePrune A.1.sub) v = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro w hw
              simp only [subNhd, Finset.mem_filter, Finset.mem_univ, true_and] at hw
              have : s(v, w) ∈ A.1.sub.edgeSet :=
                SimpleGraph.Subgraph.edgeSet_mono (doublePrune_le A.1.sub) hw
              rw [hemp] at this; exact this
            unfold vertexVariation; simp [hN0]
          have hd0 : graphSizeD c B L (A : StampedSubgraph G (Fin m)) = 0 := by
            unfold graphSizeD; simp [hk0, hu0]
          have hAD := (Finset.mem_filter.mp hA').2.2
          linarith
        have hverts_eq : A.1.sub.verts = B'.1.sub.verts := by
          rw [verts_eq_support_of_connected_of_edgeSet_nonempty A.1 A.2 hEdge_ne,
            verts_eq_support_of_connected_of_edgeSet_nonempty B'.1 B'.2 (hEdge_eq ▸ hEdge_ne)]
          ext v
          simp only [SimpleGraph.Subgraph.mem_support]
          constructor
          · rintro ⟨w, hvw⟩
            have hm : s(v, w) ∈ B'.1.sub.edgeSet := hEdge_eq ▸ SimpleGraph.Subgraph.mem_edgeSet.mpr hvw
            exact ⟨w, SimpleGraph.Subgraph.mem_edgeSet.mp hm⟩
          · rintro ⟨w, hvw⟩
            have hm : s(v, w) ∈ A.1.sub.edgeSet := hEdge_eq.symm ▸ SimpleGraph.Subgraph.mem_edgeSet.mpr hvw
            exact ⟨w, SimpleGraph.Subgraph.mem_edgeSet.mp hm⟩
        have hsub_eq : A.1.sub = B'.1.sub := by
          refine SimpleGraph.Subgraph.ext hverts_eq ?_
          funext u v; apply propext
          change s(u, v) ∈ A.1.sub.edgeSet ↔ s(u, v) ∈ B'.1.sub.edgeSet
          rw [hEdge_eq]
        have hst_eq : A.1.stamp = B'.1.stamp := by
          funext e
          by_cases he : e ∈ edgeFinset (A : StampedSubgraph G (Fin m))
          · rw [hpA.2.2.2.2.1, Finset.mem_union] at he
            rcases he with h1 | h2
            · have hne1 : p.1.1.stamp e ≠ none := (p.1.1.stamp_support e).mpr (mem_edgeFinset.mp h1)
              rw [hpA.2.2.1.2 e hne1, hpB.2.2.1.2 e hne1]
            · have hne2 : p.2.1.stamp e ≠ none := (p.2.1.stamp_support e).mpr (mem_edgeFinset.mp h2)
              rw [hpA.2.2.2.1.2 e hne2, hpB.2.2.2.1.2 e hne2]
          · have heA : e ∉ A.1.sub.edgeSet := fun h => he (mem_edgeFinset.mpr h)
            have heB : e ∉ B'.1.sub.edgeSet := by rwa [← hEdge_eq]
            rw [A.1.stamp_eq_none_of_not_mem heA, B'.1.stamp_eq_none_of_not_mem heB]
        exact Subtype.ext (StampedSubgraph.ext hsub_eq hst_eq)
      calc
        ∑ H ∈ Tail, W H ≤ ∑ H ∈ Tail, N ^ (-(D ^ 2 / 8)) * (W (f H).1 * W (f H).2) := by
          apply Finset.sum_le_sum
          intro H hH
          simp only [f, hH, ↓reduceDIte]
          exact (hsplit_H H hH).choose_spec.2.2.2.2.2
        _ = N ^ (-(D ^ 2 / 8)) * ∑ H ∈ Tail, (W (f H).1 * W (f H).2) := by rw [← Finset.mul_sum]
        _ = N ^ (-(D ^ 2 / 8)) * ∑ p ∈ Tail.image f, (W p.1 * W p.2) := by
          congr 1
          exact (Finset.sum_image (f := fun p : ConnStampedSubgraph G (Fin m) × ConnStampedSubgraph G (Fin m) => W p.1 * W p.2)
            (g := f) (fun a ha b hb h => hf_inj ha hb h)).symm
        _ ≤ N ^ (-(D ^ 2 / 8)) * ∑ p ∈ Low ×ˢ Low, (W p.1 * W p.2) := by
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hNpos.le _)
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp; rcases Finset.mem_image.mp hp with ⟨H, hH, rfl⟩; exact hf_maps H hH
          · intro p _ _; exact mul_nonneg (hW0 p.1) (hW0 p.2)
        _ = N ^ (-(D ^ 2 / 8)) * (∑ H ∈ Low, W H) ^ 2 := by
          rw [Finset.sum_product]
          congr 1
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact mul_nonneg (Real.rpow_nonneg hNpos.le _) (sq_nonneg _)
  have hLow_eq : ∑ H ∈ Low, W H = ∑ j ∈ Finset.range (R + 1), rankSum F W j := by
    have hpart : ∀ j ∈ Finset.range (R + 1),
        rankSum F W j = ∑ H ∈ Low.filter (fun H : ConnStampedSubgraph G (Fin m) => stampedRank F (H : StampedSubgraph G (Fin m)) = j), W H := by
      intro j hj
      unfold rankSum
      rw [← Finset.sum_filter]
      congr 1
      apply Finset.ext
      intro H
      simp only [Low, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
      exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl hpart]
    exact (Finset.sum_fiberwise_of_maps_to
      (g := fun H : ConnStampedSubgraph G (Fin m) => stampedRank F (H : StampedSubgraph G (Fin m)))
      (f := W)
      (fun H hH => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hH).2))).symm
  have hLow_le : ∑ H ∈ Low, W H ≤ ((R : ℝ) + 1) * N ^ (2 : ℝ) := by
    rw [hLow_eq]
    calc
      ∑ j ∈ Finset.range (R + 1), rankSum F W j
          ≤ ∑ _j ∈ Finset.range (R + 1), N ^ (2 : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        exact hZ j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      _ = ((R : ℝ) + 1) * N ^ (2 : ℝ) := by simp [Nat.cast_add]
  have hLow_nonneg : 0 ≤ ∑ H ∈ Low, W H := Finset.sum_nonneg fun H _ => hW0 H
  -- Conclude using `tail_exponent_stronger` from `Remainder.lean`!
  have hLHS : (∑ H : ConnStampedSubgraph G (Fin m),
      if stampedRank F (H : StampedSubgraph G (Fin m)) ≤ R ∧
         D ≤ graphSizeD c B L (H : StampedSubgraph G (Fin m))
      then W H else 0) = ∑ H ∈ Tail, W H := by
    rw [← Finset.sum_filter]
  rw [hLHS]
  calc
    ∑ H ∈ Tail, W H ≤ N ^ (-(D ^ 2 / 8)) * (∑ H ∈ Low, W H) ^ 2 := hTail_sum
    _ ≤ N ^ (-(D ^ 2 / 8)) * (((R : ℝ) + 1) * N ^ (2 : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLow_nonneg hLow_le 2) (Real.rpow_nonneg hNpos.le _)
    _ = ((R : ℝ) + 1) ^ 2 * N ^ (4 - D ^ 2 / 8) := by
      rw [mul_pow, ← Real.rpow_natCast (N ^ (2 : ℝ)) 2, ← Real.rpow_mul hNpos.le]
      have : N ^ (-(D ^ 2 / 8)) * (((R : ℝ) + 1) ^ 2 * N ^ ((2 : ℝ) * (2 : ℕ))) =
          ((R : ℝ) + 1) ^ 2 * (N ^ (-(D ^ 2 / 8)) * N ^ (4 : ℝ)) := by norm_num; ring
      rw [this, ← Real.rpow_add hNpos]
      congr 2; ring
    _ ≤ ((R : ℝ) + 1) ^ 2 * N ^ (4 - D ^ 2 / 100) :=
      tail_exponent_stronger (Nat.cast_nonneg R) (by linarith) hN.le

end Section2
end CoulombR3
