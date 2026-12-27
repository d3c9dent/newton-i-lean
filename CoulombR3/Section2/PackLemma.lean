import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.List
import CoulombR3.Section2.Packing
import CoulombR3.Section2.PackTree

/-!
# Lemma `l:pack` (Section 2.5): Finding separated parts of a tree

This module assembles the complete combinatorial packing lemma `lemma_2_5_pack`
(\ref{l:pack} of Section 2.5), combining the arithmetic and tree primitives in
`Packing.lean` and `PackTree.lean` with:

* Step 1 (`simplePresentPaths_card_le`): induction on `j ≤ 300` showing that
  between any two vertices (possibly equal), the number of simple present
  paths/cycles of length `1 ≤ l ≤ j` is at most `(packA M0)^(j - 1)`.
* Step 2 (`pack_short_or_many_centers`): if no `n` vertex-disjoint short
  cycles (length `≤ 300`) exist among `≥ packK n M0` present-cycle chords,
  then there are at least `6n + 1` long-chord endpoints at mutual tree
  distance `> 64`.
* Step 3 (`pack_independent_chords`): discarding the at most one centre within
  distance `32` of the root and applying `pack_independent_set_large` yields
  `m ≥ 2n` long chords `z_i w_i` whose radius-`32` balls around `z_i` are
  pairwise disjoint and avoid the root and all `w_j`.
* Step 4 (`lemma_2_5_pack`): in the induced subtree `U ⊆ D` spanned by the
  root and all `z_i, w_i`, at least `n` of these balls have a clean band
  `b_i ∈ {2, 7, 12, 17} ⊆ [2, 26]` consisting of `1` to `5` disjoint
  degree-`2` paths of length `4`.
-/

open Finset SimpleGraph
open scoped BigOperators

set_option linter.unusedSectionVars false

namespace CoulombR3
namespace Section2

section Step1

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A list `L : List V` represents a simple present path (or simple cycle when `u = v`)
in `P` from `u` to `v` of length `l = L.length - 1 ∈ [1, j]`.
The unified simplicity condition `L.dropLast.Nodup ∧ L.tail.Nodup` is equivalent to
`L.Nodup` when `u ≠ v`, and to all internal vertices being distinct and `≠ u` when `u = v`. -/
def IsSimplePresentPath (P : SimpleGraph V) (u v : V) (j : ℕ) (L : List V) : Prop :=
  2 ≤ L.length ∧ L.length ≤ j + 1 ∧
  L.head? = some u ∧ L.getLast? = some v ∧
  L.IsChain P.Adj ∧
  L.dropLast.Nodup ∧ L.tail.Nodup ∧ (L.Nodup ∨ 4 ≤ L.length)

/-- Internal vertices of a path list `L` (dropping first and last vertex). -/
def pathInternals (L : List V) : Finset V :=
  L.tail.dropLast.toFinset

omit [Fintype V] in
lemma pathInternals_card_le (L : List V) :
    (pathInternals L).card ≤ L.length - 2 := by
  unfold pathInternals
  calc L.tail.dropLast.toFinset.card
      ≤ L.tail.dropLast.length := List.toFinset_card_le _
    _ = L.length - 2 := by simp [List.length_dropLast, List.length_tail]; omega

/-- Two paths are internally vertex-disjoint if their `pathInternals` are disjoint. -/
def InternallyDisjoint (L₁ L₂ : List V) : Prop :=
  Disjoint (pathInternals L₁) (pathInternals L₂)

/-- Combinatorial fan hypothesis (conclusion of Proposition `p:fan` used in Step 1 of `l:pack`):
between any two vertices `u, v` (possibly equal) and any `j ≤ 300`, any pairwise
internally vertex-disjoint family of simple present paths/cycles of length `∈ [2, j]`
has cardinality at most `M0`. -/
def FanPathBound (P : SimpleGraph V) (M0 : ℕ) : Prop :=
  ∀ (u v : V) (j : ℕ), j ≤ 300 →
    ∀ F : Finset (List V),
      (∀ L ∈ F, IsSimplePresentPath P u v j L ∧ 3 ≤ L.length) →
      (F : Set (List V)).Pairwise InternallyDisjoint →
      F.card ≤ M0

/-- Decidable finiteness helper: all lists of length `≤ n` over a `Fintype V`. -/
noncomputable def listsOfLengthLe (n : ℕ) : Finset (List V) :=
  (Finset.range (n + 1)).biUnion fun k =>
    (Finset.univ : Finset (Fin k → V)).image List.ofFn

lemma mem_listsOfLengthLe {n : ℕ} {L : List V} (hL : L.length ≤ n) :
    L ∈ (listsOfLengthLe (V := V) n) := by
  classical
  unfold listsOfLengthLe
  refine Finset.mem_biUnion.mpr ⟨L.length, Finset.mem_range.mpr (by omega), ?_⟩
  refine Finset.mem_image.mpr ⟨fun i : Fin L.length => L.get i, Finset.mem_univ _, ?_⟩
  exact List.ofFn_get L

/-- The finite set of all simple present paths/cycles in `P` from `u` to `v` of length `≤ j`. -/
noncomputable def simplePresentPaths (P : SimpleGraph V) (u v : V) (j : ℕ) : Finset (List V) := by
  classical
  exact (listsOfLengthLe (V := V) (j + 1)).filter (IsSimplePresentPath P u v j)

lemma mem_simplePresentPaths {P : SimpleGraph V} {u v : V} {j : ℕ} {L : List V} :
    L ∈ simplePresentPaths P u v j ↔ IsSimplePresentPath P u v j L := by
  classical
  unfold simplePresentPaths
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_listsOfLengthLe h.2.1, h⟩⟩

/-- Splitting a simple present path `L` at an internal index `i` (`1 ≤ i < L.length - 1`)
produces two simple present paths `L.take (i + 1)` (from `u` to `L[i]`, length `i`)
and `L.drop i` (from `L[i]` to `v`, length `L.length - 1 - i`). -/
lemma split_simplePresentPath {P : SimpleGraph V} {u v : V} {j : ℕ} {L : List V}
    (hL : IsSimplePresentPath P u v j L) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i + 1 < L.length) :
    IsSimplePresentPath P u (L[i]'(by omega)) i (L.take (i + 1)) ∧
    IsSimplePresentPath P (L[i]'(by omega)) v (j - i) (L.drop i) := by
  rcases hL with ⟨hlen2, hlenj, hhead, hlast, hchain, hdrop, htail, _⟩
  have htake_len : (L.take (i + 1)).length = i + 1 := List.length_take_of_le (by omega)
  have hdrop_len : (L.drop i).length = L.length - i := List.length_drop
  have htake_sub : (L.take (i + 1)) <+: L.dropLast := by
    have : L.dropLast = L.take (L.length - 1) := List.dropLast_eq_take
    rw [this]
    exact List.take_prefix_take_left (by omega)
  have hdrop_sub : (L.drop i) <:+ L.tail := by
    have htail_eq : L.tail = L.drop 1 := by cases L <;> rfl
    rw [htail_eq]
    have h1 : L.drop i = (L.drop 1).drop (i - 1) := by
      rw [List.drop_drop]; congr 1; omega
    rw [h1]
    exact List.drop_suffix (i - 1) (L.drop 1)
  have htake_nodup : (L.take (i + 1)).Nodup := hdrop.sublist htake_sub.sublist
  have hdrop_nodup : (L.drop i).Nodup := htail.sublist hdrop_sub.sublist
  constructor
  · refine ⟨by omega, by omega, ?_, ?_, hchain.take (i + 1),
      htake_nodup.sublist (List.dropLast_sublist _), htake_nodup.sublist (List.tail_sublist _), Or.inl htake_nodup⟩
    · rw [List.head?_take]; simp [hhead]
    · rw [List.getLast?_eq_getElem?]
      simp [htake_len]
  · refine ⟨by omega, by omega, ?_, ?_, hchain.drop i,
      hdrop_nodup.sublist (List.dropLast_sublist _), hdrop_nodup.sublist (List.tail_sublist _), Or.inl hdrop_nodup⟩
    · rw [List.head?_drop, List.getElem?_eq_getElem (by omega : i < L.length)]
    · rw [List.getLast?_drop, ite_eq_right_iff.mpr (fun h => (by omega : False).elim), hlast]

/-- Reassembling a list `L` from `L.take (i + 1)` and `L.drop i`. -/
lemma take_append_drop_tail {L : List V} {i : ℕ} :
    L.take (i + 1) ++ (L.drop i).tail = L := by
  have h1 : (L.drop i).tail = L.drop (i + 1) := by
    have htail_eq : ∀ M : List V, M.tail = M.drop 1 := fun M => by cases M <;> rfl
    rw [htail_eq, List.drop_drop]
  rw [h1, List.take_append_drop]

/-- Every internal vertex `w ∈ pathInternals L` appears at some index `1 ≤ i < L.length - 1`. -/
lemma exists_index_of_mem_pathInternals {L : List V} {w : V} (hw : w ∈ pathInternals L) :
    ∃ i : ℕ, 1 ≤ i ∧ i + 1 < L.length ∧ ∃ hi : i < L.length, L[i]'hi = w := by
  unfold pathInternals at hw
  rw [List.mem_toFinset] at hw
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hw
  have hk_len : k < L.length - 2 := by
    have hk' : k < L.length - 1 - 1 := by simpa [List.length_dropLast, List.length_tail] using hk
    omega
  refine ⟨k + 1, by omega, by omega, by omega, ?_⟩
  have h1 : L.tail.dropLast[k]'hk = L.tail[k]'(by simp [List.length_tail]; omega) :=
    List.getElem_dropLast hk
  have h2 : L.tail[k]'(by simp [List.length_tail]; omega) = L[k + 1]'(by omega) :=
    List.getElem_tail (by simp [List.length_tail]; omega)
  rw [← h2, ← h1, hget]

/-- **Step 1 of Lemma `l:pack`**: under `FanPathBound P M0`, for every `1 ≤ j ≤ 300` and
all `u, v : V` (possibly equal), `(simplePresentPaths P u v j).card ≤ (packA M0)^(j - 1)`. -/
theorem simplePresentPaths_card_le {P : SimpleGraph V} {M0 : ℕ}
    (hfan : FanPathBound P M0) :
    ∀ j : ℕ, 1 ≤ j → j ≤ 300 → ∀ u v : V,
      (simplePresentPaths P u v j).card ≤ (packA M0) ^ (j - 1) := by
  classical
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj1 hj300 u v
    by_cases hj_eq : j = 1
    · subst hj_eq
      simp only [Nat.sub_self, pow_zero]
      -- At most one path of length 1: `[u, v]`.
      have hsub : simplePresentPaths P u v 1 ⊆ {[u, v]} := by
        intro L hL
        rw [mem_simplePresentPaths] at hL
        rcases hL with ⟨h2, hle, hhead, hlast, _, _, _⟩
        have hlen : L.length = 2 := by omega
        match L with
        | [a, b] =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
          subst hhead; subst hlast
          simp
        | [] => simp at hlen
        | [_] => simp at hlen
        | _ :: _ :: _ :: _ => simp at hlen
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hj2 : 2 ≤ j := by omega
      -- Split `simplePresentPaths P u v j` into direct (length = 2) and nondirect (length ≥ 3).
      let S := simplePresentPaths P u v j
      let Sdirect := S.filter fun L => L.length = 2
      let Snondir := S.filter fun L => 3 ≤ L.length
      have hS_split : S.card ≤ Sdirect.card + Snondir.card := by
        have hsub : S ⊆ Sdirect ∪ Snondir := by
          intro L hL
          have h2 := (mem_simplePresentPaths.mp hL).1
          by_cases h : L.length = 2
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, h⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, by omega⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hdir_le : Sdirect.card ≤ 1 := by
        have hsub : Sdirect ⊆ {[u, v]} := by
          intro L hL
          rcases Finset.mem_filter.mp hL with ⟨hS, hlen⟩
          rcases mem_simplePresentPaths.mp hS with ⟨_, _, hhead, hlast, _, _, _⟩
          match L with
          | [a, b] =>
            simp only [List.head?_cons, Option.some.injEq] at hhead
            simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
            subst hhead; subst hlast; simp
          | [] => simp at hlen
          | [_] => simp at hlen
          | _ :: _ :: _ :: _ => simp at hlen
        exact (Finset.card_le_card hsub).trans (by simp)
      -- Choose a maximal pairwise internally-disjoint subfamily `F ⊆ Snondir`.
      let validFams : Finset (Finset (List V)) :=
        Snondir.powerset.filter fun F => (F : Set (List V)).Pairwise InternallyDisjoint
      have hvalid_ne : validFams.Nonempty :=
        ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp⟩⟩
      obtain ⟨F, hF_mem, hF_max⟩ := Finset.exists_max_image validFams Finset.card hvalid_ne
      rcases Finset.mem_filter.mp hF_mem with ⟨hF_sub_pow, hF_disj⟩
      have hF_sub : F ⊆ Snondir := Finset.mem_powerset.mp hF_sub_pow
      have hF_card : F.card ≤ M0 := by
        refine hfan u v j hj300 F (fun L hL => ?_) hF_disj
        rcases Finset.mem_filter.mp (hF_sub hL) with ⟨hS, h3⟩
        exact ⟨mem_simplePresentPaths.mp hS, h3⟩
      -- Union `U` of internal vertices of `F` has size `≤ 299 * M0`.
      let U : Finset V := F.biUnion pathInternals
      have hU_card : U.card ≤ 299 * M0 := by
        calc U.card
            ≤ ∑ L ∈ F, (pathInternals L).card := Finset.card_biUnion_le
          _ ≤ ∑ _L ∈ F, 299 := Finset.sum_le_sum fun L hL => by
              have hlen := (mem_simplePresentPaths.mp (Finset.mem_filter.mp (hF_sub hL)).1).2.1
              have := pathInternals_card_le L
              omega
          _ = F.card * 299 := by simp
          _ ≤ M0 * 299 := Nat.mul_le_mul_right 299 hF_card
          _ = 299 * M0 := Nat.mul_comm _ _
      -- Every `L ∈ Snondir` meets `U` at some internal vertex.
      have hmeet : ∀ L ∈ Snondir, ∃ w ∈ U, w ∈ pathInternals L := by
        intro L hL
        by_contra hno
        push Not at hno
        have hdisj_L : ∀ L' ∈ F, InternallyDisjoint L L' := by
          intro L' hL'
          rw [InternallyDisjoint, Finset.disjoint_left]
          intro w hw hw'
          exact hno w (Finset.mem_biUnion.mpr ⟨L', hL', hw'⟩) hw
        by_cases hLF : L ∈ F
        · -- `L ∈ F` and `3 ≤ L.length`, so `pathInternals L` is nonempty!
          have h3 := (Finset.mem_filter.mp hL).2
          have hne : (pathInternals L).Nonempty := by
            refine ⟨L[1]'(by omega), ?_⟩
            unfold pathInternals
            rw [List.mem_toFinset]
            have h1 : 0 < L.tail.dropLast.length := by simp [List.length_dropLast, List.length_tail]; omega
            have hmem : L.tail.dropLast[0]'h1 ∈ L.tail.dropLast := List.getElem_mem h1
            have heq : L.tail.dropLast[0]'h1 = L[1]'(by omega) := by
              rw [List.getElem_dropLast h1, List.getElem_tail]
            rwa [heq] at hmem
          rcases hne with ⟨w, hw⟩
          exact hno w (Finset.mem_biUnion.mpr ⟨L, hLF, hw⟩) hw
        · -- `insert L F` is strictly larger, contradicting maximality of `F`.
          have hins_mem : insert L F ∈ validFams := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hL hF_sub), ?_⟩
            intro a ha b hb hab
            simp only [Finset.coe_insert, Set.mem_insert_iff] at ha hb
            rcases ha with rfl | ha <;> rcases hb with rfl | hb
            · exact (hab rfl).elim
            · exact hdisj_L b hb
            · exact (hdisj_L a ha).symm
            · exact hF_disj ha hb hab
          have hle := hF_max (insert L F) hins_mem
          rw [Finset.card_insert_of_notMem hLF] at hle
          omega
      -- Cover `Snondir` by pairs `(w, i) ∈ U ×ˢ Finset.Icc 1 (j - 1)`.
      let pairs := U ×ˢ Finset.Icc 1 (j - 1)
      let fiber : V × ℕ → Finset (List V) := fun wi =>
        (simplePresentPaths P u wi.1 wi.2 ×ˢ simplePresentPaths P wi.1 v (j - wi.2)).image
          fun pq => pq.1 ++ pq.2.tail
      have hSnondir_sub : Snondir ⊆ pairs.biUnion fiber := by
        intro L hL
        obtain ⟨w, hwU, hwInt⟩ := hmeet L hL
        obtain ⟨i, hi1, hi2, _, hLi⟩ := exists_index_of_mem_pathInternals hwInt
        have hSp := mem_simplePresentPaths.mp (Finset.mem_filter.mp hL).1
        have hlenj : L.length ≤ j + 1 := hSp.2.1
        have hsplit := split_simplePresentPath hSp hi1 hi2
        rw [hLi] at hsplit
        refine Finset.mem_biUnion.mpr ⟨(w, i), Finset.mem_product.mpr ⟨hwU, Finset.mem_Icc.mpr ⟨hi1, by omega⟩⟩, ?_⟩
        refine Finset.mem_image.mpr ⟨(L.take (i + 1), L.drop i),
          Finset.mem_product.mpr ⟨mem_simplePresentPaths.mpr hsplit.1,
            mem_simplePresentPaths.mpr hsplit.2⟩, ?_⟩
        exact take_append_drop_tail
      have hfiber_card : ∀ wi ∈ pairs, (fiber wi).card ≤ (packA M0) ^ (j - 2) := by
        intro wi hwi
        rcases Finset.mem_product.mp hwi with ⟨_, hi_mem⟩
        rcases Finset.mem_Icc.mp hi_mem with ⟨hi1, hij⟩
        have h1 : (simplePresentPaths P u wi.1 wi.2).card ≤ (packA M0) ^ (wi.2 - 1) :=
          ih wi.2 (by omega) hi1 (by omega) u wi.1
        have h2 : (simplePresentPaths P wi.1 v (j - wi.2)).card ≤ (packA M0) ^ (j - wi.2 - 1) :=
          ih (j - wi.2) (by omega) (by omega) (by omega) wi.1 v
        calc (fiber wi).card
            ≤ (simplePresentPaths P u wi.1 wi.2 ×ˢ simplePresentPaths P wi.1 v (j - wi.2)).card :=
              Finset.card_image_le
          _ = (simplePresentPaths P u wi.1 wi.2).card *
                (simplePresentPaths P wi.1 v (j - wi.2)).card := Finset.card_product _ _
          _ ≤ (packA M0) ^ (wi.2 - 1) * (packA M0) ^ (j - wi.2 - 1) := Nat.mul_le_mul h1 h2
          _ = (packA M0) ^ ((wi.2 - 1) + (j - wi.2 - 1)) := (pow_add _ _ _).symm
          _ = (packA M0) ^ (j - 2) := by congr 1; omega
      have hpairs_card : pairs.card ≤ packA M0 - 1 := by
        calc pairs.card
            = U.card * (Finset.Icc 1 (j - 1)).card := Finset.card_product _ _
          _ = U.card * (j - 1) := by simp
          _ ≤ (299 * M0) * 299 := Nat.mul_le_mul hU_card (by omega)
          _ = packA M0 - 1 := by unfold packA; ring_nf; omega
      have hnondir_le : Snondir.card ≤ (packA M0 - 1) * (packA M0) ^ (j - 2) := by
        calc Snondir.card
            ≤ (pairs.biUnion fiber).card := Finset.card_le_card hSnondir_sub
          _ ≤ ∑ wi ∈ pairs, (fiber wi).card := Finset.card_biUnion_le
          _ ≤ ∑ _wi ∈ pairs, (packA M0) ^ (j - 2) := Finset.sum_le_sum hfiber_card
          _ = pairs.card * (packA M0) ^ (j - 2) := by simp
          _ ≤ (packA M0 - 1) * (packA M0) ^ (j - 2) := Nat.mul_le_mul_right _ hpairs_card
      have hA1 : 1 ≤ packA M0 := by unfold packA; omega
      calc S.card
          ≤ Sdirect.card + Snondir.card := hS_split
        _ ≤ 1 + (packA M0 - 1) * (packA M0) ^ (j - 2) := Nat.add_le_add hdir_le hnondir_le
        _ ≤ (packA M0) ^ (j - 1) := pack_path_recurrence (packA M0) j hA1 hj2

end Step1

/-! ## Tree geodesics, convexity of balls, and spanned subtrees -/

section TreeGeodesics

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The unique simple path between `u` and `v` in a tree `D`. -/
noncomputable def treePath (D : SimpleGraph V) (hD : D.IsTree) (u v : V) : D.Walk u v :=
  (hD.existsUnique_path u v).choose

lemma treePath_isPath (D : SimpleGraph V) (hD : D.IsTree) (u v : V) :
    (treePath D hD u v).IsPath :=
  (hD.existsUnique_path u v).choose_spec.1

lemma eq_treePath_of_isPath (D : SimpleGraph V) (hD : D.IsTree) {u v : V}
    {p : D.Walk u v} (hp : p.IsPath) : p = treePath D hD u v :=
  (hD.existsUnique_path u v).choose_spec.2 p hp

lemma treePath_length (D : SimpleGraph V) (hD : D.IsTree) (u v : V) :
    (treePath D hD u v).length = D.dist u v := by
  obtain ⟨p, hp⟩ := hD.connected.exists_walk_length_eq_dist u v
  have hpeq : p = treePath D hD u v :=
    eq_treePath_of_isPath D hD (Walk.isPath_of_length_eq_dist p hp)
  rw [← hpeq, hp]

lemma treePath_reverse (D : SimpleGraph V) (hD : D.IsTree) (u v : V) :
    (treePath D hD u v).reverse = treePath D hD v u :=
  eq_treePath_of_isPath D hD ((treePath_isPath D hD u v).reverse)

lemma tree_dist_triangle (D : SimpleGraph V) (hD : D.IsTree) (a b c : V) :
    D.dist a c ≤ D.dist a b + D.dist b c := by
  have h := D.dist_le ((treePath D hD a b).append (treePath D hD b c))
  rwa [Walk.length_append, treePath_length, treePath_length] at h

lemma isChain_reverse_of_symm {R : V → V → Prop} (hsym : ∀ a b, R a b → R b a) :
    ∀ {L : List V}, L.IsChain R → L.reverse.IsChain R := by
  intro L h
  induction L with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      simp only [List.isChain_cons_cons] at h
      have hrec := ih h.2
      rw [List.reverse_cons, List.isChain_append]
      refine ⟨hrec, by simp, fun a ha b hb => ?_⟩
      simp only [List.head?_cons] at hb
      have hb' : b = x := (Option.some.inj (Option.mem_def.mp hb)).symm
      have ha' : a = y := by
        have hlast : (y :: ys).reverse.getLast? = some y := by
          rw [List.reverse_cons, List.getLast?_append_of_ne_nil _ (by simp)]
          simp
        exact Option.some.inj (ha.symm.trans hlast)
      rw [ha', hb']
      exact hsym x y h.1

lemma treePath_support_subset_of_walk (D : SimpleGraph V) (hD : D.IsTree) {u v : V}
    (w : D.Walk u v) :
    ∀ x ∈ (treePath D hD u v).support, x ∈ w.support := by
  classical
  have hpeq : w.bypass = treePath D hD u v := eq_treePath_of_isPath D hD w.bypass_isPath
  intro x hx
  rw [← hpeq] at hx
  exact Walk.support_bypass_subset_support w hx

/-- Every vertex on `treePath D hD a b` lies on `treePath D hD r a` or `treePath D hD r b`. -/
lemma treePath_support_subset_union (D : SimpleGraph V) (hD : D.IsTree) (r a b : V) :
    ∀ x ∈ (treePath D hD a b).support,
      x ∈ (treePath D hD r a).support ∨ x ∈ (treePath D hD r b).support := by
  intro x hx
  have hw := treePath_support_subset_of_walk D hD
    ((treePath D hD r a).reverse.append (treePath D hD r b)) x hx
  rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hw
  exact hw

/-- Convexity of metric balls in a tree: if `D.dist c a ≤ R` and `D.dist c b ≤ R`,
then every vertex on `treePath D hD a b` has `D.dist c x ≤ R`. -/
lemma tree_ball_convex (D : SimpleGraph V) (hD : D.IsTree) (c a b : V) {R : ℕ}
    (ha : D.dist c a ≤ R) (hb : D.dist c b ≤ R) :
    ∀ x ∈ (treePath D hD a b).support, D.dist c x ≤ R := by
  classical
  intro x hx
  rcases treePath_support_subset_union D hD c a b x hx with hxa | hxb
  · obtain ⟨i, hxi, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hxa
    have hd := geodesic_getVert_dist D hD c a (treePath D hD c a) (treePath_length D hD c a) hi
    have hlen := treePath_length D hD c a
    rw [← hxi, hd]; omega
  · obtain ⟨i, hxi, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hxb
    have hd := geodesic_getVert_dist D hD c b (treePath D hD c b) (treePath_length D hD c b) hi
    have hlen := treePath_length D hD c b
    rw [← hxi, hd]; omega

/-- The support of a `D`-walk is a `D.Adj`-chain. -/
lemma walk_support_isChain (G : SimpleGraph V) {u v : V} (w : G.Walk u v) :
    w.support.IsChain G.Adj := by
  induction w with
  | nil => simp
  | @cons a b c hab p ih =>
    simp only [Walk.support_cons]
    cases p with
    | nil => simp [hab]
    | cons hbc q =>
      simp only [Walk.support_cons, List.isChain_cons_cons] at ih ⊢
      exact ⟨hab, ih⟩

/-- Non-`D`-edges occurring as consecutive pairs in a vertex list `L`. -/
noncomputable def nonTreeEdges (D : SimpleGraph V) (L : List V) : Finset (Sym2 V) := by
  classical
  exact (List.zip L L.tail).toFinset.filter (fun p => ¬ D.Adj p.1 p.2) |>.image (fun p => s(p.1, p.2))

lemma nonTreeEdges_append (D : SimpleGraph V) [DecidableRel D.Adj] (L₁ L₂ : List V)
    (h1 : L₁ ≠ []) (h2 : L₂ ≠ []) :
    nonTreeEdges D (L₁ ++ L₂) =
      nonTreeEdges D L₁ ∪ nonTreeEdges D L₂ ∪
        (if D.Adj (L₁.getLast h1) (L₂.head h2) then ∅ else {s(L₁.getLast h1, L₂.head h2)}) := by
  classical
  -- Prove via membership of consecutive pairs in `List.zip L L.tail`.
  have hzip_mem : ∀ (M : List V) (a b : V),
      (a, b) ∈ List.zip M M.tail ↔
        ∃ i : ℕ, ∃ hi : i + 1 < M.length, M[i]'(by omega) = a ∧ M[i + 1]'hi = b := by
    intro M a b
    induction M with
    | nil => simp
    | cons x xs ih =>
      cases xs with
      | nil => simp
      | cons y ys =>
        simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq]
        constructor
        · rintro (⟨rfl, rfl⟩ | hmem)
          · exact ⟨0, by simp, rfl, rfl⟩
          · obtain ⟨i, hi, h1', h2'⟩ := ih.mp hmem
            exact ⟨i + 1, by simpa using hi, h1', h2'⟩
        · rintro ⟨i, hi, h1', h2'⟩
          cases i with
          | zero => left; exact ⟨h1'.symm, h2'.symm⟩
          | succ k =>
            right
            exact ih.mpr ⟨k, by simpa using hi, h1', h2'⟩
  have hmem_iff : ∀ (M : List V) (e : Sym2 V),
      e ∈ nonTreeEdges D M ↔
        ∃ a b, (∃ i : ℕ, ∃ hi : i + 1 < M.length, M[i]'(by omega) = a ∧ M[i + 1]'hi = b) ∧
          ¬ D.Adj a b ∧ s(a, b) = e := by
    intro M e
    unfold nonTreeEdges
    simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨hzip, hnadj⟩, rfl⟩
      exact ⟨a, b, (hzip_mem M a b).mp hzip, hnadj, rfl⟩
    · rintro ⟨a, b, hex, hnadj, rfl⟩
      exact ⟨a, b, ⟨(hzip_mem M a b).mpr hex, hnadj⟩, rfl⟩
  ext e
  rw [hmem_iff]
  simp only [Finset.mem_union, hmem_iff]
  constructor
  · rintro ⟨a, b, ⟨i, hi, ha, hb⟩, hnadj, rfl⟩
    rw [List.length_append] at hi
    by_cases hlt : i + 1 < L₁.length
    · left; left
      refine ⟨a, b, ⟨i, hlt, ?_, ?_⟩, hnadj, rfl⟩
      · simpa [List.getElem_append_left (by omega : i < L₁.length)] using ha
      · simpa [List.getElem_append_left hlt] using hb
    · by_cases heq : i + 1 = L₁.length
      · right
        have ha' : a = L₁.getLast h1 := by
          rw [← ha, List.getElem_append_left (by omega : i < L₁.length), List.getLast_eq_getElem]
          congr 1; omega
        have hb' : b = L₂.head h2 := by
          rw [← hb, List.getElem_append_right (by omega : L₁.length ≤ i + 1), List.head_eq_getElem_zero]
          congr 1; omega
        rw [ha', hb'] at hnadj ⊢
        simp [hnadj]
      · left; right
        have hge : L₁.length ≤ i := by omega
        refine ⟨a, b, ⟨i - L₁.length, by omega, ?_, ?_⟩, hnadj, rfl⟩
        · simpa [List.getElem_append_right hge] using ha
        · have : i + 1 - L₁.length = i - L₁.length + 1 := by omega
          simpa [List.getElem_append_right (by omega : L₁.length ≤ i + 1), this] using hb
  · rintro ((⟨a, b, ⟨i, hi, ha, hb⟩, hnadj, rfl⟩ | ⟨a, b, ⟨i, hi, ha, hb⟩, hnadj, rfl⟩) | hmid)
    · refine ⟨a, b, ⟨i, by rw [List.length_append]; omega, ?_, ?_⟩, hnadj, rfl⟩
      · rw [List.getElem_append_left (by omega)]; exact ha
      · rw [List.getElem_append_left hi]; exact hb
    · refine ⟨a, b, ⟨L₁.length + i, by rw [List.length_append]; omega, ?_, ?_⟩, hnadj, rfl⟩
      · rw [List.getElem_append_right (by omega)]; simpa using ha
      · rw [List.getElem_append_right (by omega)]
        have : L₁.length + i + 1 - L₁.length = i + 1 := by omega
        simpa [this] using hb
    · split_ifs at hmid with hadj
      · simp at hmid
      · rw [Finset.mem_singleton] at hmid
        subst hmid
        have hlen1 : 1 ≤ L₁.length := List.length_pos_of_ne_nil h1
        have hlen2 : 1 ≤ L₂.length := List.length_pos_of_ne_nil h2
        refine ⟨L₁.getLast h1, L₂.head h2, ⟨L₁.length - 1, by rw [List.length_append]; omega, ?_, ?_⟩, hadj, rfl⟩
        · rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
        · rw [List.getElem_append_right (by omega), List.head_eq_getElem_zero]
          congr 1; omega

lemma nonTreeEdges_eq_empty_of_isChain (D : SimpleGraph V) {L : List V} (h : L.IsChain D.Adj) :
    nonTreeEdges D L = ∅ := by
  classical
  unfold nonTreeEdges
  rw [Finset.image_eq_empty, Finset.filter_eq_empty_iff]
  intro p hp
  rw [List.mem_toFinset] at hp
  simp only [not_not]
  induction L with
  | nil => simp at hp
  | cons x xs ih =>
    cases xs with
    | nil => simp at hp
    | cons y ys =>
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp
      simp only [List.isChain_cons_cons] at h
      rcases hp with rfl | hp'
      · exact h.1
      · exact ih h.2 hp'

end TreeGeodesics

/-! ## Step 2, Step 3, Step 4 and the complete Lemma `l:pack` -/

section PackMain

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A chord `e` of tree `D` whose unique cycle in `D + e` consists entirely of edges of `P`. -/
def IsPresentChord (D : SimpleGraph V) (hD : D.IsTree) (P : SimpleGraph V) (e : Sym2 V) : Prop :=
  ∃ u v : V, e = s(u, v) ∧ u ≠ v ∧ ¬ D.Adj u v ∧ P.Adj u v ∧
    (treePath D hD u v).support.IsChain P.Adj

/-- The vertex set of the cycle formed by a chord `e = s(u, v)` and its unique `D`-path. -/
noncomputable def chordCycleVerts (D : SimpleGraph V) (hD : D.IsTree) (e : Sym2 V) : Finset V :=
  Sym2.lift ⟨fun u v => (treePath D hD u v).support.toFinset, fun u v => by
    have hrev := treePath_reverse D hD u v
    ext x; simp only [List.mem_toFinset]
    rw [← hrev, Walk.support_reverse, List.mem_reverse]⟩ e

/-- The length of the cycle of `e = s(u, v)` is `D.dist u v + 1`. -/
noncomputable def chordCycleLen (D : SimpleGraph V) (e : Sym2 V) : ℕ :=
  Sym2.lift ⟨fun u v => D.dist u v + 1, fun u v => by dsimp only; rw [D.dist_comm]⟩ e

lemma chordCycleVerts_card_le (D : SimpleGraph V) (hD : D.IsTree) (e : Sym2 V) :
    (chordCycleVerts D hD e).card ≤ chordCycleLen D e := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [chordCycleVerts, chordCycleLen, Sym2.lift_mk]
    calc (treePath D hD u v).support.toFinset.card
        ≤ (treePath D hD u v).support.length := List.toFinset_card_le _
      _ = (treePath D hD u v).length + 1 := Walk.length_support _
      _ = D.dist u v + 1 := by rw [treePath_length]

/-- Rotating a short chord's cycle to start at a vertex `w ∈ chordCycleVerts D hD e`
produces a simple present path from `w` to `w` of length `chordCycleLen D e` whose
unique non-`D`-edge is `e`. -/
lemma exists_rotated_chord_cycle (D : SimpleGraph V) (hD : D.IsTree) (P : SimpleGraph V)
    {e : Sym2 V} (he : IsPresentChord D hD P e) {w : V} (hw : w ∈ chordCycleVerts D hD e) :
    ∃ L : List V, IsSimplePresentPath P w w (chordCycleLen D e) L ∧
      nonTreeEdges D L = {e} := by
  classical
  rcases he with ⟨u, v, rfl, huv, hnadj, hPadj, hPchain⟩
  simp only [chordCycleVerts, chordCycleLen, Sym2.lift_mk, List.mem_toFinset] at hw ⊢
  let p := treePath D hD u v
  have hp_len : p.length = D.dist u v := treePath_length D hD u v
  have hp_nodup : p.support.Nodup := (treePath_isPath D hD u v).support_nodup
  have hsup_len : p.support.length = D.dist u v + 1 := by rw [Walk.length_support, hp_len]
  have hdist_ge : 2 ≤ D.dist u v := by
    by_contra hlt
    have : D.dist u v = 0 ∨ D.dist u v = 1 := by omega
    rcases this with h0 | h1
    · exact huv ((D.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
        (not_not.mpr (hD.connected u v)))
    · exact hnadj (D.dist_eq_one_iff_adj.mp h1)
  obtain ⟨k, hkw, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hw
  have hk_len : k < p.support.length := by
    have hk' : k ≤ p.length := hk
    have : p.support.length = p.length + 1 := Walk.length_support p
    omega
  have hget_k : p.support[k]'hk_len = w := by
    rw [← p.getVert_eq_support_getElem (by omega)]; exact hkw
  -- Build rotated list: `L = p.support.drop k ++ p.support.take (k + 1)`.
  let A := p.support.drop k
  let B := p.support.take (k + 1)
  let L := A ++ B
  have hA_ne : A ≠ [] := by simp [A]; omega
  have hB_ne : B ≠ [] := by simp [B]
  have hA_len : A.length = p.support.length - k := List.length_drop
  have hB_len : B.length = k + 1 := List.length_take_of_le (by omega)
  have hL_len : L.length = D.dist u v + 2 := by
    simp only [L, List.length_append, hA_len, hB_len]; omega
  have hA_head : A.head hA_ne = w := by
    rw [List.head_eq_getElem_zero]; simp [A, hget_k]
  have hA_last : A.getLast hA_ne = v := by
    have h1 : A.getLast? = p.support.getLast? := by
      rw [List.getLast?_drop, ite_eq_right_iff.mpr (fun h => (by omega : False).elim)]
    have h2 : p.support.getLast? = some v := by
      rw [List.getLast?_eq_some_getLast (Walk.support_ne_nil p), Walk.getLast_support]
    have h3 : A.getLast? = some (A.getLast hA_ne) := List.getLast?_eq_some_getLast hA_ne
    exact Option.some.inj (h3.symm.trans (h1.trans h2))
  have hB_head : B.head hB_ne = u := by
    have h1 : B.head? = p.support.head? := by rw [List.head?_take]; simp
    have h2 : p.support.head? = some u := by
      rw [List.head?_eq_some_head (Walk.support_ne_nil p), Walk.head_support]
    have h3 : B.head? = some (B.head hB_ne) := List.head?_eq_some_head hB_ne
    exact Option.some.inj (h3.symm.trans (h1.trans h2))
  have hB_last : B.getLast hB_ne = w := by
    rw [List.getLast_eq_getElem]
    simp only [B, List.getElem_take, hB_len, Nat.add_sub_cancel]
    exact hget_k
  -- `L.dropLast = A ++ p.support.take k` is a rotation of `p.support`, hence `Nodup`.
  have hdropLast : L.dropLast = p.support.drop k ++ p.support.take k := by
    have h1 : B.dropLast = p.support.take k := by
      rw [List.dropLast_eq_take, hB_len, Nat.add_sub_cancel, List.take_take, min_eq_left (by omega)]
    rw [List.dropLast_append_of_ne_nil hB_ne, h1]
  have hdrop_nodup : L.dropLast.Nodup := by
    rw [hdropLast]
    have hperm : List.Perm (p.support.drop k ++ p.support.take k) p.support :=
      List.perm_append_comm.trans (by rw [List.take_append_drop])
    exact hperm.nodup_iff.mpr hp_nodup
  -- `L.tail = (p.support.drop (k + 1)) ++ B` is also a rotation of `p.support`, hence `Nodup`.
  have htail_eq : L.tail = p.support.drop (k + 1) ++ p.support.take (k + 1) := by
    have hA_tail : A.tail = p.support.drop (k + 1) := by
      have ht : ∀ M : List V, M.tail = M.drop 1 := fun M => by cases M <;> rfl
      rw [ht, List.drop_drop]
    rw [List.tail_append_of_ne_nil hA_ne, hA_tail]
  have htail_nodup : L.tail.Nodup := by
    rw [htail_eq]
    have hperm : List.Perm (p.support.drop (k + 1) ++ p.support.take (k + 1)) p.support :=
      List.perm_append_comm.trans (by rw [List.take_append_drop])
    exact hperm.nodup_iff.mpr hp_nodup
  -- `L.IsChain P.Adj`: `A` and `B` are `P.Adj`-chains and `A.getLast = v` is `P`-adj to `B.head = u`.
  have hL_chain : L.IsChain P.Adj := by
    rw [List.isChain_append]
    refine ⟨hPchain.drop k, hPchain.take (k + 1), fun x hx y hy => ?_⟩
    have hx' : x = v := Option.some.inj (hx.symm.trans ((List.getLast?_eq_some_getLast hA_ne).trans (by rw [hA_last])))
    have hy' : y = u := Option.some.inj (hy.symm.trans ((List.head?_eq_some_head hB_ne).trans (by rw [hB_head])))
    rw [hx', hy']
    exact hPadj.symm
  -- `nonTreeEdges D L = {s(u, v)}`.
  have hDchain : p.support.IsChain D.Adj := walk_support_isChain D p
  have hnte : nonTreeEdges D L = {s(u, v)} := by
    rw [nonTreeEdges_append D A B hA_ne hB_ne,
      nonTreeEdges_eq_empty_of_isChain D (hDchain.drop k),
      nonTreeEdges_eq_empty_of_isChain D (hDchain.take (k + 1)),
      hA_last, hB_head]
    have hnadj' : ¬ D.Adj v u := fun h => hnadj h.symm
    simp [hnadj', Sym2.eq_swap]
  refine ⟨L, ⟨by omega, by omega, ?_, ?_, hL_chain, hdrop_nodup, htail_nodup, Or.inr (by omega)⟩, hnte⟩
  · rw [List.head?_append_of_ne_nil _ hA_ne, List.head?_eq_some_head hA_ne, hA_head]
  · rw [List.getLast?_append_of_ne_nil _ hB_ne, List.getLast?_eq_some_getLast hB_ne, hB_last]

/-- **Mark-path injection for Step 2**: given two centres `c₁, c₂` with `172 ≤ D.dist c₁ c₂`,
there exist marks `m₁, m₂` such that every present chord `e = s(x, y)` with `D.dist x c₁ ≤ 64`
and `D.dist y c₂ ≤ 64` yields a simple present path from `m₁` to `m₂` of length `≤ 257`
whose unique non-`D`-edge is `e`. -/
lemma exists_mark_path_for_long_chord (D : SimpleGraph V) (hD : D.IsTree) (P : SimpleGraph V)
    {c₁ c₂ : V} (hdist : 172 ≤ D.dist c₁ c₂) :
    ∃ m₁ m₂ : V, ∀ {x y : V},
      D.dist x c₁ ≤ 64 → D.dist y c₂ ≤ 64 →
      ¬ D.Adj x y → P.Adj x y → (treePath D hD x y).support.IsChain P.Adj →
      ∃ L : List V, IsSimplePresentPath P m₁ m₂ 257 L ∧ nonTreeEdges D L = {s(x, y)} := by
  classical
  let q := treePath D hD c₁ c₂
  have hq_len : q.length = D.dist c₁ c₂ := treePath_length D hD c₁ c₂
  have hq_path : q.IsPath := treePath_isPath D hD c₁ c₂
  let d := D.dist c₁ c₂
  let m₁ := q.getVert 64
  let m₂ := q.getVert (d - 64)
  have hm₁_dist1 : D.dist c₁ m₁ = 64 :=
    geodesic_getVert_dist D hD c₁ c₂ q hq_len (by omega : 64 ≤ q.length)
  have hm₂_dist1 : D.dist c₁ m₂ = d - 64 :=
    geodesic_getVert_dist D hD c₁ c₂ q hq_len (by omega : d - 64 ≤ q.length)
  -- `D.dist c₂ m₂ = 64` via `q.reverse`.
  have hm₂_dist2 : D.dist c₂ m₂ = 64 := by
    have hrev_len : q.reverse.length = D.dist c₂ c₁ := by
      rw [Walk.length_reverse, hq_len, D.dist_comm]
    have hget : q.reverse.getVert 64 = m₂ := by
      rw [Walk.getVert_reverse q 64]
      dsimp only [m₂, d]; rw [hq_len]
    rw [← hget]
    exact geodesic_getVert_dist D hD c₂ c₁ q.reverse hrev_len (by rw [Walk.length_reverse]; omega)
  -- Subpath `qmid` of `q` from `m₁` to `m₂` via `takeUntil` / `dropUntil`.
  have hm₁_mem : m₁ ∈ q.support := Walk.getVert_mem_support q 64
  let q_drop := q.dropUntil m₁ hm₁_mem
  have hq_split1 : (q.takeUntil m₁ hm₁_mem).append q_drop = q := Walk.take_spec q hm₁_mem
  have htake1_len : (q.takeUntil m₁ hm₁_mem).length = 64 := by
    have h1 : q.takeUntil m₁ hm₁_mem = treePath D hD c₁ m₁ :=
      eq_treePath_of_isPath D hD (hq_path.takeUntil hm₁_mem)
    rw [h1, treePath_length, hm₁_dist1]
  have hm₂_mem_drop : m₂ ∈ q_drop.support := by
    have hget : q_drop.getVert (d - 128) = m₂ := by
      have h1 := Walk.getVert_append (q.takeUntil m₁ hm₁_mem) q_drop (i := d - 64)
      rw [hq_split1] at h1
      have hge : ¬ (d - 64 < (q.takeUntil m₁ hm₁_mem).length) := by omega
      rw [ite_eq_right_iff.mpr (fun h => (hge h).elim), htake1_len] at h1
      have hsub : d - 64 - 64 = d - 128 := by omega
      rw [hsub] at h1
      exact h1.symm
    rw [← hget]; exact Walk.getVert_mem_support q_drop (d - 128)
  let qmid : D.Walk m₁ m₂ := q_drop.takeUntil m₂ hm₂_mem_drop
  have hqmid_path : qmid.IsPath := (hq_path.dropUntil hm₁_mem).takeUntil hm₂_mem_drop
  have hqmid_eq : qmid = treePath D hD m₁ m₂ := eq_treePath_of_isPath D hD hqmid_path
  -- Every vertex `z ∈ qmid.support` with `z ≠ m₁` and `z ≠ m₂` has `D.dist c₁ z > 64` and `D.dist c₂ z > 64`.
  have hqmid_strict : ∀ z ∈ qmid.support, z ≠ m₁ → z ≠ m₂ →
      64 < D.dist c₁ z ∧ 64 < D.dist c₂ z := by
    intro z hz hzm₁ hzm₂
    obtain ⟨r, hzr, hr⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    have hqmid_len : qmid.length = d - 128 := by
      have hcat : ((q.takeUntil m₁ hm₁_mem).append qmid).IsPath := by
        have hsub : ((q.takeUntil m₁ hm₁_mem).append qmid).append (q_drop.dropUntil m₂ hm₂_mem_drop) = q := by
          rw [← Walk.append_assoc, Walk.take_spec q_drop hm₂_mem_drop, hq_split1]
        have hnodup : ((q.takeUntil m₁ hm₁_mem).append qmid).support.Nodup := by
          have hsup := Walk.support_append ((q.takeUntil m₁ hm₁_mem).append qmid) (q_drop.dropUntil m₂ hm₂_mem_drop)
          rw [hsub] at hsup
          exact hq_path.support_nodup.sublist (by rw [hsup]; exact List.sublist_append_left _ _)
        exact Walk.IsPath.mk' hnodup
      have hcat_eq : (q.takeUntil m₁ hm₁_mem).append qmid = treePath D hD c₁ m₂ :=
        eq_treePath_of_isPath D hD hcat
      have hlen_sum : 64 + qmid.length = d - 64 := by
        have := congrArg Walk.length hcat_eq
        rw [Walk.length_append, htake1_len, treePath_length, hm₂_dist1] at this
        exact this
      omega
    have hr_pos : 0 < r := by
      by_contra h0; have : r = 0 := by omega
      rw [this, Walk.getVert_zero] at hzr; exact hzm₁ hzr.symm
    have hr_lt : r < d - 128 := by
      by_contra h0; have : r = qmid.length := by omega
      rw [this, Walk.getVert_length] at hzr; exact hzm₂ hzr.symm
    have hget_q : q.getVert (64 + r) = z := by
      have h1 := Walk.getVert_append (q.takeUntil m₁ hm₁_mem) q_drop (i := 64 + r)
      rw [hq_split1, ite_eq_right_iff.mpr (fun h => by omega), htake1_len] at h1
      have h2 := Walk.getVert_append qmid (q_drop.dropUntil m₂ hm₂_mem_drop) (i := r)
      rw [Walk.take_spec q_drop hm₂_mem_drop, ite_eq_left_iff.mpr (fun h => by omega)] at h2
      have hsub : 64 + r - 64 = r := by omega
      rw [hsub] at h1
      rw [h1, h2, hzr]
    have hd1 : D.dist c₁ z = 64 + r := by
      rw [← hget_q]
      exact geodesic_getVert_dist D hD c₁ c₂ q hq_len (by omega)
    have hd2 : D.dist c₂ z = d - (64 + r) := by
      have hrev_len : q.reverse.length = D.dist c₂ c₁ := by
        rw [Walk.length_reverse, hq_len, D.dist_comm]
      have hget_rev : q.reverse.getVert (d - (64 + r)) = z := by
        rw [Walk.getVert_reverse q (d - (64 + r)), hq_len]
        have : d - (d - (64 + r)) = 64 + r := by omega
        rw [this]; exact hget_q
      rw [← hget_rev]
      exact geodesic_getVert_dist D hD c₂ c₁ q.reverse hrev_len (by rw [Walk.length_reverse]; omega)
    omega
  refine ⟨m₁, m₂, ?_⟩
  intro x y hx hy hnadj hPadj hPxy
  have hx' : D.dist c₁ x ≤ 64 := by rwa [D.dist_comm]
  have hy' : D.dist c₂ y ≤ 64 := by rwa [D.dist_comm]
  let px := treePath D hD x m₁
  let py := treePath D hD m₂ y
  have hpx_ball : ∀ a ∈ px.support, D.dist c₁ a ≤ 64 :=
    tree_ball_convex D hD c₁ x m₁ hx' (by omega)
  have hpy_ball : ∀ b ∈ py.support, D.dist c₂ b ≤ 64 :=
    tree_ball_convex D hD c₂ m₂ y (by omega) hy'
  -- `px.support` and `py.support` are disjoint (since `D.dist c₁ c₂ ≥ 172 > 128`).
  have hpx_py_disj : ∀ a ∈ px.support, a ∉ py.support := by
    intro a ha hb
    have h1 := hpx_ball a ha
    have h2 := hpy_ball a hb
    have htri := tree_dist_triangle D hD c₁ a c₂
    rw [D.dist_comm (u := a) (v := c₂)] at htri
    omega
  -- `px.append (qmid.append py)` is a simple path from `x` to `y`, hence equals `treePath D hD x y`.
  have hcat_path : (px.append (qmid.append py)).IsPath := by
    refine Walk.IsPath.mk' ?_
    rw [Walk.support_append, Walk.support_append,
      List.tail_append_of_ne_nil (Walk.support_ne_nil qmid), List.nodup_append]
    refine ⟨(treePath_isPath D hD x m₁).support_nodup, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨(hqmid_path.support_nodup).sublist (List.tail_sublist _),
        ((treePath_isPath D hD m₂ y).support_nodup).sublist (List.tail_sublist _), ?_⟩
      intro z hz1 b hb2 heq
      subst heq
      have hz_mem : z ∈ qmid.support := List.mem_of_mem_tail hz1
      have hz_nem1 : z ≠ m₁ := by
        intro h; subst h
        have hnod := hqmid_path.support_nodup
        cases hq : qmid.support with
        | nil => exact Walk.support_ne_nil qmid hq
        | cons a tl =>
          have ha : a = m₁ := by simpa [hq] using Walk.head_support qmid
          rw [hq, ha, List.nodup_cons] at hnod
          rw [hq, List.tail_cons] at hz1
          exact hnod.1 hz1
      have hz_nem2 : z ≠ m₂ := by
        intro h; subst h
        have hnod := (treePath_isPath D hD m₂ y).support_nodup
        cases hp : py.support with
        | nil => exact Walk.support_ne_nil py hp
        | cons a tl =>
          have ha : a = m₂ := by simpa [hp] using Walk.head_support py
          rw [hp, ha, List.nodup_cons] at hnod
          rw [hp, List.tail_cons] at hb2
          exact hnod.1 hb2
      have hstrict := hqmid_strict z hz_mem hz_nem1 hz_nem2
      have hb_ball := hpy_ball z (List.mem_of_mem_tail hb2)
      omega
    · intro a ha b hb heq
      subst heq
      rw [List.mem_append] at hb
      rcases hb with hzq | hby
      · have hz_mem : a ∈ qmid.support := List.mem_of_mem_tail hzq
        have ha_nem1 : a ≠ m₁ := by
          intro h; subst h
          have hnod := hqmid_path.support_nodup
          cases hq : qmid.support with
          | nil => exact Walk.support_ne_nil qmid hq
          | cons u tl =>
            have hu : u = m₁ := by simpa [hq] using Walk.head_support qmid
            rw [hq, hu, List.nodup_cons] at hnod
            rw [hq, List.tail_cons] at hzq
            exact hnod.1 hzq
        by_cases ha_m2 : a = m₂
        · subst ha_m2
          have h1 := hpx_ball m₂ ha
          have htri := tree_dist_triangle D hD c₁ m₂ c₂
          rw [D.dist_comm (u := m₂) (v := c₂)] at htri
          omega
        · have hstrict := hqmid_strict a hz_mem ha_nem1 ha_m2
          have ha_ball := hpx_ball a ha
          omega
      · exact hpx_py_disj a ha (List.mem_of_mem_tail hby)
  have hxy_eq : px.append (qmid.append py) = treePath D hD x y :=
    eq_treePath_of_isPath D hD hcat_path
  -- Extract that `px.support` and `py.reverse.support` are `P.Adj`-chains!
  have hpx_P : px.support.IsChain P.Adj := by
    have hsup : (treePath D hD x y).support = px.support ++ (qmid.append py).support.tail := by
      rw [← hxy_eq, Walk.support_append]
    rw [hsup, List.isChain_append] at hPxy
    exact hPxy.1
  let L₁ := px.reverse.support
  let L₂ := py.reverse.support
  let L := L₁ ++ L₂
  have hL₁_ne : L₁ ≠ [] := Walk.support_ne_nil _
  have hL₂_ne : L₂ ≠ [] := Walk.support_ne_nil _
  have hL₁_P : L₁.IsChain P.Adj := by
    dsimp only [L₁]; rw [Walk.support_reverse]
    exact isChain_reverse_of_symm (fun _ _ h => h.symm) hpx_P
  have hL₂_P : L₂.IsChain P.Adj := by
    have hrev_P : (treePath D hD x y).reverse.support.IsChain P.Adj := by
      rw [Walk.support_reverse]
      exact isChain_reverse_of_symm (fun _ _ h => h.symm) hPxy
    have hrev_eq : (treePath D hD x y).reverse = py.reverse.append (qmid.reverse.append px.reverse) := by
      rw [← hxy_eq, Walk.reverse_append, Walk.reverse_append, Walk.append_assoc]
    rw [hrev_eq, Walk.support_append, List.isChain_append] at hrev_P
    exact hrev_P.1
  have hL₁_len : L₁.length ≤ 129 := by
    have h1 : L₁.length = D.dist x m₁ + 1 := by
      dsimp only [L₁]; rw [Walk.length_support, Walk.length_reverse, treePath_length]
    have htri := tree_dist_triangle D hD x c₁ m₁
    omega
  have hL₂_len : L₂.length ≤ 129 := by
    have h1 : L₂.length = D.dist m₂ y + 1 := by
      dsimp only [L₂]; rw [Walk.length_support, Walk.length_reverse, treePath_length]
    have htri := tree_dist_triangle D hD m₂ c₂ y
    rw [D.dist_comm (u := m₂) (v := c₂)] at htri
    omega
  have hL_nodup : L.Nodup := by
    rw [List.nodup_append]
    refine ⟨(treePath_isPath D hD x m₁).reverse.support_nodup,
      (treePath_isPath D hD m₂ y).reverse.support_nodup, ?_⟩
    intro a ha b hb heq
    subst heq
    dsimp only [L₁, L₂] at ha hb
    rw [Walk.support_reverse, List.mem_reverse] at ha hb
    exact hpx_py_disj a ha hb
  have hL₁_last : L₁.getLast hL₁_ne = x := Walk.getLast_support px.reverse
  have hL₂_head : L₂.head hL₂_ne = y := Walk.head_support py.reverse
  have hL_chain : L.IsChain P.Adj := by
    rw [List.isChain_append]
    refine ⟨hL₁_P, hL₂_P, fun a ha b hb => ?_⟩
    have ha' : a = x := Option.some.inj (ha.symm.trans ((List.getLast?_eq_some_getLast hL₁_ne).trans (by rw [hL₁_last])))
    have hb' : b = y := Option.some.inj (hb.symm.trans ((List.head?_eq_some_head hL₂_ne).trans (by rw [hL₂_head])))
    rw [ha', hb']; exact hPadj
  have hnte : nonTreeEdges D L = {s(x, y)} := by
    rw [nonTreeEdges_append D L₁ L₂ hL₁_ne hL₂_ne,
      nonTreeEdges_eq_empty_of_isChain D (walk_support_isChain D px.reverse),
      nonTreeEdges_eq_empty_of_isChain D (walk_support_isChain D py.reverse),
      hL₁_last, hL₂_head]
    simp [hnadj]
  refine ⟨L, ⟨?_, ?_, ?_, ?_, hL_chain, hL_nodup.sublist (List.dropLast_sublist _),
    hL_nodup.sublist (List.tail_sublist _), Or.inl hL_nodup⟩, hnte⟩
  · have h1 : 1 ≤ L₁.length := List.length_pos_of_ne_nil hL₁_ne
    have h2 : 1 ≤ L₂.length := List.length_pos_of_ne_nil hL₂_ne
    simp only [L, List.length_append]; omega
  · simp only [L, List.length_append]; omega
  · rw [List.head?_append_of_ne_nil _ hL₁_ne, List.head?_eq_some_head hL₁_ne, Walk.head_support]
  · rw [List.getLast?_append_of_ne_nil _ hL₂_ne, List.getLast?_eq_some_getLast hL₂_ne, Walk.getLast_support]

/-! ## Step 4: Spanned subtree `U` and its tree properties -/

/-- Vertices of the subtree of `D` spanned by `S` (anchored at `r ∈ S`):
the union of all tree paths from `r` to vertices in `S`. -/
noncomputable def spanVerts (D : SimpleGraph V) (hD : D.IsTree) (r : V) (S : Finset V) : Finset V :=
  S.biUnion fun s => (treePath D hD r s).support.toFinset

/-- The induced subgraph of `D` on `spanVerts D hD r S`. -/
noncomputable def spanTree (D : SimpleGraph V) (hD : D.IsTree) (r : V) (S : Finset V) :
    SimpleGraph {v : V // v ∈ spanVerts D hD r S} :=
  D.induce (spanVerts D hD r S : Set V)

lemma subset_spanVerts (D : SimpleGraph V) (hD : D.IsTree) (r : V) (S : Finset V) :
    S ⊆ spanVerts D hD r S := by
  intro s hs
  refine Finset.mem_biUnion.mpr ⟨s, hs, ?_⟩
  rw [List.mem_toFinset]
  exact Walk.end_mem_support (treePath D hD r s)

lemma spanVerts_closed_treePath (D : SimpleGraph V) (hD : D.IsTree) (r : V) (S : Finset V)
    {a b : V} (ha : a ∈ spanVerts D hD r S) (hb : b ∈ spanVerts D hD r S) :
    ∀ x ∈ (treePath D hD a b).support, x ∈ spanVerts D hD r S := by
  have hprefix : ∀ u ∈ spanVerts D hD r S,
      ∀ x ∈ (treePath D hD r u).support, x ∈ spanVerts D hD r S := by
    intro u hu x hx
    rcases Finset.mem_biUnion.mp hu with ⟨s, hs, hus⟩
    rw [List.mem_toFinset] at hus
    have htake : (treePath D hD r s).takeUntil u hus = treePath D hD r u :=
      eq_treePath_of_isPath D hD ((treePath_isPath D hD r s).takeUntil hus)
    refine Finset.mem_biUnion.mpr ⟨s, hs, List.mem_toFinset.mpr ?_⟩
    rw [← htake] at hx
    have hspec := Walk.take_spec (treePath D hD r s) hus
    rw [← hspec, Walk.mem_support_append_iff]
    exact Or.inl hx
  intro x hx
  rcases treePath_support_subset_union D hD r a b x hx with hxa | hxb
  · exact hprefix a ha x hxa
  · exact hprefix b hb x hxb

/-- Lift a `D`-walk whose support stays in `spanVerts` to a walk in `spanTree`. -/
noncomputable def liftWalkToSpan (D : SimpleGraph V) (hD : D.IsTree) (r : V) (S : Finset V)
    {u v : V} : ∀ (w : D.Walk u v) (hw : ∀ x ∈ w.support, x ∈ spanVerts D hD r S),
    (spanTree D hD r S).Walk ⟨u, hw u (Walk.start_mem_support w)⟩ ⟨v, hw v (Walk.end_mem_support w)⟩
  | .nil, _ => Walk.nil
  | .cons hab p, hw =>
    Walk.cons (show (spanTree D hD r S).Adj ⟨_, _⟩ ⟨_, _⟩ from hab)
      (liftWalkToSpan D hD r S p fun x hx => hw x (by simp [hx]))

lemma liftWalkToSpan_length (D : SimpleGraph V) (hD : D.IsTree) (r : V) (S : Finset V)
    {u v : V} (w : D.Walk u v) (hw : ∀ x ∈ w.support, x ∈ spanVerts D hD r S) :
    (liftWalkToSpan D hD r S w hw).length = w.length := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [liftWalkToSpan, ih]

lemma spanTree_isTree (D : SimpleGraph V) (hD : D.IsTree) (r : V) (S : Finset V)
    (hr : r ∈ S) : (spanTree D hD r S).IsTree := by
  have hne : Nonempty {v : V // v ∈ spanVerts D hD r S} :=
    ⟨⟨r, subset_spanVerts D hD r S hr⟩⟩
  refine ⟨⟨fun a b => ?_⟩, fun v p hp => ?_⟩
  · exact ⟨liftWalkToSpan D hD r S (treePath D hD a.1 b.1)
      (spanVerts_closed_treePath D hD r S a.2 b.2)⟩
  · -- Map cycle `p` in `spanTree` to a cycle in `D`, contradicting `hD.IsAcyclic`.
    let f : spanTree D hD r S →g D :=
      ⟨Subtype.val, fun h => h⟩
    have hmap_cyc : (p.map f).IsCycle :=
      hp.map (fun x y hxy => Subtype.ext hxy)
    exact hD.isAcyclic (p.map f) hmap_cyc

lemma spanTree_dist (D : SimpleGraph V) (hD : D.IsTree) (r : V) (S : Finset V)
    (a b : {v : V // v ∈ spanVerts D hD r S}) :
    (spanTree D hD r S).dist a b = D.dist a.1 b.1 := by
  have hle1 : (spanTree D hD r S).dist a b ≤ D.dist a.1 b.1 := by
    let w := liftWalkToSpan D hD r S (treePath D hD a.1 b.1)
      (spanVerts_closed_treePath D hD r S a.2 b.2)
    have h1 := (spanTree D hD r S).dist_le w
    rwa [liftWalkToSpan_length, treePath_length] at h1
  have hle2 : D.dist a.1 b.1 ≤ (spanTree D hD r S).dist a b := by
    have hconn : (spanTree D hD r S).Reachable a b :=
      ⟨liftWalkToSpan D hD r S (treePath D hD a.1 b.1)
        (spanVerts_closed_treePath D hD r S a.2 b.2)⟩
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist
    let f : spanTree D hD r S →g D := ⟨Subtype.val, fun h => h⟩
    have h1 := D.dist_le (p.map f)
    rw [Walk.length_map, hp] at h1
    exact h1
  omega

/-- Every vertex of `spanTree` outside `S` has degree at least `2` in `spanTree`. -/
lemma spanTree_two_le_degree_of_notMem (D : SimpleGraph V) (hD : D.IsTree)
    (r : V) (S : Finset V) (hr : r ∈ S)
    (v : {v : V // v ∈ spanVerts D hD r S}) (hv : v.1 ∉ S) :
    letI := Classical.decRel (spanTree D hD r S).Adj
    2 ≤ (spanTree D hD r S).degree v := by
  classical
  rcases Finset.mem_biUnion.mp v.2 with ⟨s, hs, hvs⟩
  rw [List.mem_toFinset] at hvs
  have hvr : v.1 ≠ r := fun h => hv (by rw [h]; exact hr)
  have hvs' : v.1 ≠ s := fun h => hv (by rw [h]; exact hs)
  let p := treePath D hD r s
  have hp_path : p.IsPath := treePath_isPath D hD r s
  obtain ⟨i, hvi, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hvs
  have hi0 : 0 < i := by
    by_contra h0
    have : i = 0 := by omega
    rw [this, Walk.getVert_zero] at hvi
    exact hvr hvi.symm
  have hiL : i < p.length := by
    have hi' : i ≤ p.length := hi
    by_contra hL
    have : i = p.length := by omega
    rw [this, Walk.getVert_length] at hvi
    exact hvs' hvi.symm
  let x : {u : V // u ∈ spanVerts D hD r S} :=
    ⟨p.getVert (i - 1), Finset.mem_biUnion.mpr ⟨s, hs, List.mem_toFinset.mpr (Walk.getVert_mem_support p _)⟩⟩
  let y : {u : V // u ∈ spanVerts D hD r S} :=
    ⟨p.getVert (i + 1), Finset.mem_biUnion.mpr ⟨s, hs, List.mem_toFinset.mpr (Walk.getVert_mem_support p _)⟩⟩
  have hxy : x ≠ y := by
    intro heq
    have hval : p.getVert (i - 1) = p.getVert (i + 1) := congrArg Subtype.val heq
    have hinj := (Walk.isPath_iff_injective_get_support p).mp hp_path
    have hlen : p.support.length = p.length + 1 := Walk.length_support p
    let i1 : Fin p.support.length := ⟨i - 1, by omega⟩
    let i2 : Fin p.support.length := ⟨i + 1, by omega⟩
    have h1 : p.support.get i1 = p.getVert (i - 1) :=
      (p.getVert_eq_support_getElem (by omega : i - 1 ≤ p.length)).symm
    have h2 : p.support.get i2 = p.getVert (i + 1) :=
      (p.getVert_eq_support_getElem (by omega : i + 1 ≤ p.length)).symm
    have hfin : i1 = i2 := hinj (h1.trans (hval.trans h2.symm))
    have : (i1 : ℕ) = (i2 : ℕ) := congrArg Fin.val hfin
    simp only [i1, i2] at this; omega
  have hxv : (spanTree D hD r S).Adj v x := by
    have hadj := p.adj_getVert_succ (i := i - 1) (by omega)
    have hsub : i - 1 + 1 = i := by omega
    rw [hsub, hvi] at hadj
    exact hadj.symm
  have hvy : (spanTree D hD r S).Adj v y := by
    have hadj := p.adj_getVert_succ (i := i) hiL
    rw [hvi] at hadj
    exact hadj
  have hsub : ({x, y} : Finset _) ⊆ (spanTree D hD r S).neighborFinset v := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rw [mem_neighborFinset]
    rcases hu with rfl | rfl
    · exact hxv
    · exact hvy
  have hcard : ({x, y} : Finset _).card = 2 := Finset.card_pair hxy
  rw [← card_neighborFinset_eq_degree]
  calc 2 = ({x, y} : Finset _).card := hcard.symm
    _ ≤ ((spanTree D hD r S).neighborFinset v).card := Finset.card_le_card hsub

/-- **Lemma `l:pack` (Section 2.5)**: given a rooted tree `D` with `root : V`, a present-edge
graph `P` satisfying `FanPathBound P M0`, and a finset `chords` of at least `packK n M0`
present-cycle chords (`n ≥ 1`), at least one of the following holds:
* `(a)` there exist `n` pairwise vertex-disjoint chord cycles of length `≤ 300`; or
* `(b)` there exist `m ≥ 2n` chords `z_i w_i` with pairwise disjoint radius-`32` balls
  around `z_i` avoiding `root` and all `w_j`, such that in the spanned subtree `U`,
  at least `n` of these balls have a clean band `b_i ∈ packBands = {2, 7, 12, 17} ⊆ [2, 26]`
  consisting of `1` to `5` disjoint degree-`2` paths of length `4`. -/
theorem lemma_2_5_pack
    (D : SimpleGraph V) (hD : D.IsTree) (root : V)
    (P : SimpleGraph V) {n M0 : ℕ} (hn : 1 ≤ n)
    (hfan : FanPathBound P M0)
    (chords : Finset (Sym2 V))
    (hchords : ∀ e ∈ chords, IsPresentChord D hD P e)
    (hK : packK n M0 ≤ chords.card) :
    (∃ F : Finset (Sym2 V), F ⊆ chords ∧ F.card = n ∧
      (∀ e ∈ F, chordCycleLen D e ≤ 300) ∧
      (F : Set (Sym2 V)).Pairwise fun e₁ e₂ =>
        Disjoint (chordCycleVerts D hD e₁) (chordCycleVerts D hD e₂)) ∨
    (∃ (I : Finset V) (w : V → V),
      2 * n ≤ I.card ∧
      (∀ z ∈ I, s(z, w z) ∈ chords) ∧
      ((I : Set V).Pairwise fun z₁ z₂ => 64 < D.dist z₁ z₂) ∧
      (∀ z ∈ I, 32 < D.dist z root) ∧
      (∀ z ∈ I, ∀ z' ∈ I, 32 < D.dist (w z) z') ∧
      (let S := insert root (I ∪ I.image w)
       let U := spanTree D hD root S
       letI := Classical.decRel U.Adj
       ∃ I' ⊆ I, n ≤ I'.card ∧ ∀ z ∈ I',
         ∃ hz : z ∈ spanVerts D hD root S,
         ∃ b ∈ packBands,
           1 ≤ (treeLevel U ⟨z, hz⟩ b).card ∧
           (treeLevel U ⟨z, hz⟩ b).card ≤ 5 ∧
           (∀ v, b ≤ U.dist ⟨z, hz⟩ v → U.dist ⟨z, hz⟩ v ≤ b + 4 → U.degree v = 2) ∧
           (∀ v, U.dist ⟨z, hz⟩ v = b →
             ∃ u, U.dist ⟨z, hz⟩ u = b + 4 ∧ ∃ p : U.Walk v u, p.length = 4))) := by
  classical
  -- Split `chords` into short (`chordCycleLen D e ≤ 300`) and long (`300 < chordCycleLen D e`).
  let shortChords := chords.filter fun e => chordCycleLen D e ≤ 300
  let longChords := chords.filter fun e => 300 < chordCycleLen D e
  -- Check whether (a) holds.
  by_cases hshort_case : ∃ F : Finset (Sym2 V), F ⊆ shortChords ∧ n ≤ F.card ∧
      (F : Set (Sym2 V)).Pairwise fun e₁ e₂ =>
        Disjoint (chordCycleVerts D hD e₁) (chordCycleVerts D hD e₂)
  · left
    rcases hshort_case with ⟨F, hFsub, hFn, hFdisj⟩
    obtain ⟨F', hF'sub, hF'card⟩ := Finset.exists_subset_card_eq hFn
    refine ⟨F', hF'sub.trans (hFsub.trans (Finset.filter_subset _ _)), hF'card,
      fun e he => (Finset.mem_filter.mp (hFsub (hF'sub he))).2,
      hFdisj.mono (Finset.coe_subset.mpr hF'sub)⟩
  -- Otherwise (a) fails: prove (b) via Steps 2, 3, 4.
  right
  push Not at hshort_case
  -- Step 2a: bound `shortChords.card ≤ 300 * n * (packA M0)^299`.
  have hshort_card : shortChords.card ≤ 300 * n * packA M0 ^ 299 := by
    let validShort : Finset (Finset (Sym2 V)) :=
      shortChords.powerset.filter fun F =>
        (F : Set (Sym2 V)).Pairwise fun e₁ e₂ =>
          Disjoint (chordCycleVerts D hD e₁) (chordCycleVerts D hD e₂)
    have hvs_ne : validShort.Nonempty :=
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp⟩⟩
    obtain ⟨F, hF_mem, hF_max⟩ := Finset.exists_max_image validShort Finset.card hvs_ne
    rcases Finset.mem_filter.mp hF_mem with ⟨hF_pow, hF_disj⟩
    have hF_sub : F ⊆ shortChords := Finset.mem_powerset.mp hF_pow
    have hF_lt : F.card < n := by
      by_contra hge; exact hshort_case F hF_sub (by omega) hF_disj
    let W : Finset V := F.biUnion (chordCycleVerts D hD)
    have hW_card : W.card ≤ 300 * n := by
      calc W.card
          ≤ ∑ e ∈ F, (chordCycleVerts D hD e).card := Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ F, 300 := Finset.sum_le_sum fun e he =>
            (chordCycleVerts_card_le D hD e).trans (Finset.mem_filter.mp (hF_sub he)).2
        _ = F.card * 300 := by simp
        _ ≤ n * 300 := Nat.mul_le_mul_right 300 hF_lt.le
        _ = 300 * n := Nat.mul_comm _ _
    -- Every `e ∈ shortChords` has its cycle meeting `W`.
    have hmeetW : ∀ e ∈ shortChords, ∃ w ∈ W, w ∈ chordCycleVerts D hD e := by
      intro e he
      by_contra hno
      push Not at hno
      have hdisj_e : ∀ e' ∈ F, Disjoint (chordCycleVerts D hD e) (chordCycleVerts D hD e') := by
        intro e' he'
        rw [Finset.disjoint_left]
        intro w hw hw'
        exact hno w (Finset.mem_biUnion.mpr ⟨e', he', hw'⟩) hw
      by_cases heF : e ∈ F
      · rcases hchords e (Finset.mem_filter.mp he).1 with ⟨u, v, rfl, _, _, _, _⟩
        have hu : u ∈ chordCycleVerts D hD s(u, v) := by
          simp [chordCycleVerts, Walk.start_mem_support]
        exact hno u (Finset.mem_biUnion.mpr ⟨s(u, v), heF, hu⟩) hu
      · have hins : insert e F ∈ validShort := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset he hF_sub), ?_⟩
          intro a ha b hb hab
          simp only [Finset.coe_insert, Set.mem_insert_iff] at ha hb
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · exact (hab rfl).elim
          · exact hdisj_e b hb
          · exact (hdisj_e a ha).symm
          · exact hF_disj ha hb hab
        have hle := hF_max (insert e F) hins
        rw [Finset.card_insert_of_notMem heF] at hle
        omega
    -- For each `w ∈ W`, at most `(packA M0)^299` short chords contain `w`.
    have hfiber : ∀ w ∈ W, (shortChords.filter fun e => w ∈ chordCycleVerts D hD e).card ≤
        packA M0 ^ 299 := by
      intro w _
      let Sw := shortChords.filter fun e => w ∈ chordCycleVerts D hD e
      have hmap : ∀ e ∈ Sw, ∃ L ∈ simplePresentPaths P w w 300, nonTreeEdges D L = {e} := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heS, hw⟩
        rcases Finset.mem_filter.mp heS with ⟨heC, hlen⟩
        obtain ⟨L, hLp, hnte⟩ := exists_rotated_chord_cycle D hD P (hchords e heC) hw
        refine ⟨L, mem_simplePresentPaths.mpr ?_, hnte⟩
        rcases hLp with ⟨h1, h2, h3, h4, h5, h6, h7⟩
        exact ⟨h1, by omega, h3, h4, h5, h6, h7⟩
      have hcard_le : Sw.card ≤ (simplePresentPaths P w w 300).card := by
        refine Finset.card_le_card_of_injOn
          (fun e => if h : e ∈ Sw then (hmap e h).choose else [])
          (fun e he => by
            have he' : e ∈ Sw := Finset.mem_coe.mp he
            simp only [he', ↓reduceDIte]
            exact Finset.mem_coe.mpr (hmap e he').choose_spec.1)
          (fun e₁ he₁ e₂ he₂ heq => ?_)
        have he₁' : e₁ ∈ Sw := Finset.mem_coe.mp he₁
        have he₂' : e₂ ∈ Sw := Finset.mem_coe.mp he₂
        simp only [he₁', he₂', ↓reduceDIte] at heq
        have h1 := (hmap e₁ he₁').choose_spec.2
        have h2 := (hmap e₂ he₂').choose_spec.2
        rw [heq] at h1
        exact Finset.singleton_injective (h1.symm.trans h2)
      exact hcard_le.trans (simplePresentPaths_card_le hfan 300 (by omega) le_rfl w w)
    have hcov : shortChords ⊆ W.biUnion fun w => shortChords.filter fun e => w ∈ chordCycleVerts D hD e := by
      intro e he
      obtain ⟨w, hwW, hw⟩ := hmeetW e he
      exact Finset.mem_biUnion.mpr ⟨w, hwW, Finset.mem_filter.mpr ⟨he, hw⟩⟩
    calc shortChords.card
        ≤ (W.biUnion fun w => shortChords.filter fun e => w ∈ chordCycleVerts D hD e).card :=
          Finset.card_le_card hcov
      _ ≤ ∑ w ∈ W, (shortChords.filter fun e => w ∈ chordCycleVerts D hD e).card := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ W, packA M0 ^ 299 := Finset.sum_le_sum hfiber
      _ = W.card * packA M0 ^ 299 := by simp
      _ ≤ (300 * n) * packA M0 ^ 299 := Nat.mul_le_mul_right _ hW_card
  -- Step 2b: maximal separated set `C` of long-chord endpoints at mutual distance `> 64`.
  let LVerts : Finset V := Finset.univ.filter fun x => ∃ y, s(x, y) ∈ longChords
  let validCenters : Finset (Finset V) :=
    LVerts.powerset.filter fun C => (C : Set V).Pairwise fun c₁ c₂ => 64 < D.dist c₁ c₂
  have hvc_ne : validCenters.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp⟩⟩
  obtain ⟨C, hC_mem, hC_max⟩ := Finset.exists_max_image validCenters Finset.card hvc_ne
  rcases Finset.mem_filter.mp hC_mem with ⟨hC_pow, hC_sep⟩
  have hC_sub : C ⊆ LVerts := Finset.mem_powerset.mp hC_pow
  -- Every `x ∈ LVerts` lies within distance `64` of some `c ∈ C`.
  have hC_cover : ∀ x ∈ LVerts, ∃ c ∈ C, D.dist x c ≤ 64 := by
    intro x hx
    by_contra hno
    push Not at hno
    by_cases hxC : x ∈ C
    · have := hno x hxC; simp at this
    · have hins : insert x C ∈ validCenters := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx hC_sub), ?_⟩
        intro a ha b hb hab
        simp only [Finset.coe_insert, Set.mem_insert_iff] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact (hab rfl).elim
        · have := hno b hb; omega
        · have := hno a ha; rw [D.dist_comm]; omega
        · exact hC_sep ha hb hab
      have hle := hC_max (insert x C) hins
      rw [Finset.card_insert_of_notMem hxC] at hle
      omega
  -- Bound `longChords.card ≤ C.card.choose 2 * (packA M0)^256`.
  have hlong_card : longChords.card ≤ C.card.choose 2 * packA M0 ^ 256 := by
    let pairsC : Finset (Finset V) := C.powersetCard 2
    let between : Finset V → Finset (Sym2 V) := fun p =>
      longChords.filter fun e => ∃ c₁ ∈ p, ∃ c₂ ∈ p, c₁ ≠ c₂ ∧
        ∃ x y, e = s(x, y) ∧ D.dist x c₁ ≤ 64 ∧ D.dist y c₂ ≤ 64
    have hcov_long : longChords ⊆ pairsC.biUnion between := by
      intro e he
      rcases hchords e (Finset.mem_filter.mp he).1 with ⟨x, y, rfl, _, _, _, _⟩
      have hxL : x ∈ LVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, he⟩
      have hyL : y ∈ LVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, by rwa [Sym2.eq_swap]⟩
      obtain ⟨c₁, hc₁, hxc₁⟩ := hC_cover x hxL
      obtain ⟨c₂, hc₂, hyc₂⟩ := hC_cover y hyL
      have hdist_xy : 300 ≤ D.dist x y := by
        have hlen := (Finset.mem_filter.mp he).2
        simp only [chordCycleLen, Sym2.lift_mk] at hlen; omega
      have htri : D.dist x y ≤ D.dist x c₁ + D.dist c₁ c₂ + D.dist c₂ y := by
        have h1 := tree_dist_triangle D hD x c₁ y
        have h2 := tree_dist_triangle D hD c₁ c₂ y
        omega
      have hc_dist : 172 ≤ D.dist c₁ c₂ :=
        center_separation htri hxc₁ (by rwa [D.dist_comm]) hdist_xy
      have hc_ne : c₁ ≠ c₂ := by intro h; subst h; simp at hc_dist
      refine Finset.mem_biUnion.mpr ⟨{c₁, c₂}, Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset hc₁ (Finset.singleton_subset_iff.mpr hc₂), Finset.card_pair hc_ne⟩,
        Finset.mem_filter.mpr ⟨he, c₁, by simp, c₂, by simp, hc_ne, x, y, rfl, hxc₁, hyc₂⟩⟩
    have hbetween_le : ∀ p ∈ pairsC, (between p).card ≤ packA M0 ^ 256 := by
      intro p hp
      obtain ⟨c₁, c₂, hne, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hp).2
      by_cases h172 : 172 ≤ D.dist c₁ c₂
      · obtain ⟨m₁, m₂, hmark⟩ := exists_mark_path_for_long_chord D hD P h172
        have hmap : ∀ e ∈ between {c₁, c₂},
            ∃ L ∈ simplePresentPaths P m₁ m₂ 257, nonTreeEdges D L = {e} := by
          intro e he
          rcases Finset.mem_filter.mp he with ⟨heL, a, ha, b, hb, hab, x, y, rfl, hxa, hyb⟩
          rcases hchords s(x, y) (Finset.mem_filter.mp heL).1 with ⟨u, v, huv_eq, _, hnadj, hPadj, hPuv⟩
          have hxy_ch : ¬ D.Adj x y ∧ P.Adj x y ∧ (treePath D hD x y).support.IsChain P.Adj := by
            rcases Sym2.eq_iff.mp huv_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hnadj, hPadj, hPuv⟩
            · refine ⟨fun h => hnadj h.symm, hPadj.symm, ?_⟩
              rw [← treePath_reverse D hD y x, Walk.support_reverse]
              exact isChain_reverse_of_symm (fun _ _ h => h.symm) hPuv
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact (hab rfl).elim
          · obtain ⟨L, hLp, hnte⟩ := hmark hxa hyb hxy_ch.1 hxy_ch.2.1 hxy_ch.2.2
            exact ⟨L, mem_simplePresentPaths.mpr hLp, hnte⟩
          · have hyx_ch : ¬ D.Adj y x ∧ P.Adj y x ∧ (treePath D hD y x).support.IsChain P.Adj := by
              refine ⟨fun h => hxy_ch.1 h.symm, hxy_ch.2.1.symm, ?_⟩
              rw [← treePath_reverse D hD x y, Walk.support_reverse]
              exact isChain_reverse_of_symm (fun _ _ h => h.symm) hxy_ch.2.2
            obtain ⟨L, hLp, hnte⟩ := hmark hyb hxa hyx_ch.1 hyx_ch.2.1 hyx_ch.2.2
            exact ⟨L, mem_simplePresentPaths.mpr hLp, by rwa [Sym2.eq_swap] at hnte⟩
          · exact (hab rfl).elim
        have hcard_le : (between {c₁, c₂}).card ≤ (simplePresentPaths P m₁ m₂ 257).card := by
          refine Finset.card_le_card_of_injOn
            (fun e => if h : e ∈ between {c₁, c₂} then (hmap e h).choose else [])
            (fun e he => by
              have he' : e ∈ between {c₁, c₂} := Finset.mem_coe.mp he
              simp only [he', ↓reduceDIte]
              exact Finset.mem_coe.mpr (hmap e he').choose_spec.1)
            (fun e₁ he₁ e₂ he₂ heq => ?_)
          have he₁' : e₁ ∈ between {c₁, c₂} := Finset.mem_coe.mp he₁
          have he₂' : e₂ ∈ between {c₁, c₂} := Finset.mem_coe.mp he₂
          simp only [he₁', he₂', ↓reduceDIte] at heq
          have h1 := (hmap e₁ he₁').choose_spec.2
          have h2 := (hmap e₂ he₂').choose_spec.2
          rw [heq] at h1
          exact Finset.singleton_injective (h1.symm.trans h2)
        exact hcard_le.trans (simplePresentPaths_card_le hfan 257 (by omega) (by omega) m₁ m₂)
      · -- If `D.dist c₁ c₂ < 172`, no long chord can join `B(c₁, 64)` and `B(c₂, 64)`.
        have hempty : between {c₁, c₂} = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          rcases Finset.mem_filter.mp he with ⟨heL, a, ha, b, hb, hab, x, y, rfl, hxa, hyb⟩
          have hdist_xy : 300 ≤ D.dist x y := by
            have hlen := (Finset.mem_filter.mp heL).2
            simp only [chordCycleLen, Sym2.lift_mk] at hlen; omega
          have htri : D.dist x y ≤ D.dist x a + D.dist a b + D.dist b y := by
            have h1 := tree_dist_triangle D hD x a y
            have h2 := tree_dist_triangle D hD a b y
            omega
          have h172' : 172 ≤ D.dist a b :=
            center_separation htri hxa (by rwa [D.dist_comm]) hdist_xy
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact hab rfl
          · exact h172 h172'
          · rw [D.dist_comm] at h172'; exact h172 h172'
          · exact hab rfl
        rw [hempty]; simp
    calc longChords.card
        ≤ (pairsC.biUnion between).card := Finset.card_le_card hcov_long
      _ ≤ ∑ p ∈ pairsC, (between p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ pairsC, packA M0 ^ 256 := Finset.sum_le_sum hbetween_le
      _ = pairsC.card * packA M0 ^ 256 := by simp
      _ = C.card.choose 2 * packA M0 ^ 256 := by rw [Finset.card_powersetCard]
  -- By `pack_many_centers`, `6 * n + 1 ≤ C.card`.
  have hC_large : 6 * n + 1 ≤ C.card := by
    by_contra hlt
    have hadd : chords.card ≤ shortChords.card + longChords.card := by
      have hsub : chords ⊆ shortChords ∪ longChords := by
        intro e he
        by_cases h : chordCycleLen D e ≤ 300
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, by omega⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    exact pack_many_centers hshort_card hlong_card hadd hK (by omega)
  -- Step 3: discard the at most one centre within distance `32` of `root`.
  let C' := C.filter fun z => 32 < D.dist z root
  have hclose_card : (C.filter fun z => D.dist z root ≤ 32).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    by_contra hab
    rcases Finset.mem_filter.mp ha with ⟨haC, har⟩
    rcases Finset.mem_filter.mp hb with ⟨hbC, hbr⟩
    have hsep := hC_sep haC hbC hab
    have htri := tree_dist_triangle D hD a root b
    rw [D.dist_comm (u := root) (v := b)] at htri
    omega
  have hC'_card : 6 * n ≤ C'.card := by
    have hpart : C.card = (C.filter fun z => D.dist z root ≤ 32).card + C'.card := by
      have h1 := Finset.card_filter_add_card_filter_not (s := C) (p := fun z => D.dist z root ≤ 32)
      have heq : C.filter (fun z => ¬ D.dist z root ≤ 32) = C' := by
        ext z; simp [C', not_le]
      rw [heq] at h1; exact h1.symm
    omega
  -- For each `z ∈ C' ⊆ LVerts`, pick an incident long chord `z w(z)`.
  let w : V → V := fun z =>
    if h : ∃ y, s(z, y) ∈ longChords then h.choose else z
  have hw_spec : ∀ z ∈ C', s(z, w z) ∈ longChords := by
    intro z hz
    have hzL : z ∈ LVerts := hC_sub (Finset.mem_filter.mp hz).1
    have hex : ∃ y, s(z, y) ∈ longChords := (Finset.mem_filter.mp hzL).2
    simpa [w, hex] using hex.choose_spec
  -- Outdegree-1 map `f : V → Option V`: `z ↦ unique z' ∈ C'` with `D.dist (w z) z' ≤ 32`.
  let f : V → Option V := fun z =>
    if h : ∃ z' ∈ C', D.dist (w z) z' ≤ 32 then some h.choose else none
  obtain ⟨I, hI_sub, hI_card, hI_indep⟩ := pack_independent_set_large n C' f hC'_card
  have hI_sep : (I : Set V).Pairwise fun z₁ z₂ => 64 < D.dist z₁ z₂ :=
    hC_sep.mono (Finset.coe_subset.mpr (hI_sub.trans (Finset.filter_subset _ _)))
  have hI_root : ∀ z ∈ I, 32 < D.dist z root := fun z hz => (Finset.mem_filter.mp (hI_sub hz)).2
  have hI_avoid_w : ∀ z ∈ I, ∀ z' ∈ I, 32 < D.dist (w z) z' := by
    intro z hz z' hz'
    by_cases heq : z = z'
    · subst heq
      have hlen := (Finset.mem_filter.mp (hw_spec z (hI_sub hz))).2
      simp only [chordCycleLen, Sym2.lift_mk] at hlen
      rw [D.dist_comm]; omega
    · by_contra hle
      push Not at hle
      have hex : ∃ u ∈ C', D.dist (w z) u ≤ 32 := ⟨z', hI_sub hz', hle⟩
      have huniq : hex.choose = z' := by
        by_contra hne
        have h1 := hex.choose_spec
        have hsep := hC_sep (Finset.mem_filter.mp h1.1).1 (Finset.mem_filter.mp (hI_sub hz')).1 hne
        have htri := tree_dist_triangle D hD hex.choose (w z) z'
        rw [D.dist_comm (u := hex.choose) (v := w z)] at htri
        omega
      have hfz : f z = some z' := by
        simp only [f, hex, ↓reduceDIte, huniq]
      exact hI_indep z hz z' hz' ⟨heq, Or.inl hfz⟩
  -- Step 4: spanned subtree `U` on `S = {root} ∪ I ∪ w(I)`.
  refine ⟨I, w, hI_card, fun z hz => (Finset.mem_filter.mp (hw_spec z (hI_sub hz))).1,
    hI_sep, hI_root, hI_avoid_w, ?_⟩
  let S : Finset V := insert root (I ∪ I.image w)
  let U := spanTree D hD root S
  have hroot_S : root ∈ S := Finset.mem_insert_self _ _
  have hU_tree : U.IsTree := spanTree_isTree D hD root S hroot_S
  have hI_S : ∀ z ∈ I, z ∈ S := fun z hz =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _ hz)
  have hI_span : ∀ z ∈ I, z ∈ spanVerts D hD root S := fun z hz =>
    subset_spanVerts D hD root S (hI_S z hz)
  -- `S.card ≤ 2 * I.card + 1`.
  have hS_card : S.card ≤ 2 * I.card + 1 := by
    calc S.card
        ≤ (I ∪ I.image w).card + 1 := Finset.card_insert_le _ _
      _ ≤ I.card + (I.image w).card + 1 := Nat.add_le_add_right (Finset.card_union_le _ _) 1
      _ ≤ I.card + I.card + 1 := Nat.add_le_add_right (Nat.add_le_add_left Finset.card_image_le _) 1
      _ = 2 * I.card + 1 := by omega
  -- `2 ≤ |V(U)|` since `I` is nonempty (`2 * n ≥ 2`) and `root ∉ I`.
  have hU_card2 : 2 ≤ Fintype.card {v : V // v ∈ spanVerts D hD root S} := by
    have hne : I.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨z0, hz0⟩
    have hne_zr : z0 ≠ root := by
      intro h; subst h; have := hI_root z0 hz0; simp at this
    have hsub : ({⟨z0, hI_span z0 hz0⟩, ⟨root, subset_spanVerts D hD root S hroot_S⟩} :
        Finset {v : V // v ∈ spanVerts D hD root S}) ⊆ Finset.univ := Finset.subset_univ _
    have hpair : ({⟨z0, hI_span z0 hz0⟩, ⟨root, subset_spanVerts D hD root S hroot_S⟩} :
        Finset {v : V // v ∈ spanVerts D hD root S}).card = 2 :=
      Finset.card_pair (fun h => hne_zr (congrArg Subtype.val h))
    exact hpair ▸ (Finset.card_le_card hsub)
  -- Total positive degree excess in `U` is at most `2 * I.card - 1`.
  have hU_excess : ∑ v : {v : V // v ∈ spanVerts D hD root S}, excessPos (U.degree v) ≤ 2 * I.card - 1 := by
    have hsum_deg : ∑ v : {v : V // v ∈ spanVerts D hD root S}, U.degree v =
        2 * ((Finset.univ : Finset {v : V // v ∈ spanVerts D hD root S}).card - 1) := by
      have h1 : ∑ v : {v : V // v ∈ spanVerts D hD root S}, U.degree v = 2 * U.edgeFinset.card := by
        convert U.sum_degrees_eq_twice_card_edges
      have h2' : U.edgeFinset.card + 1 = Fintype.card {v : V // v ∈ spanVerts D hD root S} := by
        convert hU_tree.card_edgeFinset
      rw [h1, Finset.card_univ]
      omega
    have hpos_deg : ∀ v ∈ (Finset.univ : Finset {v : V // v ∈ spanVerts D hD root S}), 1 ≤ U.degree v := by
      intro v _
      have hconn := hU_tree.connected
      have hne : ∃ u : {v : V // v ∈ spanVerts D hD root S}, u ≠ v := by
        by_contra hall; push Not at hall
        have h1 : Fintype.card {v : V // v ∈ spanVerts D hD root S} ≤ 1 :=
          Fintype.card_le_one_iff.mpr fun a b => (hall a).trans (hall b).symm
        omega
      rcases hne with ⟨u, huv⟩
      obtain ⟨p⟩ := hconn v u
      cases p with
      | nil => exact (huv rfl).elim
      | @cons _ b _ hvb _ =>
        rw [← card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨b, (U.mem_neighborFinset v b).mpr hvb⟩
    have hbal := tree_excess_eq_leaves (Finset.univ : Finset {v : V // v ∈ spanVerts D hD root S})
      hsum_deg hpos_deg (by simpa using hU_card2)
    have hleaves_le : (Finset.univ.filter fun v : {v : V // v ∈ spanVerts D hD root S} => U.degree v = 1).card ≤ S.card := by
      refine Finset.card_le_card_of_injOn Subtype.val
        (fun v hv => by
          by_contra hvS
          have h2 : 2 ≤ U.degree v := spanTree_two_le_degree_of_notMem D hD root S hroot_S v hvS
          have h1 := (Finset.mem_filter.mp hv).2
          omega)
        (fun a _ b _ h => Subtype.ext h)
    omega
  -- Define `ballExcess z` = sum of `excessPos (U.degree v)` over `U`-ball of radius `32` around `z`.
  let ballU : V → Finset {v : V // v ∈ spanVerts D hD root S} := fun z =>
    if hz : z ∈ spanVerts D hD root S then
      Finset.univ.filter fun v => U.dist ⟨z, hz⟩ v ≤ 32
    else ∅
  let ballExcess : V → ℕ := fun z => ∑ v ∈ ballU z, excessPos (U.degree v)
  have hballs_disj : (I : Set V).Pairwise fun z₁ z₂ => Disjoint (ballU z₁) (ballU z₂) := by
    intro z₁ hz₁ z₂ hz₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have h1 : D.dist z₁ v.1 ≤ 32 := by
      simp only [ballU, hI_span z₁ hz₁, ↓reduceDIte, Finset.mem_filter] at hv₁
      simpa [U, spanTree_dist] using hv₁.2
    have h2 : D.dist z₂ v.1 ≤ 32 := by
      simp only [ballU, hI_span z₂ hz₂, ↓reduceDIte, Finset.mem_filter] at hv₂
      simpa [U, spanTree_dist] using hv₂.2
    have hsep := hI_sep hz₁ hz₂ hne
    have htri := tree_dist_triangle D hD z₁ v.1 z₂
    rw [D.dist_comm (u := v.1) (v := z₂)] at htri
    omega
  have hsum_excess : ∑ z ∈ I, ballExcess z ≤ 2 * I.card - 1 := by
    calc ∑ z ∈ I, ballExcess z
        = ∑ v ∈ I.biUnion ballU, excessPos (U.degree v) :=
          (Finset.sum_biUnion hballs_disj).symm
      _ ≤ ∑ v : {v : V // v ∈ spanVerts D hD root S}, excessPos (U.degree v) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ 2 * I.card - 1 := hU_excess
  -- By `exists_many_light_balls`, at least `n` centres `z ∈ I` have `ballExcess z ≤ 3`.
  have hmany := exists_many_light_balls I n hI_card hsum_excess
  refine ⟨I.filter fun z => ballExcess z ≤ 3, Finset.filter_subset _ _, hmany, fun z hz => ?_⟩
  rcases Finset.mem_filter.mp hz with ⟨hzI, hex3⟩
  refine ⟨hI_span z hzI, ?_⟩
  let zU : {v : V // v ∈ spanVerts D hD root S} := ⟨z, hI_span z hzI⟩
  let rootU : {v : V // v ∈ spanVerts D hD root S} := ⟨root, subset_spanVerts D hD root S hroot_S⟩
  -- Branch vertices in `ballU z`: at most 3!
  let brVerts := (ballU z).filter fun v => 3 ≤ U.degree v
  have hbr_card : brVerts.card ≤ 3 := by
    refine branch_card_le_excess brVerts (excess := fun v => excessPos (U.degree v))
      (fun v hv => by
        have h3 := (Finset.mem_filter.mp hv).2
        unfold excessPos; split_ifs <;> omega) ?_
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => Nat.zero_le _)).trans hex3
  let brDists : Finset ℕ := brVerts.image fun v => U.dist zU v
  obtain ⟨b, hb_pack, hb_clear⟩ :=
    exists_clear_pack_band brDists (Finset.card_image_le.trans hbr_card)
  have hb_bounds : 2 ≤ b ∧ b ≤ 17 := by
    simp only [packBands, Finset.mem_insert, Finset.mem_singleton] at hb_pack
    rcases hb_pack with rfl | rfl | rfl | rfl <;> omega
  -- Every vertex `v` in the band `b ≤ U.dist zU v ≤ b + 4` has `U.degree v = 2`.
  have hdeg2 : ∀ v, b ≤ U.dist zU v → U.dist zU v ≤ b + 4 → U.degree v = 2 := by
    intro v hlo hhi
    have hv_ball : v ∈ ballU z := by
      simp only [ballU, hI_span z hzI, ↓reduceDIte, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by change U.dist zU v ≤ 32; omega⟩
    have hv_le2 : U.degree v ≤ 2 := by
      by_contra h3
      have hv_br : v ∈ brVerts := Finset.mem_filter.mpr ⟨hv_ball, by omega⟩
      exact hb_clear (U.dist zU v) (Finset.mem_image.mpr ⟨v, hv_br, rfl⟩) ⟨hlo, hhi⟩
    have hv_notS : v.1 ∉ S := by
      intro hvS
      have hdv : D.dist z v.1 ≤ 32 := by
        have : U.dist zU v ≤ 32 := by omega
        simpa [U, zU, spanTree_dist] using this
      have hdv_pos : 0 < D.dist z v.1 := by
        have : 0 < U.dist zU v := by omega
        simpa [U, zU, spanTree_dist] using this
      simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hvS
      rcases hvS with hr | hz' | ⟨z', hz'I, hwz'⟩
      · have := hI_root z hzI; rw [hr] at hdv; omega
      · by_cases heq : v.1 = z
        · rw [heq] at hdv_pos; simp at hdv_pos
        · have := hI_sep hzI hz' (Ne.symm heq); omega
      · have h1 := hI_avoid_w z' hz'I z hzI
        rw [hwz', D.dist_comm] at h1; omega
    have hv_ge2 : 2 ≤ U.degree v := spanTree_two_le_degree_of_notMem D hD root S hroot_S v hv_notS
    omega
  -- Inner excess (distances `< b`) is at most `3`.
  have hinner_ex : ∑ v ∈ Finset.univ.filter (fun v => U.dist zU v < b),
      (if 2 ≤ U.degree v then U.degree v - 2 else 0) ≤ 3 := by
    have hsub : Finset.univ.filter (fun v => U.dist zU v < b) ⊆ ballU z := by
      intro v hv
      simp only [ballU, hI_span z hzI, ↓reduceDIte, Finset.mem_filter] at hv ⊢
      exact ⟨Finset.mem_univ _, by change U.dist zU v ≤ 32; omega⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)).trans hex3
  have hroot_far : b ≤ U.dist zU rootU := by
    have := hI_root z hzI
    have hdist_eq : U.dist zU rootU = D.dist z root := spanTree_dist D hD root S zU rootU
    omega
  obtain ⟨h1, h5, hpaths⟩ := degree_two_band U hU_tree zU rootU b (by omega) hroot_far
    (fun v hlo hhi => hdeg2 v hlo (by omega)) hinner_ex
  refine ⟨b, hb_pack, h1, h5, hdeg2, fun v hv => ?_⟩
  obtain ⟨u, hu, p, hp⟩ := hpaths v hv
  have hveq : U.dist zU v = b := hv
  have hueq : U.dist zU u = b + 4 := by omega
  exact ⟨u, hueq, p, hp⟩

end PackMain

end Section2
end CoulombR3

