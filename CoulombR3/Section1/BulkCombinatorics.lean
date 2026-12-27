import CoulombR3.Section1.Bulk

/-!
# Deterministic graph-combinatorial part of Proposition `p:bulk` (Step 1)

This file formalizes the graph-combinatorial part of Step 1 of the proof of
Proposition `p:bulk` in Section 1.4 of the paper:

* the strong components have size at most `K0`;
* the row bound `(eq:row)`;
* the two-edge row bound `(eq:row2)`.

The definitions of the weights, arms, arm sums, strong graph and tree condition are
imported from `Bulk.lean`.  The main results are

* `strongComponent_card_le_of_treeBound` and its specialization
  `bulkStrongComponent_card_le` (item 1);
* `armFamily_sum_bound` and `rowSum_le_of_armSum`, and their specialization
  `bulkRowSum_bound` (item 2);
* `rowTwoEdgeSum_le_of_armSum` and its specialization
  `bulkTwoEdgeRowSum_bound` (item 3).

The helper `bulkWeight_nonneg_of_physical` derives the off-diagonal nonnegativity
hypothesis from `IsPhysicalSystem` and the separation assumption of the physical system.

The combinatorial inequalities are valid for arbitrary nonnegative off-diagonal weights
(`∀ i j, i ≠ j → 0 ≤ w i j`); the diagonal weights are never used by arms.  The
specialized bulk statements additionally use the hypotheses `P.N = (N : ℝ)` and
`2 ≤ probeLog N` (which is the only "large `N`" condition needed for the row bounds).
They give the explicit constants `exp (2 C_*)` for `(eq:row)` and
`bulkK0 β * exp (2 C_*)` for `(eq:row2)`.

The file contains no `sorry`.
-/

open scoped BigOperators
open Finset
open MeasureTheory Set

namespace CoulombR3
namespace Section1

/-! ### General finite-graph lemmas about connected induced subgraphs -/

section GraphLemmas

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- The graph induced on a singleton is connected. -/
lemma induce_singleton_connected (H : SimpleGraph V) (y : V) :
    (H.induce ({y} : Set V)).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨y, by simp⟩, ?_⟩
  intro w
  have hw : w = ⟨y, by simp⟩ := by
    apply Subtype.ext
    exact Set.mem_singleton_iff.mp w.2
  subst hw
  exact SimpleGraph.Reachable.refl _

omit [Fintype V] in
/-- A walk that starts in `S` and ends outside `S` has an edge crossing from `S` to
its complement. -/
lemma walk_exists_adj_crossing (H : SimpleGraph V) {u v : V} (p : H.Walk u v) :
    ∀ (S : Finset V), u ∈ S → v ∉ S → ∃ x ∈ S, ∃ y ∉ S, H.Adj x y := by
  induction p with
  | nil => intro S hu hv; exact absurd hu hv
  | @cons a b c h q ih =>
      intro S ha hc
      by_cases hb : b ∈ S
      · exact ih S hb hc
      · exact ⟨a, ha, b, hb, h⟩

/-- In a connected graph any nonempty proper finite set of vertices has an edge leaving
it. -/
lemma exists_adj_crossing_of_connected (H : SimpleGraph V) (hH : H.Connected)
    (S : Finset V) (hne : S.Nonempty) (hproper : S.card < Fintype.card V) :
    ∃ x ∈ S, ∃ y ∉ S, H.Adj x y := by
  obtain ⟨u, hu⟩ := hne
  have hnot : ∃ y : V, y ∉ S := by
    have hlt : S.card < (Finset.univ : Finset V).card := by simpa using hproper
    obtain ⟨y, -, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨y, hy⟩
  obtain ⟨v, hv⟩ := hnot
  obtain ⟨p⟩ := hH u v
  exact walk_exists_adj_crossing H p S hu hv

/-- Every finite connected graph contains a connected induced subgraph on any prescribed
number of vertices (between `1` and the total number of vertices). -/
lemma exists_connected_induce_of_card_le (H : SimpleGraph V) (hH : H.Connected) :
    ∀ m : ℕ, 1 ≤ m → m ≤ Fintype.card V →
      ∃ S : Finset V, S.card = m ∧ (H.induce (S : Set V)).Connected := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ n ih =>
      intro hm hcard
      cases n with
      | zero =>
          obtain ⟨v⟩ := hH.nonempty
          refine ⟨{v}, by simp, ?_⟩
          rw [Finset.coe_singleton]
          exact induce_singleton_connected H v
      | succ n =>
          obtain ⟨S, hScard, hSconn⟩ := ih (by omega) (by omega)
          have hproper : S.card < Fintype.card V := by omega
          have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨x, hxS, y, hyS, hxy⟩ :=
            exists_adj_crossing_of_connected H hH S hSne hproper
          refine ⟨insert y S, ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem hyS, hScard]
          · have hconn := SimpleGraph.connected_induce_union
                (G := H) (s := (S : Set V)) (t := {y}) (v := x) (w := y)
                hSconn.preconnected (induce_singleton_connected H y).preconnected
                (by simpa using hxS) (by simp) hxy
            have hset : ((insert y S : Finset V) : Set V) = (S : Set V) ∪ {y} := by
              ext z
              simp
            rw [hset]
            exact hconn

/-- Every finite connected graph contains a tree on any prescribed number of vertices,
embedded as a subgraph. -/
lemma exists_tree_embedding (H : SimpleGraph V) (hH : H.Connected)
    (m : ℕ) (hm : 1 ≤ m) (hcard : m ≤ Fintype.card V) :
    ∃ (T : SimpleGraph (Fin m)) (φ : Fin m → V),
      Function.Injective φ ∧ T.IsTree ∧
        ∀ a b, T.Adj a b → H.Adj (φ a) (φ b) := by
  obtain ⟨S, hScard, hSconn⟩ := exists_connected_induce_of_card_le H hH m hm hcard
  let H' : SimpleGraph S := H.induce (S : Set V)
  have hH' : H'.Connected := hSconn
  obtain ⟨T1, hT1le, hT1⟩ := hH'.exists_isTree_le
  have hcardS : Fintype.card S = m := by simpa using hScard
  let f : Fin m ≃ S := (Fintype.equivFinOfCardEq hcardS).symm
  refine ⟨T1.comap f, fun a => (f a).val, ?_, ?_, ?_⟩
  · intro a b hab
    exact f.injective (Subtype.ext hab)
  · exact (SimpleGraph.Iso.comap f T1).isTree_iff.mpr hT1
  · intro a b hab
    exact hT1le hab

end GraphLemmas

/-! ### Strong components have bounded size -/

/-- If all tree weights on `K0 + 1` vertices are at most `R`, then every connected
component of the graph of edges with weight larger than `β` (base `x`) has at most `K0`
vertices, provided `x^(β K0) > R`. -/
theorem strongComponent_card_le_of_treeBound
    {k : ℕ} (H : SimpleGraph (Fin k)) (w : Fin k → Fin k → ℝ)
    (hw : ∀ i j, w i j = w j i) (K0 : ℕ) (β x : ℝ)
    (hH : ∀ i j, H.Adj i j ↔ i ≠ j ∧ x ^ β < w i j)
    (htree : IsWeightTreeBound w hw K0 (x ^ (2 : ℝ)))
    (hx : 1 < x) (hβ : 0 < β) (hK : (4 : ℝ) ≤ β * (K0 : ℝ)) :
    ∀ i, (bulkStrongComponent H i).card ≤ K0 := by
  classical
  -- first, a lower bound for the tree product when every edge is strong
  have hK0pos : 0 < K0 := by
    have : (0 : ℝ) < (K0 : ℝ) := by nlinarith
    exact_mod_cast this
  have hprod_gt : ∀ (m : ℕ) (T : SimpleGraph (Fin m)) (φ : Fin m → Fin k),
      T.edgeFinset.Nonempty →
      (∀ a b, T.Adj a b → x ^ β < w (φ a) (φ b)) →
      (x ^ β) ^ T.edgeFinset.card < weightTreeProduct w hw T φ := by
    intro m T φ hne hstrong
    unfold weightTreeProduct
    have hlt := Finset.prod_lt_prod_of_nonempty₀
      (s := T.edgeFinset)
      (f := fun _ : Sym2 (Fin m) => x ^ β)
      (g := fun e : Sym2 (Fin m) =>
        Sym2.lift ⟨fun a b => w (φ a) (φ b), fun a b => hw (φ a) (φ b)⟩ e)
      (fun _ _ => Real.rpow_pos_of_pos (by linarith) β) ?_ hne
    · simpa [Finset.prod_const] using hlt
    · intro e he
      have heset : e ∈ T.edgeSet := (SimpleGraph.mem_edgeFinset).mp he
      have key : ∀ e : Sym2 (Fin m), e ∈ T.edgeSet →
          x ^ β < Sym2.lift ⟨fun a b => w (φ a) (φ b),
            fun a b => hw (φ a) (φ b)⟩ e := by
        intro e
        refine Sym2.ind ?_ e
        intro a b hab
        have hTadj : T.Adj a b := (SimpleGraph.mem_edgeSet T).mp hab
        rw [Sym2.lift_mk]
        exact hstrong a b hTadj
      exact key e heset
  intro i
  by_contra hle
  let C : Finset (Fin k) := bulkStrongComponent H i
  change ¬ C.card ≤ K0 at hle
  have hcard : K0 + 1 ≤ C.card := by omega
  -- the induced graph on the strong component is connected
  have hHcomp : (H.induce (C : Set (Fin k))).Connected := by
    have hC : (C : Set (Fin k)) = (H.connectedComponentMk i).supp := by
      ext j
      simp [C, bulkStrongComponent, SimpleGraph.ConnectedComponent.mem_supp_iff,
        SimpleGraph.ConnectedComponent.eq, SimpleGraph.reachable_comm]
    rw [hC]
    exact SimpleGraph.ConnectedComponent.connected_toSimpleGraph (H.connectedComponentMk i)
  have hFcard : K0 + 1 ≤ Fintype.card (C : Set (Fin k)) := by
    simpa using hcard
  obtain ⟨T, ψ, hψinj, hTtree, hTle⟩ :=
    exists_tree_embedding (H.induce (C : Set (Fin k))) hHcomp (K0 + 1)
      (by omega) hFcard
  let φ : Fin (K0 + 1) → Fin k := fun a => (ψ a).val
  have hφinj : Function.Injective φ := by
    intro a b hab
    exact hψinj (Subtype.ext hab)
  have hφstrong : ∀ a b, T.Adj a b → x ^ β < w (φ a) (φ b) := by
    intro a b hab
    have hHadj : (H.induce (C : Set (Fin k))).Adj (ψ a) (ψ b) := hTle a b hab
    have hH' : H.Adj (ψ a).val (ψ b).val := hHadj
    exact ((hH (φ a) (φ b)).mp hH').2
  have hedgecard : T.edgeFinset.card = K0 := by
    have h := hTtree.card_edgeFinset
    simp at h
    omega
  have hne : T.edgeFinset.Nonempty := by
    apply Finset.card_pos.mp
    rw [hedgecard]
    omega
  have htree_le : weightTreeProduct w hw T φ ≤ x ^ (2 : ℝ) :=
    htree T φ hφinj hTtree hedgecard
  have hpow := hprod_gt (K0 + 1) T φ hne hφstrong
  have hpow2 : (x ^ β) ^ K0 < weightTreeProduct w hw T φ := by
    simpa [hedgecard] using hpow
  -- compare `(x^β)^K0` with `x^2`
  have hpow_eq : (x ^ β) ^ K0 = x ^ (β * (K0 : ℝ)) := by
    rw [← Real.rpow_natCast (x ^ β) K0, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ x)]
  have h4le : (4 : ℝ) ≤ β * (K0 : ℝ) := hK
  have hx4le : x ^ 4 ≤ x ^ (β * (K0 : ℝ)) := by
    simpa [Real.rpow_natCast] using
      Real.rpow_le_rpow_of_exponent_le (le_of_lt hx) h4le
  have h24 : x ^ (2 : ℝ) < x ^ 4 := by
    have hx2 : 1 < x ^ 2 := by nlinarith
    have hx2r : x ^ (2 : ℝ) = x ^ 2 := by norm_num [Real.rpow_natCast]
    rw [hx2r]
    have hxpos : 0 < x := by linarith
    calc x ^ 2 = x ^ 2 * 1 := by ring
      _ < x ^ 2 * x ^ 2 := mul_lt_mul_of_pos_left hx2 (pow_pos hxpos 2)
      _ = x ^ 4 := by ring
  have hx2_lt : x ^ (2 : ℝ) < (x ^ β) ^ K0 := by
    rw [hpow_eq]
    linarith
  linarith

/-- `K0 = ⌈4/β⌉` satisfies `β K0 ≥ 4`. -/
lemma beta_mul_bulkK0_ge_four {β : ℝ} (hβ : 0 < β) :
    (4 : ℝ) ≤ β * (bulkK0 β : ℝ) := by
  unfold bulkK0
  have hle : (4 / β : ℝ) ≤ ((Nat.ceil (4 / β) : ℕ) : ℝ) := Nat.le_ceil _
  have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hβ)
  have hcalc : β * (4 / β) = 4 := by field_simp
  rw [hcalc] at hmul
  exact hmul

/-- `K0 = ⌈4/β⌉` is positive when `β > 0`. -/
lemma one_le_bulkK0 {β : ℝ} (hβ : 0 < β) : 1 ≤ bulkK0 β := by
  have h := beta_mul_bulkK0_ge_four hβ
  have hpos : (0 : ℝ) < (bulkK0 β : ℝ) := by nlinarith
  have hposNat : 0 < bulkK0 β := by exact_mod_cast hpos
  omega

/-- Specialization of `strongComponent_card_le_of_treeBound` to the strong graph and
tree condition of `Bulk.lean`. -/
theorem bulkStrongComponent_card_le {k : ℕ} (P : GroupSystem k) (T A₀ β : ℝ)
    (hN : 1 < P.N) (hβ : 0 < β)
    (htree : bulkTreeCondition P T A₀ (bulkK0 β)) :
    ∀ i : Fin k,
      (bulkStrongComponent (bulkStrongGraph P T A₀ β) i).card ≤ bulkK0 β := by
  unfold bulkTreeCondition at htree
  refine strongComponent_card_le_of_treeBound (bulkStrongGraph P T A₀ β)
    (bulkWeight P T A₀) (bulkWeight_symm P T A₀) (bulkK0 β) β P.N ?_ htree hN hβ
    (beta_mul_bulkK0_ge_four hβ)
  intro i j
  rfl



lemma prod_le_prod_image_of_nonneg_le_one
    {α ι : Type*} [DecidableEq α] [Fintype ι]
    (x : α → ℝ) (p : ι → α)
    (h0 : ∀ i, 0 ≤ x (p i)) (h1 : ∀ i, x (p i) ≤ 1) :
    ∏ i, x (p i) ≤ ∏ a ∈ Finset.univ.image p, x a := by
  classical
  calc ∏ i, x (p i)
      = ∏ b ∈ Finset.univ.image p,
          x b ^ ((Finset.univ : Finset ι).filter (fun i => p i = b)).card := by
        simpa using (Finset.prod_comp (s := (Finset.univ : Finset ι)) (f := x) (g := p))
    _ ≤ ∏ b ∈ Finset.univ.image p, x b := by
        apply Finset.prod_le_prod₀
        · intro b hb
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hb
          exact pow_nonneg (h0 i) _
        · intro b hb
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hb
          have hcpos : 0 < ((Finset.univ : Finset ι).filter (fun j => p j = p i)).card := by
            refine Finset.card_pos.mpr ⟨i, ?_⟩
            simp
          simpa using pow_le_of_le_one (h0 i) (h1 i) (Nat.ne_of_gt hcpos)

lemma card_fiber_image_le {α : Type*} [DecidableEq α] (s J : Finset α) (k : ℕ) :
    ((Fintype.piFinset (fun _ : Fin k => s)).filter
        (fun p : Fin k → α => (Finset.univ.image p) = J)).card ≤ J.card ^ k := by
  classical
  set F : Finset (Fin k → α) := Fintype.piFinset (fun _ : Fin k => s) with hF
  set fib : Finset (Fin k → α) := F.filter (fun p => (Finset.univ.image p) = J) with hfib
  let inj : {p : Fin k → α // p ∈ fib} → (Fin k → J) := fun p i =>
    ⟨p.1 i, by
      have hrange : (Finset.univ.image p.1) = J := (Finset.mem_filter.mp p.2).2
      have hmem : p.1 i ∈ Finset.univ.image p.1 :=
        Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      simpa [hrange] using hmem⟩
  have hinj : Function.Injective inj := by
    intro p q hpq
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun hpq i)
  have hle : Fintype.card {p : Fin k → α // p ∈ fib} ≤ Fintype.card (Fin k → J) :=
    Fintype.card_le_of_injective inj hinj
  have hcardfun : Fintype.card (Fin k → J) = J.card ^ k := by
    simp
  calc fib.card = Fintype.card {p : Fin k → α // p ∈ fib} := (Fintype.card_coe fib).symm
    _ ≤ Fintype.card (Fin k → J) := hle
    _ = J.card ^ k := hcardfun

lemma sum_pow_le_card_pow_mul_sum_prod
    {α : Type*} [DecidableEq α] (s : Finset α) (x : α → ℝ)
    (h0 : ∀ a ∈ s, 0 ≤ x a) (h1 : ∀ a ∈ s, x a ≤ 1) (k : ℕ) :
    (∑ a ∈ s, x a) ^ k ≤
      (k : ℝ) ^ k * ∑ J ∈ s.powerset.filter (fun J => J.card ≤ k), ∏ a ∈ J, x a := by
  classical
  rw [Finset.sum_pow']
  set F : Finset (Fin k → α) := Fintype.piFinset (fun _ : Fin k => s) with hF
  have hle1 : ∀ p ∈ F, ∏ i : Fin k, x (p i) ≤ ∏ a ∈ Finset.univ.image p, x a := by
    intro p hp
    apply prod_le_prod_image_of_nonneg_le_one x p
    · intro i
      exact h0 (p i) ((Fintype.mem_piFinset.mp hp) i)
    · intro i
      exact h1 (p i) ((Fintype.mem_piFinset.mp hp) i)
  have hmapsTo : ∀ p ∈ F, (Finset.univ.image p) ∈ s.powerset := by
    intro p hp
    refine Finset.mem_powerset.mpr ?_
    intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
    exact (Fintype.mem_piFinset.mp hp) i
  have hgroup : ∑ p ∈ F, ∏ a ∈ Finset.univ.image p, x a
      = ∑ J ∈ s.powerset, ∑ p ∈ F.filter (fun p : Fin k → α => Finset.univ.image p = J),
          ∏ a ∈ J, x a := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := F) (t := s.powerset)
      (g := fun p : Fin k → α => Finset.univ.image p) hmapsTo
      (f := fun p : Fin k → α => ∏ a ∈ Finset.univ.image p, x a)
    rw [← hfib]
    apply Finset.sum_congr rfl
    intro J hJ
    apply Finset.sum_congr rfl
    intro p hp
    rw [(Finset.mem_filter.mp hp).2]
  have hinner : ∀ J ∈ s.powerset,
      ∑ p ∈ F.filter (fun p : Fin k → α => Finset.univ.image p = J), ∏ a ∈ J, x a
        ≤ (k : ℝ) ^ k * ∏ a ∈ J, x a := by
    intro J hJ
    have hJsub : J ⊆ s := Finset.mem_powerset.mp hJ
    have hprod_nonneg : 0 ≤ ∏ a ∈ J, x a :=
      Finset.prod_nonneg (fun a ha => h0 a (hJsub ha))
    have hsum_const :
        ∑ p ∈ F.filter (fun p : Fin k → α => Finset.univ.image p = J), ∏ a ∈ J, x a
          = (((F.filter (fun p : Fin k → α => Finset.univ.image p = J)).card : ℕ) : ℝ) *
              ∏ a ∈ J, x a := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsum_const]
    have hcard : (F.filter (fun p : Fin k → α => Finset.univ.image p = J)).card ≤ k ^ k := by
      by_cases hJk : J.card ≤ k
      · have hle := card_fiber_image_le s J k
        have hpow : J.card ^ k ≤ k ^ k := Nat.pow_le_pow_left hJk k
        exact le_trans hle hpow
      · have hempty : F.filter (fun p : Fin k → α => Finset.univ.image p = J) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro p hp
          have hrange : (Finset.univ.image p) = J := (Finset.mem_filter.mp hp).2
          have himg : (Finset.univ.image p).card ≤ (Finset.univ : Finset (Fin k)).card :=
            Finset.card_image_le
          rw [hrange] at himg
          simp at himg
          omega
        simp [hempty]
    calc (((F.filter (fun p : Fin k → α => Finset.univ.image p = J)).card : ℕ) : ℝ) *
          ∏ a ∈ J, x a
        ≤ ((k ^ k : ℕ) : ℝ) * ∏ a ∈ J, x a := by
          apply mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hprod_nonneg
      _ = (k : ℝ) ^ k * ∏ a ∈ J, x a := by
          push_cast
          ring
  have hrestrict : ∑ J ∈ s.powerset,
      ∑ p ∈ F.filter (fun p : Fin k → α => Finset.univ.image p = J), ∏ a ∈ J, x a
        = ∑ J ∈ s.powerset.filter (fun J => J.card ≤ k),
          ∑ p ∈ F.filter (fun p : Fin k → α => Finset.univ.image p = J), ∏ a ∈ J, x a := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro J hJ hJnot
    have hJk : ¬ J.card ≤ k := by
      intro h
      exact hJnot (Finset.mem_filter.mpr ⟨hJ, h⟩)
    have hempty : F.filter (fun p : Fin k → α => Finset.univ.image p = J) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have hrange : (Finset.univ.image p) = J := (Finset.mem_filter.mp hp).2
      have himg : (Finset.univ.image p).card ≤ (Finset.univ : Finset (Fin k)).card :=
        Finset.card_image_le
      rw [hrange] at himg
      simp at himg
      omega
    simp [hempty]
  calc ∑ p ∈ F, ∏ i : Fin k, x (p i)
      ≤ ∑ p ∈ F, ∏ a ∈ Finset.univ.image p, x a := Finset.sum_le_sum hle1
    _ = ∑ J ∈ s.powerset,
          ∑ p ∈ F.filter (fun p : Fin k → α => Finset.univ.image p = J), ∏ a ∈ J, x a := hgroup
    _ = ∑ J ∈ s.powerset.filter (fun J => J.card ≤ k),
          ∑ p ∈ F.filter (fun p : Fin k → α => Finset.univ.image p = J), ∏ a ∈ J, x a := hrestrict
    _ ≤ ∑ J ∈ s.powerset.filter (fun J => J.card ≤ k),
          (k : ℝ) ^ k * ∏ a ∈ J, x a :=
        Finset.sum_le_sum (fun J hJ => hinner J (Finset.mem_filter.mp hJ).1)
    _ = (k : ℝ) ^ k * ∑ J ∈ s.powerset.filter (fun J => J.card ≤ k), ∏ a ∈ J, x a := by
        rw [Finset.mul_sum]

lemma le_of_pow_le_mul_pow (S B : ℝ) (M : ℕ) (hM : 1 ≤ M) (hS : 0 ≤ S) (hB : 0 ≤ B)
    (h : S ^ M ≤ (M : ℝ) ^ M * B) :
    S ≤ (M : ℝ) * B ^ (1 / (M : ℝ)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have h' : S ^ (M : ℝ) ≤ (M : ℝ) ^ (M : ℝ) * B := by
    simpa [Real.rpow_natCast] using h
  have hSpow : 0 ≤ S ^ (M : ℝ) := by positivity
  have hroot := Real.rpow_le_rpow hSpow h' (z := 1 / (M : ℝ)) (by positivity)
  have hleft : (S ^ (M : ℝ)) ^ (1 / (M : ℝ)) = S := by
    rw [← Real.rpow_mul hS]
    have hmul : (M : ℝ) * (1 / (M : ℝ)) = 1 := by field_simp
    rw [hmul, Real.rpow_one]
  have hright : ((M : ℝ) ^ (M : ℝ) * B) ^ (1 / (M : ℝ)) =
      (M : ℝ) * B ^ (1 / (M : ℝ)) := by
    rw [Real.mul_rpow (by positivity) hB]
    have hbase : ((M : ℝ) ^ (M : ℝ)) ^ (1 / (M : ℝ)) = (M : ℝ) := by
      rw [← Real.rpow_mul (le_of_lt hMpos)]
      have hmul : (M : ℝ) * (1 / (M : ℝ)) = 1 := by field_simp
      rw [hmul, Real.rpow_one]
    rw [hbase]
  rwa [hleft, hright] at hroot

lemma armWeight_nonneg {N : ℕ} (w : Fin N → Fin N → ℝ)
    (hw0 : ∀ i j, i ≠ j → 0 ≤ w i j)
    (i : Fin N) (a : Arm N) (ha : Arm.ValidFrom i a) : 0 ≤ Arm.weight w i a := by
  cases a with
  | inl j =>
      have hij : i ≠ j := by
        have h := ha.1
        simpa [Arm.vertices] using h
      simpa [Arm.weight] using hw0 i j hij
  | inr p =>
      obtain ⟨j, k⟩ := p
      have hij : i ≠ j := by
        have h := ha.1
        simp only [Arm.vertices, Finset.mem_insert, Finset.mem_singleton, not_or] at h
        exact h.1
      have hjk : j ≠ k := by
        simpa [Arm.ValidFrom, Arm.Distinct] using ha.2
      simp only [Arm.weight]
      exact mul_nonneg (hw0 i j hij) (hw0 j k hjk)

lemma armFamily_sum_bound {N : ℕ} (w : Fin N → Fin N → ℝ)
    (hw0 : ∀ i j, i ≠ j → 0 ≤ w i j)
    (i : Fin N) (M : ℕ) (hM : 1 ≤ M) (B : ℝ) (hB0 : 0 ≤ B)
    (harm : armSum w i M ≤ B)
    (σ : Finset (Arm N)) (hσ : IsArmFamily i σ) :
    ∑ a ∈ σ, min 1 (Arm.weight w i a) ≤ (M : ℝ) * B ^ (1 / (M : ℝ)) := by
  classical
  let x : Arm N → ℝ := fun a => min 1 (Arm.weight w i a)
  have hx0 : ∀ a ∈ σ, 0 ≤ x a := by
    intro a ha
    exact le_min zero_le_one (armWeight_nonneg w hw0 i a (hσ.1 a ha))
  have hx1 : ∀ a ∈ σ, x a ≤ 1 := by
    intro a _
    exact min_le_left _ _
  have hxle : ∀ a ∈ σ, x a ≤ Arm.weight w i a := by
    intro a _
    exact min_le_right _ _
  have hpower := sum_pow_le_card_pow_mul_sum_prod σ x hx0 hx1 M
  have hsub : σ.powerset.filter (fun J => J.card ≤ M) ⊆
      (Finset.univ : Finset (Finset (Arm N))).filter
        (fun J => J.card ≤ M ∧ IsArmFamily i J) := by
    intro J hJ
    rw [Finset.mem_filter] at hJ
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hJ.2, ?_⟩
    constructor
    · intro a ha
      exact hσ.1 a ((Finset.mem_powerset.mp hJ.1) ha)
    · intro a ha b hb hab
      exact hσ.2 a ((Finset.mem_powerset.mp hJ.1) ha)
        b ((Finset.mem_powerset.mp hJ.1) hb) hab
  have hprod_le : ∑ J ∈ σ.powerset.filter (fun J => J.card ≤ M), ∏ a ∈ J, x a
      ≤ armSum w i M := by
    calc ∑ J ∈ σ.powerset.filter (fun J => J.card ≤ M), ∏ a ∈ J, x a
        ≤ ∑ J ∈ σ.powerset.filter (fun J => J.card ≤ M),
            ∏ a ∈ J, Arm.weight w i a := by
          apply Finset.sum_le_sum
          intro J hJ
          apply Finset.prod_le_prod₀
          · intro a ha
            have hJsub : J ⊆ σ := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1
            exact le_min zero_le_one (armWeight_nonneg w hw0 i a (hσ.1 a (hJsub ha)))
          · intro a ha
            exact hxle a ((Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1) ha)
      _ ≤ ∑ J ∈ (Finset.univ : Finset (Finset (Arm N))).filter
              (fun J => J.card ≤ M ∧ IsArmFamily i J), ∏ a ∈ J, Arm.weight w i a := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hsub
            intro J hJ _
            have hJarm : IsArmFamily i J := (Finset.mem_filter.mp hJ).2.2
            exact Finset.prod_nonneg (fun a ha => armWeight_nonneg w hw0 i a (hJarm.1 a ha))
      _ = armSum w i M := by
            rfl
  have hbound : (∑ a ∈ σ, x a) ^ M ≤ (M : ℝ) ^ M * B := by
    calc (∑ a ∈ σ, x a) ^ M
        ≤ (M : ℝ) ^ M * ∑ J ∈ σ.powerset.filter (fun J => J.card ≤ M), ∏ a ∈ J, x a := hpower
      _ ≤ (M : ℝ) ^ M * armSum w i M := by
          apply mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ ≤ (M : ℝ) ^ M * B := by
          apply mul_le_mul_of_nonneg_left harm (by positivity)
  have hS0 : 0 ≤ ∑ a ∈ σ, x a := Finset.sum_nonneg hx0
  exact le_of_pow_le_mul_pow (∑ a ∈ σ, x a) B M hM hS0 hB0 hbound

open CoulombR3.Section1
open scoped BigOperators
open Finset

noncomputable def strongRank {N : ℕ} (H : SimpleGraph (Fin N)) (j : Fin N) : ℕ := by
  classical
  exact ((bulkStrongComponent H j).filter (fun l => l < j)).card

lemma strongRank_lt {N : ℕ} (H : SimpleGraph (Fin N)) {K0 : ℕ}
    (hcomp : ∀ j, (bulkStrongComponent H j).card ≤ K0) (j : Fin N) :
    strongRank H j < K0 := by
  classical
  unfold strongRank
  have hsub : (bulkStrongComponent H j).filter (fun l => l < j) ⊆ bulkStrongComponent H j :=
    Finset.filter_subset _ _
  have hproper : (bulkStrongComponent H j).filter (fun l => l < j) ⊂ bulkStrongComponent H j := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
    intro heq
    have hjmem : j ∈ (bulkStrongComponent H j).filter (fun l => l < j) := by
      rw [heq]
      simp [bulkStrongComponent]
    exact (lt_irrefl j) (Finset.mem_filter.mp hjmem).2
  have hlt := Finset.card_lt_card hproper
  have := hcomp j
  omega

lemma strongRank_eq_of_reachable_of_eq {N : ℕ} (H : SimpleGraph (Fin N)) {j1 j2 : Fin N}
    (hreach : H.Reachable j1 j2) (hrank : strongRank H j1 = strongRank H j2) : j1 = j2 := by
  classical
  by_contra hne
  have key : ∀ a b : Fin N, H.Reachable a b → a < b →
      strongRank H a = strongRank H b → False := by
    intro a b hab hlt hrankeq
    have hcomp_eq : bulkStrongComponent H a = bulkStrongComponent H b := by
      ext l
      simp only [bulkStrongComponent, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; exact hab.symm.trans h
      · intro h; exact hab.trans h
    have hsub : (bulkStrongComponent H a).filter (fun l => l < a) ⊆
        (bulkStrongComponent H b).filter (fun l => l < b) := by
      intro l hl
      rw [Finset.mem_filter] at hl ⊢
      refine ⟨?_, ?_⟩
      · rw [← hcomp_eq]
        exact hl.1
      · exact lt_trans hl.2 hlt
    have hamem : a ∈ (bulkStrongComponent H b).filter (fun l => l < b) := by
      rw [Finset.mem_filter]
      refine ⟨?_, hlt⟩
      simpa [bulkStrongComponent] using hab.symm
    have hanot : a ∉ (bulkStrongComponent H a).filter (fun l => l < a) := by
      rw [Finset.mem_filter]
      exact fun h => (lt_irrefl a) h.2
    have hssub : (bulkStrongComponent H a).filter (fun l => l < a) ⊂
        (bulkStrongComponent H b).filter (fun l => l < b) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
      intro heq
      exact hanot (heq ▸ hamem)
    have hcard := Finset.card_lt_card hssub
    unfold strongRank at hrankeq
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact key j1 j2 hreach hlt hrank
  · exact key j2 j1 hreach.symm hgt hrank.symm

lemma arms_same_rank_isArmFamily {N : ℕ} (H : SimpleGraph (Fin N))
    (w : Fin N → Fin N → ℝ) (threshold : ℝ)
    (hH : ∀ a b, H.Adj a b ↔ a ≠ b ∧ threshold < w a b)
    (i : Fin N) (k : Fin N → Fin N) (hk_ne : ∀ j, k j ≠ j) (r : ℕ) :
    IsArmFamily i ((Finset.univ.filter (fun j : Fin N =>
      j ≠ i ∧ threshold < w j (k j) ∧ k j ≠ i ∧ strongRank H j = r)).image
        (fun j => (Sum.inr (j, k j) : Arm N))) := by
  classical
  set S : Finset (Fin N) := Finset.univ.filter (fun j : Fin N =>
    j ≠ i ∧ threshold < w j (k j) ∧ k j ≠ i ∧ strongRank H j = r) with hS
  constructor
  · intro a ha
    rw [Finset.mem_image] at ha
    obtain ⟨j, hjS, rfl⟩ := ha
    rw [Finset.mem_filter] at hjS
    refine ⟨?_, ?_⟩
    · simp only [Arm.vertices, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hjS.2.1 h.symm, fun h => hjS.2.2.2.1 h.symm⟩
    · exact (hk_ne j).symm
  · intro a ha b hb hab
    rw [Finset.mem_image] at ha hb
    obtain ⟨j1, hj1S, rfl⟩ := ha
    obtain ⟨j2, hj2S, rfl⟩ := hb
    rw [Finset.mem_filter] at hj1S hj2S
    have hjne : j1 ≠ j2 := by
      intro h
      apply hab
      subst h
      rfl
    have hreach1 : H.Reachable j1 (k j1) := by
      have hadj : H.Adj j1 (k j1) := (hH j1 (k j1)).mpr ⟨(hk_ne j1).symm, hj1S.2.2.1⟩
      exact hadj.reachable
    have hreach2 : H.Reachable j2 (k j2) := by
      have hadj : H.Adj j2 (k j2) := (hH j2 (k j2)).mpr ⟨(hk_ne j2).symm, hj2S.2.2.1⟩
      exact hadj.reachable
    have hnreach : ¬ H.Reachable j1 j2 := by
      intro hreach
      have hrankeq : strongRank H j1 = strongRank H j2 := by
        rw [hj1S.2.2.2.2, hj2S.2.2.2.2]
      exact hjne (strongRank_eq_of_reachable_of_eq H hreach hrankeq)
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [Arm.vertices, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
    have hcomp1 : H.Reachable j1 z := by
      rcases hz1 with hz | hz
      · rw [hz]
      · rw [hz]
        exact hreach1
    have hcomp2 : H.Reachable j2 z := by
      rcases hz2 with hz | hz
      · rw [hz]
      · rw [hz]
        exact hreach2
    exact hnreach (hcomp1.trans hcomp2.symm)

open Finset

lemma rowTwoEdgeSum_le_of_armSum {N : ℕ} (H : SimpleGraph (Fin N))
    (w : Fin N → Fin N → ℝ) (hw0 : ∀ a b, a ≠ b → 0 ≤ w a b) (threshold : ℝ)
    (hH : ∀ a b, H.Adj a b ↔ a ≠ b ∧ threshold < w a b)
    (i : Fin N) (K0 : ℕ)
    (hcomp : ∀ j, (bulkStrongComponent H j).card ≤ K0)
    (k : Fin N → Fin N) (hk_ne : ∀ j, k j ≠ j)
    (hk_max : ∀ j l, l ≠ j → w j l ≤ w j (k j))
    (M : ℕ) (hM : 1 ≤ M) (B : ℝ) (hB0 : 0 ≤ B)
    (harm : armSum w i M ≤ B) :
    ∑ j ∈ (Finset.univ.filter (fun j : Fin N =>
        j ≠ i ∧ threshold < w j (k j) ∧ k j ≠ i)),
        min 1 (w i j * w j (k j)) ≤
      (K0 : ℝ) * ((M : ℝ) * B ^ (1 / (M : ℝ))) := by
  classical
  -- `hk_max` records that `k j` is a maximizer.  The combinatorial estimate only
  -- needs that `k j` is a strong neighbour when `w j (k j)` is large.
  have _ := hk_max
  set S : Finset (Fin N) := Finset.univ.filter (fun j : Fin N =>
    j ≠ i ∧ threshold < w j (k j) ∧ k j ≠ i) with hS
  have hrank_lt : ∀ j ∈ S, strongRank H j < K0 := by
    intro j _
    exact strongRank_lt H hcomp j
  have hmaps : ∀ j ∈ S, strongRank H j ∈ Finset.range K0 := by
    intro j hj
    exact Finset.mem_range.mpr (hrank_lt j hj)
  have hfiber := Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.range K0)
    (g := fun j : Fin N => strongRank H j) hmaps
    (f := fun j : Fin N => min 1 (w i j * w j (k j)))
  have hclass : ∀ r ∈ Finset.range K0,
      ∑ j ∈ S.filter (fun j : Fin N => strongRank H j = r),
          min 1 (w i j * w j (k j)) ≤ (M : ℝ) * B ^ (1 / (M : ℝ)) := by
    intro r hr
    let Sr : Finset (Fin N) := Finset.univ.filter (fun j : Fin N =>
      j ≠ i ∧ threshold < w j (k j) ∧ k j ≠ i ∧ strongRank H j = r)
    have hSr : S.filter (fun j : Fin N => strongRank H j = r) = Sr := by
      ext j
      simp [hS, Sr, and_assoc]
    rw [hSr]
    let σ : Finset (Arm N) := Sr.image (fun j : Fin N => (Sum.inr (j, k j) : Arm N))
    have hσ : IsArmFamily i σ := by
      have h := arms_same_rank_isArmFamily H w threshold hH i k hk_ne r
      simpa [σ, Sr] using h
    have hsum_arms : ∑ j ∈ Sr, min 1 (w i j * w j (k j))
        = ∑ a ∈ σ, min 1 (Arm.weight w i a) := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro j _
        rfl
      · intro j1 _ j2 _ h
        exact congrArg Prod.fst (Sum.inr.inj h)
    have hle := armFamily_sum_bound w hw0 i M hM B hB0 harm σ hσ
    calc ∑ j ∈ Sr, min 1 (w i j * w j (k j))
        = ∑ a ∈ σ, min 1 (Arm.weight w i a) := hsum_arms
      _ ≤ (M : ℝ) * B ^ (1 / (M : ℝ)) := hle
  calc ∑ j ∈ S, min 1 (w i j * w j (k j))
      = ∑ r ∈ Finset.range K0,
          ∑ j ∈ S.filter (fun j : Fin N => strongRank H j = r),
            min 1 (w i j * w j (k j)) := hfiber.symm
    _ ≤ ∑ r ∈ Finset.range K0, (M : ℝ) * B ^ (1 / (M : ℝ)) :=
        Finset.sum_le_sum hclass
    _ = (K0 : ℝ) * ((M : ℝ) * B ^ (1 / (M : ℝ))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

open CoulombR3.Section1
open scoped BigOperators
open Finset

lemma singleEdge_arms_isArmFamily {N : ℕ} (i : Fin N) :
    IsArmFamily i ((Finset.univ.erase i).image (fun j : Fin N => (Sum.inl j : Arm N))) := by
  classical
  constructor
  · intro a ha
    rw [Finset.mem_image] at ha
    obtain ⟨j, hj, rfl⟩ := ha
    rw [Finset.mem_erase] at hj
    refine ⟨?_, ?_⟩
    · simpa [Arm.vertices] using hj.1.symm
    · trivial
  · intro a ha b hb hab
    rw [Finset.mem_image] at ha hb
    obtain ⟨j1, hj1, rfl⟩ := ha
    obtain ⟨j2, hj2, rfl⟩ := hb
    have hne : j1 ≠ j2 := by
      intro h
      apply hab
      subst h
      rfl
    simp [Arm.vertices, hne]

lemma rowSum_le_of_armSum {N : ℕ} (w : Fin N → Fin N → ℝ)
    (hw0 : ∀ i j, i ≠ j → 0 ≤ w i j)
    (i : Fin N) (M : ℕ) (hM : 1 ≤ M) (B : ℝ) (hB0 : 0 ≤ B)
    (harm : armSum w i M ≤ B) :
    ∑ j ∈ Finset.univ.erase i, min 1 (w i j) ≤ (M : ℝ) * B ^ (1 / (M : ℝ)) := by
  classical
  let σ : Finset (Arm N) := (Finset.univ.erase i).image (fun j : Fin N => (Sum.inl j : Arm N))
  have hσ : IsArmFamily i σ := singleEdge_arms_isArmFamily i
  have h := armFamily_sum_bound w hw0 i M hM B hB0 harm σ hσ
  have hsum : ∑ a ∈ σ, min 1 (Arm.weight w i a)
      = ∑ j ∈ Finset.univ.erase i, min 1 (w i j) := by
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro j _
      rfl
    · intro x _ y _ h
      exact Sum.inl.inj h
  rwa [hsum] at h


/-! ### The asymptotic row bounds -/

/-- `⌊log N⌋ · (N^C_*)^{1/⌊log N⌋} ≤ e^{2 C_*} log N` for `log N ≥ 2`. -/
lemma floor_log_mul_rpow_bound {N : ℕ} (hN : 1 < N) (hL : 2 ≤ probeLog N)
    (Cstar : ℝ) (hCstar : 0 ≤ Cstar) :
    (Nat.floor (probeLog N) : ℝ) *
        (((N : ℝ) ^ Cstar) ^ (1 / (Nat.floor (probeLog N) : ℝ)))
      ≤ Real.exp (2 * Cstar) * probeLog N := by
  set M : ℕ := Nat.floor (probeLog N) with hMdef
  set L : ℝ := probeLog N with hLdef
  have hLpos : 0 < L := by linarith
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hN)
  have hLprop : L = Real.log (N : ℝ) := by rw [hLdef]; rfl
  have hMle : (M : ℝ) ≤ L := Nat.floor_le (le_of_lt hLpos)
  have hMgt : L < (M : ℝ) + 1 := Nat.lt_floor_add_one L
  have hMge : L / 2 ≤ (M : ℝ) := by linarith
  have hMpos : 0 < (M : ℝ) := by linarith
  have hcoef : Cstar * (1 / (M : ℝ)) * L ≤ 2 * Cstar := by
    have h1 : Cstar * (1 / (M : ℝ)) ≤ Cstar * (2 / L) := by
      apply mul_le_mul_of_nonneg_left _ hCstar
      rw [div_le_div_iff₀ hMpos hLpos]
      linarith
    calc Cstar * (1 / (M : ℝ)) * L
        ≤ Cstar * (2 / L) * L := by
          apply mul_le_mul_of_nonneg_right h1 (le_of_lt hLpos)
      _ = 2 * Cstar := by
          field_simp
  have hpow_eq : ((N : ℝ) ^ Cstar) ^ (1 / (M : ℝ))
      = (N : ℝ) ^ (Cstar * (1 / (M : ℝ))) := by
    rw [Real.rpow_mul (le_of_lt hNpos)]
  have hpow_le : (N : ℝ) ^ (Cstar * (1 / (M : ℝ))) ≤ Real.exp (2 * Cstar) := by
    rw [Real.rpow_def_of_pos hNpos, ← hLprop]
    apply Real.exp_le_exp.mpr
    ring_nf at hcoef ⊢
    exact hcoef
  calc (M : ℝ) * (((N : ℝ) ^ Cstar) ^ (1 / (M : ℝ)))
      = (M : ℝ) * (N : ℝ) ^ (Cstar * (1 / (M : ℝ))) := by rw [hpow_eq]
    _ ≤ (M : ℝ) * Real.exp (2 * Cstar) := by
        apply mul_le_mul_of_nonneg_left hpow_le (le_of_lt hMpos)
    _ ≤ L * Real.exp (2 * Cstar) := by
        apply mul_le_mul_of_nonneg_right hMle (by positivity)
    _ = Real.exp (2 * Cstar) * L := by ring

/-- For `N ≥ 2`, there is a choice of a maximizer `k j ≠ j` of `l ↦ w_{jl}` for every
vertex `j`. -/
lemma exists_offDiag_maximizer {N : ℕ} (hN : 2 ≤ N) (w : Fin N → Fin N → ℝ) :
    ∃ k : Fin N → Fin N, (∀ j, k j ≠ j) ∧
      (∀ j l, l ≠ j → w j l ≤ w j (k j)) := by
  classical
  have hne : ∀ j : Fin N, (Finset.univ.erase j).Nonempty := by
    intro j
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem (Finset.mem_univ j)]
    simp
    omega
  choose k hk_mem hk_max using fun j =>
    Finset.exists_max_image (Finset.univ.erase j) (fun l => w j l) (hne j)
  refine ⟨k, ?_, ?_⟩
  · intro j
    exact (Finset.mem_erase.mp (hk_mem j)).1
  · intro j l hl
    exact hk_max j l (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ l⟩)

/-! ### Nonnegativity of the bulk weights from separation -/

lemma GroupSystem.qScale_pos_of_r_pos {k : ℕ} (P : GroupSystem k) {i j : Fin k} {t : ℝ}
    (hr : 0 < P.r i j t) : 0 < P.qScale i j t := by
  unfold GroupSystem.qScale
  have hsqrt : 0 < Real.sqrt (P.N * P.r i j t) :=
    Real.sqrt_pos.mpr (mul_pos P.hN hr)
  have hinv : 0 < (Real.sqrt (P.N * P.r i j t))⁻¹ := inv_pos.mpr hsqrt
  have hsum : 0 < P.r i j t + ‖P.vRel i j t‖ + (Real.sqrt (P.N * P.r i j t))⁻¹ := by
    positivity
  exact lt_min zero_lt_one hsum

lemma GroupSystem.I_int_nonneg {k : ℕ} (P : GroupSystem k) (i j : Fin k) (J' : Set ℝ) :
    0 ≤ P.I_int i j J' := by
  unfold GroupSystem.I_int
  refine mul_nonneg (inv_nonneg.mpr P.hN.le) ?_
  exact setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun t =>
    inv_nonneg.mpr (pow_nonneg (norm_nonneg _) 2))

lemma GroupSystem.W_int_nonneg {k : ℕ} (P : GroupSystem k) {i j : Fin k}
    (hsep : ∀ t ∈ Icc (0 : ℝ) P.t₁, 0 < P.r i j t)
    {J' : Set ℝ} (hJ'_meas : MeasurableSet J') (hJ'_sub : J' ⊆ Icc (0 : ℝ) P.t₁) :
    0 ≤ P.W_int i j J' := by
  unfold GroupSystem.W_int
  refine mul_nonneg (inv_nonneg.mpr P.hN.le) ?_
  refine setIntegral_nonneg hJ'_meas fun t ht => ?_
  have hr : 0 < P.r i j t := hsep t (hJ'_sub ht)
  have hq : 0 < P.qScale i j t := P.qScale_pos_of_r_pos hr
  positivity

lemma GroupSystem.blockWeight_nonneg {k : ℕ} (P : GroupSystem k) {i j : Fin k}
    {T A₀ : ℝ} (hT : 0 < T) (hA₀ : 0 < A₀) (hN3 : 3 ≤ P.N)
    (hsep : ∀ t ∈ Icc (0 : ℝ) P.t₁, 0 < P.r i j t) (h0t : 0 ≤ P.t₁) (l : ℕ) :
    0 ≤ P.blockWeight i j T A₀ l := by
  unfold GroupSystem.blockWeight
  split_ifs with h0 h1
  · exact le_rfl
  · have hL : 0 < Real.log P.N := log_pos_of_three_le hN3
    have hℓ : 0 < blockLen T P.N := blockLen_pos hT hN3
    have hI : 0 ≤ P.I_int i j (blockTrunc T P.N P.t₁ l) := P.I_int_nonneg i j _
    have hW : 0 ≤ P.W_int i j (blockTrunc T P.N P.t₁ l) :=
      P.W_int_nonneg hsep (blockTrunc_measurableSet _ _ _ _) (blockTrunc_subset_Icc _ _ _ _)
    have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) P.t₁ := ⟨le_rfl, h0t⟩
    have hr0 : 0 < P.r i j 0 := hsep 0 h0mem
    have hq0 : 0 < P.qScale i j 0 := P.qScale_pos_of_r_pos hr0
    positivity
  · have hL : 0 < Real.log P.N := log_pos_of_three_le hN3
    have hℓ : 0 < blockLen T P.N := blockLen_pos hT hN3
    have hI : 0 ≤ P.I_int i j (blockTrunc T P.N P.t₁ l) := P.I_int_nonneg i j _
    have hW : 0 ≤ P.W_int i j (blockTrunc T P.N P.t₁ l) :=
      P.W_int_nonneg hsep (blockTrunc_measurableSet _ _ _ _) (blockTrunc_subset_Icc _ _ _ _)
    positivity

lemma GroupSystem.totalWeight_nonneg_of_separated {k : ℕ} (P : GroupSystem k) {i j : Fin k}
    {T A₀ : ℝ} (hT : 0 < T) (hA₀ : 0 < A₀) (hN3 : 3 ≤ P.N)
    (hsep : ∀ t ∈ Icc (0 : ℝ) P.t₁, 0 < P.r i j t) (h0t : 0 ≤ P.t₁) :
    0 ≤ P.totalWeight i j T A₀ := by
  unfold GroupSystem.totalWeight
  exact Finset.sum_nonneg (fun l _ => P.blockWeight_nonneg hT hA₀ hN3 hsep h0t l)

/-- Off-diagonal nonnegativity of the bulk pair weights, assuming the particles stay
separated on `[0, P.t₁]`. -/
lemma bulkWeight_nonneg_of_separated {N : ℕ} (P : GroupSystem N) (T A₀ : ℝ)
    (hT : 0 < T) (hA₀ : 0 < A₀) (hN3 : 3 ≤ P.N) (h0t : 0 ≤ P.t₁)
    (hsep : ∀ i j : Fin N, i ≠ j → ∀ t ∈ Icc (0 : ℝ) P.t₁, 0 < P.r i j t) :
    ∀ i j : Fin N, i ≠ j → 0 ≤ bulkWeight P T A₀ i j := by
  intro i j hij
  unfold bulkWeight
  exact P.totalWeight_nonneg_of_separated hT hA₀ hN3 (hsep i j hij) h0t

/-- Off-diagonal nonnegativity of the physical bulk weights on `[0,s]`. -/
lemma bulkWeight_nonneg_of_physical
    (B : VlasovBackground) {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B N Ω) (ω : Ω) (s : ℝ) (P : GroupSystem N)
    (hP : IsPhysicalSystem B S ω s P) {A₀ : ℝ} (hA₀ : 0 < A₀) (hN3 : 3 ≤ N) :
    ∀ i j : Fin N, i ≠ j → 0 ≤ bulkWeight P B.T A₀ i j := by
  rcases hP with ⟨hs0, hsT, ht0, ht1, hPN, hL0, hcls, hF, hB, hg, huv, hx0, hv0⟩
  have h0t : 0 ≤ P.t₁ := by rw [ht1]; exact hs0
  have hsep : ∀ i j : Fin N, i ≠ j → ∀ t ∈ Icc (0 : ℝ) P.t₁, 0 < P.r i j t := by
    intro i j hij t ht
    have hclsij : P.cls i = P.cls j := by rw [hcls]
    have ht' : t ∈ Icc P.t₀ P.t₁ := ⟨by simpa [ht0] using ht.1, ht.2⟩
    exact P.hsep i j hclsij hij t ht'
  have hPN3 : 3 ≤ P.N := by
    rw [hPN]
    exact_mod_cast hN3
  exact bulkWeight_nonneg_of_separated P B.T A₀ B.hT hA₀ hPN3 h0t hsep

/-- The row bound `(eq:row)` for the bulk pair weights, with the explicit constant
`exp (2 C_*)`. -/
theorem bulkRowSum_bound {N : ℕ} (P : GroupSystem N) (T A₀ : ℝ) (Cstar : ℝ)
    (hCstar : 0 ≤ Cstar) (hPN : P.N = (N : ℝ)) (hL : 2 ≤ probeLog N)
    (i : Fin N)
    (harm : bulkArmCondition P T A₀ (Nat.floor (probeLog N)) Cstar)
    (hw0 : ∀ a b, a ≠ b → 0 ≤ bulkWeight P T A₀ a b) :
    ∑ j ∈ Finset.univ.erase i, min 1 (bulkWeight P T A₀ i j)
      ≤ Real.exp (2 * Cstar) * probeLog N := by
  classical
  set M : ℕ := Nat.floor (probeLog N) with hMdef
  have hM : 1 ≤ M := by
    exact Nat.le_floor (show (1 : ℝ) ≤ probeLog N by linarith)
  have hN : 1 < N := by
    have hlogpos : 0 < probeLog N := by linarith
    have := (Real.log_pos_iff (x := (N : ℝ)) (by positivity)).mp hlogpos
    exact_mod_cast this
  have hB0 : 0 ≤ P.N ^ Cstar := Real.rpow_nonneg (le_of_lt P.hN) Cstar
  have h := rowSum_le_of_armSum (bulkWeight P T A₀) hw0 i M hM (P.N ^ Cstar) hB0 (harm i)
  have hbound : (M : ℝ) * (P.N ^ Cstar) ^ (1 / (M : ℝ))
      ≤ Real.exp (2 * Cstar) * probeLog N := by
    rw [hPN]
    exact floor_log_mul_rpow_bound hN hL Cstar hCstar
  exact le_trans h hbound

/-- The two-edge row bound `(eq:row2)` for the bulk pair weights, for any choice of a
maximizer `k j` of `l ↦ w_{jl}`. -/
theorem bulkTwoEdgeRowSum_bound {N : ℕ} (P : GroupSystem N) (T A₀ β : ℝ)
    (Cstar : ℝ) (hCstar : 0 ≤ Cstar) (hPN : P.N = (N : ℝ))
    (hL : 2 ≤ probeLog N) (hβ : 0 < β)
    (i : Fin N) (k : Fin N → Fin N)
    (hk_ne : ∀ j, k j ≠ j)
    (hk_max : ∀ j l, l ≠ j →
      bulkWeight P T A₀ j l ≤ bulkWeight P T A₀ j (k j))
    (htree : bulkTreeCondition P T A₀ (bulkK0 β))
    (harm : bulkArmCondition P T A₀ (Nat.floor (probeLog N)) Cstar)
    (hw0 : ∀ a b, a ≠ b → 0 ≤ bulkWeight P T A₀ a b) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin N =>
        j ≠ i ∧ P.N ^ β < bulkWeight P T A₀ j (k j) ∧ k j ≠ i),
        min 1 (bulkWeight P T A₀ i j * bulkWeight P T A₀ j (k j))
      ≤ (bulkK0 β : ℝ) * (Real.exp (2 * Cstar) * probeLog N) := by
  classical
  have hN : 1 < N := by
    have hlogpos : 0 < probeLog N := by linarith
    have := (Real.log_pos_iff (x := (N : ℝ)) (by positivity)).mp hlogpos
    exact_mod_cast this
  have hPNlt : 1 < P.N := by
    rw [hPN]
    exact_mod_cast hN
  have hcomp : ∀ j : Fin N,
      (bulkStrongComponent (bulkStrongGraph P T A₀ β) j).card ≤ bulkK0 β :=
    bulkStrongComponent_card_le P T A₀ β hPNlt hβ htree
  set M : ℕ := Nat.floor (probeLog N) with hMdef
  have hM : 1 ≤ M := by
    exact Nat.le_floor (show (1 : ℝ) ≤ probeLog N by linarith)
  have hB0 : 0 ≤ P.N ^ Cstar := Real.rpow_nonneg (le_of_lt P.hN) Cstar
  have h := rowTwoEdgeSum_le_of_armSum (bulkStrongGraph P T A₀ β)
    (bulkWeight P T A₀) hw0 (P.N ^ β) (fun a b => Iff.rfl) i (bulkK0 β)
    hcomp k hk_ne hk_max M hM (P.N ^ Cstar) hB0 (harm i)
  have hinner : (M : ℝ) * (P.N ^ Cstar) ^ (1 / (M : ℝ))
      ≤ Real.exp (2 * Cstar) * probeLog N := by
    rw [hPN]
    exact floor_log_mul_rpow_bound hN hL Cstar hCstar
  calc ∑ j ∈ Finset.univ.filter (fun j : Fin N =>
        j ≠ i ∧ P.N ^ β < bulkWeight P T A₀ j (k j) ∧ k j ≠ i),
        min 1 (bulkWeight P T A₀ i j * bulkWeight P T A₀ j (k j))
      ≤ (bulkK0 β : ℝ) * ((M : ℝ) * (P.N ^ Cstar) ^ (1 / (M : ℝ))) := h
    _ ≤ (bulkK0 β : ℝ) * (Real.exp (2 * Cstar) * probeLog N) := by
        apply mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg _)


end Section1
end CoulombR3
