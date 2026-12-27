import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Ring

/-!
# Lemma `l:pack`, the degree-two band

On a finite tree the vertices at distance `b ≥ 1` from a centre satisfy
`#(level b) = 2 + ∑_{dist < b} (deg - 2)`. An excess of at most `3` inside
that ball therefore leaves at most `5 = 2 + 3` vertices on the level. If every
vertex at distances `b` through `b + 3` has degree two, each of them extends
along a unique path of length four to distance `b + 4`, and these paths are
disjoint. A root outside the band supplies at least one such path.
-/

open scoped BigOperators
open Finset SimpleGraph

set_option linter.unusedSectionVars false

namespace CoulombR3
namespace Section2

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

instance (T : SimpleGraph V) : T.LocallyFinite := fun _ => Fintype.ofFinite _

variable (T : SimpleGraph V) [DecidableRel T.Adj]

/-- Vertices at distance `k` from `z`. -/
def treeLevel (z : V) (k : ℕ) : Finset V :=
  univ.filter fun v => T.dist z v = k

theorem geodesic_getVert_dist (hT : T.IsTree) (z v : V) (p : T.Walk z v)
    (hp : p.length = T.dist z v) {i : ℕ} (hi : i ≤ p.length) :
    T.dist z (p.getVert i) = i := by
  have hpre : T.dist z (p.getVert i) ≤ i := by
    have hlen : (p.take i).length = i := by simp [hi]
    simpa [hlen] using dist_le (p.take i)
  have hpost : T.dist (p.getVert i) v ≤ p.length - i := by
    have hlen : (p.drop i).length = p.length - i := by simp
    simpa [hlen] using dist_le (p.drop i)
  have htri : T.dist z v ≤ T.dist z (p.getVert i) + T.dist (p.getVert i) v :=
    Connected.dist_triangle (hconn := hT.connected) (u := z) (v := p.getVert i) (w := v)
  omega

theorem exists_unique_treeParent (hT : T.IsTree) (z v : V) (hv : 0 < T.dist z v) :
    ∃! p, T.Adj v p ∧ T.dist z p + 1 = T.dist z v := by
  obtain ⟨w, hwlen⟩ := hT.connected.exists_walk_length_eq_dist z v
  have hnnil : ¬w.Nil := by
    rw [← Walk.length_eq_zero_iff]
    omega
  have hpath : w.IsPath := Walk.isPath_of_length_eq_dist w hwlen
  have hdist : T.dist z w.penultimate + 1 = T.dist z v := by
    have hd := geodesic_getVert_dist T hT z v w hwlen (i := w.length - 1) (by omega)
    rw [show w.penultimate = w.getVert (w.length - 1) from rfl, hd, hwlen]
    omega
  refine ⟨w.penultimate, ⟨(w.adj_penultimate hnnil).symm, hdist⟩, ?_⟩
  intro q hq
  obtain ⟨p, hplen⟩ := hT.connected.exists_walk_length_eq_dist z q
  have hpathq : p.IsPath := Walk.isPath_of_length_eq_dist p hplen
  have hvmem : v ∉ p.support := by
    intro hvmem
    have hle1 : T.dist z v ≤ (p.takeUntil v hvmem).length := dist_le _
    have hle2 : (p.takeUntil v hvmem).length ≤ p.length := p.length_takeUntil_le_length hvmem
    have hqdist : T.dist z q + 1 = T.dist z v := hq.2
    omega
  have hconcat : (p.concat hq.1.symm).IsPath := hpathq.concat hvmem hq.1.symm
  have hlenconcat : (p.concat hq.1.symm).length = T.dist z v := by
    rw [Walk.length_concat, hplen, hq.2]
  have hP : (⟨w, hpath⟩ : T.Path z v) = ⟨p.concat hq.1.symm, hconcat⟩ :=
    (hT.isAcyclic.subsingleton_path z v).elim _ _
  have hwalk : w = p.concat hq.1.symm := by
    simpa using congrArg Subtype.val hP
  have hpen : w.penultimate = (p.concat hq.1.symm).penultimate := by rw [hwalk]
  rw [Walk.penultimate_concat] at hpen
  exact hpen.symm

noncomputable def treeParent (hT : T.IsTree) (z v : V) (hv : 0 < T.dist z v) : V :=
  (exists_unique_treeParent T hT z v hv).choose

theorem treeParent_spec (hT : T.IsTree) (z v : V) (hv : 0 < T.dist z v) :
    T.Adj v (treeParent T hT z v hv) ∧
      T.dist z (treeParent T hT z v hv) + 1 = T.dist z v :=
  (exists_unique_treeParent T hT z v hv).choose_spec.1

/-- Neighbours of `v` lying one step farther from `z`. -/
def treeChildren (z v : V) : Finset V :=
  (T.neighborFinset v).filter fun w => T.dist z w = T.dist z v + 1

theorem treeChildren_card (hT : T.IsTree) (z v : V) (hv : 0 < T.dist z v) :
    (treeChildren T z v).card = T.degree v - 1 := by
  let parent := treeParent T hT z v hv
  have hspec := treeParent_spec T hT z v hv
  have hnot : parent ∉ treeChildren T z v := by
    intro hmem
    have hfar : T.dist z parent = T.dist z v + 1 := (Finset.mem_filter.mp hmem).2
    have hclose : T.dist z parent + 1 = T.dist z v := hspec.2
    omega
  have hmem : parent ∈ T.neighborFinset v := by
    simpa [mem_neighborFinset] using hspec.1
  have hsplit : T.neighborFinset v = insert parent (treeChildren T z v) := by
    ext w
    simp only [Finset.mem_insert, Finset.mem_filter, mem_neighborFinset, treeChildren]
    constructor
    · intro hadj
      have hstep := hT.dist_eq_dist_add_one_of_adj z hadj
      rcases hstep with hcloser | hfar
      · left
        exact (exists_unique_treeParent T hT z v hv).unique ⟨hadj, hcloser.symm⟩ hspec
      · right
        exact ⟨hadj, hfar⟩
    · intro h
      rcases h with rfl | ⟨hadj, _⟩
      · exact hspec.1
      · exact hadj
  have hcard := Finset.card_insert_of_notMem hnot
  have : (insert parent (treeChildren T z v)).card = T.degree v := by
    rw [← hsplit]
    simp [card_neighborFinset_eq_degree]
  omega

theorem treeLevel_succ (hT : T.IsTree) (z : V) (k : ℕ) (hk : 0 < k) :
    treeLevel T z (k + 1) = (treeLevel T z k).biUnion (treeChildren T z) := by
  ext w
  simp only [treeLevel, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
    treeChildren, mem_neighborFinset]
  constructor
  · intro hw
    have hpos : 0 < T.dist z w := by omega
    let parent := treeParent T hT z w hpos
    have hspec := treeParent_spec T hT z w hpos
    refine ⟨parent, ?_, hspec.1.symm, ?_⟩
    · have hclose : T.dist z parent + 1 = T.dist z w := hspec.2
      omega
    · have hclose : T.dist z parent + 1 = T.dist z w := hspec.2
      omega
  · rintro ⟨v, hv, hadj, hdist⟩
    omega

theorem treeChildren_disjoint (hT : T.IsTree) (z : V) (k : ℕ) (_hk : 0 < k) :
    (treeLevel T z k : Set V).PairwiseDisjoint (treeChildren T z) := by
  intro v hv v' hv' hne
  rw [Function.onFun, Finset.disjoint_left]
  intro w hw hw'
  have hmem := Finset.mem_filter.mp hw
  have hmem' := Finset.mem_filter.mp hw'
  have hadj : T.Adj w v := by
    have : T.Adj v w := by simpa [mem_neighborFinset] using hmem.1
    exact this.symm
  have hadj' : T.Adj w v' := by
    have : T.Adj v' w := by simpa [mem_neighborFinset] using hmem'.1
    exact this.symm
  have hdist : T.dist z v + 1 = T.dist z w := hmem.2.symm
  have hdist' : T.dist z v' + 1 = T.dist z w := hmem'.2.symm
  have hpos : 0 < T.dist z w := by omega
  have huniq := exists_unique_treeParent T hT z w hpos
  have hvparent : v = treeParent T hT z w hpos :=
    huniq.unique ⟨hadj, hdist⟩ (treeParent_spec T hT z w hpos)
  have hv'parent : v' = treeParent T hT z w hpos :=
    huniq.unique ⟨hadj', hdist'⟩ (treeParent_spec T hT z w hpos)
  exact hne (hvparent.trans hv'parent.symm)

theorem treeLevel_succ_card (hT : T.IsTree) (z : V) (k : ℕ) (hk : 0 < k) :
    ((treeLevel T z (k + 1)).card : ℤ) =
      ∑ v ∈ treeLevel T z k, ((T.degree v : ℤ) - 1) := by
  have hcard : (treeLevel T z (k + 1)).card =
      ∑ v ∈ treeLevel T z k, (treeChildren T z v).card := by
    rw [treeLevel_succ T hT z k hk, Finset.card_biUnion (treeChildren_disjoint T hT z k hk)]
  have hsub : ∀ v ∈ treeLevel T z k, (treeChildren T z v).card = T.degree v - 1 := by
    intro v hv
    have hvpos : 0 < T.dist z v := by
      have : T.dist z v = k := (Finset.mem_filter.mp hv).2
      omega
    exact treeChildren_card T hT z v hvpos
  rw [hcard]
  have hcast : ∀ v ∈ treeLevel T z k,
      ((treeChildren T z v).card : ℤ) = (T.degree v : ℤ) - 1 := by
    intro v hv
    have hdeg : 1 ≤ T.degree v := by
      have hc := hsub v hv
      have hpos : 0 < T.dist z v := by
        have : T.dist z v = k := (Finset.mem_filter.mp hv).2
        omega
      have hadj := (treeParent_spec T hT z v hpos).1
      have : 0 < T.degree v := hadj.degree_pos_left
      omega
    rw [hsub v hv, Nat.cast_sub hdeg, Nat.cast_one]
  simpa using Finset.sum_congr rfl hcast

theorem treeLevel_card_formula (hT : T.IsTree) (z : V) (b : ℕ) (hb : 1 ≤ b) :
    ((treeLevel T z b).card : ℤ) =
      2 + ∑ v ∈ univ.filter fun v => T.dist z v < b, ((T.degree v : ℤ) - 2) := by
  induction b with
  | zero => omega
  | succ b ih =>
    cases b with
    | zero =>
      have hlevel : treeLevel T z 1 = T.neighborFinset z := by
        ext w
        simp [treeLevel, mem_neighborFinset, dist_eq_one_iff_adj]
      have hfilter : univ.filter (fun v => T.dist z v < 1) = {z} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hlt
          exact ((hT.connected.dist_eq_zero_iff (u := z) (v := v)).mp (by omega)).symm
        · intro hv
          subst hv
          simp
      have hsum : ∑ v ∈ univ.filter fun v => T.dist z v < 1, ((T.degree v : ℤ) - 2) =
          (T.degree z : ℤ) - 2 := by
        rw [hfilter, Finset.sum_singleton]
      have hcard : (treeLevel T z 1).card = T.degree z := by
        simp [hlevel, card_neighborFinset_eq_degree]
      rw [hsum, hcard]
      omega
    | succ n =>
      have hn : 1 ≤ n.succ := by omega
      have ih' := ih hn
      have hpos : 0 < n.succ := by omega
      have hstep := treeLevel_succ_card T hT z n.succ hpos
      have hunion : univ.filter (fun v => T.dist z v < n.succ + 1) =
          univ.filter (fun v => T.dist z v < n.succ) ∪ treeLevel T z n.succ := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, treeLevel]
        omega
      have hdisj : Disjoint (univ.filter fun v => T.dist z v < n.succ)
          (treeLevel T z n.succ) := by
        rw [Finset.disjoint_left]
        intro v hv hv'
        have hlt := (Finset.mem_filter.mp hv).2
        have heq := (Finset.mem_filter.mp hv').2
        omega
      have hsum : ∑ v ∈ univ.filter fun v => T.dist z v < n.succ + 1,
            ((T.degree v : ℤ) - 2) =
          (∑ v ∈ univ.filter fun v => T.dist z v < n.succ, ((T.degree v : ℤ) - 2)) +
            ∑ v ∈ treeLevel T z n.succ, ((T.degree v : ℤ) - 2) := by
        rw [hunion, Finset.sum_union hdisj]
      have hsplit : ∑ v ∈ treeLevel T z n.succ, ((T.degree v : ℤ) - 1) =
          ∑ v ∈ treeLevel T z n.succ, ((T.degree v : ℤ) - 2) +
            (treeLevel T z n.succ).card := by
        have hterm : ∀ v ∈ treeLevel T z n.succ,
            (T.degree v : ℤ) - 1 = (T.degree v : ℤ) - 2 + 1 := by
          intro v _
          omega
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
          nsmul_eq_mul, mul_one]
      rw [Nat.succ_eq_add_one n] at hstep hunion hdisj hsum hsplit
      rw [hstep, hsplit, ih', hsum]
      ring

theorem degree_sub_two_le_excess (d : ℕ) : (d : ℤ) - 2 ≤ (if 2 ≤ d then d - 2 else 0 : ℕ) := by
  by_cases hd : 2 ≤ d
  · simp [hd]
  · simp [hd]
    omega

/-- At most `5 = 2 + 3` vertices lie on a level whose inner excess is at most `3`. -/
theorem treeLevel_card_le_five (hT : T.IsTree) (z : V) (b : ℕ) (hb : 1 ≤ b)
    (hexcess : ∑ v ∈ univ.filter fun v => T.dist z v < b,
        (if 2 ≤ T.degree v then T.degree v - 2 else 0) ≤ 3) :
    (treeLevel T z b).card ≤ 5 := by
  have hform := treeLevel_card_formula T hT z b hb
  have hle : ∑ v ∈ univ.filter fun v => T.dist z v < b, ((T.degree v : ℤ) - 2) ≤ 3 := by
    have hterm : ∀ v ∈ univ.filter fun v => T.dist z v < b,
        (T.degree v : ℤ) - 2 ≤
          ((if 2 ≤ T.degree v then T.degree v - 2 else 0 : ℕ) : ℤ) :=
      fun v _ => by simpa using degree_sub_two_le_excess (T.degree v)
    have hsum := Finset.sum_le_sum hterm
    have hsame : (∑ v ∈ univ.filter fun v => T.dist z v < b,
          ((if 2 ≤ T.degree v then T.degree v - 2 else 0 : ℕ) : ℤ)) =
        ∑ v ∈ univ.filter fun v => T.dist z v < b,
          (if 2 ≤ T.degree v then (T.degree v : ℤ) - 2 else 0) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hd : 2 ≤ T.degree v
      · simp [hd, Nat.cast_sub hd]
      · simp [hd]
    have hnat : (∑ v ∈ univ.filter fun v => T.dist z v < b,
        (if 2 ≤ T.degree v then T.degree v - 2 else 0) : ℤ) ≤ 3 := by
      exact_mod_cast hexcess
    exact hsum.trans (hsame ▸ hnat)
  have : ((treeLevel T z b).card : ℤ) ≤ 5 := by omega
  exact_mod_cast this

theorem treeLevel_nonempty_of_le (hT : T.IsTree) (z root : V) (b : ℕ)
    (hb : b ≤ T.dist z root) : (treeLevel T z b).Nonempty := by
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist z root
  refine ⟨p.getVert b, ?_⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  have hi : b ≤ p.length := by omega
  simpa using geodesic_getVert_dist T hT z root p hp (i := b) hi

theorem treeChildren_singleton (hT : T.IsTree) (z v : V) (hv : 0 < T.dist z v)
    (hdeg : T.degree v = 2) : ∃ w, treeChildren T z v = {w} := by
  apply Finset.card_eq_one.mp
  have hcard := treeChildren_card T hT z v hv
  omega

noncomputable def treeChild (hT : T.IsTree) (z v : V) (hv : 0 < T.dist z v)
    (hdeg : T.degree v = 2) : V :=
  Classical.choose (treeChildren_singleton T hT z v hv hdeg)

theorem treeChild_spec (hT : T.IsTree) (z v : V) (hv : 0 < T.dist z v)
    (hdeg : T.degree v = 2) : treeChildren T z v = {treeChild T hT z v hv hdeg} :=
  Classical.choose_spec (treeChildren_singleton T hT z v hv hdeg)

theorem treeChild_adj (hT : T.IsTree) (z v : V) (hv : 0 < T.dist z v)
    (hdeg : T.degree v = 2) :
    T.Adj v (treeChild T hT z v hv hdeg) ∧
      T.dist z (treeChild T hT z v hv hdeg) = T.dist z v + 1 := by
  have hmem : treeChild T hT z v hv hdeg ∈ treeChildren T z v := by
    rw [treeChild_spec T hT z v hv hdeg]
    simp
  have hfilt := Finset.mem_filter.mp hmem
  have hadj : T.Adj v (treeChild T hT z v hv hdeg) := by
    simpa [mem_neighborFinset] using hfilt.1
  exact ⟨hadj, hfilt.2⟩

theorem treeParent_treeChild (hT : T.IsTree) (z v : V) (hv : 0 < T.dist z v)
    (hdeg : T.degree v = 2) :
    treeParent T hT z (treeChild T hT z v hv hdeg)
        (by have := (treeChild_adj T hT z v hv hdeg).2; omega) = v := by
  have hchild := treeChild_adj T hT z v hv hdeg
  have hpos : 0 < T.dist z (treeChild T hT z v hv hdeg) := by
    have hdist : T.dist z (treeChild T hT z v hv hdeg) = T.dist z v + 1 := hchild.2
    omega
  have hvprop : T.Adj (treeChild T hT z v hv hdeg) v ∧
      T.dist z v + 1 = T.dist z (treeChild T hT z v hv hdeg) := by
    refine ⟨hchild.1.symm, ?_⟩
    have hdist : T.dist z (treeChild T hT z v hv hdeg) = T.dist z v + 1 := hchild.2
    omega
  exact ((exists_unique_treeParent T hT z _ hpos).unique hvprop
    (treeParent_spec T hT z _ hpos)).symm

/-- A clean band contains between one and five paths of length four. -/
theorem degree_two_band (hT : T.IsTree) (z root : V) (b : ℕ) (hb : 1 ≤ b)
    (hroot : b ≤ T.dist z root)
    (hdeg : ∀ v, b ≤ T.dist z v → T.dist z v ≤ b + 3 → T.degree v = 2)
    (hexcess : ∑ v ∈ univ.filter fun v => T.dist z v < b,
        (if 2 ≤ T.degree v then T.degree v - 2 else 0) ≤ 3) :
    1 ≤ (treeLevel T z b).card ∧ (treeLevel T z b).card ≤ 5 ∧
      ∀ v, T.dist z v = b → ∃ w, T.dist z w = T.dist z v + 4 ∧
        ∃ p : T.Walk v w, p.length = 4 := by
  have hcard := treeLevel_card_le_five T hT z b hb hexcess
  have hne := treeLevel_nonempty_of_le T hT z root b hroot
  have hone : 1 ≤ (treeLevel T z b).card := by
    have : 0 < (treeLevel T z b).card := Finset.card_pos.mpr hne
    omega
  refine ⟨hone, hcard, ?_⟩
  intro v hv
  have hvb : T.dist z v = b := hv
  have hdeg0 : T.degree v = 2 := hdeg v (by omega) (by omega)
  have hvpos : 0 < T.dist z v := by omega
  let v1 := treeChild T hT z v hvpos hdeg0
  have hadj1 := treeChild_adj T hT z v hvpos hdeg0
  have hdist1 : T.dist z v1 = T.dist z v + 1 := hadj1.2
  have hdeg1 : T.degree v1 = 2 := hdeg v1 (by omega) (by omega)
  have hv1 : 0 < T.dist z v1 := by omega
  let v2 := treeChild T hT z v1 hv1 hdeg1
  have hadj2 := treeChild_adj T hT z v1 hv1 hdeg1
  have hdist2 : T.dist z v2 = T.dist z v1 + 1 := hadj2.2
  have hdeg2 : T.degree v2 = 2 := hdeg v2 (by omega) (by omega)
  have hv2 : 0 < T.dist z v2 := by omega
  let v3 := treeChild T hT z v2 hv2 hdeg2
  have hadj3 := treeChild_adj T hT z v2 hv2 hdeg2
  have hdist3 : T.dist z v3 = T.dist z v2 + 1 := hadj3.2
  have hdeg3 : T.degree v3 = 2 := hdeg v3 (by omega) (by omega)
  have hv3 : 0 < T.dist z v3 := by omega
  let v4 := treeChild T hT z v3 hv3 hdeg3
  have hadj4 := treeChild_adj T hT z v3 hv3 hdeg3
  have hdist4 : T.dist z v4 = T.dist z v3 + 1 := hadj4.2
  let p := (((Walk.nil : T.Walk v v).concat hadj1.1).concat hadj2.1).concat hadj3.1
      |>.concat hadj4.1
  have hdist : T.dist z v4 = T.dist z v + 4 := by
    omega
  have hlen : p.length = 4 := by
    simp [p, Walk.length_concat, Walk.length_nil]
  exact ⟨v4, hdist, p, hlen⟩

/-- An interior vertex of a geodesic has two distinct neighbours on that geodesic.
In the subtree spanned by a set `S`, every vertex outside `S` is interior to some
geodesic between points of `S`, so the only possible leaves lie in `S`. -/
theorem geodesic_internal_neighbors {a b v : V} (p : T.Walk a b)
    (hp : p.length = T.dist a b) (hv : v ∈ p.support) (hva : v ≠ a) (hvb : v ≠ b) :
    ∃ x y, x ≠ y ∧ T.Adj x v ∧ T.Adj v y := by
  obtain ⟨i, hvi, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  have hi0 : 0 < i := by
    by_contra h0
    have hi0' : i = 0 := by omega
    have hstart : p.getVert i = a := by rw [hi0', Walk.getVert_zero]
    exact hva (hvi.symm.trans hstart)
  have hiL : i < p.length := by
    by_contra hL
    have hiL' : i = p.length := by omega
    have hend : p.getVert i = b := by rw [hiL', Walk.getVert_length]
    exact hvb (hvi.symm.trans hend)
  have hpath : p.IsPath := Walk.isPath_of_length_eq_dist p hp
  refine ⟨p.getVert (i - 1), p.getVert (i + 1), ?_, ?_, ?_⟩
  · intro heq
    have hinj := (Walk.isPath_iff_injective_get_support p).mp hpath
    have hlen : p.support.length = p.length + 1 := Walk.length_support p
    let i1 : Fin p.support.length := ⟨i - 1, by omega⟩
    let i2 : Fin p.support.length := ⟨i + 1, by omega⟩
    have h1 : p.support.get i1 = p.getVert (i - 1) :=
      (p.getVert_eq_support_getElem (by omega : i - 1 ≤ p.length)).symm
    have h2 : p.support.get i2 = p.getVert (i + 1) :=
      (p.getVert_eq_support_getElem (by omega : i + 1 ≤ p.length)).symm
    have hget : p.support.get i1 = p.support.get i2 := h1.trans (heq.trans h2.symm)
    have hfin : i1 = i2 := hinj hget
    have hval : (i1 : ℕ) = i2 := congrArg Fin.val hfin
    simp only [i1, i2] at hval
    omega
  · have hadj := p.adj_getVert_succ (i := i - 1) (by omega)
    simpa [hvi, Nat.sub_add_cancel hi0] using hadj
  · have hadj := p.adj_getVert_succ (i := i) hiL
    simpa [hvi] using hadj

end

end Section2
end CoulombR3
