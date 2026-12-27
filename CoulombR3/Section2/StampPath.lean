import CoulombR3.Section2.Terminal
import CoulombR3.Section1.Secant
import CoulombR3.Section2.PackTree
open SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {m k : ℕ}

private lemma two_adj {S : G.Subgraph} {v a b : V} (ha : S.Adj v a)
    (hb : S.Adj v b) (ne : a ≠ b) : 2 ≤ subDeg S v := by
  have sub : ({a,b} : Finset V) ⊆ subNhd S v := by
    simp [Finset.insert_subset_iff,subNhd,ha,hb]
  simpa [Finset.card_pair ne,card_subNhd] using (Finset.card_le_card sub)

private theorem prune_segment {S : G.Subgraph} {a b c d : V}
    (h : S.Adj a b) (i : S.Adj b c) (j : S.Adj c d) (n : a ≠ c) (o : b ≠ d) :
    (pruneOnce S).Adj b c :=
  ⟨⟨S.edge_vert i,two_adj h.symm i n⟩,⟨S.edge_vert i.symm,two_adj i.symm j o⟩,i⟩

theorem path_core {S : G.Subgraph} (v : ℕ → V)
    (inj : InjOn v (Iic k)) (adj : ∀ i < k, S.Adj (v i) (v (i+1)))
    (i : ℕ) (hi : 2 ≤ i) (hk : i + 3 ≤ k) : (doublePrune S).Adj (v i) (v (i+1)) := by
  have ne (j : ℕ) (hj : j + 2 ≤ k) : v j ≠ v (j+2) :=
    fun h => (by omega : j ≠ j+2) (inj (show j ≤ k by omega) hj h)
  have once (j : ℕ) (hj : 1 ≤ j) (hj' : j+2 ≤ k) : (pruneOnce S).Adj (v j) (v (j+1)) := by
    exact prune_segment (by simpa [Nat.sub_add_cancel hj] using adj (j-1) (by omega))
      (adj j (by omega)) (adj (j+1) (by omega))
      (by simpa [show j-1+2=j+1 by omega] using ne (j-1) (by omega)) (ne j hj')
  exact prune_segment (by simpa [show i-1+1=i by omega] using once (i-1) (by omega) (by omega))
    (once i (by omega) (by omega)) (once (i+1) (by omega) hk)
    (by simpa [show i-1+2=i+1 by omega] using ne (i-1) (by omega)) (ne i (by omega))

private lemma stamp_gap (H : StampedSubgraph G (Fin m)) (e f : Sym2 V) :
    |normStamp H e - normStamp H f| ≤ 1 := by
  have := normStamp_nonneg H e
  have := normStamp_nonneg H f
  rw [abs_le]
  constructor <;> linarith [normStamp_le_one H e,normStamp_le_one H f]

theorem vertex_gap (H : StampedSubgraph G (Fin m)) {a b c : V}
    (h : (doublePrune H.sub).Adj a b) (i : (doublePrune H.sub).Adj b c) (ne : a ≠ c) :
    |normStamp H s(a,b) - normStamp H s(b,c)| ≤ vertexVariation H b := by
  have sub : ({a,c} : Finset V) ⊆ subNhd (doublePrune H.sub) b := by
    simp [Finset.insert_subset_iff,subNhd,h.symm,i]
  by_cases he : (subNhd (doublePrune H.sub) b).card ≥ 3
  · rw [vertexVariation,ite_eq_left he]
    exact (stamp_gap ..).trans (by exact_mod_cast (show (1:ℝ) ≤ ((subNhd (doublePrune H.sub) b).card : ℝ) - 2 by
      linarith [show (3:ℝ) ≤ (subNhd (doublePrune H.sub) b).card by exact_mod_cast he]))
  have eq := Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_pair ne]; omega)
  rw [vertexVariation_eq_pair H ne eq.symm,show s(a,b) = s(b,a) from Sym2.eq_swap]

noncomputable def pathVar (k : ℕ) (f : ℕ → ℝ) :=
  ∑ i ∈ Finset.range (k-1), |f i - f (i+1)|

theorem path_variation (H : StampedSubgraph G (Fin m)) (v : ℕ → V)
    (inj : InjOn v (Iic k)) (adj : ∀ i < k, H.sub.Adj (v i) (v (i+1))) :
    pathVar k (fun i => normStamp H s(v i,v (i+1))) ≤ 4 + stampVariation H := by
  let bad : Finset ℕ := {0,1,k-3,k-2}
  let I := Finset.range (k-1)
  have card : bad.card ≤ 4 := by
    unfold bad
    exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ ((Finset.card_insert_le ..).trans
      (Nat.succ_le_succ ((Finset.card_insert_le ..).trans (by simp)))))
  apply le_trans (b := ∑ i ∈ I, ((if i ∈ bad then (1:ℝ) else 0) + vertexVariation H (v (i+1))))
  · apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    split
    · exact (stamp_gap ..).trans (le_add_of_nonneg_right (vertexVariation_nonneg ..))
    next he =>
      simp [bad] at he
      rw [zero_add]
      exact vertex_gap H (path_core v inj adj i (by omega) (by omega))
        (path_core v inj adj (i+1) (by omega) (by omega))
        (fun h => (by omega : i ≠ i+2) (inj (show i ≤ k by omega) (show i+2 ≤ k by omega) h))
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  apply add_le_add
  · exact_mod_cast (Finset.card_le_card (show I.filter (· ∈ bad) ⊆ bad from fun _ h => (Finset.mem_filter.mp h).2)).trans card
  have hin : Set.InjOn (fun i => v (i+1)) I := by
    intro i hi j hj he
    simp [I] at hi hj
    exact Nat.succ.inj (inj (show i+1 ≤ k by omega) (show j+1 ≤ k by omega) he)
  rw [← Finset.sum_image hin]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => vertexVariation_nonneg ..

open CoulombR3.Section1
theorem path_count (H : StampedSubgraph G (Fin m)) (v : ℕ → V)
    (inj : InjOn v (Iic k)) (adj : ∀ i < k, H.sub.Adj (v i) (v (i+1))) :
    k ≤ edgeCount H := by
  let e := fun i => s(v i,v (i+1))
  have hi : Set.InjOn e (Finset.range k) := by
    intro i a j b h
    simp only [Finset.mem_coe,Finset.mem_range] at a b
    rcases Sym2.eq_iff.mp h with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact inj (show i ≤ k by omega) (show j ≤ k by omega) h1
    have := inj (show i ≤ k by omega) (show j+1 ≤ k by omega) h1
    have := inj (show i+1 ≤ k by omega) (show j ≤ k by omega) h2
    omega
  have sub : (Finset.range k).image e ⊆ edgeFinset H := by
    intro f hf
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hf
    exact mem_edgeFinset.mpr (adj i (Finset.mem_range.mp hi))
  rw [edgeCount_eq_card_edgeFinset]
  simpa [Finset.card_image_of_injOn hi] using Finset.card_le_card sub

/-- Blocks are numbered from one, whereas the stamp index starts at zero. -/
theorem path_times {T N : ℝ} (ht : 0 < T) (hn : 3 ≤ N)
    (H : StampedSubgraph G (Fin (blockCount N))) (v : ℕ → V)
    (inj : InjOn v (Iic k)) (adj : ∀ i < k, H.sub.Adj (v i) (v (i+1)))
    (τ : ℕ → ℝ) (pins : ∀ i < k, ∃ l, H.stamp s(v i,v (i+1)) = some l ∧
      (τ i ∈ blockSet T N (l.val+1) ∨ (l.val = 0 ∧ τ i ≤ 0))) :
    pathVar k (fun i => max (τ i) 0) ≤ T * (4 + stampVariation H + 2 * edgeCount H / blockCount N) := by
  let f := fun i => normStamp H s(v i,v (i+1))
  let d := blockLen T N
  have hd := blockLen_pos ht hn
  have close (i) (hi : i < k) : |max (τ i) 0 - T * f i| ≤ d := by
    obtain ⟨l,he,h⟩ := pins i hi
    have eq : T * f i = (l.val:ℝ) * d := by
      simp [f,normStamp,he,d,blockLen]
      ring
    rw [eq]
    rcases h with h|⟨hl,hτ⟩
    · simp only [blockSet,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,mem_Icc] at h
      have h0 : 0 ≤ τ i := (mul_nonneg (Nat.cast_nonneg _) hd.le).trans h.1
      rw [max_eq_left h0,abs_le]
      unfold d
      constructor <;> linarith [h.1,h.2]
    simpa [hl,max_eq_right hτ,d] using hd.le
  have diff (i : ℕ) (hi : i ∈ Finset.range (k-1)) :
      |max (τ i) 0 - max (τ (i+1)) 0| ≤ T * |f i - f (i+1)| + 2*d := by
    have := Finset.mem_range.mp hi
    have h := abs_le.mp (close i (by omega))
    have h' := abs_le.mp (close (i+1) (by omega))
    have p := mul_le_mul_of_nonneg_left (le_abs_self (f i-f (i+1))) ht.le
    have q := mul_le_mul_of_nonneg_left (neg_le_abs (f i-f (i+1))) ht.le
    rw [abs_le]; constructor <;> linarith
  apply (Finset.sum_le_sum diff).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_add T]
  apply add_le_add (mul_le_mul_of_nonneg_left (path_variation H v inj adj) ht.le)
  have h : (↑(k-1 : ℕ) : ℝ) ≤ edgeCount H := by exact_mod_cast (Nat.sub_le k 1).trans (path_count H v inj adj)
  apply (mul_le_mul_of_nonneg_right h (show 0 ≤ 2*d by unfold d; positivity)).trans_eq
  unfold d blockLen
  ring


private theorem prune_depth {S : G.Subgraph} (tree : S.coe.IsTree) (z : S.verts)
    (D : G.Subgraph) (le : D ≤ S) (n : ℕ)
    (h : ∀ v : S.verts, v.val ∈ D.verts → S.coe.dist z v ≤ n+1) :
    ∀ v : S.verts, v.val ∈ (pruneOnce D).verts → S.coe.dist z v ≤ n := by
  intro v hv
  by_contra he
  have hv' : 0 < S.coe.dist z v := by omega
  obtain ⟨p,_,uniq⟩ := exists_unique_treeParent S.coe tree z v hv'
  have sub : subNhd D v.val ⊆ {p.val} := by
    intro y hy
    have hadj := (Finset.mem_filter.mp hy).2
    have hyD := D.edge_vert hadj.symm
    let w : S.verts := ⟨y,le.1 hyD⟩
    have hw := h w hyD
    have hwv : S.coe.Adj v w := le.2 hadj
    have eq := tree.dist_eq_dist_add_one_of_adj z hwv
    exact Finset.mem_singleton.mpr (congrArg Subtype.val (uniq w ⟨hwv,by omega⟩))
  have bound := Finset.card_le_card sub
  rw [Finset.card_singleton,card_subNhd] at bound
  exact (by omega : ¬ 2 ≤ subDeg D v.val) hv.2

theorem variation_depth_two (H : StampedSubgraph G (Fin m)) (tree : H.sub.coe.IsTree)
    (z : H.sub.verts) (depth : ∀ v, H.sub.coe.dist z v ≤ 2) : stampVariation H = 0 := by
  have h1 := prune_depth tree z H.sub le_rfl 1 (fun v _ => depth v)
  have h2 := prune_depth tree z (pruneOnce H.sub) (pruneOnce_le _) 0 h1
  have empty (v : V) : subNhd (doublePrune H.sub) v = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro w hw
    have a := (Finset.mem_filter.mp hw).2
    have le := doublePrune_le H.sub
    have hv := (doublePrune H.sub).edge_vert a
    have hw' := (doublePrune H.sub).edge_vert a.symm
    let x : H.sub.verts := ⟨v,le.1 hv⟩
    let y : H.sub.verts := ⟨w,le.1 hw'⟩
    have hx := h2 x hv
    have hy := h2 y hw'
    exact tree.dist_ne_of_adj z (show H.sub.coe.Adj x y from le.2 a) (by omega)
  simp [stampVariation,vertexVariation,empty]

end CoulombR3.Section2


