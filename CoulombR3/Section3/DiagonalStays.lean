import CoulombR3.Section3.ExternalSolution
import CoulombR3.Section3.Diagonal
open SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section3.Diagonal
open Section2
noncomputable section
variable {V : Type} [Fintype V] {G : SimpleGraph V}
set_option maxHeartbeats 1000000

def edges (H : G.Subgraph) := (Set.toFinite H.edgeSet).toFinset

lemma degree_sum (H : G.Subgraph) : ∑ v : V, subDeg H v = 2 * (edges H).card := by
  have t := sum_subNhd_eq_sum_edgeFinset H (fun _ _ => 1)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,card_subNhd] at t
  have e : ∑ v : V, (subDeg H v : ℝ) = 2 * ((edges H).card:ℝ) := by
    rw [t]
    calc
      _ = ∑ _e ∈ edges H, (2:ℝ) := by
        apply Finset.sum_congr rfl
        intro a _
        induction a using Sym2.ind with
        | _ x y => norm_num
      _ = _ := by simp [mul_comm]
  exact_mod_cast e

def extra (H J : G.Subgraph) (v : V) := subNhd J v \ subNhd H v

lemma extra_card {H J : G.Subgraph} (le : H ≤ J) (v : V) :
    (extra H J v).card + subDeg H v = subDeg J v := by
  unfold extra
  exact Finset.card_sdiff_add_card_eq_card (subNhd_subset_of_le le v)

lemma extra_sum {H J : G.Subgraph} (le : H ≤ J) :
    ∑ v : V, (extra H J v).card = 2 * ((edges J).card - (edges H).card) := by
  have t := Finset.sum_congr (s₁:=Finset.univ) rfl (fun v _ => extra_card le v)
  rw [Finset.sum_add_distrib,degree_sum,degree_sum] at t
  omega

def num (p : V → V → Prop) (v : V) := (Finset.univ.filter (p v)).card

lemma fromNum (p : V → V → Prop) (v w : V) (h : w ∈ Finset.univ.filter (p v)) : p v w :=
  (Finset.mem_filter.mp h).2

lemma count_extra {H J : G.Subgraph} (le : H ≤ J) (p : V → V → Prop)
    (cover : ∀ v w, J.Adj v w → ¬ H.Adj v w → p v w ∨ p w v) :
    (edges J).card ≤ (edges H).card +
      ∑ v : V, num p v := by
  unfold num
  have a : ∑ v : V, (extra H J v).card ≤
      ∑ v : V, ((Finset.univ.filter (p v)).card +
        (Finset.univ.filter (fun w => p w v)).card) := by
    apply Finset.sum_le_sum
    intro v _
    apply le_trans _ (Finset.card_union_le _ _)
    apply Finset.card_le_card
    intro w hw
    simp [extra,subNhd] at hw
    simpa using cover v w hw.1 hw.2
  have eq : (∑ v : V, (Finset.univ.filter (fun w => p w v)).card) =
      ∑ v : V, (Finset.univ.filter (p v)).card := by
    simp_rw [Finset.card_eq_sum_ones,Finset.sum_filter]
    rw [Finset.sum_comm]
  rw [extra_sum le,Finset.sum_add_distrib,eq] at a
  omega

lemma prune_growth {H J : G.Subgraph} (le : H ≤ J) :
    (edges (pruneOnce J)).card ≤ (edges (pruneOnce H)).card +
      4 * ((edges J).card - (edges H).card) := by
  let p := fun v w => w ∈ extra H J v ∨ (subDeg H v ≤ 1 ∧ 2 ≤ subDeg J v ∧ H.Adj v w)
  have cover : ∀ v w, (pruneOnce J).Adj v w → ¬(pruneOnce H).Adj v w → p v w ∨ p w v := by
    intro v w a b
    by_cases h : H.Adj v w
    · by_cases d : 2 ≤ subDeg H v
      · have x : subDeg H w ≤ 1 := by
          by_contra! z
          exact b ⟨⟨H.edge_vert h,d⟩,⟨H.edge_vert h.symm,z⟩,h⟩
        exact .inr (.inr ⟨x,a.2.1.2,h.symm⟩)
      exact .inl (.inr ⟨by omega,a.1.2,h⟩)
    exact .inl (.inl (by simp [extra,subNhd,a.2.2,h]))
  apply (count_extra (pruneOnce_mono le) p cover).trans
  apply Nat.add_le_add_left
  have t : ∀ v, num p v ≤ 2 * (extra H J v).card := by
    intro v
    unfold num
    have d := extra_card le v
    by_cases h : subDeg H v ≤ 1 ∧ 2 ≤ subDeg J v
    · apply le_trans (b:=(subNhd J v).card)
      · apply Finset.card_le_card
        intro w hw
        simp [p,extra,subNhd] at hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.elim And.left (fun z => le.2 z.2.2)⟩
      rw [card_subNhd]
      omega
    apply le_trans (b := (extra H J v).card)
    · apply Finset.card_le_card
      intro w hw
      have a := (fromNum p v _ hw)
      exact a.elim id (fun z => (h ⟨z.1,z.2.1⟩).elim)
    omega
  apply (Finset.sum_le_sum (fun v _ => t v)).trans
  rw [← Finset.mul_sum,extra_sum le]
  omega

def fresh (H J : G.Subgraph) := (Set.toFinite (J.verts \ H.verts)).toFinset

lemma fresh_sum {H J : G.Subgraph} (le : H ≤ J)
    (cross : ∀ v w, J.Adj v w → v ∉ H.verts → w ∈ H.verts) :
    ∑ v ∈ fresh H J, subDeg J v ≤ (edges J).card - (edges H).card := by
  let S := fresh H J
  let I := S.sigma (fun v => subNhd J v)
  let f : (Σ _ : V, V) → Sym2 V := fun a => s(a.1,a.2)
  have a (v w : V) (h : (⟨v,w⟩ : Σ _ : V, V) ∈ I) : J.Adj v w ∧ v ∉ H.verts := by
    simp [I,S,fresh,subNhd] at h
    exact ⟨h.2,h.1.2⟩
  have inj : Set.InjOn f I := by
    rintro ⟨v,w⟩ m ⟨u,z⟩ n e
    obtain ⟨b,c⟩ := a v w m
    obtain ⟨_,d⟩ := a u z n
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    exact (d (cross _ _ b c)).elim
  have sub : I.image f ⊆ edges J \ edges H := by
    intro e he
    obtain ⟨⟨v,w⟩,h,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b,c⟩ := a _ _ h
    simp [edges,f,b,show ¬H.Adj v w from fun t => c (H.edge_vert t)]
  have se : edges H ⊆ edges J := by
    intro e he
    simp only [edges,Set.Finite.mem_toFinset] at *
    exact Subgraph.edgeSet_mono le he
  have t := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inj, Finset.card_sdiff_of_subset se] at t
  simpa [I,S,Finset.card_sigma,card_subNhd] using t

lemma vertex_cost {m : ℕ} {H J : StampedSubgraph G (Fin m)} (le : H ≤ J) (v : V) :
    vertexVariation J v ≤ vertexVariation H v +
      3 * ((extra (doublePrune H.sub) (doublePrune J.sub) v).card : ℝ) := by
  have h := doublePrune_mono le.1
  have d := extra_card h v
  by_cases a : subDeg (doublePrune H.sub) v = subDeg (doublePrune J.sub) v
  · have n := Finset.eq_of_subset_of_card_le (subNhd_subset_of_le h v) (le_of_eq a.symm)
    have e : vertexVariation J v = vertexVariation H v := by
      unfold vertexVariation
      rw [← n]
      split
      · rfl
      split
      case isFalse => rfl
      congr 1
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      have eq (z) (hz : z ∈ subNhd (doublePrune H.sub) v) : normStamp H s(v,z) = normStamp J s(v,z) :=
        normStamp_eq_of_le le ((doublePrune_le H.sub).2 (Finset.mem_filter.mp hz).2)
      rw [eq x hx,eq y hy]
    rw [e]
    exact le_add_of_nonneg_right (by positivity)
  have u := vertexVariation_le_subDeg J v
  have l : (subDeg (doublePrune H.sub) v : ℝ) - 2 ≤ vertexVariation H v := by
    by_cases b : 3 ≤ subDeg (doublePrune H.sub) v
    · simp [vertexVariation,card_subNhd,b]
    have t : (subDeg (doublePrune H.sub) v : ℝ) ≤ 2 := by exact_mod_cast (by omega : subDeg (doublePrune H.sub) v ≤ 2)
    linarith [vertexVariation_nonneg H v]
  have p : (1:ℝ) ≤ (extra (doublePrune H.sub) (doublePrune J.sub) v).card := by
    exact_mod_cast (by omega : 1 ≤ (extra (doublePrune H.sub) (doublePrune J.sub) v).card)
  have z := congrArg (fun n : ℕ => (n:ℝ)) d
  push_cast at z
  linarith

variable {m : ℕ} {H J : StampedSubgraph G (Fin m)}

lemma excess (le : H ≤ J) (c : H.sub.Connected) (d : J.sub.Connected)
    (cross : ∀ v w, J.sub.Adj v w → v ∉ H.sub.verts → w ∈ H.sub.verts)
    (F : Finset (Sym2 V)) :
    ∑ v ∈ fresh H.sub J.sub, (subDeg J.sub v - 1) ≤ stampedRank F J - stampedRank F H := by
  have a := fresh_sum le.1 cross
  have b : ∑ v ∈ fresh H.sub J.sub, (subDeg J.sub v - 1 + 1) =
      ∑ v ∈ fresh H.sub J.sub, subDeg J.sub v := by
    apply Finset.sum_congr rfl
    intro v hv
    simp [fresh] at hv
    obtain ⟨i,hi⟩ := c.nonempty
    let : Nontrivial J.sub.verts := ⟨⟨⟨v,hv.1⟩,⟨i,le.1.1 hi⟩,by
      intro e
      have : v = i := congrArg Subtype.val e
      exact hv.2 (this.symm ▸ hi)⟩⟩
    obtain ⟨u,adj⟩ := d.preconnected.exists_adj_of_nontrivial ⟨v,hv.1⟩
    exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,adj⟩⟩)
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one] at b
  have t : H.sub.verts.ncard ≤ H.sub.edgeSet.ncard + 1 := by
    simpa only [Nat.card_coe_set_eq,coe_edgeSet_ncard] using c.coe.card_vert_le_card_edgeSet_add_one
  have u : distinguishedCount F H ≤ distinguishedCount F J :=
    Set.ncard_le_ncard (Set.inter_subset_inter (Subgraph.edgeSet_mono le.1) (Set.Subset.refl _))
  unfold stampedRank edgeCount vertexCount
  unfold edges at a
  rw [← Set.ncard_eq_toFinset_card,← Set.ncard_eq_toFinset_card] at a
  have q : (fresh H.sub J.sub).card = J.sub.verts.ncard - H.sub.verts.ncard := by
    unfold fresh
    rw [← Set.ncard_eq_toFinset_card, Set.ncard_sdiff le.1.1]
  omega

theorem stays (le : H ≤ J) (c : H.sub.Connected) (d : J.sub.Connected)
    (F : Finset (Sym2 V)) (E : Finset V) (size : E.card ≤ 2)
    (attach : ∀ v w, J.sub.Adj v w → ¬ H.sub.Adj v w →
      (v ∈ H.sub.verts ∧ (v ∈ E ∨ 2 ≤ subDeg H.sub v) ∧ w ∉ H.sub.verts) ∨
      (w ∈ H.sub.verts ∧ (w ∈ E ∨ 2 ≤ subDeg H.sub w) ∧ v ∉ H.sub.verts)) :
    stampVariation J ≤ stampVariation H + 48 * (1 + ((stampedRank F J - stampedRank F H : ℕ) : ℝ)) := by
  have cross : ∀ v w, J.sub.Adj v w → v ∉ H.sub.verts → w ∈ H.sub.verts := by
    intro v w a b
    exact ((attach v w a (fun h => b (H.sub.edge_vert h))).resolve_left (fun x => b x.1)).1
  let S := fresh H.sub J.sub
  let p := fun v w => (v ∈ S ∧ 2 ≤ subDeg J.sub v ∧ J.sub.Adj v w) ∨
      (v ∈ E ∧ subDeg H.sub v ≤ 1 ∧ H.sub.Adj v w)
  have old (v w) (a : H.sub.Adj v w) (b : subDeg H.sub v < 2) (z : 2 ≤ subDeg J.sub v) : p v w := by
    have g := extra_card le.1 v
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < (extra H.sub J.sub v).card by omega)
    simp [extra,subNhd] at hu
    have l := (attach _ _ hu.1 hu.2).resolve_right (fun x => x.2.2 (H.sub.edge_vert a))
    exact .inr ⟨l.2.1.resolve_right (by omega),by omega,a⟩
  have cover : ∀ v w, (pruneOnce J.sub).Adj v w → ¬ (pruneOnce H.sub).Adj v w → p v w ∨ p w v := by
    intro v w a b
    by_cases h : H.sub.Adj v w
    · by_cases x : 2 ≤ subDeg H.sub v
      · exact .inr (old w v h.symm (lt_of_not_ge (fun y =>
          b ⟨⟨H.sub.edge_vert h,x⟩,⟨H.sub.edge_vert h.symm,y⟩,h⟩)) a.2.1.2)
      exact .inl (old v w h (lt_of_not_ge x) a.1.2)
    rcases attach v w a.2.2 h with l|l
    · exact .inr (.inl ⟨by simpa [S,fresh] using And.intro a.2.1.1 l.2.2,a.2.1.2,a.2.2.symm⟩)
    exact .inl (.inl ⟨by simpa [S,fresh] using And.intro a.1.1 l.2.2,a.1.2,a.2.2⟩)
  have point (v) : num p v ≤ (if v ∈ S then 2 * (subDeg J.sub v - 1) else 0) +
      (if v ∈ E then 1 else 0) := by
    unfold num
    by_cases h : v ∈ S ∧ 2 ≤ subDeg J.sub v
    · apply le_trans (b := (subNhd J.sub v).card)
      · apply Finset.card_le_card
        intro w hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(fromNum p v _ hw).elim
          (fun t => t.2.2) (fun t => le.1.2 t.2.2)⟩
      rw [card_subNhd,ite_eq_left h.1]
      omega
    by_cases g : v ∈ E ∧ subDeg H.sub v ≤ 1
    · apply le_trans (b := (subNhd H.sub v).card)
      · apply Finset.card_le_card
        intro w hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((fromNum p v _ hw).resolve_left
          (fun t => h ⟨t.1,t.2.1⟩)).2.2⟩
      rw [card_subNhd,ite_eq_left g.1]
      omega
    apply le_trans (b := (∅ : Finset V).card)
    · apply Finset.card_le_card
      intro w hw
      exact False.elim ((fromNum p v _ hw).elim (fun t => h ⟨t.1,t.2.1⟩)
        (fun t => g ⟨t.1,t.2.1⟩))
    simp
  have a := count_extra (pruneOnce_mono le.1) p cover
  have b := Finset.sum_le_sum (s := Finset.univ) (fun v _ => point v)
  rw [Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,← Finset.mul_sum,
    Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul,mul_one] at b
  have x := excess le c d cross F
  have y := prune_growth (pruneOnce_mono le.1)
  have z := extra_sum (doublePrune_mono le.1)
  have k : ∑ v : V, (extra (doublePrune H.sub) (doublePrune J.sub) v).card ≤
      16 * (1 + (stampedRank F J - stampedRank F H)) := by
    unfold doublePrune at *
    unfold S at b
    omega
  have t := Finset.sum_le_sum (s := Finset.univ) (fun v _ => vertex_cost le v)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Nat.cast_sum] at t
  unfold stampVariation
  have kk := Nat.cast_le (α := ℝ) |>.mpr k
  push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_one, Nat.cast_ofNat] at kk
  linarith

theorem stays_path (le : H ≤ J) (c : H.sub.Connected) (d : J.sub.Connected)
    (F : Finset (Sym2 V)) {a b : V} (P : G.Walk a b) (simple : P.IsPath)
    (inside : P.toSubgraph ≤ H.sub)
    (attach : ∀ v w, J.sub.Adj v w → ¬ H.sub.Adj v w →
      (v ∈ P.support ∧ w ∉ H.sub.verts) ∨ (w ∈ P.support ∧ v ∉ H.sub.verts)) :
    stampVariation J ≤ stampVariation H + 48 * (1 + ((stampedRank F J - stampedRank F H : ℕ) : ℝ)) := by
  have point (v) (h : v ∈ P.support) : v ∈ H.sub.verts ∧
      (v ∈ ({a,b} : Finset V) ∨ 2 ≤ subDeg H.sub v) := by
    refine ⟨inside.1 (by simpa using h),?_⟩
    obtain ⟨i,rfl,hi⟩ := Walk.mem_support_iff_exists_getVert.mp h
    by_cases x : i = 0
    · left; simp [x]
    by_cases y : i = P.length
    · left; simp [y]
    right
    rw [← simple.ncard_neighborSet_toSubgraph_internal_eq_two x (lt_of_le_of_ne hi y)]
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    apply Finset.card_le_card
    intro w hw
    rw [Set.Finite.mem_toFinset] at hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,inside.2 hw⟩
  apply stays le c d F {a,b} (by simpa using Finset.card_insert_le a ({b} : Finset V))
  intro v w h n
  rcases attach v w h n with l|l
  · exact .inl ⟨(point v l.1).1,(point v l.1).2,l.2⟩
  exact .inr ⟨(point w l.1).1,(point w l.1).2,l.2⟩

/-- Joint amplification applies to the stopped remainder as well. -/
theorem absorb_joint {N ε ν Y : ℝ} (hn : 2 ≤ N) (he : 2 ≤ N ^ ε)
    (hv : ν ≤ 1) (hy : 0 ≤ Y)
    (bound : Y ≤ N ^ (3 * ν) * (N ^ (5 * ε) + N ^ (-14 : ℝ) * Y)) :
    Y ≤ N ^ (6 * ε + 3 * ν) := by
  have h : 0 < N := by linarith
  have a : N ^ (3 * ν) * N ^ (-14 : ℝ) ≤ 1 / 2 := by
    rw [← Real.rpow_add h]
    apply le_trans (b := N ^ (-1 : ℝ))
    · exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_neg_one,one_div]
    exact inv_anti₀ (by norm_num) hn
  have b := mul_le_mul_of_nonneg_right a hy
  have u : Y ≤ 2 * (N ^ (5 * ε) * N ^ (3 * ν)) := by linarith
  apply u.trans
  rw [Real.rpow_add h,show 6 * ε = ε + 5 * ε by ring,Real.rpow_add h,mul_assoc]
  exact mul_le_mul_of_nonneg_right he (by positivity)

end
end CoulombR3.Section3.Diagonal
