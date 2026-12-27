import CoulombR3.Section2.ReduceStop
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

set_option maxHeartbeats 2000000

def d (A : G.Subgraph) := A.edgeSet.ncard + 1 - A.verts.ncard
def lim (g k : ℕ) (η : ℝ) := (g+4)*(k+2)+⌈100/η⌉₊
def fee (g : ℕ) (α : ℝ) := 400*((g:ℝ)+1)^2*α

def Move (N η α b : ℝ) (w : Sym2 V → ℝ) (g k : ℕ) (J A : G.Subgraph) :=
  (∃ u ∈ J.verts, ∃ v, ∃ h : G.Adj u v, s(u,v) ∉ J.edgeSet ∧
    N^η < w s(u,v) ∧ A = J ⊔ G.subgraphOfAdj h) ∨
  (J ≤ A ∧ A.Connected ∧ d J < d A ∧ (edges A \ edges J).card ≤ k ∧
    (∀ e ∈ edges A \ edges J, N^(-(4*α)) ≤ w e) ∧
    ((edges A \ edges J).filter fun e => w e < N^b).card ≤ 100*(g+1)^2)

structure State (N η α : ℝ) (w : Sym2 V → ℝ) (g k : ℕ) (I A : G.Subgraph)
    (T : G.Subgraph) (E : Finset (Sym2 V)) (r : ℕ) : Prop where
  sub : I ≤ A
  con : A.Connected
  pos : ∀ e ∈ A.edgeSet, 0 < w e
  tree : T.coe.IsTree
  span : T.verts = A.verts
  inside : T ≤ A
  kept : E ⊆ edges T
  heavy : ∀ e ∈ E, N^η ≤ w e
  count : r ≤ d A
  sz : A.edgeSet.ncard ≤ k+2+E.card+r*(k+1)
  cost : loss N w A ≤ loss N w I + r*fee g α

variable {N η α b : ℝ} {w : Sym2 V → ℝ} {g k r : ℕ} {I T : G.Subgraph} {E : Finset (Sym2 V)}

lemma advance (hn : 1 < N) (ha : 0 < α) (hb : 0 < b) (ht : 0 < η)
    (s : State N η α w g k I J T E r) (m : Move N η α b w g k J A) :
    J.edgeSet.ncard < A.edgeSet.ncard ∧ ∃ T' E' r', State N η α w g k I A T' E' r' ∧
      E'.card ≤ E.card+1 ∧ r' ≤ r+1 := by
  have np := zero_lt_one.trans hn
  have fp : 0 ≤ fee g α := by unfold fee; positivity
  rcases m with ⟨u,hu,v,h,miss,hw,rfl⟩ | ⟨sub,con,inc,len,lo,num⟩
  · let K := J ⊔ G.subgraphOfAdj h
    have sub : J ≤ K := le_sup_left
    have ne : K.edgeSet.ncard = J.edgeSet.ncard+1 := by
      unfold K; rw [touch_edges29,Set.ncard_insert_of_notMem miss]
    have nv : K.verts = insert v J.verts := touch_verts29 J hu h
    have pos : ∀ e ∈ K.edgeSet, 0 < w e := by
      unfold K; rw [touch_edges29]
      rintro e (rfl|he)
      · exact (Real.rpow_pos_of_pos np _).trans hw
      exact s.pos e he
    have cost : loss N w K = loss N w J := by
      have ee : edges K = insert s(u,v) (edges J) := by ext; simp [edges,K]
      have z : negContrib N w s(u,v) = 0 := le_antisymm
        (neg_le hn le_rfl (by simpa using (Real.one_le_rpow hn.le ht.le).trans hw.le))
        (negContrib_nonneg ..)
      unfold loss
      rw [ee,Finset.sum_insert (by simpa [edges] using miss),z,zero_add]
    refine ⟨by exact ne.symm ▸ Nat.lt_succ_self _,?_⟩
    by_cases hv : v ∈ J.verts
    · rw [Set.insert_eq_of_mem hv] at nv
      refine ⟨T,E,r+1,⟨s.sub.trans sub,touch_conn29 _ s.con hu h,pos,s.tree,s.span.trans nv.symm,
        s.inside.trans sub,s.kept,s.heavy,?_,?_,?_⟩,by omega,le_rfl⟩
      · change r+1 ≤ d K
        have bound := s.con.coe.card_vert_le_card_edgeSet_add_one
        rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq,coe_edgeSet_ncard] at bound
        have := s.count
        unfold d at *
        rw [ne,nv]
        omega
      · rw [ne,Nat.add_mul,one_mul]; have := s.sz; omega
      · rw [cost,Nat.cast_add,Nat.cast_one]; linarith [s.cost]
    · let L := T ⊔ G.subgraphOfAdj h
      have tu : u ∈ T.verts := s.span.symm ▸ hu
      have tv : v ∉ T.verts := s.span.symm ▸ hv
      have ec : (insert s(u,v) E).card = E.card+1 := Finset.card_insert_of_notMem
        (fun he => miss ((Set.Finite.mem_toFinset _).mp (mono_edges s.inside (s.kept he))))
      refine ⟨L,insert s(u,v) E,r,⟨s.sub.trans sub,touch_conn29 _ s.con hu h,pos,
        ⟨(touch_conn29 T (Subgraph.connected_iff'.mpr s.tree.connected) tu h).coe,
          leaf29 T s.tree tu tv h⟩,?_,sup_le_sup_right s.inside _,?_,?_,?_,?_,?_⟩,ec.le,by omega⟩
      · unfold L; rw [touch_verts29 _ tu,s.span,nv]
      · have ee : edges L = insert s(u,v) (edges T) := by ext; simp [edges,L]
        rw [ee]; exact Finset.insert_subset_insert _ s.kept
      · intro e he
        rcases Finset.mem_insert.mp he with rfl|h'
        · exact hw.le
        exact s.heavy e h'
      · change r ≤ d K
        unfold d; rw [ne,nv,Set.ncard_insert_of_notMem hv]; have := s.count; unfold d at this; omega
      · rw [ne,ec]; have := s.sz; omega
      · rw [cost]; exact s.cost
  · have more : J.edgeSet.ncard < A.edgeSet.ncard := by
      have := Set.ncard_le_ncard sub.1
      unfold d at inc; omega
    obtain ⟨L,tl,la,lv,lt⟩ := extend (inferInstance : Finite V) con s.tree (s.inside.trans sub)
    refine ⟨more,L,E,r+1,⟨s.sub.trans sub,con,?_,lt,lv,la,s.kept.trans (mono_edges tl),
      s.heavy,s.count.trans_lt inc,?_,?_⟩,by omega,le_rfl⟩
    · intro e he
      by_cases p : e ∈ J.edgeSet
      · exact s.pos e p
      exact lt_of_lt_of_le (Real.rpow_pos_of_pos np _) (lo e (by simp [edges,he,p]))
    · rw [Finset.card_sdiff_of_subset (mono_edges sub),card_edges,card_edges] at len
      rw [Nat.add_mul,one_mul]; have := s.sz; omega
    · have bound := sparse_loss hn (by positivity : 0 ≤ 4*α) _ lo
        (le_trans (Finset.card_le_card (Finset.monotone_filter_right _ (fun e _ h =>
          h.trans_le (Real.one_le_rpow hn.le hb.le)))) num)
      have eq : loss N w A = (∑ e ∈ edges A \ edges J, negContrib N w e) + loss N w J :=
        (Finset.sum_sdiff (mono_edges sub)).symm
      rw [eq,Nat.cast_add,Nat.cast_one]
      push_cast at bound
      have prev := s.cost
      unfold fee at *
      linarith

lemma size_cost (s : State N η α w g k I A T E r) (ha : 0 < α)
    (small : α < 1/10^7*((g:ℝ)+1)^(-4:ℤ))
    (neg : loss N w I ≤ 6/5) (rle : r ≤ g) (ele : E.card ≤ ⌈100/η⌉₊) :
    A.edgeSet.ncard ≤ lim g k η ∧ loss N w A < 3/2 ∧
      loss N w A ≤ loss N w I + 400*((g:ℝ)+1)^3*α := by
  have cost : loss N w A ≤ loss N w I + 400*((g:ℝ)+1)^3*α := by
    refine s.cost.trans (add_le_add le_rfl ?_)
    calc
      _ ≤ ((g:ℝ)+1)*fee g α := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show r ≤ g+1 by omega)) (by unfold fee; positivity)
      _ = _ := by unfold fee; ring
  refine ⟨?_,?_,cost⟩
  · have b := s.sz
    have := Nat.mul_le_mul_right (k+1) rle
    unfold lim
    nlinarith
  · rw [zpow_neg,zpow_ofNat,← div_eq_mul_inv,lt_div_iff₀ (by positivity)] at small
    have gg : 0 ≤ (g:ℝ)*((g:ℝ)+1)^3*α := by positivity
    linarith

def Ended (N η α b : ℝ) (w : Sym2 V → ℝ) (g k : ℕ) (I A : G.Subgraph) :=
  Relation.ReflTransGen (Move N η α b w g k) I A ∧ (∀ H, ¬ Move N η α b w g k A H) ∧
  I ≤ A ∧ A.Connected ∧ A.edgeSet.ncard ≤ lim g k η ∧
  loss N w A ≤ loss N w I + 400*((g:ℝ)+1)^3*α


theorem lemma_2_11_grow {F : Finset (Sym2 V)} {M : ℝ}
    (hn : 1 < N) (hm : 1 ≤ M) (ha : 0 < α) (hb : 0 < b) (ht : 0 < η)
    (small : α < 1/10^7*((g:ℝ)+1)^(-4:ℤ))
    (stop : Stops F G N w g (lim g k η)) (ci : I.Connected)
    (pi : ∀ e ∈ I.edgeSet, 0 < w e) (si : I.edgeSet.ncard ≤ k+2) (neg : loss N w I ≤ 6/5) :
    ∃ A, Ended N η α b w g k I A ∧ seedRank29 F A < g ∧
      N^(-(2:ℝ)) ≤ capFactor M w A * ∏ e ∈ edges A, w e := by
  let valid := fun A : G.Subgraph => Relation.ReflTransGen (Move N η α b w g k) I A ∧
    ∃ T E r, State N η α w g k I A T E r ∧ r ≤ g ∧ E.card ≤ ⌈100/η⌉₊
  obtain ⟨x,hx⟩ := ci.nonempty
  obtain ⟨D,_,di,dv,dt⟩ := extend (inferInstance : Finite V) ci (singleton_tree x) (by simpa using hx)
  have init : valid I := by
    refine ⟨.refl,D,∅,0,⟨le_rfl,ci,pi,dt,dv,di,by simp,by simp,by omega,?_,?_⟩,by omega,by simp⟩
    · simpa using si
    · simp
  let candidates := Finset.univ.filter valid
  obtain ⟨A,hA,maximal⟩ := Finset.exists_max_image candidates (fun A => A.edgeSet.ncard)
    ⟨I,Finset.mem_filter.mpr ⟨Finset.mem_univ _,init⟩⟩
  obtain ⟨path,T,E,r,s,rr,ee⟩ := (Finset.mem_filter.mp hA).2
  obtain ⟨sz,cost,inc⟩ := size_cost s ha small neg rr ee
  obtain ⟨rank,heavy⟩ := stop A s.con s.pos sz cost
  refine ⟨A,⟨path,?_,s.sub,s.con,sz,inc⟩,rank,?_⟩
  · intro J step
    obtain ⟨more,T',E',r',s',e',rle⟩ := advance hn ha hb ht s step
    have dr : r < g := by
      have z := s.count
      unfold d at z
      unfold seedRank29 at rank
      rw [Nat.card_coe_set_eq] at rank
      omega
    have el : E.card < ⌈100/η⌉₊ := by
      have z := (lt_div_iff₀ ht).mpr (heavy T s.inside s.tree E s.kept η s.heavy)
      exact_mod_cast z.trans_le (Nat.le_ceil (100/η))
    exact more.not_ge (maximal J (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      path.tail step,T',E',r',s',by omega,by omega⟩))
  · exact (Real.rpow_le_rpow_of_exponent_le hn.le (show -(2:ℝ) ≤ -loss N w A by linarith)).trans
      (capFactor_mul_prod_ge_negContrib hm hn w A s.pos)

end
end CoulombR3.Section2.Reduction

