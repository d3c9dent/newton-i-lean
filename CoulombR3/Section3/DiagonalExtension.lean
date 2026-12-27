import CoulombR3.Section3.DiagonalStays
open SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section3.Diagonal
open Section2 Section2.Sync Section2.Reduction.Blocks
noncomputable section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {m : ℕ}
set_option maxHeartbeats 1600000

omit [Fintype V] in
lemma covered_connected (H D : G.Subgraph) (hc : H.Connected)
    (cover : ∀ v ∈ D.verts, ∃ w, D.Adj v w)
    (cross : ∀ v w, D.Adj v w → v ∉ H.verts → w ∈ H.verts) :
    (H ⊔ D).Connected := by
  rw [Subgraph.connected_iff', connected_iff_exists_forall_reachable]
  obtain ⟨x,hx⟩ := hc.nonempty
  refine ⟨⟨x,.inl hx⟩,?_⟩
  have go (v) (hv : v ∈ H.verts) :
      (H ⊔ D).coe.Reachable ⟨x,.inl hx⟩ ⟨v,.inl hv⟩ :=
    Reachable.map (Subgraph.inclusion (le_sup_left : H ≤ H ⊔ D)) (hc ⟨x,hx⟩ ⟨v,hv⟩)
  rintro ⟨v,hv⟩
  by_cases h : v ∈ H.verts
  · exact go v h
  obtain ⟨w,hw⟩ := cover v (Or.resolve_left hv h)
  apply (go w (cross v w hw h)).trans
  apply Adj.reachable
  exact Or.inr hw.symm

omit [Fintype V] in
lemma unique_extension (H D E : StampedSubgraph G (Fin m)) (cd : ∀ v ∈ D.sub.verts, ∃ w, D.sub.Adj v w)
    (ce : ∀ v ∈ E.sub.verts, ∃ w, E.sub.Adj v w)
    (dd : Disjoint H.sub.edgeSet D.sub.edgeSet) (de : Disjoint H.sub.edgeSet E.sub.edgeSet)
    (eq : graft H D = graft H E) : D = E := by
  have q := congrArg (fun J => J.sub.edgeSet) eq
  simp only [graft,Subgraph.edgeSet_sup] at q
  have e : D.sub.edgeSet = E.sub.edgeSet := by
    ext x
    have t := Set.ext_iff.mp q x
    simp only [Set.mem_union] at t
    exact ⟨fun h => (t.mp (.inr h)).resolve_left (Set.disjoint_left.mp dd.symm h),
      fun h => (t.mpr (.inr h)).resolve_left (Set.disjoint_left.mp de.symm h)⟩
  apply StampedSubgraph.ext
  · have adj : D.sub.Adj = E.sub.Adj := by
      funext i j
      exact propext (Set.ext_iff.mp e s(i,j))
    apply Subgraph.ext _ adj
    ext v
    constructor
    · intro h
      obtain ⟨w,hw⟩ := cd v h
      rw [adj] at hw
      exact E.sub.edge_vert hw
    intro h
    obtain ⟨w,hw⟩ := ce v h
    rw [← adj] at hw
    exact D.sub.edge_vert hw
  · funext x
    by_cases h : x ∈ H.sub.edgeSet
    · rw [D.stamp_eq_none_of_not_mem (Set.disjoint_left.mp dd h),
        E.stamp_eq_none_of_not_mem (Set.disjoint_left.mp de h)]
    simpa [graft,h] using congrArg (fun J => J.stamp x) eq


lemma stamp_sum (w : Sym2 V → ℝ) (wl : Sym2 V → Fin m → ℝ)
    (hs : ∀ e, ∑ l, wl e l = w e) (hw : ∀ e l, 0 ≤ wl e l) (D : G.Subgraph) :
    ∏ e ∈ edges D, w e ≤ ∑ X : StampedSubgraph G (Fin m) with X.sub = D, edgeWeightProd wl X := by
  let E := edges D
  let f : (E → Fin m) → StampedSubgraph G (Fin m) := fun σ =>
    { sub := D
      stamp := fun e => if h : e ∈ E then some (σ ⟨e,h⟩) else none
      stamp_support := by
        intro e
        by_cases h : e ∈ E
        · simp [h,show e ∈ D.edgeSet from (Set.Finite.mem_toFinset _).mp h]
        · simp [h,show e ∉ D.edgeSet from fun a => h ((Set.Finite.mem_toFinset _).mpr a)] }
  have inj : Function.Injective f := by
    intro σ τ h
    funext e
    simpa [f,e.2] using congrArg (fun X => X.stamp e.val) h
  have p (σ : E → Fin m) : edgeWeightProd wl (f σ) = ∏ e : E, wl e.1 (σ e) := by
    unfold edgeWeightProd
    change (∏ e ∈ E, _) = _
    rw [← Finset.prod_coe_sort E]
    apply Finset.prod_congr rfl
    intro e _
    simp [f,e.2]
  unfold edges
  rw [← sum_stampings_edgeWeightProd w wl hs D]
  apply le_trans (b := ∑ X ∈ Finset.univ.image f, edgeWeightProd wl X)
  · rw [Finset.sum_image inj.injOn]
    exact le_of_eq (Finset.sum_congr rfl (fun σ _ => (p σ).symm))
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro X hx
    obtain ⟨σ,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  exact fun X _ _ => edgeWeightProd_nonneg wl hw X

theorem disconnected_relwords {M c B N ε t : ℝ} (hm : 0 < M) (hc : 0 < c) (hb : 0 < B)
    (hn : 1 < N) (R : ℕ)
    (big : 200*B*(48*(1+(R:ℝ))) + (48*(1+(R:ℝ)))^2 ≤ ε*B^2)
    (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e)
    (wl : Sym2 V → Fin m → ℝ) (hwl : ∀ e l, 0 ≤ wl e l) (sum : ∀ e, ∑ l, wl e l = w e)
    (H : ExteriorStamp G m) (F : Finset (Sym2 V)) (n j limit : ℕ)
    (pos : 0 < weightP M c B (Real.log N) w wl H)
    (hs : (edgeCount H.1:ℝ) ≤ 100*c*Real.log N) (hv : stampVariation H.1 ≤ 100*B)
    (hd : (n:ℝ) ≤ 2*c*Real.log N) (hl : edgeCount H.1 + n ≤ limit)
    (hj : j ≤ R) (S : Finset G.Subgraph)
    {a b : V} (path : G.Walk a b) (simple : path.IsPath) (inside : path.toSubgraph ≤ H.1.sub)
    (good : ∀ D ∈ S, (∀ v ∈ D.verts, ∃ u, D.Adj v u) ∧ D.edgeSet.ncard = n ∧
      (∀ e ∈ D.edgeSet, w e ≤ M) ∧
      (∀ v u, D.Adj v u → (v ∈ path.support ∧ u ∉ H.1.sub.verts) ∨
        (u ∈ path.support ∧ v ∉ H.1.sub.verts)) ∧
      exteriorRank F (H.1.sub ⊔ D) = stampedRank F H.1 + j)
    (budget : extensionWeight F (weightP M c B (Real.log N) w wl) limit H j ≤ N^t) :
    ∑ D ∈ S, ∏ e ∈ edges D, w e ≤ Real.exp (203*(n:ℝ)/c) * N^(ε+t) := by
  let W := weightP (G:=G) M c B (Real.log N) w wl
  let P := Real.exp (203*(n:ℝ)/c + ε*Real.log N)
  let U := Finset.univ.filter fun D : StampedSubgraph G (Fin m) => D.sub ∈ S
  have mem (D : StampedSubgraph G (Fin m)) (h : D ∈ U) : D.sub ∈ S := (Finset.mem_filter.mp h).2
  have ds (D : StampedSubgraph G (Fin m)) (h : D ∈ U) : Disjoint H.1.sub.edgeSet D.sub.edgeSet := by
    apply Set.disjoint_left.mpr
    intro e
    induction e using Sym2.ind with
    | _ v u =>
      intro x y
      have k : H.1.sub.Adj v u := x
      rcases (good _ (mem D h)).2.2.2.1 v u y with l|l
      · exact l.2 (H.1.sub.edge_vert k.symm)
      exact l.2 (H.1.sub.edge_vert k)
  have con (D : StampedSubgraph G (Fin m)) (h : D ∈ U) : (graft H.1 D).IsConnected := by
    apply covered_connected _ _ H.2 (good _ (mem D h)).1
    intro v u x y
    have p (z) (hz : z ∈ path.support) : z ∈ H.1.sub.verts := inside.1 (by simpa using hz)
    rcases (good _ (mem D h)).2.2.2.1 v u x with l|l
    · exact (y (p v l.1)).elim
    exact p u l.1
  let J := fun D => if h : D ∈ U then (⟨graft H.1 D,con D h⟩ : ExteriorStamp G m) else H
  have val (D) (h : D ∈ U) : (J D).1 = graft H.1 D := by simp [J,h]
  let Q := fun X : ExteriorStamp G m =>
    if H.1 ≤ X.1 ∧ edgeCount X.1 ≤ limit ∧ stampedRank F X.1 = stampedRank F H.1 + j
    then W X / W H else 0
  have inj : Set.InjOn J ↑U := by
    intro D d E e eq
    apply unique_extension H.1 D E (good _ (mem D d)).1 (good _ (mem E e)).1 (ds D d) (ds E e)
    rw [← val D d,← val E e,eq]
  have q0 (J : ExteriorStamp G m) : 0 ≤ Q J := by
    unfold Q
    split
    · exact div_nonneg (weightP_nonneg _ _ _ _ _ _ hwl _) pos.le
    · exact le_rfl
  have hsum : ∑ D ∈ U, Q (J D) ≤ N^t := by
    rw [← Finset.sum_image inj]
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun J _ _ => q0 J)) budget
  have single (D) (h : D ∈ U) : edgeWeightProd wl D ≤ P * Q (J D) := by
    obtain ⟨_,sz,low,att,rank⟩ := good _ (mem D h)
    have dis := ds D h
    have he : edgeCount (graft H.1 D) = edgeCount H.1 + n := by
      change (H.1.sub ⊔ D.sub).edgeSet.ncard = _
      rw [Subgraph.edgeSet_sup,Set.ncard_union_eq dis,sz]
      rfl
    have ok : H.1 ≤ (J D).1 ∧ edgeCount (J D).1 ≤ limit ∧
        stampedRank F (J D).1 = stampedRank F H.1 + j := by
      rw [val D h,he]
      exact ⟨graft_left _ _,hl,rank⟩
    have st := stays_path (graft_left H.1 D) H.2 (con D h) F path simple inside
      (fun v u x y => att v u (Or.resolve_left x y))
    have rr : stampedRank F (graft H.1 D) = stampedRank F H.1 + j := rank
    rw [rr,Nat.add_sub_cancel_left] at st
    have cost := exterior_penalty hc hb (Real.log_pos hn) (by positivity) big H.1 (graft H.1 D) n he hs hd hv
      (st.trans (by gcongr))
    have cap : capFactor M w D.sub = 1 := by
      unfold capFactor negLogCap
      rw [Finset.sum_eq_zero,neg_zero,Real.exp_zero]
      intro e eD
      rw [Set.Finite.mem_toFinset] at eD
      exact max_eq_left (Real.log_nonpos (div_nonneg (hw e) hm.le) ((div_le_one hm).mpr (low e eD.1)))
    unfold Q
    rw [ite_eq_left ok,← mul_div_assoc, le_div_iff₀ pos]
    unfold W weightP P
    rw [val D h,graft_prod _ _ dis,show (graft H.1 D).sub = H.1.sub ⊔ D.sub from rfl,
      exterior_cap w hw hm _ _ dis (fun v u _ x => low s(v,u) x),cap]
    have p := Real.exp_le_exp.mpr (show -penaltyS c B (Real.log N) H.1 ≤
      203*(n:ℝ)/c + ε*Real.log N + -penaltyS c B (Real.log N) (graft H.1 D) by linarith)
    rw [Real.exp_add] at p
    have z := mul_le_mul_of_nonneg_right p (mul_nonneg (capFactor_pos M w H.1.sub).le
      (mul_nonneg (edgeWeightProd_nonneg wl hwl H.1) (edgeWeightProd_nonneg wl hwl D)))
    convert z using 1 <;> ring
  calc
    _ ≤ ∑ D ∈ S, ∑ X : StampedSubgraph G (Fin m) with X.sub = D, edgeWeightProd wl X :=
      Finset.sum_le_sum fun D _ => stamp_sum w wl sum hwl D
    _ = ∑ D ∈ U, edgeWeightProd wl D := by
      unfold U
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro X _
      simp [Finset.sum_ite_eq]
    _ ≤ ∑ D ∈ U, P * Q (J D) := Finset.sum_le_sum single
    _ ≤ P * N^t := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
    _ = _ := by
      unfold P
      rw [Real.exp_add, mul_comm ε, ← Real.rpow_def_of_pos (show 0 < N by linarith),
        mul_assoc, Real.rpow_add (show 0 < N by linarith)]

end
end CoulombR3.Section3.Diagonal
