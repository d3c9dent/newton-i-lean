import CoulombR3.Section3.CoordinatesGap
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open SimpleGraph Sync

omit [NormedSpace ℝ E] in
lemma trail_sum {I : Type} {D : SimpleGraph I} {x y : I} (r : D.Walk x y)
    (hr : r.edges.Nodup) (z : I → E) (v : Sym2 I → ℝ)
    (h : ∀ p q, D.Adj p q → ‖z p - z q‖ ≤ v s(p,q)) :
    ‖z x - z y‖ ≤ ∑ i ∈ r.edges.toFinset, v i := by
  induction r with
  | nil => simp
  | @cons x y w a r ih =>
    rw [Walk.edges_cons,List.nodup_cons] at hr
    rw [Walk.edges_cons,List.toFinset_cons,Finset.sum_insert (by simpa using hr.1)]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (z y) _).trans (add_le_add (h _ _ a) (ih hr.2))

omit [NormedSpace ℝ E] in
lemma loop_sum {I : Type} [Fintype I] {D : SimpleGraph I} {C : Finset (Sym2 I)}
    {x y : I} (r : loopSet D C) (m : s(x,y) ∈ C) (z : I → E) (v : Sym2 I → ℝ)
    (hv : ∀ i, 0 ≤ v i) (h : ∀ p q, s(p,q) ∈ C.erase s(x,y) → ‖z p - z q‖ ≤ v s(p,q)) :
    ‖z x - z y‖ ≤ ∑ i ∈ C.erase s(x,y), v i := by
  obtain ⟨_,q,hq,rfl⟩ := r
  let S := q.toSubgraph.spanningCoe
  have es : S.edgeSet = q.edgeSet := by
    unfold S; rw [Subgraph.edgeSet_spanningCoe,Walk.edgeSet_toSubgraph]
  have keep : ∀ i ∈ q.edges, i ∈ S.edgeSet := by rw [es]; exact fun _ h => h
  have loop : loopSet S q.edges.toFinset := ⟨_,q.transfer S keep,hq.transfer _,by rw [Walk.edges_transfer]⟩
  have cy := cyclic_iff.mpr (show ∃ U, loopSet S U ∧ s(x,y) ∈ U from ⟨_,loop,m⟩)
  have reach : (S.deleteEdges {s(x,y)}).Reachable x y :=
    not_not.mp (mt isBridge_iff.mpr (Finset.mem_filter.mp cy).2)
  obtain ⟨p,hp⟩ := reach.exists_isPath
  have inside (i : Sym2 I) (hi : i ∈ (S.deleteEdges {s(x,y)}).edgeSet) :
      i ∈ q.edges.toFinset.erase s(x,y) := by
    rw [edgeSet_deleteEdges,es] at hi
    exact Finset.mem_erase.mpr ⟨hi.2,List.mem_toFinset.mpr hi.1⟩
  exact (trail_sum p hp.isTrail.edges_nodup z v fun _ _ a => h _ _ (inside _ a)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => inside _ (p.edges_subset_edgeSet (List.mem_toFinset.mp hi))) fun i _ _ => hv i)

variable {V : Set (Fin n)}

variable {L : Layout V} {ha : 0 ≤ a} {A : Path a (Op (State n))}
    {g h : Force a V} {P P' η η' X Y : ℝ}

variable {p q : V} {F : Path a (Op R3)} {k w : ℝ → ℝ} {s : ℝ}

theorem Layout.LoopBill {D : SimpleGraph V} {C : Finset (Sym2 V)} (r : loopSet D C)
    (j : s(p,q) ∈ C) {τ : Sym2 V → ℝ}
    (l : ∀ x y, s(x,y) ∈ C.erase s(p,q) → L.Link x y (τ s(x,y)))
    (fit : L.Fits a) (reg : (L.matrix ha A).det ≠ 0) (d : Dynamic A) (b : L.Bound ha A Y)
    (m : Dominates F k)
    (h : (∫ t in Icc 0 a, ∑ i ∈ C.erase s(p,q), |t-τ i| * k t) ≤ η) :
    L.Cost ha A (pair p q F) 0 (4*η) Y := by
  let w := fun t => ∑ i ∈ C.erase s(p,q), |t-τ i|
  have lever : L.Lever ha A p q Y w := by
    intro u hu i x hx t ht
    have hy := b.1
    unfold w
    rw [Finset.mul_sum]
    refine le_trans (loop_sum r j (fun z : V => pos z (L.column ha A u i x t))
      (fun e => 2*Y*|t-τ e|) (by intro; positivity)
      (fun r z h => (l r z (by simpa only [Finset.mem_erase] using h)).moment fit reg d b u hu i x hx t ht)) ?_
    exact le_of_eq (Finset.sum_congr (by ext; simp) (by intros; rfl))
  exact lever.bill b m (ContinuousOn.integrableOn_Icc ((show ContinuousOn w (Icc 0 a) by
    unfold w; fun_prop).mul m.1)) (by simpa only [w,Finset.sum_mul] using h)

end
end CoulombR3.Section3.Coordinates
