import CoulombR3.Section2.ReduceCharge
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

namespace Blocks
variable {D M : SimpleGraph V}
local instance (priority := high) chargeEq (D M : SimpleGraph V) : DecidableEq (Live D M) :=
  fun x y => Classical.propDecidable (x = y)
lemma live_count {U : Finset (Live D M)} (h : (liftGraph U).IsAcyclic) :
    U.card + Nat.card (liftGraph U).ConnectedComponent = Nat.card M.ConnectedComponent := by
  let f := fun e : Live D M => e.val
  have eq : (liftGraph U).edgeSet = M.edgeSet ∪ f '' (↑U : Set (Live D M)) := by
    apply Set.Subset.antisymm
    · rw [liftGraph,edgeSet_sup,edgeSet_fromEdgeSet]
      exact Set.union_subset_union_right _ Set.diff_subset
    rintro x (a|⟨e,he,rfl⟩)
    · rw [liftGraph,edgeSet_sup]; exact Or.inl a
    exact (lift_mem U e).mpr he
  have dis : Disjoint M.edgeSet (f '' (↑U : Set (Live D M))) := by
    rw [Set.disjoint_left]
    rintro _ a ⟨e,_,rfl⟩
    exact e.property.2 a
  have n := h.ncard_edgeSet_add_card_connectedComponent
  have m := (h.anti (show M ≤ liftGraph U from le_sup_left)).ncard_edgeSet_add_card_connectedComponent
  rw [eq,Set.ncard_union_eq dis,Set.ncard_image_of_injective _ (show Function.Injective f from
    Subtype.val_injective),Set.ncard_coe_finset] at n
  omega

def color (U : Finset (Live D M)) : M.ConnectedComponent → (liftGraph U).ConnectedComponent :=
  ConnectedComponent.map (.ofLE (show M ≤ liftGraph U from le_sup_left))

lemma onto_color (U : Finset (Live D M)) : Function.Surjective (color U) := by
  intro c
  obtain ⟨x,h⟩ := c.nonempty_supp
  exact ⟨M.connectedComponentMk x,h⟩

lemma sparse_of_forest {U : Finset (Live D M)} (h : (liftGraph U).IsAcyclic) :
    Sparse left right U := by
  intro X Y sub ne endsIn
  obtain ⟨y,hy⟩ := ne
  let Z := insert y Yᶜ
  have inj : Set.InjOn (color X) (↑Z : Set _) := by
    intro a ha b hb eq
    by_contra bad
    have occurs (z : M.ConnectedComponent) (nz : z ∉ Y) {q}
        (same : color X z = color X q) : z = q := by
      obtain ⟨u,hu⟩ := z.nonempty_supp
      obtain ⟨v,hv⟩ := q.nonempty_supp
      change M.connectedComponentMk u = z at hu
      change M.connectedComponentMk v = q at hv
      rw [← hu,← hv] at same
      have step {i j} (a : (liftGraph X).Adj i j) :
          M.connectedComponentMk i = z → M.connectedComponentMk j = z := by
        rw [liftGraph,sup_adj,fromEdgeSet_adj] at a
        intro t
        rcases a with m|⟨⟨e,he,r⟩,_⟩
        · rw [← ConnectedComponent.sound m.reachable]; exact t
        have both := endsIn e he
        unfold left right at both
        rcases Sym2.eq_iff.mp ((ends_eq e.val).trans r) with ⟨x,_⟩|⟨_,x⟩
        · rw [x,t] at both; exact False.elim (nz both.1)
        · rw [x,t] at both; exact False.elim (nz both.2)
      have go {i j} (p : (liftGraph X).Walk i j) :
          M.connectedComponentMk i = z → M.connectedComponentMk j = z := by
        induction p with
        | nil => exact id
        | cons a _ ih => exact fun t => ih (step a t)
      have reach : (liftGraph X).Reachable u v := ConnectedComponent.exact same
      exact (go reach.some hu).symm.trans hv
    simp [Z] at ha hb
    rcases ha with a'|a'
    · rcases hb with b'|b'
      · exact bad (a'.trans b'.symm)
      exact bad (occurs b b' eq.symm).symm
    exact bad (occurs a a' eq)
  have n := Finset.card_image_of_injOn inj
  have b := Finset.card_le_univ (Z.image (color X))
  rw [n,show Z = insert y Yᶜ from rfl,Finset.card_insert_of_notMem (by simpa using hy),
    Fintype.card_eq_nat_card] at b
  have d := Finset.card_compl_add_card Y
  rw [Fintype.card_eq_nat_card] at d
  have := live_count (h.anti (lift_mono sub))
  omega

lemma mono_color {U : Finset (Live D M)} (e : Live D M) (he : e ∈ U) :
    color U (left e) = color U (right e) :=
  ConnectedComponent.sound (lift_adj he (ends_eq e.val)).reachable

lemma terminal_color {U K T : Finset (Live D M)} (sub : T ⊆ U)
    {w : Sym2 V → ℝ} (ch : Chords K T w) (e : Live D M) (he : e ∈ K) :
    color U (left e) = color U (right e) := by
  by_cases t : e ∈ T
  · exact mono_color _ (sub t)
  obtain ⟨_,p,_,path⟩ := ch e (Finset.mem_sdiff.mpr ⟨he,t⟩)
  have go {x y} (q : (liftGraph K).Walk x y)
      (h : ∀ f ∈ q.edges, f ∈ (liftGraph T).edgeSet) : (liftGraph T).Reachable x y := by
    induction q with
    | nil => exact .rfl
    | @cons i j k a p ih =>
      rw [Walk.edges_cons] at h
      have m : (liftGraph T).Adj i j := h _ List.mem_cons_self
      exact m.reachable.trans (ih (fun f hf => h f (List.mem_cons_of_mem _ hf)))
  exact ConnectedComponent.sound ((go p (fun f hf => (path f hf).1)).symm.mono (lift_mono sub))

theorem total_bound (c : D.Connected) (sub : M ≤ D)
    {o : Option V} {S K T : Finset (Live D M)} {w : Sym2 V → ℝ} {a b : ℕ → ℝ} {i : ℕ}
    {L R} (run : Run left right (o.map M.connectedComponentMk)
      (fun e : Live D M => w e.val) a b i S L R K)
    (ts : T ⊆ K) (ch : Chords K T w)
    (nd : (L ++ (K \ T).toList).Nodup)
    (ac : (liftGraph (Finset.univ \ (L ++ (K \ T).toList).toFinset)).IsAcyclic) :
    (L ++ (K \ T).toList).length ≤ 2*graphNullity D := by
  let removed := L ++ (K \ T).toList
  let U := Finset.univ \ removed.toFinset
  have tk : T ∩ K ⊆ U := by
    intro e he
    obtain ⟨t,k⟩ := Finset.mem_inter.mp he
    have nl := (Finset.mem_sdiff.mp ((prune_order (run_spec run).2.2.2.2.2).1 k)).2
    simp [U,removed,t,nl]
  obtain ⟨x⟩ := c.nonempty
  let z := M.connectedComponentMk (o.getD x)
  have base (y) (h : o.map M.connectedComponentMk = some y) : y = z := by
    unfold z
    cases o <;> simp at h ⊢; exact h.symm
  have count : U.card + Fintype.card (liftGraph U).ConnectedComponent = Fintype.card M.ConnectedComponent := by
    simp only [Fintype.card_eq_nat_card]; exact live_count ac
  have bound := charged_bound left right (quotient_link c) _ U (sparse_of_forest ac)
    (color U) (onto_color U) (fun e => mono_color e) run (terminal_color
      (show T ⊆ U from fun e he => tk (Finset.mem_inter.mpr ⟨he,ts he⟩)) ch)
    (fun e h n => by simp [U,removed,h,n]) z base count
  have sz : U.card = Fintype.card (Live D M) - removed.length := by
    unfold U
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,List.toFinset_card_of_nodup nd]
  have le : removed.length ≤ Fintype.card (Live D M) := by
    rw [← List.toFinset_card_of_nodup nd]; exact Finset.card_le_univ _
  have qr := quotient_rank c sub
  rw [← Fintype.card_eq_nat_card,← Fintype.card_eq_nat_card] at qr
  change removed.length ≤ _
  omega
end Blocks

end
end CoulombR3.Section2.Reduction


