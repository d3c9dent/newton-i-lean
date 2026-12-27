import CoulombR3.Section3.SeedSchedule
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Specification
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}


open Reduction Reduction.Blocks
attribute [local instance high] Coordinates.Replay.liveEq
variable {F : SimpleGraph V} {a b : ℕ → ℝ} {o : Option V} {i j : ℕ}
  {L : List (Sym2 V)} {S : Finset (Live G F)} {P : List (F.ConnectedComponent × Live G F)}

lemma inner_length (c : G.Connected) (sub : F ≤ G) (mt : Matching F)
    {p : Option (Sym2 V)} (s : ScheduledInternal G F w a b i p L)
    (ask : ∀ e, p = some e → e ∈ cyclic G ∧ e ∉ F.edgeSet)
    (k : graphNullity G ≤ 1) : L.length ≤ graphNullity G := by
  cases p with
  | none =>
    simp only [ScheduledInternal] at s
    split at s
    · obtain ⟨x,_,rfl,_⟩ := s; simp_all
    have t := scheduled_bound c sub (matching_acyclic mt) s
    omega
  | some e =>
    obtain ⟨M,rfl,u,_⟩ := s
    obtain ⟨z,f⟩ := ask e rfl
    obtain ⟨hc,hg,_⟩ := prescribed c z M
    have d : F ≤ G.deleteEdges {e} := by
      intro x y h
      refine deleteEdges_adj.mpr ⟨sub h,fun m => f ?_⟩
      rw [← (show s(x,y) = e from m)]
      exact h
    have t := scheduled_bound hc d (matching_acyclic mt) u
    rw [List.length_cons]; omega

lemma outer_length {J : G.Subgraph} (c : G.Connected) (ca : J.Connected)
    (x : J.verts) (sub : F ≤ G) (mt : Matching F)
    (sep : ∀ u v, F.Adj u v → u ∉ J.verts)
    (Y : List (Sym2 V)) (ac : (J.spanningCoe.deleteEdges {e | e ∈ Y}).IsAcyclic)
    (h : let D := trim G J.spanningCoe Y
         let R := restoreBridges J.spanningCoe Y ⊔ F
         ∃ S Q, firstPrune D R x.val S Q ∧
           Schedule D R (some (R.connectedComponentMk x.val)) (priority R w) a b 0 S L j) :
    L.length + 2*graphNullity J.coe ≤ 2*graphNullity G := by
  obtain ⟨dc,_,_,ranks⟩ := remove_internal c J.spanningCoe_le Y ac
  have k := restored_exterior ca x sub mt sep Y ac
  have u := disjoint_forest (restoreBridges_isAcyclic_and_reachable _ _ ac).1 mt
    (fun u v z m t => sep u v m (J.edge_vert (restoreBridges_le _ _ t)))
  obtain ⟨S,Q,p,s⟩ := h
  have v := schedule_bound (o:=some x.val) dc k.2.1 u p s
  have a := embed_rank ca
  omega

end
end CoulombR3.Section3.Specification
