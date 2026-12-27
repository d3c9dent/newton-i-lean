import CoulombR3.Section2.ReduceUnique
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

open Sync
namespace Blocks
variable {D M : SimpleGraph V}
local instance (priority := high) journalEq (D M : SimpleGraph V) : DecidableEq (Live D M) :=
  fun x y => Classical.propDecidable (x = y)

variable {K : Finset (Live D M)}

lemma prune_union {U F : Finset (Live D M)} {o : Option M.ConnectedComponent} {P}
    (p : Pruned left right o K U P)
    (sep : ∀ e ∈ K, ∀ v, touches left right e v → ∀ f ∈ F, ¬ touches left right f v) :
    Pruned left right o (F ∪ K) (F ∪ U) P := by
  induction p with
  | stop => exact .stop _
  | @step v e S J L h p ih =>
    have n := sep e h.2.1 v h.2.2.1
    have free : e ∉ F := fun m => n e m h.2.2.1
    apply Pruned.step
    · refine ⟨h.1,Finset.mem_union_right _ h.2.1,h.2.2.1,?_⟩
      rw [← h.2.2.2]
      symm
      exact same_degree ⟨Finset.subset_union_right,fun i m w a f b c =>
        (Finset.mem_union.mp b).elim (fun t => (sep i m w a f t c).elim) id⟩ h.2.1 h.2.2.1
    rw [show (F ∪ S).erase e = F ∪ S.erase e by ext i; simp; grind]
    exact ih (fun i m => sep i (Finset.mem_of_mem_erase m))

lemma prune_chain {U F : Finset (Live D M)} {o : Option M.ConnectedComponent} {P Q}
    (p : Pruned left right o K U P) (q : Pruned left right o U F Q) :
    Pruned left right o K F (P++Q) := by
  induction p with
  | stop => exact q
  | step h _ ih => exact .step h (ih q)

inductive Journal (D M : SimpleGraph V) (o : Option M.ConnectedComponent)
    (w : Sym2 V → ℝ) (a b : ℕ → ℝ) :
    ℕ → Finset (Live D M) → List (Sym2 V) → ℕ →
      List (M.ConnectedComponent × Live D M) → Finset (Live D M) → Prop
  | stop {i S C Q} : Run left right o (fun e : Live D M => w e.val) a b i S C Q ∅ →
      Journal D M o w a b i S (C.map Subtype.val) (i+C.length) Q ∅
  | batch {i S C Q K B T L j W H} :
      Run left right o (fun e : Live D M => w e.val) a b i S C Q K →
      ClosedPart left right K B → (∃ e ∈ B, ∀ f ∈ B, EdgeChain left right B e f) →
      Core left right o B →
      Ready left right o B (i+C.length) (fun e => w e.val) a b →
      T ⊆ B → (liftGraph T).IsAcyclic → Chords B T w →
      Journal D M o w a b (i+C.length+1) (K \ B) L j W H →
      Journal D M o w a b i S ((C ++ (B \ T).toList).map Subtype.val ++ L) j (Q++W) (T ∪ H)

lemma journal {o : Option M.ConnectedComponent} {w : Sym2 V → ℝ} {a b : ℕ → ℝ}
    {i j : ℕ} {S : Finset (Live D M)} {L : List (Sym2 V)}
    (s : Schedule D M o w a b i S L j) :
    ∃ R : List (Live D M), L = R.map Subtype.val ∧ R.toFinset ⊆ S ∧
      ∃ P H, Journal D M o w a b i S L j P H ∧ Pruned left right o (S \ R.toFinset) H P := by
  induction s with
  | @stop i S C Q run =>
    obtain ⟨_,_,nd,_,m,p⟩ := run_spec run
    exact ⟨C,rfl,fun e he => m e (List.mem_toFinset.mp he),Q,∅,.stop run,p⟩
  | @batch i S C Q K B T L j run cl link core ready t atree ch s ih =>
    obtain ⟨R,rfl,sub,W,H,log,pp⟩ := ih
    obtain ⟨_,_,nc,_,m,p⟩ := run_spec run
    have ks := (prune_order p).1
    let Z := (B \ T).toList ++ R
    have zs : Z.toFinset ⊆ K := by
      intro e he
      simp [Z] at he
      rcases he with h|h
      · exact cl.1 h.1
      exact (Finset.mem_sdiff.mp (sub (List.mem_toFinset.mpr h))).1
    have eq : K \ Z.toFinset = T ∪ ((K \ B) \ R.toFinset) := by
      ext e
      have h : e ∈ B → e ∈ K := fun m => cl.1 m
      have g : e ∈ T → e ∈ B := fun m => t m
      have d : e ∈ R → e ∈ K ∧ e ∉ B := fun m =>
        Finset.mem_sdiff.mp (sub (List.mem_toFinset.mpr m))
      simp [Z]
      tauto
    have p' : Pruned left right o (S \ (C ++ Z).toFinset) (K \ Z.toFinset) Q := by
      rw [show S \ (C ++ Z).toFinset = (S \ C.toFinset) \ Z.toFinset by ext; simp; tauto]
      simpa using prune_append p zs (.stop _)

    have rest : Pruned left right o (K \ Z.toFinset) (T ∪ H) W := by
      rw [eq]
      apply prune_union pp
      intro e m v a f b c
      obtain ⟨k,n⟩ := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp m).1
      exact n (cl.2 f (t b) v c e k a)
    refine ⟨C++Z,by simp [Z],?_,Q++W,T ∪ H,.batch run cl link core ready t atree ch log,
      prune_chain p' rest⟩
    intro e he
    rcases List.mem_append.mp (List.mem_toFinset.mp he) with h|h
    · exact m e h
    exact (Finset.mem_sdiff.mp (ks (zs (List.mem_toFinset.mpr h)))).1

theorem orient_schedule {w : Sym2 V → ℝ} {a b : ℕ → ℝ}
    {i j : ℕ} {S : Finset (Live D M)} {L : List (Sym2 V)} {P}
    (sub : M ≤ D) (o : Option V)
    (p : Pruned left right (o.map M.connectedComponentMk) Finset.univ S P)
    (s : Schedule D M (o.map M.connectedComponentMk) w a b i S L j) :
    ∃ Q H, Journal D M (o.map M.connectedComponentMk) w a b i S L j Q H ∧
      ∃ z : V → V, Assignment (D.deleteEdges {e | e ∈ L}) z ∧ (∀ x, o = some x → z x = x) ∧
        ∀ v e, (v,e) ∈ P++Q → e.val ∉ L ∧
          ∃ x y, s(x,y) = e.val ∧ M.connectedComponentMk y = v ∧
            ((D.deleteEdges {e | e ∈ L}).deleteEdges {e.val}).Reachable (z y) x := by
  obtain ⟨R,rfl,rs,Q,H,h,q⟩ := journal s
  have pr := prune_append p rs q
  obtain ⟨z,hz,fix,en⟩ := orient o pr
  have eq := lift_delete sub R
  refine ⟨Q,H,h,fun x => z (M.connectedComponentMk x),⟨fun x => (hz.1 x).mono eq.le,
    fun _ _ r => propagate hz (r.mono eq.ge)⟩,fix,?_⟩
  intro v e m
  obtain ⟨x,y,a,b,r⟩ := en v e m
  refine ⟨?_,x,y,a,b,?_⟩
  · rw [List.mem_map_of_injective Subtype.val_injective]
    exact fun n => (Finset.mem_sdiff.mp ((prune_order pr).2.2.2.2 v e m).1).2
      (List.mem_toFinset.mpr n)
  dsimp only
  rwa [b,← eq]
end Blocks
end
end CoulombR3.Section2.Reduction


