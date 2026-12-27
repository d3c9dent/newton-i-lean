import CoulombR3.Section3.SeedApprove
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


open SimpleGraph Reduction.Blocks Layout
namespace Replay
variable {V : Set (Fin n)} {M : SimpleGraph V} {L : Layout V}
  {W : Type} [Fintype W] {D R : SimpleGraph W} {f : W → V} {d : V → ℕ}
  {o : Option R.ConnectedComponent} {S J B : Finset (Live D R)} {e g : Live D R}
  {v w : R.ConnectedComponent} {x y : W}
attribute [local instance high] liveEq

variable {q : Rates V} {Z : Finset (Sym2 V)} {i j k : ℕ} {l m : List (Move V)}
    {μ : Sym2 W → ℝ} {P : Record D R}

variable {r : R.ConnectedComponent → W} {C : List (Live D R)} {K T : Finset (Live D R)}
    {A : List (Sym2 W)} {pay : ℕ → Finset (Live D R) → Finset (Live D R) → Prop}

theorem run_internal (c : Chart M f R o) (h : L.Rooted M d)
    (w : ∀ e : Live D R, μ e.val = q.mass (across f e))
    (run : RootRun D R o μ q.lo q.hi r i S C P K)
    (a : Flow L f o S) (z : ReadLog L f P) (g : Skipped L f (C.map Subtype.val))
    (nd : (C.map Subtype.val).Nodup) (dis : Disjoint (lift f (C.map Subtype.val)) Z)
    (sup : Supported f o K Z) :
    ∃ l, Manual L M q Z i l (i+C.length) ∧ covered l = lift f (C.map Subtype.val) ∧
      Internal D f l ∧ Supported f o S (covered l ∪ Z) := by
  induction run with
  | done => exact ⟨[],.nil _,rfl,by simp [Internal],by simpa using sup⟩
  | @next S i e J K P C Q core rule p _ run ih =>
    have go := g.gone (e:=e) (List.mem_cons_self ..)
    have y := (a.skip go).prune p (z.split.1.log h.ord)
    rw [List.map_cons,List.nodup_cons] at nd
    rw [List.map_cons,lift_cons,Finset.disjoint_insert_left] at dis
    obtain ⟨b,bk,eq,int,zone⟩ := ih y z.split.2
      (g.sub fun _ m => List.mem_cons_of_mem _ m) nd.2 dis.2 sup
    obtain ⟨m,t,im,u⟩ := approved_internal c h a (w e) z.split.1 go rule p zone
    have l : Disjoint m.edges (covered b ∪ Z) := by
      rw [t,eq,Finset.disjoint_singleton_left]
      intro j
      rcases Finset.mem_union.mp j with j|j
      · apply nd.1
        exact (List.mem_map_of_injective (Sym2.map.injective c.inj)).mp (List.mem_toFinset.mp j)
      exact dis.1 j
    have mS : e ∈ S := rule.elim And.left (fun q => q.2.1.1)
    refine ⟨m::b,?_,?_,?_,?_⟩
    · rw [List.length_cons,show i + (C.length+1) = i+1+C.length by omega]
      exact .cons u l bk
    · rw [covered_cons,t,eq,List.map_cons,lift_cons,Finset.singleton_union]
      rfl
    · intro e b mem
      rcases List.mem_cons.mp mem with hp|hp
      · exact im _ _ hp.symm
      exact int _ _ hp
    rw [covered_cons,t,Finset.union_assoc]
    exact (Supported.one o mS).union (zone.mono ((prune_order p).1.trans (Finset.erase_subset ..)))

theorem trace_internal (c : Chart M f R o) (h : L.Rooted M d)
    (w : ∀ e : Live D R, μ e.val = q.mass (across f e))
    (tr : BoundTrace D R o μ q.lo q.hi r pay i S A j P K)
    (payable : Pays o f q μ pay j)
    (a : Flow L f o S) (z : ReadLog L f P) (g : Skipped L f A)
    (nd : A.Nodup) (dis : Disjoint (lift f A) Z)
    (sup : Supported f o (∅ : Finset (Live D R)) Z) :
    ∃ l, Manual L M q Z i l j ∧ covered l = lift f A ∧ Internal D f l ∧ Supported f o S (covered l ∪ Z) := by
  induction tr with
  | stop run => exact run_internal c h w run a z g nd dis sup
  | @batch i S C Q K B T A j Y H run cl li core ready sub ac ch py tr ih =>
    rw [List.map_append,List.append_assoc] at g nd dis ⊢
    have gg : Skipped L f (C.map Subtype.val) := g.sub (fun _ t => List.mem_append_left _ t)
    have flow := advance_run h.ord run a z.split.1 gg
    have flow' := flow.cut cl
    obtain ⟨dc,ds⟩ := split_lift c.inj nd dis
    obtain ⟨dx,dy⟩ := split_lift c.inj (List.nodup_append.mp nd).2.1 ds
    obtain ⟨m,bk,mm,int,st⟩ := ih payable flow' z.split.2
      (g.sub (fun _ t => List.mem_append_right _ (List.mem_append_right _ t)))
      (List.nodup_append.mp (List.nodup_append.mp nd).2.1).2.1 dy
    have ok := payable (i+C.length) (trace_le tr) B T li core ready sub ac ch py
    let b := (B \ T).image (across f)
    let l := Move.group b :: m
    have eq : covered l = lift f ((B \ T).toList.map Subtype.val ++ A) := by
      rw [lift_append,lift_list,← mm]
      rfl
    have mb : Manual L M q Z (i+C.length) l j := by
      refine .cons ⟨fun _ _ _ => group_check ok,by simp⟩ ?_ bk
      rw [mm]
      rw [lift_list] at dx
      exact dx
    have reach : Supported f o K (covered l ∪ Z) := by
      rw [eq,lift_append,lift_list,← mm,Finset.union_assoc]
      exact (group_support (Finset.sdiff_subset.trans cl.1) f).union
        (st.mono Finset.sdiff_subset)
    rw [← eq] at dc
    obtain ⟨a',b',u,ia,s⟩ := run_internal c h w run a z.split.1 gg (List.nodup_append.mp nd).1 dc reach
    refine ⟨a'++l,b'.append mb,by rw [covered_append,u,eq,← lift_append],
      ?_,by rw [covered_append,Finset.union_assoc]; exact s⟩
    intro e b h
    rcases List.mem_append.mp h with h|h
    · exact ia _ _ h
    exact int _ _ (by simpa [l] using h)

end Replay

end
end CoulombR3.Section3.Coordinates
