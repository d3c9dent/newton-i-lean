import CoulombR3.Section2.ReduceBind
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

open Sync
namespace Blocks
variable {D M : SimpleGraph V}
local instance (priority := high) fixedEq (D M : SimpleGraph V) : DecidableEq (Live D M) :=
  fun x y => Classical.propDecidable (x = y)

variable {K : Finset (Live D M)}

variable {U F T : SimpleGraph V} {S : Set V}
theorem expand_fixed (incl : U ≤ F) (acy : F.IsAcyclic)
    (diff : ∀ x y, F.Adj x y → ¬ U.Adj x y → x ∈ S)
    (tree : T ≤ F) (conn : ∀ x ∈ S, ∀ y ∈ S, T.Reachable x y)
    (outer inner : V → V) (ho : Assignment F outer) (fixed : ∀ x ∈ S, outer x ∈ S)
    (hi : ∀ x ∈ S, inner x ∈ S ∧ U.Reachable x (inner x))
    (eq : ∀ x ∈ S, ∀ y ∈ S, U.Reachable x y → inner x = inner y) :
    ∃ z, Assignment U z ∧ (∀ x, z x = outer x ∨ (outer x ∈ S ∧ z x ∈ S)) ∧ (∀ x ∈ S, z x = inner x) ∧
      (∀ x y, U.Reachable x y → y ∈ S → z x ∈ S) ∧
      ∀ e ∉ T.edgeSet, ∀ x, (F.deleteEdges {e}).Reachable (outer x) x →
        (U.deleteEdges {e}).Reachable (z x) x := by
  obtain ⟨r,hr,rc,rs⟩ := root_choice U S
  let z := fun x => if r x ∈ S then inner (r x) else outer x
  have reach (x) : U.Reachable x (z x) := by
    unfold z
    split
    next m => exact (hr x).trans (hi _ m).2
    next n =>
      suffices ∀ {y}, F.Reachable x y → U.Reachable x y from this (ho.1 x)
      intro y h
      obtain ⟨p⟩ := h
      suffices ∀ {u v}, ∀ t : F.Walk u v, U.Reachable x u → U.Reachable x v from
        this p .rfl
      intro u v t
      induction t with
      | nil => exact id
      | @cons i j k a t ih =>
        intro b
        have m : U.Adj i j := Classical.byContradiction fun h => n (rs x i b (diff i j a h))
        exact ih (b.trans m.reachable)
  have seed (x) (m : x ∈ S) : z x = inner x := by
    have a := rs x x .rfl m
    simpa only [z,if_pos a] using eq _ a x m (hr x).symm
  refine ⟨z,⟨reach,?_⟩,?_,seed,?_,?_⟩
  · intro x y h
    simp only [z,rc x y h,ho.2 x y (h.mono incl)]
  · intro x
    unfold z
    split
    next m => exact .inr ⟨(ho.2 x (r x) ((hr x).mono incl)).symm ▸ fixed _ m,(hi _ m).1⟩
    exact .inl rfl
  · intro x y h m
    have a := rs x y h m
    simpa only [z,if_pos a] using (hi _ a).1
  intro e ne x h
  apply retract_path incl acy (reach x).symm
  by_cases m : r x ∈ S
  · have sub : T ≤ F.deleteEdges {e} := by
      intro i j a
      rw [deleteEdges_adj]
      exact ⟨tree a,fun b => ne ((show s(i,j) = e from b) ▸
        (show s(i,j) ∈ T.edgeSet from a))⟩
    have hx : outer x ∈ S := (ho.2 x (r x) ((hr x).mono incl)).symm ▸ fixed _ m
    have path := (conn (inner (r x)) (hi _ m).1 (outer x) hx).mono sub
    simpa only [z,if_pos m] using path.trans h
  simpa only [z,if_neg m] using h
theorem seed_fixed (ca : A.Connected) (X Y : List (Sym2 V))
    (outside : ∀ e ∈ X, e ∉ A.edgeSet) (inside : ∀ e ∈ Y, e ∈ A.edgeSet)
    (internal : (A.spanningCoe.deleteEdges {e | e ∈ Y}).IsAcyclic)
    (ac : (G.deleteEdges {e | e ∈ X++Y}).IsAcyclic)
    (keep : restoreBridges A.spanningCoe Y ≤ restoreBridges G (X++Y)) :
    let R := restoreBridges A.spanningCoe Y
    let D := G.deleteEdges (A.spanningCoe.edgeSet \ R.edgeSet)
    let F := D.deleteEdges {e | e ∈ X}
    let U := G.deleteEdges {e | e ∈ X++Y}
    let I := A.spanningCoe.deleteEdges {e | e ∈ Y}
    ∀ outer inner, Assignment F outer → (∀ x ∈ A.verts, outer x ∈ A.verts) →
      Assignment I inner →
      ∃ z, Assignment U z ∧ (∀ x, z x = outer x ∨ (outer x ∈ A.verts ∧ z x ∈ A.verts)) ∧ (∀ x ∈ A.verts, z x = inner x) ∧
        (∀ x y, U.Reachable x y → y ∈ A.verts → z x ∈ A.verts) ∧
        (∀ e ∉ A.edgeSet, ∀ x, (F.deleteEdges {e}).Reachable (outer x) x →
          (U.deleteEdges {e}).Reachable (z x) x) ∧
        ∀ e, ∀ x ∈ A.verts, (I.deleteEdges {e}).Reachable (inner x) x →
          (U.deleteEdges {e}).Reachable (z x) x := by
  intro R D F U I outer inner ho fixed hi
  have rt : R ≤ A.spanningCoe := restoreBridges_le ..
  have ii : I ≤ U := by
    intro x y h
    rw [deleteEdges_adj] at h ⊢
    exact ⟨A.adj_sub h.1,fun m => (List.mem_append.mp m).elim
      (fun n => outside _ n h.1) h.2⟩
  have uf : U ≤ F := by
    intro x y h
    rw [deleteEdges_adj] at h ⊢
    rw [deleteEdges_adj]
    exact ⟨⟨h.1,fun m => m.2 (survive A.spanningCoe Y
      ((deleteEdges_adj ..).mpr ⟨m.1,fun n => h.2 (List.mem_append.mpr (.inr n))⟩))⟩,
      fun n => h.2 (List.mem_append.mpr (.inl n))⟩
  have rf : R ≤ F := by
    intro x y h
    rw [deleteEdges_adj,deleteEdges_adj]
    exact ⟨⟨A.adj_sub (rt h),fun m => m.2 h⟩,fun n => outside _ n (rt h)⟩
  have fr : F ≤ restoreBridges G (X++Y) := by
    intro x y h
    rw [deleteEdges_adj,deleteEdges_adj] at h
    by_cases m : s(x,y) ∈ Y
    · exact keep (show R.Adj x y from Classical.byContradiction fun n =>
        h.1.2 ⟨inside _ m,n⟩)
    exact survive G (X++Y) ((deleteEdges_adj ..).mpr
      ⟨h.1.1,fun n => (List.mem_append.mp n).elim h.2 m⟩)
  have af : F.IsAcyclic := by
    intro v p h
    exact (restoreBridges_isAcyclic_and_reachable G (X++Y) ac).1 (p.mapLe fr) (h.mapLe fr)
  have conn (x) (hx : x ∈ A.verts) (y) (hy : y ∈ A.verts) : R.Reachable x y := by
    let f : A.coe →g A.spanningCoe := ⟨Subtype.val,fun h => h⟩
    exact ((restoreBridges_isAcyclic_and_reachable A.spanningCoe Y internal).2 x y).mpr
      ((ca.coe.preconnected ⟨x,hx⟩ ⟨y,hy⟩).map f)
  have diff (x y) (h : F.Adj x y) (n : ¬ U.Adj x y) : x ∈ A.verts := by
    rw [deleteEdges_adj,deleteEdges_adj] at h
    have m : s(x,y) ∈ Y := Classical.byContradiction fun b =>
      n ((deleteEdges_adj ..).mpr ⟨h.1.1,fun t => (List.mem_append.mp t).elim h.2 b⟩)
    exact A.edge_vert (inside _ m)
  have ir (x) (hx : x ∈ A.verts) : inner x ∈ A.verts ∧ U.Reachable x (inner x) := by
    refine ⟨?_,(hi.1 x).mono ii⟩
    obtain ⟨p⟩ := (hi.1 x).symm
    generalize inner x = y at p ⊢
    cases p with
    | nil => exact hx
    | cons a _ => exact A.edge_vert ((deleteEdges_adj ..).mp a).1
  have eq (x) (hx : x ∈ A.verts) (y) (hy : y ∈ A.verts) (h : U.Reachable x y) :
      inner x = inner y := by
    apply hi.2
    let p := h.some.toPath
    have mem := inside_path ca (X++Y) Y ac internal keep hx hy p.val p.property
    suffices ∀ {i j}, ∀ t : U.Walk i j, (∀ e ∈ t.edges, e ∈ A.edgeSet) →
        I.Reachable i j from this p.val mem
    intro i j t
    induction t with
    | nil => exact fun _ => .rfl
    | @cons u v k a t ih =>
      intro m
      have b : I.Adj u v := (deleteEdges_adj ..).mpr
        ⟨m s(u,v) (by simp),fun n => ((deleteEdges_adj ..).mp a).2 (List.mem_append.mpr (.inr n))⟩
      exact b.reachable.trans (ih fun e he => m e (by simp [he]))
  obtain ⟨z,hz,changeRoot,h0,h1,h2⟩ := expand_fixed uf af diff rf conn outer inner ho fixed ir eq
  refine ⟨z,hz,changeRoot,h0,h1,fun e n => h2 e (fun m => n (edgeSet_mono rt m)),?_⟩
  intro e x hx h
  rw [h0 x hx]
  exact h.mono (by intro u v a; rw [deleteEdges_adj] at a ⊢; exact ⟨ii a.1,a.2⟩)


theorem reorient_fixed (ca : A.Connected) (o : A.verts) (X Y P : List (Sym2 V))
    (outside : ∀ e ∈ X, e ∉ A.edgeSet) (inside : ∀ e ∈ Y, e ∈ A.edgeSet)
    (refac : (A.spanningCoe.deleteEdges {e | e ∈ P}).IsAcyclic)
    (internal : (A.spanningCoe.deleteEdges {e | e ∈ Y}).IsAcyclic)
    (ac : (G.deleteEdges {e | e ∈ X++Y}).IsAcyclic)
    (keep : restoreBridges A.spanningCoe Y ≤ restoreBridges G (X++Y)) :
    let F := (trim G A.spanningCoe P).deleteEdges {e | e ∈ X}
    let U := G.deleteEdges {e | e ∈ X++Y}
    let I := A.spanningCoe.deleteEdges {e | e ∈ Y}
    ∀ outer inner, Assignment F outer → outer o.val = o.val → Assignment I inner →
      ∃ z, Assignment U z ∧ (∀ x, z x = outer x ∨ (outer x ∈ A.verts ∧ z x ∈ A.verts)) ∧ (∀ x ∈ A.verts, z x = inner x) ∧
        (∀ x y, U.Reachable x y → y ∈ A.verts → z x ∈ A.verts) ∧
        (∀ e ∉ A.edgeSet, ∀ x, (F.deleteEdges {e}).Reachable (outer x) x →
          (U.deleteEdges {e}).Reachable (z x) x) ∧
        ∀ e, ∀ x ∈ A.verts, (I.deleteEdges {e}).Reachable (inner x) x →
          (U.deleteEdges {e}).Reachable (z x) x := by
  intro F U I outer inner ho fix hi
  let B := (trim G A.spanningCoe Y).deleteEdges {e | e ∈ X}
  have hb : Assignment B outer :=
    ⟨fun x => trim_path A Y internal _ outside _ (deleteEdges_le _) (ho.1 x),
      fun x y h => ho.2 x y (trim_path A P refac _ outside _ (deleteEdges_le _) h)⟩
  have seed (x) (hx : x ∈ A.verts) : outer x ∈ A.verts := by
    have le : A.spanningCoe ≤ G.deleteEdges {e | e ∈ X} := by
      intro i j a
      exact (deleteEdges_adj ..).mpr ⟨A.adj_sub a,fun n => outside _ n a⟩
    have r : A.spanningCoe.Reachable x o.val :=
      (ca.coe.preconnected ⟨x,hx⟩ o).map (⟨Subtype.val,fun h => h⟩ : A.coe →g A.spanningCoe)
    rw [ho.2 x o.val (trim_path A P refac _ outside G le_rfl (r.mono le)),fix]
    exact o.property
  obtain ⟨z,u,eqr,v,r,t,y⟩ := seed_fixed ca X Y outside inside internal ac keep outer inner hb seed hi
  refine ⟨z,u,eqr,v,r,?_,y⟩
  intro e n x h
  apply t e n x
  have join (H : SimpleGraph V) : (H.deleteEdges {e | e ∈ X}).deleteEdges {e} =
      H.deleteEdges (insert e {e | e ∈ X}) := by ext; simp
  unfold F at h
  rw [join] at h ⊢
  exact trim_path A Y internal _ (by
    intro f m
    rcases m with rfl|m
    · exact n
    exact outside _ m) _ (deleteEdges_le _) h

def InsideTrace (D M : SimpleGraph V) (w : Sym2 V → ℝ) (q : Sym2 V → ℝ → ℝ)
    (N : ℝ) (a b γ : ℕ → ℝ) (i : ℕ) (p : Option (Sym2 V)) (Y : List (Sym2 V)) (z : V → V) :=
  match p with
  | some e => ∃ L, Y = e::L ∧ Sealed (D.deleteEdges {e}) M w q N a b γ i L z
  | none => Sealed D M w q N a b γ i Y z ∨
      (graphNullity D = 1 ∧ ∃ e, Y = [e] ∧ b i < w e ∧
        ∃ C : Finset (Sym2 V), ∃ he : e ∈ C, loopSet D C ∧
          (∀ f ∈ C, f ≠ e → f ∈ (D.deleteEdges {e}).edgeSet ∧ w e ≤ w f) ∧
          cycleSpan q C ⟨e,he⟩ * w e ≤ N^(-(2*γ i)))

theorem seal_inside (c : D.Connected) (sub : M ≤ D) {w : Sym2 V → ℝ}
    (peak : Peak D M w) {a b : ℕ → ℝ} {i Y p}
    {N δ : ℝ} {g : ℕ} {γ β : ℕ → ℝ} {q : Sym2 V → ℝ → ℝ}
    (hn : 1 < N) (hd : 0 < δ) (hs : δ < 1/10) (rank : graphNullity D < g)
    (data : Profile D M w q g N δ a b γ β)
    (limit : i+Y.length ≤ 2*g)
    (free : ∀ e, p = some e → e ∉ M.edgeSet)
    (keep : ∀ e ∈ M.edgeSet, e ∉ Y)
    (h : ScheduledInternal D M w a b i p Y) :
    ∃ z, Assignment (D.deleteEdges {e | e ∈ Y}) z ∧ InsideTrace D M w q N a b γ i p Y z := by
  cases p with
  | some e =>
    obtain ⟨L,rfl,r,_⟩ := h
    have le : M ≤ D.deleteEdges {e} := by
      intro u v m
      rw [deleteEdges_adj]
      exact ⟨sub m,fun eq => free _ rfl ((show s(u,v) = e from eq) ▸
        (show s(u,v) ∈ M.edgeSet from m))⟩
    obtain ⟨z,ass,t⟩ := seal_plain le (peak_matching sub peak) hn hd hs
      ((rank_mono (deleteEdges_le _)).trans_lt rank) (γ:=γ) (β:=β) (q:=q)
      (fun n m => by
        obtain ⟨u,v,b,t,f,d⟩ := data n m
        exact ⟨u,v,b,t,f,scale_sub d (deleteEdges_le _)⟩) (by simp at limit; omega) r
    refine ⟨z,?_,L,rfl,t⟩
    rwa [show D.deleteEdges {f | f ∈ e::L} = (D.deleteEdges {e}).deleteEdges {f | f ∈ L}
      by ext; simp]
  | none =>
    by_cases r : graphNullity D = 1
    · simp only [ScheduledInternal,r,ite_true] at h
      obtain ⟨e,m,rfl,least⟩ := h
      let x : Live D M := ⟨e,(Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp m).1,
        fun t => keep e t List.mem_cons_self⟩
      have tree : (D.deleteEdges {e}).IsTree := by
        obtain ⟨cc,d,_⟩ := prescribed c m []
        apply isTree_iff_connected_and_card.mpr
        refine ⟨cc,?_⟩
        have l := cc.card_vert_le_card_edgeSet_add_one
        rw [r] at d
        unfold graphNullity at d
        rw [card_connectedComponent_eq_one_iff.mpr cc] at d
        simp only [Nat.card_coe_set_eq] at d l ⊢
        omega
      have mt := peak_matching sub peak
      obtain ⟨P,K,p,c',hx,g⟩ := rank_one_rule sub mt r (x:=x) m tree least a b i
      rcases g with ⟨Q,run⟩|⟨ready,_⟩
      · have s : Schedule D M none w a b i K [e] (i+[x].length) := .stop run
        obtain ⟨z,u,v,_⟩ := root_choice (D.deleteEdges {f | f ∈ [e]}) ∅
        obtain ⟨t,ass,bound⟩ := seal_plain sub mt hn hd hs rank data limit
          (show Scheduled D M w none a b i [e] from ⟨K,P,_,p,s,z,⟨u,v⟩,by simp⟩)
        exact ⟨t,ass,.inl bound⟩
      have ord := (rank_one_core sub mt r (x:=x) m tree p c').2.2 x hx
      obtain ⟨z,u,v,_⟩ := root_choice (D.deleteEdges {f | f ∈ [e]}) ∅
      have high := ready.2 x ord
      obtain ⟨bp,bu,sc,ab,_,d⟩ := data i (by simp at limit; omega)
      have synced := minimum_indexed (a:=a) (ε:=fun n => N^(-(2*γ n))) hn hd hs bp bu sc d r rank m least
      obtain ⟨n,l,k,F,f,walk,path,span⟩ := heavy_outside synced (by
        intro n l u
        have : n = i := by omega
        subst n
        exact ⟨ab,high⟩)
      have eq : n = i := by omega
      subst n
      exact ⟨z,⟨u,v⟩,.inr ⟨r,e,rfl,high,F,f,walk,path,span⟩⟩
    simp only [ScheduledInternal,r,ite_false] at h
    obtain ⟨z,u,v⟩ := seal_plain sub (peak_matching sub peak) hn hd hs rank data limit h
    exact ⟨z,u,.inl v⟩


end Blocks
end
end CoulombR3.Section2.Reduction


