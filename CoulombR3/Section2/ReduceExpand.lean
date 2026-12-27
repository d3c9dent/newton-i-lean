import CoulombR3.Section2.ReducePaths
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

namespace Blocks
variable {U F T : SimpleGraph V} {S : Set V}

lemma retract_path (incl : U ≤ F) (acy : F.IsAcyclic) {x y : V}
    (r : U.Reachable x y) {e : Sym2 V} (h : (F.deleteEdges {e}).Reachable x y) :
    (U.deleteEdges {e}).Reachable x y := by
  let p := r.some.toPath
  let q := h.some.toPath
  have eq : p.val.mapLe incl = q.val.mapLe (deleteEdges_le _) :=
    congrArg Subtype.val (acy.path_unique ⟨_,p.property.mapLe incl⟩
      ⟨_,q.property.mapLe (deleteEdges_le _)⟩)
  have ee := congrArg Walk.edges eq
  rw [Walk.edges_mapLe_eq_edges,Walk.edges_mapLe_eq_edges] at ee
  have miss : e ∉ p.val.edges := by
    rw [ee]
    intro m
    have a := q.val.edges_subset_edgeSet m
    rw [edgeSet_deleteEdges] at a
    exact a.2 rfl
  suffices ∀ {u v}, ∀ t : U.Walk u v, e ∉ t.edges → (U.deleteEdges {e}).Reachable u v from
    this p.val miss
  intro u v t
  induction t with
  | nil => exact fun _ => .rfl
  | @cons i j k a t ih =>
    intro n
    rw [Walk.edges_cons,List.mem_cons,not_or] at n
    have b : (U.deleteEdges {e}).Adj i j := (deleteEdges_adj ..).mpr
      ⟨a,fun m => n.1 (Eq.symm m)⟩
    exact b.reachable.trans (ih n.2)

def Assignment (U : SimpleGraph V) (z : V → V) :=
  (∀ x, U.Reachable x (z x)) ∧ ∀ x y, U.Reachable x y → z x = z y

theorem expand_roots (incl : U ≤ F) (acy : F.IsAcyclic)
    (diff : ∀ x y, F.Adj x y → ¬ U.Adj x y → x ∈ S)
    (tree : T ≤ F) (conn : ∀ x ∈ S, ∀ y ∈ S, T.Reachable x y)
    (outer inner : V → V) (ho : Assignment F outer) (fixed : ∀ x ∈ S, outer x ∈ S)
    (hi : ∀ x ∈ S, inner x ∈ S ∧ U.Reachable x (inner x))
    (eq : ∀ x ∈ S, ∀ y ∈ S, U.Reachable x y → inner x = inner y) :
    ∃ z, Assignment U z ∧ (∀ x ∈ S, z x = inner x) ∧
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
  refine ⟨z,⟨reach,?_⟩,seed,?_,?_⟩
  · intro x y h
    simp only [z,rc x y h,ho.2 x y (h.mono incl)]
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
theorem seed_orientation (ca : A.Connected) (X Y : List (Sym2 V))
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
      ∃ z, Assignment U z ∧ (∀ x ∈ A.verts, z x = inner x) ∧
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
  obtain ⟨z,hz,h0,h1,h2⟩ := expand_roots uf af diff rf conn outer inner ho fixed ir eq
  refine ⟨z,hz,h0,h1,fun e n => h2 e (fun m => n (edgeSet_mono rt m)),?_⟩
  intro e x hx h
  rw [h0 x hx]
  exact h.mono (by intro u v a; rw [deleteEdges_adj] at a ⊢; exact ⟨ii a.1,a.2⟩)

end Blocks
end
end CoulombR3.Section2.Reduction




