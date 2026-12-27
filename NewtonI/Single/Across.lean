import NewtonI.Single.Two

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Coarse.Single
noncomputable section
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6600
set_option synthInstance.maxHeartbeats 95000
open TreeVolume CoulombR3.Section3.Coordinates CoulombR3.Section3.Coordinates.Range
open Reduction.Blocks Replay
attribute [local instance high] Replay.liveEq
open NewtonI.Single

variable {n : ℕ} {H : Full n} {q : Branch H} {x y z : H.verts}
  {o : Orientation q} {v : Times q} {use : Set (Ed q)}
  {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
  {p : H.verts → RoughPin} {L : RoughSpatialField} {z₃ : PhasePoint}
  {a₁ b₁ y₁ y₂ : H.verts}
  {ask short : H.verts → H.verts → Prop}
  {μ : H.verts → Measure RoughPin} {ν : Ed q → Measure RoughPin}
  {M₀ r₀ : ℕ} {free : H.verts → Prop}
variable {B : Kit}

variable {data : RoughFieldData B.Tbar B.T}
  {c : Certified B data n} {j : Desk q x}
  {E : Set (H.verts → RoughPin)} {f : {v // ¬free v} → RoughPin}
  {v₁ v₂ v₃ : H.verts} {K : ℝ≥0∞}

def Across (tree : q.tree.IsTree) (x y a b : H.verts) :=
  x ∈ (treePath q.tree tree a b).support ∧ y ∈ (treePath q.tree tree a b).support

lemma Across.reverse (s : Across tree x y a₁ b₁) : Across tree x y b₁ a₁ := by
  unfold Across
  rwa [←treePath_reverse,Walk.support_reverse,List.mem_reverse,List.mem_reverse]

lemma nonloose (e : q.tree.Adj x y) (u : ¬loose x y a₁) (w : ¬loose x y b₁) :
    a₁=b₁ ∨ q.tree.Adj a₁ b₁ := by
  simp only [loose,not_and,not_not] at u w
  rcases eq_or_ne a₁ x with ha|ha <;> rcases eq_or_ne b₁ x with hb|hb
  · exact .inl (ha.trans hb.symm)
  · exact .inr (by rw [ha,w hb];exact e)
  · exact .inr (by rw [u ha,hb];exact e.symm)
  exact .inl ((u ha).trans (w hb).symm)

lemma lost_edge (v : Sym2 H.verts) (m : v ∈ q.tree.edgeSet)
    (a : ¬roughExteriorEdge (loose x y) v = true) : v = s(x,y) := by
  induction v using Sym2.ind with
  | _ l r =>
    have p : q.tree.Adj l r := m
    have u : ¬loose x y l := fun h => a (by
      unfold roughExteriorEdge;refine @decide_eq_true _ (Classical.propDecidable _) ?_;exact ⟨l,by simp,h⟩)
    have w : ¬loose x y r := fun h => a (by
      unfold roughExteriorEdge;refine @decide_eq_true _ (Classical.propDecidable _) ?_;exact ⟨r,by simp,h⟩)
    simp only [loose,not_and,not_not] at u w
    rcases eq_or_ne l x with z|z
    · have g := w (fun e => p.ne (z.trans e.symm))
      rw [z,g]
    have g := u z
    rcases eq_or_ne r x with i|i
    · rw [g,i,Sym2.eq_swap]
    exact False.elim (p.ne (g.trans (w i).symm))

lemma short_distance (m : ¬Long tree (loose x y) a₁ b₁) :
    q.tree.dist a₁ b₁ ≤ 8 := by
  let W := treePath q.tree tree a₁ b₁
  let test := roughExteriorEdge (loose x y)
  have u : W.edges.countP (fun v => !test v) ≤ 1 := by
    let S := W.edges.filter (fun v => !test v)
    have d : S.Nodup := (treePath_isPath q.tree tree a₁ b₁).edges_nodup.filter _
    have sub : S.toFinset ⊆ {s(x,y)} := by
      intro v h
      obtain ⟨a,b⟩ := List.mem_filter.mp (List.mem_toFinset.mp h)
      exact Finset.mem_singleton.mpr
        (lost_edge _ (W.edges_subset_edgeSet a) (by simpa [test] using b))
    rw [List.countP_eq_length_filter,← List.toFinset_card_of_nodup d]
    exact (Finset.card_le_card sub).trans (by simp)
  have t := W.edges.length_eq_countP_add_countP test
  simp only [decide_not, Bool.decide_eq_true] at t
  change ¬8 ≤ W.edges.countP test at m
  have h : W.edges.length = q.tree.dist a₁ b₁ := by rw [Walk.length_edges,treePath_length]
  omega

lemma across_of_not_usable (e : q.tree.Adj x y) (ne : a₁ ≠ b₁) (na : ¬ q.tree.Adj a₁ b₁)
    (m : ¬usable tree x (loose x y) a₁ b₁) :
    Across tree x y a₁ b₁ ∧ q.tree.dist a₁ b₁ ≤ 8 := by
  refine ⟨?_,short_distance (fun l => m ⟨ne,na,.inl l⟩)⟩
  by_contra d
  refine m ⟨ne,na,.inr ?_⟩
  rintro v ⟨a,t,g⟩
  have u : v ≠ x := by rintro rfl;rw [dist_self] at t;omega
  refine ⟨u,?_⟩
  rintro rfl
  have eq : treeParent q.tree tree x v t = x :=
    (exists_unique_treeParent q.tree tree x v t).unique (treeParent_spec ..)
      ⟨e.symm,by rw [dist_self,q.tree.dist_eq_one_iff_adj.mpr e]⟩
  rw [eq] at g
  exact d ⟨List.mem_toFinset.mp g,List.mem_toFinset.mp a⟩

end
end NewtonI.Coarse.Single

