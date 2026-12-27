import NewtonI.Single.Across

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Coarse.Single
noncomputable section
set_option maxHeartbeats 290000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 430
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

lemma split_len {a b v : H.verts} (m : v ∈ (treePath q.tree tree a b).support) :
    q.tree.dist a b = q.tree.dist a v + q.tree.dist v b := by
  have u := treePath_isPath q.tree tree a b
  have e := congrArg Walk.length ((treePath q.tree tree a b).take_spec m)
  rw [Walk.length_append,eq_treePath_of_isPath _ tree (u.takeUntil m),
    eq_treePath_of_isPath _ tree (u.dropUntil m),treePath_length,treePath_length,
    treePath_length] at e
  exact e.symm

lemma Across.separate (s : Across tree x y a₁ b₁) (ne : a₁ ≠ x) :
    a₁ ∉ (treePath q.tree tree x b₁).support := by
  intro m
  have u := split_len s.1
  have v := split_len m
  have z := down_pos tree ne
  rw [show q.tree.dist a₁ x = q.tree.dist x a₁ from q.tree.dist_comm] at u
  omega

lemma Across.through (s : Across tree x y a₁ b₁) {r : H.verts}
    (m : r ∈ (treePath q.tree tree x a₁).support) (ne : r ≠ x) :
    roughPathPin q.tree tree x s(a₁,b₁) r := by
  have u := rough_treePath_convex q.tree tree s.1 (treePath q.tree tree a₁ b₁).start_mem_support
  have e := down_pos tree ne
  have z := rough_parent_path_subset q.tree tree e
    (treePath q.tree tree x (treeParent q.tree tree x r e)).end_mem_support
  exact ⟨List.mem_toFinset.mpr (u m),e,List.mem_toFinset.mpr
    (u (rough_treePath_convex q.tree tree (treePath q.tree tree x a₁).start_mem_support m z))⟩

def Gentle (j : Desk q x) (y a b : H.verts) :=
  ∀ i, loose x y i → roughPathPin q.tree j.tree x s(a,b) i → Plain j i

lemma Gentle.reverse (g : Gentle j y a₁ b₁) : Gentle j y b₁ a₁ := by
  unfold Gentle
  rw [Sym2.eq_swap];exact g

def Corner (j : Desk q x) (y a b : H.verts) :=
  loose x y a ∧ Plain j a ∧ Outside j a b ∧
  ((q.tree.Adj a x ∧ b = y) ∨ (q.tree.Adj a y ∧ b = x))

lemma direction (e : q.tree.Adj x y) (na : ¬q.tree.Adj a₁ b₁)
    (s : Across j.tree x y a₁ b₁) (g : Gentle j y a₁ b₁)
    (u : loose x y a₁) :
    Choice j (loose x y) a₁ b₁ ∨ Corner j y a₁ b₁ := by
  have z := g a₁ u (s.through (treePath q.tree j.tree x a₁).end_mem_support u.1)
  have of₁ := s.separate u.1
  by_cases b : loose x y b₁
  · have d := g.reverse b₁ b (s.reverse.through (treePath q.tree j.tree x b₁).end_mem_support b.1)
    exact .inl ⟨u,z,of₁,.inl ⟨b,d,s.reverse.separate b.1,fun t => of₁
      (t ▸ (treePath q.tree j.tree x b₁).end_mem_support)⟩⟩
  have k := down_pos j.tree u.1
  let i := treeParent q.tree j.tree x a₁ k
  have adj : q.tree.Adj a₁ i := (treeParent_spec ..).1
  by_cases t : loose x y i
  · have m : i ∈ (treePath q.tree j.tree x a₁).support :=
      rough_parent_path_subset q.tree j.tree k (treePath q.tree j.tree x i).end_mem_support
    exact .inl ⟨u,z,of₁,.inr ⟨i,k,rfl,t,g i t (s.through m t.1),
      fun h => fixed_pair j.tree e _ b i h t,adj.ne.symm⟩⟩
  refine .inr ⟨u,z,of₁,?_⟩
  simp only [loose,not_and,not_not] at b t
  rcases eq_or_ne i x with p|p
  · rw [p] at adj
    exact .inl ⟨adj,b (by rintro rfl;exact na adj)⟩
  rw [t p] at adj
  exact .inr ⟨adj,by_contra fun m => na ((b m).symm ▸ adj)⟩

end
end NewtonI.Coarse.Single

