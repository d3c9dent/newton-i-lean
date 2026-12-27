import NewtonI.Single.Gentle

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Coarse.Single
noncomputable section
set_option maxHeartbeats 510000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 480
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
variable {h : Ed q}

def Alternative (tree : q.tree.IsTree) (x y : H.verts) (σ : Finset (Ed q))
    (a b : H.verts) :=
  let free := loose x y
  let j := singleDesk tree x σ free a b
  usable tree x free a b ∨ Choice j free a b ∨ Choice j free b a

theorem second (c : Certified B data n) (law : ProductLaw B x μ)
    (e : q.tree.Adj x y) (alt : Alternative tree x y σ a₁ b₁)
    (l : (singleDesk tree x σ (loose x y) a₁ b₁).sound)
    (f : {v // ¬loose x y v} → RoughPin) :
    charge μ f ((singleDesk tree x σ (loose x y) a₁ b₁).event B data.field z₃) ≤
      cost B q 1 := by
  let j := singleDesk tree x σ (loose x y) a₁ b₁
  rcases alt with m|m|m
  · exact c.valid.single tree x σ _ _ _ (fixed_pair tree e) m l μ law z₃ f
  · refine (charge_sub ?_).trans (two_free (z₃:=z₃) c law m)
    exact fun _ k => ⟨k.1,(k.2 a₁ b₁ ⟨rfl,rfl⟩).1⟩
  refine (charge_sub ?_).trans (two_free (z₃:=z₃) c law m)
  intro p k
  obtain ⟨t,ht,d⟩ := (k.2 a₁ b₁ ⟨rfl,rfl⟩).1
  exact ⟨k.1,t,ht,by rw [Desk.gap,norm_sub_rev]; exact d⟩

def Tri (q : Branch H) (x y a b : H.verts) :=
  (q.tree.Adj a x ∧ b = y) ∨ (q.tree.Adj a y ∧ b = x)

lemma alternative_of_wide (e : q.tree.Adj x y) (na : ¬q.tree.Adj a₁ b₁)
    (ne : a₁ ≠ b₁) (t : ¬Tri q x y a₁ b₁) (t' : ¬Tri q x y b₁ a₁)
    (g : Across tree x y a₁ b₁ → q.tree.dist a₁ b₁ ≤ 8 →
      Gentle (singleDesk tree x σ (loose x y) a₁ b₁) y a₁ b₁) :
    Alternative tree x y σ a₁ b₁ := by
  by_cases m : usable tree x (loose x y) a₁ b₁
  · exact .inl m
  obtain ⟨a,l⟩ := across_of_not_usable e ne na m
  have k := g a l
  right
  by_cases u : loose x y a₁
  · exact .inl ((direction e na a k u).resolve_right fun f => t f.2.2.2)
  have v : loose x y b₁ := by_contra fun f => (nonloose e u f).elim ne na
  exact .inr ((direction e (fun d => na d.symm) a.reverse k.reverse v).resolve_right
    fun f => t' f.2.2.2)

end
end NewtonI.Coarse.Single
