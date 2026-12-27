import NewtonI.Single.Launch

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

/-- For opposite branches vary one of their last pins. For a single branch
vary its last pin or its parent. -/
def Choice (j : Desk q x) (free : H.verts → Prop) (a b : H.verts) :=
  free a ∧ Plain j a ∧ Outside j a b ∧
  ((free b ∧ Plain j b ∧ Outside j b a ∧ b ≠ a) ∨
    ∃ i hi, treeParent q.tree j.tree x a hi = i ∧
      free i ∧ Plain j i ∧ Outside j i b ∧ i ≠ a)

def proximity (B : Kit) (j : Desk q x) (L : RoughSpatialField)
    (z : PhasePoint) (a b : H.verts) :=
  {p | j.globalAt B L z p ∧ ∃ t ∈ Icc 0 B.T,
    j.gap B L a b (p,z) t ≤ B.C * brush n}

lemma small3 (c : Certified B data n) {e₁ e₂ e₃ : ℝ≥0∞}
    (b₁ : e₁ ≤ toll B q) (b₂ : e₂ ≤ toll B q) (b₃ : e₃ ≤ toll B q) :
    e₁ + e₂ + e₃ ≤ cost B q 1 := by
  refine (add_le_add (add_le_add b₁ b₂) b₃).trans (le_trans ?_ (total_toll c))
  rw [show toll B q + toll B q + toll B q = 3 * toll B q by ring]
  exact mul_le_mul' (by norm_num) le_rfl

lemma second_gap (c : Certified B data n) {a b t : ℝ}
    (h : roughDelta n ≤ |a-b|) (k : |t-a| ≤ spanN n) : spanN n ≤ |t-b| := by
  have a := successor_clock c h k
  exact a.1

lemma two_free (c : Certified B data n) (law : ProductLaw B x μ)
    (choice : Choice j free a₁ b₁) :
    charge μ f (proximity B j data.field z₃ a₁ b₁) ≤ cost B q 1 := by
  obtain ⟨a,p,u,r⟩ := choice
  have hit := terminal_fee (z₃:=z₃) (f:=f) c law a p u
  rcases r with ⟨b,l,v,d⟩|⟨i,hi,g,b,l,v,d⟩
  · have time := clock_fee (f:=f) c j.tree law a p.1 d
    have other := terminal_fee (z₃:=z₃) (f:=f) c law b l v
    refine (charge_sub ?_).trans (charge_union.trans ((add_le_add charge_union le_rfl).trans
      (small3 c hit other time)))
    rintro r ⟨k,t,q,tv⟩
    by_cases w : |(r a₁).1-(r b₁).1| ≤ roughDelta n
    · exact Or.inr w
    left
    rcases le_total (spanN n) |t-(r a₁).1| with g|g
    · exact Or.inl ⟨k,t,q,tv,g⟩
    right
    refine ⟨k,t,q,?_,second_gap c (le_of_not_ge w) g⟩
    rwa [Desk.gap,norm_sub_rev]
  have time := clock_fee (f:=f) c j.tree law a p.1 d
  have other := earlier_fee (z₃:=z₃) (f:=f) c law b l v g
  refine (charge_sub ?_).trans (charge_union.trans ((add_le_add charge_union le_rfl).trans
    (small3 c hit other time)))
  rintro r ⟨k,t,q,tv⟩
  by_cases w : |(r a₁).1-(r i).1| ≤ roughDelta n
  · exact Or.inr w
  left
  rcases le_total (spanN n) |t-(r a₁).1| with g|g
  · exact Or.inl ⟨k,t,q,tv,g⟩
  exact Or.inr ⟨k,t,q,tv,le_of_not_ge w,g⟩

end
end NewtonI.Coarse.Single
