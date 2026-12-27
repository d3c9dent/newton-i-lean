import NewtonI.Single.Subcase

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

open NewtonI.Particles Physical Physical.Trial
open NewtonI.Coordinates NewtonI.Tree Physical.PinLedger Physical.SyncPin Timing
open NewtonI.Tree.PriceData
variable {A : Cover.Family} {P Q : Trial A}
  {bg : Physical.Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y z : H.verts} {d a s C G K : ℝ} {L : Layout H.verts}
  {v : Times q} {o : Orientation q} {use : Set (Ed q)}
  {w : FixedLabels p} {tag : Set (Ed q)} {B : Kit}
  {j : Ed q} {e : Edge A.n} {i i₀ i₁ : Fin A.n} {t : ℝ}
  {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
  {g : H.verts → RoughPin} {D : RoughSpatialField} {z₃ : PhasePoint}
  {a₁ b₁ y₁ y₂ : H.verts}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size

variable {r M₀ : ℕ} {b₁₀ : Ed q → RoughPin} {z₄ : PhasePoint}
  {anchor : (Ed q → RoughPin) → ℝ} {E : Set (TreeVolume.Config (Ed q))}
  {data : RoughFieldData B.Tbar B.T} {J : H.coe.Subgraph}
  {ν ω : Ed q → Measure RoughPin} {τ : ℝ} {s₁ : ℝ} {h : Ed q}
variable (env : Stage ch Mp C₀ A B data) (sc : Scheme bg h₀ p q x d)
variable {f : Ed q} {b : H.verts} {mode : Special} {cl : Times q → ℝ}
  {board : Desk q (o.father h)} {δ : ℝ}
def Sheet (ch : FixedChoice bg err h₀) (Mp : ℕ) (C₀ : ℝ)
    (p : PinLedger.Plan H) (l : List (Replay.Move H.verts)) (o : Orientation q)
    (x : H.verts) (use : Set (Ed q)) (a d : ℝ) (anchor : (Ed q → RoughPin) → ℝ)
    (E : Set (TreeVolume.Config (Ed q))) (h : Ed q) (y z : H.verts)
    (mode : Special) (δ : ℝ) (cl : Times q → ℝ) (σ : Finset (Ed q)) (tree : q.tree.IsTree) :=
  ∀ r z₀, (r,z₀) ∈ E → ∃ P : Trial A, ∃ t₀,
    Sampled P ch Mp C₀ p l o x use a d r z₀ (anchor r) t₀ ∧
    Marks P o σ ∧ Spec P h mode δ (observedTimes r) ∧
    (lay p l q (observedTimes r) t₀).anchor (o.child h) = cl (observedTimes r) ∧
    Live P y z ∧ (chordCycleLen q.tree s(y,z) ≤ 300 →
      Checks P bg o tree (observedTimes r) y z)

variable (aw : Away o (o.father h)) (tube : TubeBudget bg err)
    (law : ∀ i, Control B.Tbar B.T B.R B.M B.D (ω i))
    [∀ i, IsFiniteMeasure (ν i)] (agree : ∀ i, i ≠ h → ν i = ω i)
    (ma : Measurable anchor) (me : MeasurableSet E)
    (co : Sheet ch Mp C₀ p l o x use B.Tbar d anchor E h a₁ b₁ mode δ cl σ sc.isTree)

include co in
lemma flip_sheet :
    Sheet ch Mp C₀ p l o x use B.Tbar d anchor E h b₁ a₁ mode δ cl σ sc.isTree := by
  intro r z e
  obtain ⟨P,t₀,a,k,m,n,w,j⟩ := co _ _ e
  exact ⟨P,t₀,a,k,m,n,back_live w,fun i => back_check (j (by rwa [Sym2.eq_swap]))⟩

set_option maxRecDepth 1500
set_option maxHeartbeats 1000000
include env sc aw tube law agree ma me co

lemma small_sheet (ne : a₁ ≠ b₁) (t : Tri q (o.father h) (o.child h) a₁ b₁) :
    ((Measure.pi ν).prod volume) E ≤ gain B H (ν h univ) := by
  obtain ⟨f,rfl,m⟩ := get_form sc.isTree aw ne t
  let j : Desk q (o.father h) := ⟨sc.isTree,σ,fun _ _ => False,fun _ _ => False⟩
  refine triangle (board:=j) (cl:=cl) (mode:=mode) (δ:=δ) (l:=l) (use:=use)
    env sc m aw tube ?_ law agree ma me
  intro r z e
  obtain ⟨P,t₀,a,k,w,n,y,u⟩ := co _ _ e
  have b := m.test sc.isTree
  have g := u b.1 _ b.2
  exact ⟨P,t₀,a,k,w,n,g.1,g.2,y⟩

theorem sheet_bound (m : H.coe.Adj a₁ b₁) (n : ¬q.tree.Adj a₁ b₁) :
    ((Measure.pi ν).prod volume) E ≤ gain B H (ν h univ) := by
  by_cases z : Tri q (o.father h) (o.child h) a₁ b₁
  · exact small_sheet env sc aw tube law agree ma me co m.ne z
  by_cases y : Tri q (o.father h) (o.child h) b₁ a₁
  · exact small_sheet env sc aw tube law agree ma me (flip_sheet sc co) m.symm.ne y
  refine wide (tree:=sc.isTree) (l:=l) (use:=use) (anchor:=anchor)
    env sc aw law agree me ?_
  intro r z₀ e
  obtain ⟨P,t₀,a,_,k,_,u,i⟩ := co _ _ e
  exact ⟨P,t₀,a,k.at_pin.specified,a₁,b₁,m,n,u,i,z,y⟩

end
end NewtonI.Coarse.Single
