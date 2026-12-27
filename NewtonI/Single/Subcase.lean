import NewtonI.Single.Triangle
import NewtonI.Single.Wide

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
lemma get_form (tree : q.tree.IsTree) (aw : Away o (o.father h))
    (ne : a₁ ≠ b) (u : Tri q (o.father h) (o.child h) a₁ b) :
    ∃ f, o.child f = a₁ ∧ Form o h f b := by
  have free : loose (o.father h) (o.child h) a₁ := by
    rcases u with ⟨w,rfl⟩|⟨w,rfl⟩
    · exact ⟨w.ne,ne⟩
    exact ⟨ne,w.ne⟩
  obtain ⟨z,m,k⟩ : ∃ z, q.tree.Adj a₁ z ∧
      ((z = o.father h ∧ b = o.child h) ∨ (z = o.child h ∧ b = o.father h)) := by
    rcases u with ⟨w,rfl⟩|⟨w,rfl⟩
    · exact ⟨_,w,.inl ⟨rfl,rfl⟩⟩
    exact ⟨_,w,.inr ⟨rfl,rfl⟩⟩
  let f : Ed q := ⟨s(a₁,z),m⟩
  have nn : 0 < q.tree.dist (o.father h) a₁ :=
    Nat.pos_of_ne_zero (tree.connected.dist_eq_zero_iff.not.mpr free.1.symm)
  have a : q.tree.dist (o.father h) z ≤ 1 := by
    rcases k with ⟨rfl,_⟩|⟨rfl,_⟩
    · simp
    exact (q.tree.dist_eq_one_iff_adj.mpr (father_adj o h)).le
  have n : s(a₁,z) = s(o.child f,o.father f) := o.names f
  rcases Sym2.eq_iff.mp n with ⟨l,g⟩|⟨l,g⟩
  · exact ⟨f,l.symm,by rw [←g]; exact k,by rw [←l];exact free⟩
  have i := aw f
  rw [←l,←g] at i
  omega

lemma Form.test (tree : q.tree.IsTree) (m : Form o h f b) :
    chordCycleLen q.tree s(o.child f,b) ≤ 300 ∧ OnPath tree (o.child f) b f := by
  let L : q.tree.Walk (o.child f) b := .cons (father_adj o f).symm (.cons m.chord.symm .nil)
  have u : o.child f ≠ b := by
    rcases m.side with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact m.free.2
    exact m.free.1
  have w : L.IsPath := by
    simp [Walk.isPath_def,L, (father_adj o f).symm.ne,u,m.chord.symm.ne]
  have k := (eq_treePath_of_isPath q.tree tree w).symm
  simp only [chordCycleLen,Sym2.lift_mk,OnPath,←treePath_length q.tree tree,k]
  exact ⟨by simp [L],by simp [L,o.names]⟩

lemma back_check (n : Checks P bg o tree v a₁ b₁) : Checks P bg o tree v b₁ a₁ := by
  intro j t
  apply n
  unfold OnPath at t ⊢
  rwa [←treePath_reverse,Walk.edges_reverse,List.mem_reverse]

lemma back_live (n : Live P i i₀) : Live P i₀ i := by
  unfold Live Trial.w
  rw [Mask.symmetric]
  exact n

end
end NewtonI.Coarse.Single
