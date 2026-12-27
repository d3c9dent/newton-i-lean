import CoulombR3.Section3.CoordinatesLadder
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


open SimpleGraph Sync Reduction.Blocks PinMoment Replay
variable {P Q : GroupSystem n} {T : Twin P Q} {B : ExtendedBackground} {U : Pins.Calibration}
  {p p₁ : LocalTestParams} {A M v w b Y X δ σ : ℝ} {H : Full n}
  {D : Path (duration P Q) (Op (State n))} {k i j : ℕ} {S : Set (Sym2 (Fin n))} {t : Pins.Times n}
  {L : Layout H.verts} {F R : SimpleGraph H.verts} {d : H.verts → ℕ}
  {e : Sym2 H.verts} {E J Z : Finset (Sym2 H.verts)} {l : List (Move H.verts)}
  {a₀ b₀ : ℕ → ℝ}

variable {g h : ℝ} {z : ℕ} {W : CoordPowers z}


structure Plan (I : Type) where
  outside : List (Move I)
  middle : Option (Sym2 I)
  inside : List (Move I)

namespace Plan
variable {I : Type} [DecidableEq I] (π : Plan I)
def core := π.middle.toFinset ∪ covered π.inside
def omitted := covered π.outside ∪ π.core
def count := π.outside.length + π.inside.length
def tree (G : SimpleGraph I) := G.deleteEdges (π.omitted : Set (Sym2 I))

lemma left : covered π.outside ⊆ π.omitted := Finset.subset_union_left
lemma right : covered π.inside ⊆ π.omitted := Finset.subset_union_right.trans Finset.subset_union_right
lemma mid {e : Sym2 I} (m : π.middle = some e) : e ∈ π.omitted :=
  Finset.mem_union_right _ (Finset.mem_union_left _ (by rw [m]; simp))

lemma forest [Fintype I] (G : SimpleGraph I) : edges (π.tree G) = edges G \ π.omitted := by
  ext e
  rw [edges_iff,Finset.mem_sdiff,edges_iff,tree,edgeSet_deleteEdges]
  rfl

end Plan
variable {π : Plan H.verts}

structure Ledger (L : Layout H.verts) (R : SimpleGraph H.verts) (π : Plan H.verts)
    (r : Rates H.verts) : Prop where
  outer : Book L R r π.core 0 π.outside π.outside.length
  inner : Book L R r ∅ π.outside.length π.inside π.count

structure Convention (L : Layout H.verts) (F : SimpleGraph H.verts) (π : Plan H.verts)
    (S : Set (Sym2 (Fin n))) : Prop where
  outside : Anchored L π.outside
  inside : Anchored L π.inside
  outTime : Timed H F π.outside S
  inTime : Timed H F π.inside S

structure Omitted (H : Full n) (R : SimpleGraph H.verts) (π : Plan H.verts) (g : ℝ) (z : ℕ) :
    Prop where
  reg : Disjoint (edges R) π.omitted
  pre : ∀ e, π.middle = some e → e ∉ covered π.inside
  sub : π.omitted ⊆ edges H.coe
  size : (π.omitted.card:ℝ) ≤ g
  len : π.count ≤ z

def Chosen (B : ExtendedBackground) (p : LocalTestParams) (H : Full n) (π : Plan H.verts)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :=
  ∀ e, π.middle = some e → ((edge H hn hc e).dStar B.Tbar).real univ ≤ P.N^(-p.a/2)

lemma Plan.partition (o : Omitted H R π g z) (r : R ≤ π.tree H.coe) :
    Disjoint (edges R ∪ π.omitted) (edges (π.tree H.coe) \ edges R) ∧
    (edges R ∪ π.omitted) ∪ (edges (π.tree H.coe) \ edges R) = edges H.coe := by
  have sub : edges R ⊆ edges (π.tree H.coe) :=
    fun _ h => edges_iff.mpr (edgeSet_mono r (edges_iff.mp h))
  rw [π.forest] at sub ⊢
  have h := o.sub
  constructor
  · refine Finset.disjoint_left.mpr ?_
    intro i m t
    simp only [Finset.mem_union,Finset.mem_sdiff] at m t
    tauto
  ext i
  have u := @sub i
  have v := @h i
  simp only [Finset.mem_union,Finset.mem_sdiff] at u v ⊢
  tauto

end
end CoulombR3.Section3.Coordinates
