import CoulombR3.Section3.RestoreChord
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Restoration
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n} {r : Pins.Request n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size

open Replay Reduction.Blocks
open Coordinates.Range
variable {c : Scene H} {η : ℝ} {e : w.Tiny ε} {x y z : H.verts} {j₁ : Sym2 H.verts}
  {s₀ u₀ : ℝ}

lemma read_book {L : Layout H.verts} {q q' : Rates H.verts} {R : SimpleGraph H.verts}
    {l : List (Move H.verts)} {I : Finset (Sym2 H.verts)}
    (a : Book L R q I i l k) (b : Book L R q' I i l k) (m : j₁ ∈ covered l) :
    ∃ j < k, ∃ v ∈ l, j₁ ∈ v.edges ∧ ∃ Z, Check L R q j Z v ∧ Check L R q' j Z v := by
  induction a with
  | nil => simp at m
  | @cons i k v l h _ t ih =>
    cases b with
    | cons h' _ t' =>
      rcases Finset.mem_union.mp m with y|y
      · have l := t.length
        exact ⟨i,by omega,v,List.mem_cons_self,y,_,h,h'⟩
      obtain ⟨j,hj,w,hw,y,Z,c,d⟩ := ih t' y
      exact ⟨j,hj,w,List.mem_cons_of_mem v hw,y,Z,c,d⟩

lemma deleted_bill {j₁ : Sym2 H.verts} (h : j₁ ∈ H.coe.edgeSet)
    (q : j₁ ∉ c.forest.edgeSet) : j₁ ∈ c.π.omitted := by
  unfold Scene.forest Plan.tree at q
  rw [edgeSet_deleteEdges] at q
  exact not_not.mp (fun g => q ⟨h,g⟩)

end
end CoulombR3.Section3.Restoration
