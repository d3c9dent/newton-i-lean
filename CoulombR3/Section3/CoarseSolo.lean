import CoulombR3.Section3.CoarseReindex
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size

open Replay Reduction.Blocks Coordinates.Range Restoration
variable {q q' : Branch H} {m m' : Mode H} {b₀ η : ℝ}
    {t₀ : H.verts → ℝ} {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
    {x y z : H.verts}

open Kick
variable {o : Orientation q} {v : Times q} {use : Set (Ed q)} {cp : 1 ≤ C}

variable {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
    {p : H.verts → RoughPin} {L : RoughSpatialField} {z₃ : PhasePoint}

variable {a₁ b₁ y₁ y₂ : H.verts}
open Section2.Reduction

variable {J₁ : Board q x} {ask short : H.verts → H.verts → Prop}
  {data : RoughFieldData B.Tbar B.T}

variable {μ : H.verts → Measure RoughPin} {ν : Ed q → Measure RoughPin}
    {M₀ r₀ : ℕ} {free : H.verts → Prop}

def except (x y : H.verts) := y ≠ x

lemma open_root (tree : q.tree.IsTree) (x : H.verts) : cutOK tree x (except x) := by
  intro v u y h
  have e : v = x := not_not.mp u
  have l : treePath q.tree tree x x = Walk.nil := (eq_treePath_of_isPath q.tree tree Walk.IsPath.nil).symm
  rw [e,l] at h
  simpa [except] using h

lemma except_path (tree : q.tree.IsTree) (x a b : H.verts) (ne : a ≠ b)
    (na : ¬q.tree.Adj a b) : usable tree x (except x) a b := by
  refine ⟨ne,na,.inr ?_⟩
  rintro v ⟨_,k,_⟩ rfl
  rw [dist_self] at k
  omega

lemma long_away (tree : q.tree.IsTree) (x a b : H.verts) :
    Long tree (except x) a b ↔ 8 ≤ q.tree.dist a b := by
  have v : ∀ e ∈ (treePath q.tree tree a b).edges, roughExteriorEdge (except x) e = true := by
    intro e h
    unfold roughExteriorEdge
    refine @decide_eq_true (∃ v ∈ e, except x v) (Classical.propDecidable _) ?_
    induction e using Sym2.ind with
    | _ l r =>
      have e : q.tree.Adj l r := (treePath q.tree tree a b).edges_subset_edgeSet h
      by_cases z : l=x
      · exact ⟨r,by simp,fun w => e.ne (z.trans w.symm)⟩
      exact ⟨l,by simp,z⟩
  rw [Long,List.countP_eq_length.mpr v,Walk.length_edges,treePath_length]

lemma Board.at_m (j : Board q x) (w : Coordinates.Range) (B : ExtendedBackground)
    (C : ℝ) (L : RoughSpatialField) (z : PhasePoint) : MeasurableSet (j.event w B C L z) :=
  (j.joint w B C L).preimage (measurable_id.prodMk measurable_const)

lemma Ticket.unfixed (issued : Ticket w B A C L n) (tree : q.tree.IsTree) (x : H.verts)
    (a b : H.verts) (ne : a ≠ b) (na : ¬q.tree.Adj a b)
    (s : (solo tree x σ (except x) a b).sound) (law : BranchLaw w B A x μ)
    (z : PhasePoint) :
    Measure.pi μ ((solo tree x σ (except x) a b).event w B C L z) ≤ cost39 w B A q 1 := by
  let j := solo tree x σ (except x) a b
  let u := fun _ : {v // ¬ except x v} => (0 : RoughPin)
  let := law.finite
  have h := roughPi_apply_fixed μ (except x) u (j.at_m w B C L z)
  have e : (fun v => if d : except x v then μ v else Measure.dirac (u ⟨v,d⟩)) = μ := by
    funext v; split
    · rfl
    next d =>
      change Measure.dirac (0:RoughPin) = μ v
      rw [show v=x from not_not.mp d,law.root]
  rw [e] at h
  rw [h]
  exact issued.single tree x σ (except x) a b (open_root tree x)
    (except_path tree x a b ne na) s μ law z u

end
end CoulombR3.Section3.TreeVolume
