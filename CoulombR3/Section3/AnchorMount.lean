import CoulombR3.Section3.AnchorUnique
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.Anchor
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


variable {a₀ ρ ρ₀ t₁ t₂ c₀ : ℝ} {f : R3 → R3}

variable {I₀ D₀' : Full n} {e f : LocalEdge P} {G₁ : PulseProfile P e.left e.right}
    {x : Pair} {mode : Bool} {j₀ j₁ : Core a.q a.J}
variable (num : Numbers r θ η) (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)
    (g : Grown r B A b₀ η k (labels hn hc) I₀ (a.J.map H.hom))
    (panel : Panel r B U bM ε d Z D₀ A C k b n data)
    (l₀ : p₁.Lives B U bM d Z A k b hn hc t₀)
    (rel : p₁.RelationAt P (project a.q t₀) z₂)

structure Mount (a : Route r H) extends Frame (twig a.q a.J) (Core a.q a.J) where
  fixed : layout = actualLayout (Seat.zero a)

namespace Mount
variable (h : Mount a)
def Attached (e : LocalEdge P) := code a h.left = e.left ∧ code a h.right = e.right

lemma label_at (att : h.Attached e) : label a.q h.slot.val = name e := by
  rw [←name_local (Seat.zero a),←h.fixed,h.names]
  change s(code a h.left,code a h.right) = _
  rw [att.1,att.2]; rfl

lemma old_child (j : Core a.q a.J) : (h.old j).val = a.turn.child j.val := by
  unfold Frame.old
  rw [h.fixed]
  rfl

lemma old_father (j : Core a.q a.J) : (h.before (h.old j)).val = a.turn.father j.val := by
  have t : h.old j ≠ a.entry := by
    unfold Frame.old;rw [h.fixed];exact (place a j).2
  have b := far_pos a.twigs t
  obtain ⟨i,y,z⟩ := points a _ b
  have d : i = j := (place a).injective (Subtype.ext (Subtype.ext (y.trans (h.old_child j))))
  subst i
  rw [z]
  unfold Frame.before
  rw [h.fixed]
  exact congrArg Subtype.val (first_stem b)

lemma distinct (att : h.Attached e) (j : Core a.q a.J) (no : j ≠ h.slot) :
    label a.q j.val ≠ name e := by
  rw [←h.label_at att]
  exact fun b => no (Subtype.ext (label_injective _ b))

include num vc in
lemma exists_attached (u : Only B A hn hc (a.J.map H.hom) e) (ap : 0 < A) :
    ∃ h : Mount a, h.Attached e := by
  obtain ⟨j,y⟩ := u.kept num vc ap
  rw [← name_local (Seat.zero a)] at y
  let h := actualLayout (Seat.zero a)
  obtain ⟨i,f,t⟩ : ∃ i f, h.edge j = s(i,f) :=
    ⟨_,_,rfl⟩
  change Sym2.map (code a) (h.edge j) = s(e.left,e.right) at y
  rw [t] at y
  change s(code a i,code a f) = _ at y
  rw [Sym2.eq_iff] at y
  rcases y with y|y
  · exact ⟨⟨⟨h,i,f,j,t⟩,rfl⟩,y⟩
  exact ⟨⟨⟨h,f,i,j,t.trans (Sym2.eq_swap ..)⟩,rfl⟩,y.2,y.1⟩

include num g in
lemma other (att : h.Attached e) (u : Only B A hn hc (a.J.map H.hom) e)
    (y : a.J.verts) (no : h.free y) (z : Fin n) (ne : code a y ≠ z) :
    bulkWeight P B.T A (code a y) z ≤ (n:ℝ)^mu₁ := by
  refine u.incident num g _ (code_mem a y) z ne ?_
  rw [name,←att.1,←att.2,Ne,Sym2.eq_iff]
  rintro (q|q)
  · exact no.1 (Subtype.ext (Subtype.ext q.1))
  exact no.2 (Subtype.ext (Subtype.ext q.1))
end Mount

end
end CoulombR3.Section3.Anchor
