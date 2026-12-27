import CoulombR3.Section3.SpeedComparison
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.VelocityTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {M' W s t S : ℝ} {p p' : V → RoughPin} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

open Pins.Powers
variable {w : Coordinates.Range} {i₀ j₀ : Fin n} {t₁ : ℝ}

variable {D₁ : ℝ} {f : V → Fin n}

variable {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
    {v₀ : TreeVolume.Times a.q}
variable (l₀ : p₁.Lives B U bM d Z A k b hn hc t₀)
    (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)
    (rel : p₁.RelationAt P (project a.q t₀) z₂)

def shift (a : Route r H) :=
  if insideCost a.q a.J = 0 then 0 else 2*TreeVolume.radius r H a.mode

lemma shift_nn (a : Route r H) (pn : 0 < (n:ℝ)) : 0 ≤ shift a := by
  have h : 0 < TreeVolume.radius r H a.mode := boxScaleP0_pos pn
  unfold shift; split <;> positivity

def localPins (a : Route r H) (v : TreeVolume.Times a.q) (z : Phases (Ed a.q) × PhasePoint) :=
  replant (root:=a.entry) a.held a.away (inner a.J (TreeVolume.pack v z).1)

def code (a : Route r H) (y : a.J.verts) := y.val.val

lemma points (a : Route r H) (y : a.J.verts) (h : 0 < (twig a.q a.J).dist a.entry y) :
    ∃ j : Core a.q a.J,
      a.turn.child j.val = y.val ∧
      a.turn.father j.val = (treeParent (twig a.q a.J) a.twigs a.entry y h).val := by
  have ne : y ≠ a.entry := fun e => by rw [e,dist_self] at h; omega
  let b : Down a.origin := ⟨y.val,fun m => ne (Subtype.ext m)⟩
  have e := a.away.endpoints a.tree b
  exact ⟨(place a).symm ⟨y,ne⟩,e.1,e.2.trans (twig_parent a.tree a.twigs a.entry y h _).symm⟩

lemma local_eq (e : Ed a.q) (y : a.J.verts) (eq : a.turn.child e = y.val) :
    localPins a v₀ z₂ y = (v₀ e,z₂.1 e) := by
  refine (replant_at (root:=a.entry) a.held a.away (TreeVolume.pack v₀ z₂).1 y).trans ?_
  rw [←eq]
  exact plant_at a.tree a.away _ _

include l₀ vc rel
lemma error_at (c : clear a) (j : Core a.q a.J) :
    ‖z₂.1 j.val-truth a.turn (project a.q t₀) P j.val‖ ≤ shift a := by
  have m := l₀.realizes vc
  have pn : 0 < (n:ℝ) := by linarith [m.size]
  by_cases h : lost a.q j.val
  · have p : 0 < insideCost a.q a.J := Finset.card_pos.mpr
      ⟨j.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,j.property⟩⟩
    rw [shift,ite_eq_right p.ne']
    exact cell_near (boxScaleP0_pos pn) (rel.free j.val h)
  have l : j.val.val ∉ a.q.order.R.edgeSet := fun b => c j (m.pair_tag _ b)
  rw [rel.kept j.val (not_not.mp h),datum,ite_eq_right (fun g => l g.1),sub_self,norm_zero]
  exact shift_nn _ pn

lemma pin_data (c : clear a) :
    AccuratePins B P (code a) a.twigs a.entry (localPins a (project a.q t₀) z₂) (shift a) := by
  intro y h
  obtain ⟨j,e,f⟩ := points a y h
  rw [local_eq _ _ e]
  refine ⟨(l₀.realizes vc).clock _,?_⟩
  have u := error_at l₀ vc rel c j
  rw [truth,e,f] at u
  exact u

end
end CoulombR3.Section3.VelocityTest
