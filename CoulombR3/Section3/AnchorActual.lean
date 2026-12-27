import CoulombR3.Section3.AnchorForest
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

namespace Mount
variable (h : Mount a) (att : h.Attached e)
    (u : Only B A hn hc (a.J.map H.hom) e)

include num vc panel l₀ rel att u
lemma close : h.PinsClose B P (code a) (record a (project a.q t₀) z₂).1
    (2*primary n) := by
  intro j no
  have p := (h.difference num vc panel l₀ rel att u j no).trans
    (Frame.shift_le num (by linarith [panel.size]) a)
  refine ⟨(l₀.realizes vc).clock j.val,?_⟩
  rw [TreeVolume.truth,Restoration.segment,cast_sub] at p
  unfold actual VelocityTest.code
  rw [h.old_child,h.old_father]
  exact p

include g in
lemma accurate (ok : Scale r B A P) (fund : Frame.Funds r B U bM l n)
    (bm : 0 ≤ bM) (card : Fintype.card a.J.verts ≤ l) (profile : U.fits e G₁)
    (hs : s ∈ Icc 0 P.t₁) (init : ‖x - recorded P e.left e.right s‖ ≤ primary n)
    (cond : ModeOK (e:=e) s bM r.p.nu G₁ x mode) :
    h.Accurate r B U bM l mode P (code a) data.field
      (follow B n (sourceCap B r U) s x) (record a (project a.q t₀) z₂).1 := by
  have z := l₀.realizes vc
  obtain ⟨a₁,a₂⟩ := u.both num g
  exact h.toFrame.estimate fund bm card z.prefixes ok num panel.fld profile a₁ a₂ hs init hn
    cond att.1 att.2 (fun y _ m => z.bounded panel.lit y.val m) (h.other num g att u)
    (h.close num vc panel l₀ rel att u)
end Mount

end
end CoulombR3.Section3.Anchor
