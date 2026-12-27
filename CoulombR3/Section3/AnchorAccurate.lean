import CoulombR3.Section3.AnchorStart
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

variable (tab : Pins.Timetable P B U r.base A d bM)
  (li : Licensed r U P B A) {req : Pins.Request n}
  (legal : a.Legal B U A k b hn hc req) (hit : name e ∈ req.prescribed)
  (elig : t₀ ∈ a.useTimes B U A d bM Z k b hn hc req)

variable (ok : Scale r B A P) (fund : Frame.Funds r B U bM l n)
    (bm : 0 ≤ bM) (card : Fintype.card a.J.verts ≤ l)

def ResultAt (P : GroupSystem n) (B : ExtendedBackground) (U : Pins.Calibration)
    (bM : ℝ) (l : ℕ) (L : RoughSpatialField) (mode : Bool) (p : PinsIn a.q a.J)
    (s : ℝ) (x : Pair) :=
  h.Accurate r B U bM l mode P (code a) L (follow B n (sourceCap B r U) s x) p

include num vc g panel l₀ rel att u tab li ok fund bm card
theorem lemma_3_20_anchoraccurate
    (band : ¬h.slow → t₀ (name e) ∈ Pins.centralBand B U e bM) :
    let p := (record a (project a.q t₀) z₂).1
    let t := pin (t₀ (name e))
    (¬h.slow → ∀ y : PhasePoint, ‖y-history P t e.left‖ ≤ primary n →
      h.ResultAt P B U bM l data.field false p t (h.fast (p h.slot) y)) ∧
    (h.slow → ∀ x, ‖x-recorded P e.left e.right 0‖ ≤ primary n →
      h.ResultAt P B U bM l data.field true p 0 x) := by
  intro p t
  obtain ⟨F,f⟩ := (tab.peak e).mpr (central num vc u tab li).1
  have ph := (l₀.realizes vc).physical_copy
  have prof := U.peak_fits f
  constructor
  · intro m y ini
    have time : t ∈ Icc 0 P.t₁ := by
      have z := (l₀.realizes vc).clock h.slot.val
      have v : project a.q t₀ h.slot.val = t₀ (name e) := congrArg t₀ (h.label_at att)
      rw [v] at z
      exact ⟨le_max_right ..,max_le z.2 ph.nn⟩
    have z : h.fast (p h.slot) y = (y,y+(history P t e.right-history P t e.left)) :=
      h.normal num vc panel l₀ rel att u m y
    rw [z]
    refine h.accurate num vc g panel l₀ rel att u ok fund bm card prof time ?_
      (show |t-F.tau| ≤ bM*F.h ∧ _ from ⟨band_pin f (band m),?_⟩)
    · refine max_le ini ?_
      change ‖y+(history P t e.right-history P t e.left)-history P t e.right‖ ≤ _
      rw [show y+(history P t e.right-history P t e.left)-history P t e.right =
        y-history P t e.left by abel]; exact ini
    · simp only [sep,recorded,Prod.fst_add,Prod.fst_sub];abel
  intro slow x ini
  have w := (h.slow_iff vc l₀ att).mp slow
  rw [←prof.1] at w
  exact h.accurate num vc g panel l₀ rel att u ok fund bm card prof
    ⟨le_rfl,ph.nn⟩ ini (show (0:ℝ) = 0 ∧ _ from ⟨rfl,w⟩)
end Mount

end
end CoulombR3.Section3.Anchor
