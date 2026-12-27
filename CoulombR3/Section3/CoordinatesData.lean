import CoulombR3.Section3.CoordinatesEstimates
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


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D : ℝ} {k i j b : ℕ} {t : Pins.Times n} {r : Pins.Request n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
attribute [local irreducible] wide levels fine size

namespace Range
variable {w : Range} {ε : ℝ}

variable {c : Scene H} {e : w.Tiny ε}

structure Data (w : Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (M ε d Z D A : ℝ) (k b : ℕ) (c : Scene H) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) : Prop where
  phys : w.Prefixes B A P
  clean : w.Clean B A (labels hn hc)
  chosen : w.Selected B A ε D Z H (labels hn hc)
  dist : ∀ j ∈ H.edgeSet, j ∈ Pins.actualF (labels hn hc) w.ν ↔ j ∈ c.distinguished
  pairs : c.R = Pins.pairs H (labels hn hc) (w.ν (c.slot+1))
  main : ∀ j ∈ c.forest.edgeSet, j ∉ c.R.edgeSet →
    (matched B U (w.q c.slot) (edge H hn hc j) ↔ j ∈ c.strong)
  valid : c.slot ≤ w.g
  allowed : Extension w B U M d A k c.slot c.t c.req.sync H (labels hn hc)
  seen : ∀ j ∈ c.forest.edgeSet, -1 ≤ c.t (Reduction.Blocks.embedEdge H j)
  tracks : Pins.Tracks H B.T c.t (w.variation Z k b)
  anchors : ∀ j, c.z j = j → c.r j ∈ Icc 0 P.t₁
  chosenD : Chosen B (w.q c.slot) H c.π hn hc

def Account (w : Range) (B : ExtendedBackground) (A : ℝ) (k : ℕ)
    (c : Scene H) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :=
  Ledger c.L c.R c.π
    (rates B A (w.lo c.slot) (w.hi c.slot) H c.forest hn hc k)

variable (u : Prepared e B U M d Z D A k b n)
    (x : Data w B U M ε d Z D A k b c hn hc)
    (x' : Data w B U M ε d Z D A k b c hn hc')
    (o : ∀ i ∉ H.verts, history P 0 i = history Q 0 i)
include x

lemma Data.times (j) (h : j ∈ H.edgeSet) : c.t j ≤ P.t₁ := x.allowed.upper (physical x.phys.first).nn j h

include u
theorem Data.edge : Complete H (Pins.actualF (labels hn hc) w.ν) ∧ Sparse H A ε w.α hn hc := by
  obtain ⟨l⟩ := u.pin.lane P x.phys 0 (Nat.zero_le _)
  exact u.bd hn hc H x.phys l x.chosen

include x'
omit u in
lemma Data.pairing : Twin P Q := ⟨hn,physical x.phys.first,physical x'.phys.first⟩

include o
theorem same_dist :
    Pins.actualF (labels hn hc) w.ν = Pins.actualF (labels hn hc') w.ν := by
  exact fixed_F (x.pairing x') o (x.edge u).1 (x'.edge u).1
    (fun j hj => (x.dist j hj).trans (x'.dist j hj).symm)

end Range

end
end CoulombR3.Section3.Coordinates
