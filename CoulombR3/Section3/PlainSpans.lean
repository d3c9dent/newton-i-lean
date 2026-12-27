import CoulombR3.Section3.PlainWeights
import CoulombR3.Section3.CoordinatesOptions
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.FirstEquality
open Section1 Section2 SimpleGraph Section2.Sync
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}



open Pins
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {a b : X → ℝ} {f : X → ℝ → ℝ}

open Section2.Particles Diagonal Orbit TreeVolume Repeat
variable {P : X → GroupSystem n} {B : ExtendedBackground} {U : Calibration}
  {p : LocalTestParams} {A d : ℝ} {t : X → ℝ} {j : Sym2 (Fin n)}

variable {e : (x : X) → LocalEdge (P x)}

variable {r : Coordinates.Range} {bM : ℝ}

namespace Surveyed
variable (h : Surveyed B U r A d bM P)
include h

variable {H : Full n} {hn : 3 ≤ n} {c : ∀ x, (P x).cls = fun _ => 0}
    {s : X → Pins.Times n}

open Coordinates Coordinates.Range Coordinates.Replay Reduction.Blocks PinMoment
variable {i : ℕ} {F : SimpleGraph H.verts} {C : Finset (Sym2 H.verts)} {j' : Sym2 H.verts}

lemma spanB (l : loopSet H.coe C) (z : C.Nonempty) :
    Measurable fun x => cycleSpan (PinMoment.clocks B A H hn (c x)) C z := by
  have m (i) (u : i ∈ C) (v : ℝ) :
      Measurable fun x => PinMoment.clocks B A H hn (c x) i v :=
    h.quant (fixed_edge hn c (embedded (edges_iff.mpr (loop_in l u)))) h.ap v
  unfold cycleSpan cycleRight cycleLeft
  apply Measurable.sub
  · apply measurable_of_Iic
    intro a
    exact (Known.each fun i u => Known.le (m i u (3/4)) (measurable_const (a:=a))).congr
      (l:=fun x => cycleRight (PinMoment.clocks B A H hn (c x)) C z ≤ a)
      (fun _ => (Finset.sup'_le_iff z _).symm)
  apply measurable_of_Ici
  intro a
  exact (Known.each fun i u => Known.le (measurable_const (a:=a)) (m i u (1/4))).congr
    (l:=fun x => a ≤ cycleLeft (PinMoment.clocks B A H hn (c x)) C z)
    (fun _ => (Finset.le_inf'_iff z _).symm)

lemma chordB (v : ℝ) (C : Finset (Sym2 H.verts)) (j' : Sym2 H.verts) :
    Known fun x => Chord B A v H hn (c x) C j' := by
  by_cases a : j' ∈ C
  case neg => exact (Known.const False).congr fun _ => (iff_false_intro (fun b => a b.mem)).symm
  by_cases l : loopSet H.coe C
  case neg => exact (Known.const False).congr fun _ => (iff_false_intro (fun b => l b.loop)).symm
  have m (i) (u : i ∈ C) : Measurable fun x => Pins.weight B A (edge H hn (c x) i) :=
    h.price (fixed_edge hn c (embedded (edges_iff.mpr (loop_in l u)))) A
  have heavy := Known.lt (h.number.pow_const (-v)) (m j' a)
  have least : Known fun x => ∀ i ∈ C, i ≠ j' →
      Pins.weight B A (edge H hn (c x) j') ≤ Pins.weight B A (edge H hn (c x) i) :=
    Known.each fun i u => (Known.const _).imp (Known.le (m j' a) (m i u))
  have span := Known.le ((h.spanB (c:=c) (hn:=hn) l ⟨_,a⟩).mul (m j' a)) (h.number.pow_const (-2*v))
  exact (heavy.both (least.both span)).congr fun _ =>
    ⟨fun t => ⟨a,l,t.1,t.2.1,t.2.2⟩,fun t => ⟨t.heavy,t.least,t.span⟩⟩

lemma rateB (F : SimpleGraph H.verts) (k i j : ℕ) (e : Sym2 H.verts) :
    Known fun x => (r.price B A k i H F hn (c x)).chord j e :=
  Known.some fun C => (h.chordB _ C e).both (Known.const _)

end Surveyed

end
end CoulombR3.Section3.FirstEquality
