import CoulombR3.Section3.PlainBandData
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

lemma domainB (u : Fixed e) (mt : Measurable t) :
    Known fun x => t x ∈ Pins.domain B (e x) :=
  (Known.le (h.initial_band u).neg mt).both (Known.le mt h.stop)

lemma pointB (u : Fixed e) (mt : Measurable t) :
    Known fun x => t x ∈ pointFailure B A d (e x) :=
  Known.lt ((h.number.pow_const (-1/2+d)).mul ((h.price u A).pow_const (-1/2:ℝ))) (h.caliper u mt)

lemma exceptionsB (u : Fixed e) (mt : Measurable t) :
    Known fun x => t x ∈ exceptions B U r.base A d (e x) := by
  have z : Known fun x => t x ∈ (∅ : Set ℝ) := Known.const False
  have v := h.centralB u mt (h.number.pow_const d)
  have p := h.recentWindow u mt
  unfold exceptions
  refine (((h.domainB u mt).neg.either (h.pointB u mt)).either ?_).either ?_
  · exact (h.centredB u).branch (t:=t) (g:=fun x => (centralBand B U (e x) ((P x).N^d))ᶜ)
      (f:=fun _ => ∅) v.neg z
  · exact (h.recentB u).branch (t:=t) (g:=fun x => (recentBand B A (e x))ᶜ)
      (f:=fun _ => ∅) p.neg z

lemma midB (u : Fixed e) (mt : Measurable t) :
    Known fun x => t x ∈ mid B A (e x) :=
  (Known.le (h.quant u h.ap _) mt).both (Known.le mt (h.quant u h.ap _))

lemma weakB (u : Fixed e) : Known fun x => weak B U r.base (e x) :=
  (h.isolated u).neg.both (Known.le (h.dprice u) (h.number.pow_const _))

lemma enforcedB (u : Fixed e) (ν : ℝ) (pr : Prop) :
    Known fun x => enforced B U A (e x) ν pr :=
  (h.centredB u).both ((Known.const pr).either
    ((Known.lt (h.number.pow_const _) (h.price u A)).either (Known.le (h.number.pow_const _) (h.theta u))))
end Surveyed

end
end CoulombR3.Section3.FirstEquality
