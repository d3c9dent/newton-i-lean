import CoulombR3.Section3.PlainIsolation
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

lemma bandData (u : Fixed e) :
    Measurable (fun x => U.centre B (e x)) ∧
    Measurable (fun x => U.radiusAt B (e x)) ∧
    Measurable (fun x => U.width B (e x)) := by
  let S := {x | (e x).IsolatedAtSpeed B.toVlasovBackground U.ε}
  have ms : MeasurableSet S := h.isolated u
  let f x := earliest (e x)
  let g x := (P x).r (e x).left (e x).right (f x)
  have mf : Measurable (S.indicator f) := (h.tau u).indicator ms
  have mg : Measurable (S.indicator g) := (h.at_tau u).indicator ms
  have eq : ∀ x, U.centre B (e x) = S.indicator f x ∧
      U.radiusAt B (e x) = S.indicator g x ∧
      U.width B (e x) = S.indicator g x / (e x).initialScale := by
    intro x
    unfold Calibration.centre Calibration.radiusAt Calibration.width
    cases z : U.peak B (e x) with
    | some F =>
      have v : x ∈ S := ((h.tab x).peak _).mp ⟨_,z⟩
      simp only [Option.elim_some,PulseProfile.h,PulseProfile.p,U.peak_first z,(U.peak_fits z).1,
        indicator_of_mem v,f,g,and_self]
    | none =>
      have v : x ∉ S := fun m => by
        obtain ⟨F,t⟩ := ((h.tab x).peak _).mpr m
        simp [z] at t
      simp [indicator_of_notMem v]
  rw [funext (fun x => (eq x).1),funext (fun x => (eq x).2.1),funext (fun x => (eq x).2.2)]
  exact ⟨mf,mg,mg.div (h.scale_init u)⟩

lemma theta (u : Fixed e) : Measurable fun x => U.angle B (e x) :=
  measurable_const.div ((h.number.mul (h.bandData u).2.1).mul ((h.scale_init u).pow_const (2:ℕ)))

lemma centredB (u : Fixed e) : Known fun x => centred B U A (e x) :=
  (h.isolated u).both (Known.le (h.number.pow_const _) (h.price u A))

lemma recentB (u : Fixed e) : Known fun x => recent B U r.base (e x) :=
  (h.isolated u).neg.both (Known.lt (h.number.pow_const _) (h.dprice u))

lemma centralB (u : Fixed e) (mt : Measurable t) (ma : Measurable a) :
    Known fun x => t x ∈ centralBand B U (e x) (a x) :=
  Known.le (mt.sub (h.bandData u).1).abs (ma.mul (h.bandData u).2.2)

lemma recentWindow (u : Fixed e) (mt : Measurable t) :
    Known fun x => t x ∈ recentBand B A (e x) :=
  let v := h.location_meas u h.ap
  (Known.le (v.sub (h.number.pow_const _)) mt).both (Known.le mt (v.add (h.number.pow_const _)))
end Surveyed

end
end CoulombR3.Section3.FirstEquality
