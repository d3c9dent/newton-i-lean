import CoulombR3.Section3.PlainExceptions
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

lemma cutB (m : j ∈ H.edgeSet) (mt : Measurable t)
    (k : ℕ) (v : Pins.Request n) (z : j ∈ v.prescribed → MeasurableSet (v.target j)) :
    Known fun x => t x ∈ Pins.cut B U r.base A bM (labels hn (c x)) H k r.ν v j := by
  let e x := labels hn (c x) j
  have u : Fixed e := fixed_edge hn c m
  have w : Known fun x => t x ∈ (univ : Set ℝ) := Known.const True
  unfold Pins.cut restricted
  refine Known.both ?_ ?_
  · by_cases l : j ∈ v.prescribed
    · simp only [ite_eq_left l]
      exact mt (z l)
    simp only [ite_eq_right l]
    have g : Known fun x => governed B U r.base (labels hn (c x)) H k v j :=
      (Known.const _).both ((Known.const _).both (h.weakB u))
    exact g.branch (t:=t) (g:=fun x => mid B A (e x)) (f:=fun _ => univ) (h.midB u mt) w
  exact (h.enforcedB u _ _).branch (t:=t) (g:=fun x => centralBand B U (e x) bM)
    (f:=fun _ => univ) (h.centralB u mt measurable_const) w

lemma eligibleB (H : Full n) (ms : Measurable s) (Z : ℝ) (k b : ℕ) (v : Pins.Request n)
    (z : ∀ j ∈ H.edgeSet, j ∈ v.prescribed → MeasurableSet (v.target j)) :
    Known fun x => s x ∈ Pins.eligible B U r.base A d bM (labels hn (c x)) H
      (by exact_mod_cast hn) Z r.g k b r.ν v := by
  unfold Pins.eligible admissible
  simp only [mem_ofPred_eq,comp_apply]
  refine Known.both (Known.each ?_) (ms (accurate_meas H B.hT _ _ _))
  intro j m
  have w := (measurable_pi_apply j).comp ms
  exact (h.cutB m w k v (z j m)).both (h.exceptionsB (fixed_edge hn c m) w).neg

lemma gapB (H : Full n) (i : ℕ) :
    Known fun x => Gap H (fun j => (labels hn (c x) j).initialScale) (P x).N r.ν i := by
  unfold Gap
  apply Known.each
  intro j m
  have w := h.scale_init (fixed_edge hn c m)
  exact (Known.le w (h.number.pow_const _)).either (Known.le (h.number.pow_const _) w)

lemma smallB (j : Sym2 (Fin n)) :
    Known fun x => j ∈ actualF (labels hn (c x)) r.ν := by
  simp only [actualF,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases l : j.IsDiag
  · simp only [l,not_true,false_and]; exact Known.const _
  exact (Known.const _).both (Known.le (h.scale_init (fixed_label hn c l)) (h.number.pow_const _))

end Surveyed

end
end CoulombR3.Section3.FirstEquality
