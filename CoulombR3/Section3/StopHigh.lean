import CoulombR3.Section3.StopDecay
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Stop
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}



open Section2.Particles Orbit Diagonal
variable {P : GroupSystem n} {r : Coordinates.Range} {B : ExtendedBackground}
  {A D₀ Z : ℝ} {H : Full n} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0}
  {f : Sym2 (Fin n) → LocalEdge P} {M₀ : ℕ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine

open Repeat
variable {p : LocalTestParams} {y : State n}

open PrefixMass
variable {s t : ℝ} {e : LocalEdge P}

open TreeVolume
variable {b β γ c : ℝ}

variable {u v : ∀ n : ℕ, State n → Prop}

def High (B : ExtendedBackground) (u : ∀ n : ℕ, State n → Prop) :=
  Decay (fun n => samples B (Fin n) {y | ¬u n y})

namespace High

lemma limit (h : High B u) : Tendsto (fun n => samples B (Fin n) {y | ¬u n y}) atTop (𝓝 0) :=
  Decay.limit h

lemma both (h : High B u) (g : High B v) : High B fun n y => u n y ∧ v n y := by
  unfold High at *
  refine (h.add g).mono (Eventually.of_forall fun n => ?_)
  exact (measure_mono (show {y | ¬(u n y ∧ v n y)} ⊆ {y | ¬u n y} ∪ {y | ¬v n y} by
    simp only [subset_def,mem_ofPred_eq,mem_union]; tauto)).trans (measure_union_le _ _)

lemma mono (h : High B u) (f : ∀ᶠ n : ℕ in atTop, ∀ y, u n y → v n y) : High B v := by
  unfold High at *
  refine h.mono ?_
  filter_upwards [f] with n a
  exact measure_mono fun y z g => z (a y g)

lemma realBound {f : ℕ → ℝ} (a : Decay (fun n => ENNReal.ofReal (f n)))
    (g : ∀ᶠ n : ℕ in atTop, (samples B (Fin n)).real {y | ¬u n y} ≤ f n) : High B u := by
  refine a.mono ?_
  filter_upwards [g] with n h
  exact (ofReal_measureReal (measure_ne_top _ _)).ge.trans (ENNReal.ofReal_le_ofReal h)

lemma success {f : ℕ → ℝ} (a : Decay (fun n => ENNReal.ofReal (f n)))
    (g : ∀ᶠ n : ℕ in atTop, ∃ E, MeasurableSet E ∧
      1 - f n ≤ (samples B (Fin n)).real E ∧ ∀ y ∈ E, u n y) : High B u := by
  apply realBound a
  filter_upwards [g] with n w
  obtain ⟨E,m,b,t⟩ := w
  apply (measureReal_mono (show {y | ¬u n y} ⊆ Eᶜ from fun y z l => z (t y l))).trans
  rw [probReal_compl_eq_one_sub m]
  linarith

def domain (B : ExtendedBackground) (u : ∀ n : ℕ, State n → Prop) (n : ℕ) :=
  (toMeasurable (samples B (Fin n)) {y | ¬u n y})ᶜ

lemma dom_meas : MeasurableSet (domain B u n) := (measurableSet_toMeasurable _ _).compl

lemma valid (v : y ∈ domain B u n) : u n y :=
  by_contra fun h => v (subset_toMeasurable _ _ h)

lemma full (h : High B u) : High B fun n y => y ∈ domain B u n := by
  unfold High domain
  simp only [mem_compl_iff,not_not,ofPred_mem_eq,measure_toMeasurable]
  exact h

end High

end
end CoulombR3.Section3.Stop
