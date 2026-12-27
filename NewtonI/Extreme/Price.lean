import NewtonI.Extreme.Comparison

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Extreme
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial VP VP.Picard
noncomputable section
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 8192
open scoped NewtonI.Descent
open NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open NewtonI.Tree
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B T b κ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {I : Initial} {ht : 0 < T} {hT : T ≤ I.T₀}

open CoulombR3.Section3.Stop (Decay)
open SimpleGraph
open Physical.Prefix
open NewtonI.Descent (Band bands depth speed Class price tile wheels tick)
open NewtonI.Run (Draw)
variable {r z Qm ρ ξ : ℝ} {e : Physical.Edge A.n}
set_option linter.unusedSectionVars false
variable {i j : Fin A.n} {t u L M N ε γ δ η κ : ℝ}




open NewtonI.Descent (visit_outer visited union_price deep_cost banded)
variable {F : NewtonBackground} {v : Band}

variable {x : State n}

lemma price_tail (F : NewtonBackground) (s : Tuned bg ch Mp C₀ A.n)
    (m : Matches bg A A.n) (hn : 0 < (A.n:ℝ)) (lg : 1 ≤ Real.log A.n)
    (w : SparseWindow bg 1 (pinParam bg 0).chi A.n)
    (hz : 0 < z) (U : Set (State A.n))
    (l : ∀ x ∈ U, ∃ P : Trial A, P.P.x = x ∧ Stop.Usable P ch C₀ C ∧ P.light ∧ P.P.s = A.T) :
    (product F.seedLaw A.n).real (U ∩ high A.T z) ≤ cost F bg err C₀ / z := by
  unfold Extreme.cost
  rcases le_total z (mult bg err * C₀) with h|h
  · exact measureReal_le_one.trans ((one_le_div hz).mpr (h.trans (le_max_left ..)))
  have p := mult_pos bg err
  have v : U ∩ high A.T z ⊆ Extreme.rare A ch C₀ (z/mult bg err) := by
    rintro x ⟨hx,j⟩
    obtain ⟨P,rfl,u,g,t⟩ := l x hx
    exact high_rare s m u g t h j
  have r := (measure_mono v).trans (rare_mass F s m lg hn w (div_pos hz p))
  have a := fee_pos F bg
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top r).trans ?_
  rw [ENNReal.toReal_ofReal (by positivity),div_div_eq_mul_div]
  exact div_le_div_of_nonneg_right (le_max_right ..) hz.le




end
end NewtonI.Extreme
