import NewtonI.Extreme.Constant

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

lemma ceiling (F : NewtonBackground) (s : Tuned bg ch Mp C₀ A.n) (m : Matches bg A A.n)
    (u : Stop.Usable P ch C₀ C) (l : P.light) (last : P.P.s = A.T) :
    inverse A.T P.P.x + (vmax A.T P.P.x)^2 ≤ cost F bg err C₀ * P.N^(dg bg err) := by
  have h : 1 ≤ C₀ * P.N^(dg bg err) := one_le_mul_of_one_le_of_one_le
    (by linarith only [s.cutoff]) (Real.one_le_rpow P.one (dg_pos bg h₀).le)
  refine (joint_bound u.stop l last h (aggregate_impact s m u)).trans ?_
  rw [sized u m,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg P.nn.le _)

lemma high_rare (s : Tuned bg ch Mp C₀ A.n) (m : Matches bg A A.n)
    (u : Stop.Usable P ch C₀ C) (l : P.light) (last : P.P.s = A.T)
    (large : mult bg err * C₀ ≤ z) (x : P.P.x ∈ high A.T z) :
    P.P.x ∈ rare A ch C₀ (z/mult bg err) := by
  have p := mult_pos bg err
  have c : C₀ ≤ z/mult bg err := (le_div_iff₀ p).mpr ((mul_comm _ _).le.trans large)
  have r : ∃ e, z/mult bg err < impact P e := by
    by_contra! b
    have h := joint_bound u.stop l last (by linarith only [s.cutoff,c] : 1 ≤ z/mult bg err) b
    rw [sized u m,mul_div_cancel₀ _ p.ne'] at h
    rcases x.2 with v|v
    · linarith only [v,h,sq_nonneg (vmax A.T P.P.x)]
    · linarith only [v,h,inverse_pos last]
  obtain ⟨e,t⟩ := r
  exact ⟨P,⟨u.toPrefixOK,e,expensive s m u (c.trans_lt t),t⟩,rfl⟩



end
end NewtonI.Extreme
