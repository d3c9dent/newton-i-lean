import NewtonI.Extreme.Velocity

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

def mult (bg : Physical.Background) (err : ℝ) := factor (speedLimit (K0 bg err) bg.M bg.H bg.E)
def cost (F : NewtonBackground) (bg : Physical.Background) (err C₀ : ℝ) :=
  max (mult bg err*C₀) (4*fee F bg*mult bg err)

lemma mult_pos (bg : Physical.Background) (err : ℝ) : 0 < mult bg err := factor_pos _

lemma cost_pos (F : NewtonBackground) (bg : Physical.Background) (err C₀ : ℝ) :
    0 < cost F bg err C₀ :=
  lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) (fee_pos _ _)) (mult_pos _ _)) (le_max_right ..)

lemma dg_small (bg : Physical.Background) (h₀ : 0 < err) : dg bg err < err/2 := by
  have b := kappa_beta bg h₀
  unfold beta at b
  linarith only [h₀,dg_df bg h₀,df_le_kappa bg h₀,b,eps_err bg h₀,four_gamma bg h₀]

lemma sized (s : Stop.Usable P ch C₀ C) (m : Matches bg A A.n) :
    factor P.Cvel = mult bg err := by
  rw [Cvel,s.choice,m.2.2.2.1,m.2.2.1,m.2.2.2.2.1]
  rfl

end
end NewtonI.Extreme
