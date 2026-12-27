import NewtonI.Extreme.Price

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

open NewtonI.Rates (success Good active)
variable {d : Draw I ht hT ch Mp C₀ C D n}

lemma alive (d : Draw I ht hT ch Mp C₀ C D n) (x : State d.A.n)
    (m : x ∈ success d) (li : Occupation.Light (qChoice bg err h₀) n) :
    (d.X x).light := by
  rw [Trial.light,(active m).2.1.choice]
  exact d.size.symm ▸ li

lemma at_pressure (d : Draw I ht hT ch Mp C₀ C D n) (x : State d.A.n)
    (m : x ∈ success d) (li : Occupation.Light (qChoice bg err h₀) n) :
    inverse T x + (vmax T x)^2 ≤ cost (I.ref ht hT) bg err C₀ * (d.A.n:ℝ)^(dg bg err) := by
  obtain ⟨e,u,_,r⟩ := active m
  have h := ceiling (I.ref ht hT) d.chart.tuned d.chart.matched u (alive d x m li) r
  have eT : d.A.T = T := congrArg NewtonBackground.T d.field
  rw [e,eT] at h
  exact h

lemma for_all_z (d : Draw I ht hT ch Mp C₀ C D n)
    (li : Occupation.Light (qChoice bg err h₀) n)
    (lg : 1 ≤ Real.log n) (hn : 0 < (n:ℝ))
    (w : SparseWindow bg 1 (pinParam bg 0).chi n) :
    ∀ z > 0, (I.iid d.A.n).real (success d ∩ high T z) ≤ cost (I.ref ht hT) bg err C₀ / z := by
  intro z hz
  have h : ∀ x ∈ success d, ∃ P : Trial d.A,
      P.P.x = x ∧ Stop.Usable P ch C₀ C ∧ P.light ∧ P.P.s = d.A.T := by
    intro x m
    obtain ⟨e,u,_,r⟩ := active m
    exact ⟨_,e,u,alive d x m li,r⟩
  have q := price_tail (I.ref ht hT) d.chart.tuned d.chart.matched
    (by rwa [d.size]) (by rwa [d.size]) (by rwa [d.size]) hz (success d) h
  have eT : d.A.T = T := congrArg NewtonBackground.T d.field
  rw [I.seed_eq ht hT,eT] at q
  exact q

def peak (T : ℝ) (ε : ℝ) (x : State n) :=
  inverse T x + (vmax T x)^2 ≤ (n:ℝ)^ε

theorem large (I : Initial) (ht : 0 < T) (hT : T ≤ I.T₀)
    (ch : FixedChoice bg err h₀) (le : err ≤ ε) (Mp : ℕ) (C₀ C D : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ d : Draw I ht hT ch Mp C₀ C D n,
      (∀ x ∈ success d, inverse T x + (vmax T x)^2 ≤
         cost (I.ref ht hT) bg err C₀ * (d.A.n:ℝ)^(dg bg err) ∧ peak T ε x) ∧
      ∀ z > 0, (I.iid d.A.n).real (success d ∩ high T z) ≤ cost (I.ref ht hT) bg err C₀ / z := by
  have r : 0 < ε - dg bg err := by linarith only [dg_small bg h₀,h₀,le]
  have grow := ((tendsto_rpow_atTop r).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (cost (I.ref ht hT) bg err C₀)
  filter_upwards [grow,Occupation.light_eventual _ ch.hFits,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (0:ℝ)),
    sparse_window bg (show (0:ℝ) ≤ 1 by norm_num)] with n l a g p w
  intro d
  refine ⟨fun x m => ⟨at_pressure d x m a,(at_pressure d x m a).trans ?_⟩,for_all_z d a g p w⟩
  rw [d.size]
  refine (mul_le_mul_of_nonneg_right l (by positivity)).trans_eq ?_
  change (n:ℝ)^(ε-dg bg err)*(n:ℝ)^(dg bg err) = (n:ℝ)^ε
  rw [← Real.rpow_add p,sub_add_cancel]


end
end NewtonI.Extreme
