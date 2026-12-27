import NewtonI.Rates.Edge
import NewtonI.TV.Proposition

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Rates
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
set_option linter.unusedSectionVars false
variable {i j : Fin A.n} {t u L M N ε γ δ η κ : ℝ}




/-- The integrated force error in (strong) uses the true particle position. -/
def residual (F : NewtonBackground) (x : State n) (i : Fin n) (t : ℝ) :=
  ∫ u in (0:ℝ)..t, acc (evolve u x) i - F.E u (evolve u x i).1

def atTime (F : NewtonBackground) (x : State n) (i : Fin n) (t : ℝ) :=
  phaseError (evolve t x i) (F.Φ t (x i)) + ‖residual F x i t‖

def strongError (F : NewtonBackground) (x : State n) (i : Fin n) :=
  sSup (atTime F x i '' Icc 0 F.T)

def mean (F : NewtonBackground) (x : State n) :=
  (∑ i, strongError F x i ^ 2) / n

def pulse (P : Trial A) (i : Fin A.n) (t : ℝ) :=
  P.deviation i t - (P.P.x i).2

lemma from_acceleration (P : Trial A) (i : Fin A.n) (ht : t ∈ P.P.J) :
    residual A.D.B P.P.x i t = pulse P i t := by
  have hc : ContinuousOn (fun u => acc (P.P.z u) i) P.P.J := by
    simp_rw [acc_eq_sum]
    exact continuousOn_finsetSum _ (fun k _ => P.P.cforce i k)
  have h : residual A.D.B P.P.x i t =
      ∫ u in (0:ℝ)..t, acc (P.P.z u) i - P.P.E i u := by
    apply intervalIntegral.integral_congr
    intro u hu
    dsimp only
    rw [P.P.regular.evolve_eq P.P.size (P.sub_I ht hu)]
  rw [h,intervalIntegral.integral_sub ((hc.mono (P.sub_I ht)).intervalIntegrable)
    ((P.P.cE i).mono (P.sub_I ht)).intervalIntegrable,
    Pair.increment (fun _ hu => (P.P.regular.dv hu i).hasDerivWithinAt) hc ht,P.P.regular.initial,
    pulse,Trial.deviation,V]
  abel

lemma atTime_eq (P : Trial A) (i : Fin A.n) (ht : t ∈ P.P.J) :
    atTime A.D.B P.P.x i t = P.shift i t + P.vs i t + ‖pulse P i t‖ := by
  rw [atTime,from_acceleration P i ht,P.P.regular.evolve_eq P.P.size ht]
  rfl

lemma error_bound {F : NewtonBackground} {x : State n} {j : Fin n}
    (hn : 0 < n) (d : x ∈ domain F.T) (h : ∀ t ∈ Icc 0 F.T, atTime F x j t ≤ M) :
    F.err hn x j ≤ strongError F x j ∧ strongError F x j ≤ M := by
  have a : ∀ y ∈ atTime F x j '' Icc 0 F.T, y ≤ M := by
    rintro _ ⟨s,u,rfl⟩
    exact h s u
  have p (s : Icc 0 F.T) : phaseError (evolve s x j) (F.Φ s (x j)) ≤ strongError F x j :=
    (le_add_of_nonneg_right (norm_nonneg (residual F x j s))).trans
      (le_csSup ⟨M,a⟩ ⟨s,s.property,rfl⟩)
  have l : 0 ≤ strongError F x j :=
    (phaseError_nonneg _ _).trans (p ⟨0,le_rfl,F.hT.le⟩)
  refine ⟨(ContinuousMap.norm_le _ l).mpr ?_,csSup_le
    ((nonempty_Icc.mpr F.hT.le).image _) a⟩
  intro s
  change ‖phaseError (euclidean.symm (path hn F.T j x s))
    (euclidean.symm (euclidean (F.Φ s (x j))))‖ ≤ _
  rw [path_eval hn j d,ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply,
    Real.norm_of_nonneg (phaseError_nonneg _ _)]
  exact p s


end
end NewtonI.Rates


