import CoulombR3.Section3.StopPositive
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

def trial (B : ExtendedBackground) (n : ℕ) : CharacteristicSample B.toVlasovBackground n (State n) where
  P := samples B (Fin n)
  hP := prob ..
  Z i y := y i
  hZ_meas := measurable_pi_apply
  hZ_iIndep := by
    have : IsProbabilityMeasure (phaseDensity (B.f 0)) := B.hf_prob _ ⟨le_rfl,B.hT.le⟩
    exact ProbabilityTheory.iIndepFun_pi (μ:=fun _ : Fin n => phaseDensity (B.f 0))
      (X:=fun _ => id) (fun _ => measurable_id.aemeasurable)
  hZ_law i := by
    have : IsProbabilityMeasure (phaseDensity (B.f 0)) := B.hf_prob _ ⟨le_rfl,B.hT.le⟩
    exact (measurePreserving_eval (fun _ : Fin n => phaseDensity (B.f 0)) i).map_eq

def IsOrbit (B : ExtendedBackground) (y : State n) (s : ℝ) (P : GroupSystem n) :=
  IsPhysicalSystem B.toVlasovBackground (trial B n) y s P

namespace IsOrbit
variable (h : IsOrbit B y s P)
include h
lemma track (hn : 3 ≤ n) (a : 0 < A) : Track B A P := by
  obtain ⟨_,t,z,f,u,_,o,g,b,_,v,_⟩ := h
  exact ⟨⟨z,u,o,g,b,v⟩,hn,f.le.trans t,a⟩

lemma finish : P.t₁ = s := h.2.2.2.1
lemma input : history P 0 = y := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,e,f⟩ := h
  exact funext fun i => Prod.ext (e i) (f i)
lemma prefix_orbit (l : Track B A P) (m : t ∈ Icc 0 P.t₁) : IsOrbit B y t (l.slice m) := by
  obtain ⟨_,_,_,_,u,x,o,g,b,d,v,e,f⟩ := h
  exact ⟨m.1,m.2.trans l.time,rfl,rfl,u,x,o,g,b,d,v,e,f⟩
end IsOrbit

def apart (y : State n) := ∀ i j, i ≠ j → 1/(n:ℝ) ≤ ‖(y i).1 - (y j).1‖
def probed (B : ExtendedBackground) (β γ c : ℝ) (y : State n) :=
  probeGood (trial B n) (bulkKStar β) c (dyadicScaleCount n γ) (dyadicScaleList n γ) y
def packed (B : ExtendedBackground) (A C : ℝ) (M₀ : ℕ) (y : State n) :=
  ∀ {s : ℝ} {P : GroupSystem n}, IsOrbit B y s P →
    bulkArmCondition P B.T A ⌊probeLog n⌋₊ C →
    FanExtendedTree (bulkWeight P B.T A) (bulkWeight_symm P B.T A) ((n:ℝ)^(2:ℝ)) →
    FanPathBound (presentGraph P B.T A) M₀

end
end CoulombR3.Section3.Stop
