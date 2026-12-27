import CoulombR3.Section3.StopPressure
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

lemma take_pulse {t b c : ℝ} (f : ℝ → ℝ) (d : s ∈ Icc 0 t) :
    (pulseTimeMeasure t b c f).restrict (Iic s) = pulseTimeMeasure s b c f := by
  have a : Iic s ∩ Icc (-b) 0 = Icc (-b) 0 :=
    inter_eq_self_of_subset_right (fun _ m => m.2.trans d.1)
  have z : Iic s ∩ Ioc 0 t = Ioc 0 s := by ext; simp; grind
  rw [pulseTimeMeasure,pulseTimeMeasure,Measure.restrict_add,Measure.restrict_smul,
    restrict_withDensity measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic,a,z]

namespace Track
variable (l : Track B A P) (m : s ∈ Icc 0 P.t₁)

def slice (l : Track B A P) (m : s ∈ Icc 0 P.t₁) :=
  P.restrict 0 s m.1 ⟨l.zero.le,l.nn⟩ ⟨l.zero.le.trans m.1,m.2⟩

lemma sliced : Track B A (l.slice m) :=
  ⟨⟨rfl,l.size,l.one,l.force,l.bulk,l.speed⟩,l.size3,m.2.trans l.time,l.pos⟩

abbrev part (l : Track B A P) (m : s ∈ Icc 0 P.t₁) (e : LocalEdge P) : LocalEdge (l.slice m) := e

lemma part_labels (j : Sym2 (Fin n)) :
    labels l.size3 (l.sliced m).one j = l.part m (labels l.size3 l.one j) := rfl

lemma part_weight (e : LocalEdge P) : Pins.lawOf B A (l.part m e) =
    (Pins.lawOf B A e).restrict (Iic s) := by
  unfold Pins.lawOf LocalEdge.omega GroupSystem.pulseWeightMeasure
  rw [Measure.restrict_smul,take_pulse _ m]
  rfl

lemma part_d (e : LocalEdge P) : (l.part m e).dStar B.Tbar =
    (e.dStar B.Tbar).restrict (Iic s) := (take_pulse _ m).symm

lemma part_mass (e : LocalEdge P) (E : Set ℝ) :
    (Pins.lawOf B A (l.part m e)).real E = Wt e B.T B.Tbar A E s := by
  rw [l.part_weight m,Measure.real,Measure.restrict_apply' measurableSet_Iic,inter_comm]; rfl

lemma part_D (e : LocalEdge P) (E : Set ℝ) :
    ((l.part m e).dStar B.Tbar).real E = Dt e B.Tbar E s := by
  rw [l.part_d m,Measure.real,Measure.restrict_apply' measurableSet_Iic,inter_comm]; rfl

lemma total_slice (e : LocalEdge P) :
    weight B A (l.part m e) = prefixW e B.T B.Tbar A s := by
  rw [← (l.sliced m).bill]
  unfold Pins.weight
  rw [l.part_mass m,Wt,PrefixMass.mass,inter_univ]
  rfl

end Track

end
end CoulombR3.Section3.Stop
