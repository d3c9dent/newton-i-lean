import CoulombR3.Section3.PlainBorel
import CoulombR3.Section3.CoordinatesRange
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

structure Surveyed (B : ExtendedBackground) (U : Calibration) (r : Coordinates.Range)
    (A d bM : ℝ) (P : X → GroupSystem n) : Prop extends Paths B P where
  pref : ∀ x, r.Prefixes B A (P x)
  tab : ∀ x, Timetable (P x) B U r.base A d bM
  ap : 0 < A

namespace Surveyed
variable (h : Surveyed B U r A d bM P)
include h

lemma along (g : Y → X) (m : Measurable g) : Surveyed B U r A d bM (P ∘ g) :=
  ⟨h.toPaths.along g m, fun _ => h.pref _,fun _ => h.tab _,h.ap⟩

lemma primitive_cont (x : X) (i j : Fin n) :
    ContinuousOn (localPairCorrection B.toVlasovBackground (P x) i j) (Icc 0 (P x).t₁) := by
  obtain ⟨_,_,_,_,_,sys,_⟩ := (h.pref x).first
  rw [sys.2.2.2.1]
  exact (continuousOn_bulkRemainderIntegral sys _ _).sub (continuousOn_bulkRemainderIntegral sys _ _)

lemma isolated (u : Fixed e) :
    Known fun x => (e x).IsolatedAtSpeed B.toVlasovBackground U.ε := by
  let f x t := -(U.ε * (P x).qScale (e x).left (e x).right t)
  let g x t := -‖localPairCorrection B.toVlasovBackground (P x) (e x).left (e x).right t‖
  have cf : ∀ x, ContinuousOn (f x) (Icc 0 (P x).t₁) := by
    intro x
    have l := (P x).qScale_continuousOn (e x).property.2
    rw [GroupSystem.J,(h.flow x).zero] at l
    exact (continuousOn_const.mul l).neg
  have cg : ∀ x, ContinuousOn (g x) (Icc 0 (P x).t₁) :=
    fun x => (h.primitive_cont x _ _).norm.neg
  obtain ⟨i,j,l,r⟩ := u
  have m := minValue_meas measurable_const h.stop h.nn cf (by
    intro t m v
    simp only [f,l,r]
    exact (measurable_const.mul (h.scale i j m v)).neg)
  have p := minValue_meas measurable_const h.stop h.nn cg (by
    intro t m v
    simp only [g,l,r]
    exact (h.correction i j m v).norm.neg)
  apply (Known.le m p).congr
  intro x
  have q := (firstMin_spec (h.nn x) (cf x)).1
  have w := (firstMin_spec (h.nn x) (cg x)).1
  constructor
  · intro c
    exact ⟨_,q.1,fun t ht => neg_le_neg_iff.mp (c.trans (w.2 t ht))⟩
  rintro ⟨t,ht,b⟩
  exact (q.2 t ht).trans (neg_le_neg (b _ w.1))

end Surveyed

end
end CoulombR3.Section3.FirstEquality
