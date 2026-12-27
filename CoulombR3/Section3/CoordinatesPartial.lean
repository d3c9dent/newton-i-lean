import CoulombR3.Section3.CoordinatesAdmissible
import CoulombR3.Section3.MomentShared
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D : ℝ} {k i j b : ℕ} {t : Pins.Times n} {r : Pins.Request n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
attribute [local irreducible] wide levels fine size

namespace Range
variable {w : Range} {ε : ℝ}

variable {c : Scene H} {e : w.Tiny ε}


def Extension (w : Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (M d A : ℝ) (k i : ℕ) (t : Pins.Times n) (S : Set (Sym2 (Fin n)))
    (H : Full n) (f : Sym2 (Fin n) → LocalEdge P) :=
  ∃ u, Admissible w B U M d A k i u S H f ∧ EqOn u t S ∧
    ∀ j ∈ H.edgeSet, -1 ≤ t j → u j = t j

variable {S : Set (Sym2 (Fin n))} {f : Sym2 (Fin n) → LocalEdge P}

lemma Admissible.extends_all (a : Admissible w B U M d A k i t S H f) :
    Extension w B U M d A k i t S H f :=
  ⟨t,a,fun _ _ => rfl,fun _ _ _ => rfl⟩

lemma Admissible.lower (a : Admissible w B U M d A k i t S H f) (j) (m : j ∈ H.edgeSet) :
    -1 ≤ t j :=
  le_trans (neg_le_neg ((min_le_left ..).trans (B.hTbar_le.trans B.hT_le_one))) (a.time j m).1.1

lemma Extension.upper (a : Extension w B U M d A k i t S H f) (p : 0 ≤ P.t₁)
    (j) (m : j ∈ H.edgeSet) : t j ≤ P.t₁ := by
  rcases le_total (-1) (t j) with h|h
  · obtain ⟨u,a,_,e⟩ := a
    rw [← e j m h]
    exact (a.time j m).1.2
  linarith

end Range
end
end CoulombR3.Section3.Coordinates
