import CoulombR3.Section3.PlainSelectionB
import CoulombR3.Section3.PlainEligible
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

namespace Surveyed
variable (h : Surveyed B U r A d bM P)
include h

variable {H : Full n} {hn : 3 ≤ n} {c : ∀ x, (P x).cls = fun _ => 0}
    {s : X → Pins.Times n}

lemma costB (u : Fixed e) : Measurable fun x => Section3.weight B A (e x) := by
  have w := funext fun x => omega_weight (h.pref x).first (h.tab x).large h.ap (e x)
  rw [← w]
  exact h.price u A

lemma stampB (u : Fixed e) (l : Fin (blockCount n)) :
    Measurable fun x => blockList B.T A (P x) (e x) l := by
  have p : 3 ≤ (n:ℝ) := by exact_mod_cast h.hn
  have z := funext fun x => pin_bin (h.tab x) p (e x) l
  rw [← z]
  exact h.pulseMass u A (s:=fun _ => {y | wordBin B.T p y = l})
    (measurableSet_eq_fun ((bin_law B.hT p).1.comp measurable_snd) measurable_const)

lemma stampedB {D Z : ℝ} (H : Pins.Graphs n) :
    Measurable fun x => weightP ((n:ℝ)^r.ζ) D Z (Real.log n)
      (Section3.total B A (labels hn (c x))) (stamps B A (labels hn (c x))) H := by
  have pos : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  apply weightB _ _ H (Real.rpow_pos_of_pos pos _)
  · intro j m; exact h.costB (fixed_edge hn c m)
  · intro x j _
    unfold Section3.total
    rw [←omega_weight (h.pref x).first (h.tab x).large h.ap]
    exact measureReal_nonneg
  intro j m l; exact h.stampB (fixed_edge hn c m) l

lemma pooledB (D Z ε : ℝ) (I H : Full n) (s : ℕ → ℝ) :
    Known fun x => H ∈ underlying
      (Witness r.K r.g r.R n r.δ r.α ε D Z (actualF (labels hn (c x)) r.ν)
        (Section3.total B A (labels hn (c x))) (weightP ((n:ℝ)^r.ζ) D Z (Real.log n)
          (Section3.total B A (labels hn (c x))) (stamps B A (labels hn (c x)))) I s) := by
  apply witnessB
  · exact h.stampedB
  · exact fun j => h.smallB j
  intro j u
  exact h.costB (fixed_label hn c (SimpleGraph.not_isDiag_of_mem_edgeSet ⊤ u))

end Surveyed

end
end CoulombR3.Section3.FirstEquality
