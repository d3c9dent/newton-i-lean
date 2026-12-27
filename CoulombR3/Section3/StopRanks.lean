import CoulombR3.Section3.StopFamily
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Stop
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}



open Section2.Particles Orbit Diagonal Repeat PrefixMass
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {P : X → GroupSystem n} {B : ExtendedBackground} {A D₀ Z : ℝ}
    {p : LocalTestParams} {r : Coordinates.Range}
    {e : (x : X) → LocalEdge (P x)} {t : X → ℝ} {j : Sym2 (Fin n)}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine

namespace Family
variable (h : Family B A P)
include h

variable {hn : 3 ≤ n} {c : ∀ x, (P x).cls = fun _ => 0}

lemma small (v : ℕ → ℝ) (j : Sym2 (Fin n)) :
    Known fun x => j ∈ Pins.actualF (labels hn (c x)) v := by
  simp only [Pins.actualF,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases l : j.IsDiag
  · simp only [l,not_true,false_and]; exact Known.const _
  exact (Known.const _).both (Known.le (h.scale_init (fixed_label hn c l)) (h.number.pow_const _))

lemma price (r : Coordinates.Range) (D Z : ℝ) (H : Pins.Graphs n) (mt : Measurable t) :
    Measurable fun x => listPrice r B A D Z hn (labels hn (c x)) (t x) H := by
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  unfold listPrice
  apply weightB _ _ H (Real.rpow_pos_of_pos np _)
  · intro j m
    exact h.cdf (fixed_edge hn c m) A mt
  · exact fun _ _ _ => measureReal_nonneg
  intro j m i
  exact h.pulseMass (fixed_edge hn c m) A
    (s:=fun x => Iic (t x) ∩ {y | wordBin B.T (by exact_mod_cast hn : 3 ≤ (n:ℝ)) y = i})
    ((measurableSet_le measurable_snd (mt.comp measurable_fst)).inter
      (measurableSet_eq_fun ((bin_law B.hT (by exact_mod_cast hn : 3 ≤ (n:ℝ))).1.comp measurable_snd) measurable_const))

lemma rank (r : Coordinates.Range) (D Z : ℝ) (g : ℕ) :
    Gauge B.T fun x => sumAt r B A D Z hn (labels hn (c x)) g := by
  constructor
  · intro x
    rw [←h.end_eq x]
    exact (h.track x).continuous_sum r D Z (labels hn (c x)) g
  intro t mt _
  exact rankB _ _ (fun H => h.price r D Z H mt) (h.small _) g

end Family

def rankHit (r : Coordinates.Range) (B : ExtendedBackground) (A D Z : ℝ)
    (hn : 3 ≤ n) {P : GroupSystem n} (hc : P.cls = fun _ => 0) (s : ℝ) :=
  ∃ g ∈ Finset.range (r.R+1), boundAt r n g ≤ sumAt r B A D Z hn (labels hn hc) g s

lemma Family.rankHit (h : Family B A P) (r : Coordinates.Range) (D Z : ℝ)
    (hn : 3 ≤ n) (c : ∀ x, (P x).cls = fun _ => 0) :
    Detect B.T fun x => rankHit r B A D Z hn (c x) :=
  Detect.any fun g _ => (Gauge.const _).le (h.rank (c:=c) (hn:=hn) r D Z g)

end
end CoulombR3.Section3.Stop
