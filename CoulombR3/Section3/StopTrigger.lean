import CoulombR3.Section3.StopNeighbors
import CoulombR3.Section3.StopBefore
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

open Repeat
variable {p : LocalTestParams} {y : State n}

def fires (r : Coordinates.Range) (B : ExtendedBackground) (A D Z : ℝ)
    (hn : 3 ≤ n) {P : GroupSystem n} (hc : P.cls = fun _ => 0) (s : ℝ) :=
  rankHit r B A D Z hn hc s ∨ loops r B A (labels hn hc) s ∨ localHit r B A P s

section

open Section2.Particles Orbit Diagonal Repeat PrefixMass
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {P : X → GroupSystem n} {B : ExtendedBackground} {A D₀ Z : ℝ}
    {p : LocalTestParams} {r : Coordinates.Range}
    {e : (x : X) → LocalEdge (P x)} {t : X → ℝ} {j : Sym2 (Fin n)}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine

namespace Family
variable (h : Family B A P)
include h

lemma interval (p : LocalTestParams) :
    Detect B.T fun x s => ∃ e : LocalEdge (P x), intervalHit B p A e s := by
  let c x := (h.flow x).one
  have u (a : Pairs n) : Detect B.T fun x => intervalHit B p A (asEdge (c x) a) := by
    refine ((Detect.known (Known.le (h.number.pow_const (-(1/3:ℝ)+p.nu))
      (h.scale_init (fixed_pair c a)))).both ((h.low p c a).le (Gauge.const 0))).congr ?_
    exact fun x t m => ((h.track x).interval_iff p _ m.2).symm
  refine (Detect.some u).congr ?_
  intro x s _
  constructor
  · rintro ⟨a,v⟩; exact ⟨_,v⟩
  rintro ⟨e,v⟩
  exact ⟨⟨e.val,e.property.1⟩,v⟩

lemma local_detect (r : Coordinates.Range) :
    Detect B.T fun x => localHit r B A (P x) :=
  Detect.any fun i _ => (h.pair_hit (r.q i)).either (h.interval _)

lemma first (r : Coordinates.Range) (D Z : ℝ) (hn : 3 ≤ n) :
    ∃ τ : X → ℝ, Measurable τ ∧
    ∀ x, First (fires r B A D Z hn (h.flow x).one) B.T (τ x) :=
  ((h.rankHit r D Z hn _).either ((h.loopHit r).either (h.local_detect r))).first B.hT.le

end Family
end

end
end CoulombR3.Section3.Stop
