import CoulombR3.Section3.StopGoodStart
import CoulombR3.Section3.StopRestrict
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

def cycleEnd (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ)
    (f : Sym2 (Fin n) → LocalEdge P) (i j : ℕ) :=
  Test (· ≤ ·) ⊤ (qtime B A f) (Section3.total B A f) (Sync.size r.g (r.hi i j))
    (P.N^(-r.lo i j)) (P.N^(r.hi i j)) (P.N^(-(2*r.lo i j)))

def alert (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ) (hn : 3 ≤ n)
    {P : GroupSystem n} (hc : P.cls = fun _ => 0) :=
  (∃ i ≤ r.g, ∃ j < r.J, cycleEnd r B A (labels hn hc) i j) ∨ localHit r B A P P.t₁

def equal (r : Coordinates.Range) (B : ExtendedBackground) (A D Z : ℝ) (hn : 3 ≤ n)
    {P : GroupSystem n} (hc : P.cls = fun _ => 0) :=
  ∃ g ∈ Finset.range (5*r.K), Equality r B A D Z (labels hn hc) g

namespace Track
variable (l : Track B A P) (m : s ∈ Icc 0 P.t₁)

lemma weak_cycle (i j : ℕ) :
    cycleEnd r B A (labels l.size3 (l.sliced m).one) i j ↔
    loopAt r B A (labels l.size3 l.one) i j s := by
  let f := labels l.size3 l.one
  have u : Section3.total B A (labels l.size3 (l.sliced m).one) = money B A f s :=
    funext fun _ => l.total_slice m _
  have q : qtime B A (labels l.size3 (l.sliced m).one) = quantAt B A f s :=
    funext fun _ => l.quantile m _
  unfold cycleEnd; rw [u,q,(l.sliced m).size]; rfl

lemma weak_iff :
    alert r B A l.size3 (l.sliced m).one ↔
    loops r B A (labels l.size3 l.one) s ∨ localHit r B A P s := by
  unfold alert loops localHit
  apply or_congr
  · simp only [Finset.mem_range,Nat.lt_succ_iff,l.weak_cycle m]
  exact exists_congr fun i => and_congr_right fun _ => l.local_slice m le_rfl _

lemma acted (u : control r B A D₀ Z (labels l.size3 (l.sliced m).one))
    (d : StrictTop r B A D₀ Z (labels l.size3 (l.sliced m).one)) :
    fires r B A D₀ Z l.size3 l.one s ↔
    equal r B A D₀ Z l.size3 (l.sliced m).one ∨ alert r B A l.size3 (l.sliced m).one := by
  unfold fires; rw [l.weak_iff m]
  apply or_congr_left
  refine ⟨l.at_rank m _ _ _ u d,?_⟩
  rintro ⟨g,v,w⟩
  refine ⟨g,Finset.mem_range.mpr (Nat.lt_succ_of_le (first_limit r (Finset.mem_range.mp v)).2),?_⟩
  rw [l.posted m]; exact w.ge

end Track

end
end CoulombR3.Section3.Stop
