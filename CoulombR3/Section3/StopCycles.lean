import CoulombR3.Section3.StopRanks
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

open PrefixMass
variable {s t : ℝ} {e : LocalEdge P}

def quantAt (B : ExtendedBackground) (A : ℝ) (f : Sym2 (Fin n) → LocalEdge P) (s : ℝ) :=
  fun j => edgeQ (f j) B.T B.Tbar A s

def loopAt (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ)
    (f : Sym2 (Fin n) → LocalEdge P) (i j : ℕ) (s : ℝ) :=
  Test (· ≤ ·) ⊤ (quantAt B A f s) (money B A f s) (Sync.size r.g (r.hi i j))
    ((n:ℝ)^(-r.lo i j)) ((n:ℝ)^(r.hi i j)) ((n:ℝ)^(-(2*r.lo i j)))

def loops (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ)
    (f : Sym2 (Fin n) → LocalEdge P) (s : ℝ) :=
  ∃ i ∈ Finset.range (r.g+1), ∃ j ∈ Finset.range r.J, loopAt r B A f i j s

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

lemma span (C : Finset (Sym2 (Fin n))) (z : C.Nonempty)
    (u : ∀ j ∈ C, ¬j.IsDiag) :
    Gauge B.T fun x t => cycleSpan (quantAt B A (labels hn (c x)) t) C z *
      cycleMinWeight (money B A (labels hn (c x)) t) C z := by
  let f := fun j (b : ℝ) x (t : ℝ) => edgeQ (labels hn (c x) j) B.T B.Tbar A t b
  have m (j) (a : j ∈ C) (b) : Gauge B.T (f j b) := h.quantG (fixed_label hn c (u j a)) b
  exact ((Gauge.sup (u:=fun j => f j (3/4)) z (fun j a => m j a _)).sub
    (Gauge.inf (u:=fun j => f j (1/4)) z (fun j a => m j a _))).mul
    (Gauge.inf (u:=fun j x => prefixW (labels hn (c x) j) B.T B.Tbar A)
      z (fun j a => h.moneyG (fixed_label hn c (u j a))))

lemma cycle (k : ℕ) (a b ε : ℝ) :
    Detect B.T fun x t => Test (· ≤ ·) ⊤ (quantAt B A (labels hn (c x)) t)
      (money B A (labels hn (c x)) t) k a b ε := by
  unfold Test
  apply Detect.take
  intro C l
  have u : ∀ j ∈ C, ¬j.IsDiag :=
    fun _ m => not_isDiag_of_mem_edgeSet ⊤ (PinMoment.loop_in l m)
  have z : C.Nonempty := Finset.card_pos.mp (by have := loop_card l; omega)
  simp only [exists_prop_of_true z]
  refine ((Gauge.const _).le (h.span C z u)).both (Detect.either ?_ ?_)
  · refine (Detect.const _).both (Detect.each fun i m => ?_)
    exact (Gauge.const _).le (h.moneyG (fixed_label hn c (u i m)))
  apply Detect.some
  intro H
  refine (Detect.const _).both ((Detect.const _).both ((Detect.const _).both ((Detect.const _).both ?_)))
  let E := H.edgeSet.toFinite.toFinset
  have v := Detect.each (D:=E) (r:=fun i x t => a ≤ money B A (labels hn (c x)) t i)
    (fun i m => (Gauge.const _).le (h.moneyG (fixed_edge hn c ((Set.Finite.mem_toFinset _).mp m))))
  exact v.congr fun _ _ _ => by simp only [E,Set.Finite.mem_toFinset]

lemma loopHit (r : Coordinates.Range) :
    Detect B.T fun x => loops r B A (labels hn (c x)) :=
  Detect.any fun _ _ => Detect.any fun _ _ => h.cycle _ _ _ _

end Family

end
end CoulombR3.Section3.Stop
