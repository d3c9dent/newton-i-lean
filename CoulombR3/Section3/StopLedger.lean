import CoulombR3.Section3.StopIdentities
import CoulombR3.Section3.StopContinuous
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

def money (B : ExtendedBackground) (A : ℝ) (f : Sym2 (Fin n) → LocalEdge P) (s : ℝ) :=
  fun j => prefixW (f j) B.T B.Tbar A s

def blocks (B : ExtendedBackground) (A : ℝ) (hn : 3 ≤ n)
    (f : Sym2 (Fin n) → LocalEdge P) (s : ℝ) (j : Sym2 (Fin n))
    (i : Fin (blockCount n)) :=
  Wt (f j) B.T B.Tbar A {t | wordBin B.T (by exact_mod_cast hn) t = i} s

def listPrice (r : Coordinates.Range) (B : ExtendedBackground) (A D Z : ℝ)
    (hn : 3 ≤ n) (f : Sym2 (Fin n) → LocalEdge P) (s : ℝ) : Pins.Graphs n → ℝ :=
  weightP ((n:ℝ)^r.ζ) D Z (Real.log n) (money B A f s) (blocks B A hn f s)

def sumAt (r : Coordinates.Range) (B : ExtendedBackground) (A D Z : ℝ)
    (hn : 3 ≤ n) (f : Sym2 (Fin n) → LocalEdge P) (g : ℕ) (s : ℝ) :=
  rankSum (Pins.actualF f r.ν) (listPrice r B A D Z hn f s) g

namespace Track
variable (l : Track B A P) (m : s ∈ Icc 0 P.t₁)
include l
lemma bin (e : LocalEdge P) (i : Fin (blockCount n)) :
    (e.omega B.T B.Tbar A).real {t | wordBin B.T (by exact_mod_cast l.size3 : 3 ≤ (n:ℝ)) t = i} =
      blockList B.T A P e i := by
  have eq : ∀ y : ℝ, P.N = y → ∀ (h : 3 ≤ y) (j : Fin (blockCount y)),
      (e.omega B.T B.Tbar A).real {t | wordBin B.T h t = j} =
        P.blockWeight e.left e.right B.T A (j.val+1) := by
    rintro _ rfl h j
    exact Pins.actual_bin e l.zero B.hT l.time B.hTbar l.pos h j
  exact eq _ l.size _ _

lemma pos_at (e : LocalEdge P) (s : ℝ) (m : s ∈ Icc 0 P.t₁) :
    0 < prefixW e B.T B.Tbar A s := by
  rw [← l.total_slice m,← (l.sliced m).bill]
  exact ((l.sliced m).distribution (l.part m e)).pos

lemma continuous_sum (r : Coordinates.Range) (D Z : ℝ) (f : Sym2 (Fin n) → LocalEdge P) (g : ℕ) :
    ContinuousOn (sumAt r B A D Z l.size3 f g) (Icc 0 P.t₁) := by
  apply rank_cont (Pins.actualF f r.ν) (listPrice r B A D Z l.size3 f) g
  intro H
  apply graph_cont (money B A f) (blocks B A l.size3 f) _ _ _ _
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le l.old) _) H
  · intro j
    let _ := (l.distribution (f j)).finite
    let _ := (l.distribution (f j)).null
    exact (PrefixMass.cdf _).continuousOn
  · exact fun t ht j => l.pos_at _ _ ht
  intro j i
  let _ := (l.distribution (f j)).finite
  let _ := (l.distribution (f j)).null
  exact (PrefixMass.cont _ _).continuousOn

lemma posted (r : Coordinates.Range) (D Z : ℝ) (f : Sym2 (Fin n) → LocalEdge P) (g : ℕ) :
    sumAt r B A D Z l.size3 f g s =
      FirstEquality.mass r B A D Z (fun j => l.part m (f j)) g := by
  have p : money B A f s = Section3.total B A (fun j => l.part m (f j)) :=
    funext fun j => (l.total_slice m (f j)).symm
  have q : blocks B A l.size3 f s = stamps B A (fun j => l.part m (f j)) := by
    funext j i
    exact (l.part_mass m (f j) _).symm.trans ((l.sliced m).bin (l.part m (f j)) i)
  unfold sumAt listPrice
  rw [p,q]; rfl
end Track

end
end CoulombR3.Section3.Stop
