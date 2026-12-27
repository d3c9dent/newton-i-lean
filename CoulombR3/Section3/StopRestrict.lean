import CoulombR3.Section3.StopEarlier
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

namespace Track
variable (l : Track B A P) (m : s ∈ Icc 0 P.t₁)

lemma pair_slice (d : t ≤ s) (p : LocalTestParams) (e f : LocalEdge P) :
    pairAt B p A (l.part m e) (l.part m f) t ↔ pairAt B p A e f t := by
  simp only [pairAt,l.earlier_Wj m d,l.earlier_Dj m d,l.earlier_R m d]
  simp only [l.earlier_W m d,l.earlier_D m d]
  rfl

lemma interval_slice (d : t ≤ s) (p : LocalTestParams) (e : LocalEdge P) (a b : ℝ) :
    intervalAt B p A (l.part m e) t a b ↔ intervalAt B p A e t a b := by
  unfold intervalAt
  rw [l.earlier_W m d]
  have v : (∑ f ∈ (l.part m e).neighbors, Dt f B.Tbar (Icc a b ∩ Ioi 0) t) =
      ∑ f ∈ e.neighbors, Dt f B.Tbar (Icc a b ∩ Ioi 0) t :=
    Finset.sum_congr (rfl : e.neighbors = e.neighbors) fun f _ => l.earlier_D m d f _
  rw [v]; rfl

lemma interval_hit_slice (d : t ≤ s) (p : LocalTestParams) (e : LocalEdge P) :
    intervalHit B p A (l.part m e) t ↔ intervalHit B p A e t := by
  simp only [intervalHit,l.interval_slice m d]
  rfl

lemma local_slice (d : t ≤ s) (p : LocalTestParams) :
    localAt B p A (l.slice m) t ↔ localAt B p A P t := by
  constructor <;> rintro (⟨e,f,a,t⟩|⟨e,t⟩)
  · exact .inl ⟨e,f,a,(l.pair_slice m d p e f).mp t⟩
  · exact .inr ⟨e,(l.interval_hit_slice m d p e).mp t⟩
  · exact .inl ⟨l.part m e,l.part m f,a,(l.pair_slice m d p e f).mpr t⟩
  exact .inr ⟨l.part m e,(l.interval_hit_slice m d p e).mpr t⟩

lemma at_local (r : Coordinates.Range) (p : 0 < s)
    (old : ∀ u ∈ Ico 0 s, ¬localHit r B A P u) (i : ℕ) (v : i ≤ r.g+1) :
    NoStrictPhysicalLocalTests (l.slice m) (r.q i) B.T B.Tbar A := by
  apply first_tests (P:=l.slice m) rfl B.hT (l.sliced m).three p
  intro t z
  exact safe (l.sliced m) fun u => old t z
    ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le v),(l.local_slice m z.2.le _).mp u⟩

end Track

end
end CoulombR3.Section3.Stop
