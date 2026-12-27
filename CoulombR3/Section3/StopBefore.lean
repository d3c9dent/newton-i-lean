import CoulombR3.Section3.StopCycles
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

lemma quiet (r : Coordinates.Range)
    (old : ∀ u ∈ Ico 0 s, ¬loops r B A (labels l.size3 l.one) u) (p : 0 < s) :
    r.Clean B A (labels l.size3 (l.sliced m).one) := by
  intro i b j w
  let f := labels l.size3 l.one
  have u : (fun e => Pins.weight B A (labels l.size3 (l.sliced m).one e)) =
      money B A f s := by
    funext e; rw [l.part_labels m,(l.sliced m).bill,l.total_slice m]; rfl
  have q : qtime B A (labels l.size3 (l.sliced m).one) = quantAt B A f s := by
    funext e
    change edgeQ (l.part m (f e)) B.T B.Tbar A s = _
    exact l.quantile m _
  unfold Pins.Powers.test
  dsimp only
  rw [u,q,show (l.slice m).N = (n:ℝ) from l.size]
  apply first_safe (q:=quantAt B A f) (w:=money B A f)
  · exact fun e a => ((l.distribution (f e)).cont a)
  · intro e
    let _ := (l.distribution (f e)).finite
    let _ := (l.distribution (f e)).null
    exact PrefixMass.cdf _
  · exact p
  exact fun t mt v => old t mt
    ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le b),j,Finset.mem_range.mpr w,v⟩

lemma limits (r : Coordinates.Range) (D Z : ℝ)
    (old : ∀ u ∈ Ico 0 s, ¬rankHit r B A D Z l.size3 l.one u) (p : 0 < s) :
    control r B A D Z (labels l.size3 (l.sliced m).one) := by
  intro g v
  let f := labels l.size3 l.one
  have con := l.continuous_sum r D Z f g
  have h : Tendsto (sumAt r B A D Z l.size3 f g) (𝓝[<] s) (𝓝 (sumAt r B A D Z l.size3 f g s)) :=
    (con s m).tendsto.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (mem_of_superset (Ico_mem_nhdsLT p) (fun _ d => ⟨d.1,d.2.le.trans m.2⟩))))
  change FirstEquality.mass r B A D Z (fun j => l.part m (f j)) g ≤ _
  rw [← l.posted m]
  apply le_of_tendsto h
  filter_upwards [Ico_mem_nhdsLT p] with t ht
  exact le_of_not_gt fun a => old t ht ⟨g,Finset.mem_range.mpr (Nat.lt_succ_of_le v),a.le⟩

lemma at_rank (r : Coordinates.Range) (D Z : ℝ)
    (bound : control r B A D Z (labels l.size3 (l.sliced m).one))
    (hi : StrictTop r B A D Z (labels l.size3 (l.sliced m).one))
    (v : rankHit r B A D Z l.size3 l.one s) :
    ∃ g ∈ Finset.range (5*r.K), Equality r B A D Z (labels l.size3 (l.sliced m).one) g := by
  obtain ⟨g,w,q⟩ := v
  have z := Nat.le_of_lt_succ (Finset.mem_range.mp w)
  rw [l.posted m] at q
  refine ⟨g,Finset.mem_range.mpr (lt_of_not_ge fun a => (hi g a z).not_ge q),?_⟩
  exact le_antisymm (bound g z) q

end Track

end
end CoulombR3.Section3.Stop
