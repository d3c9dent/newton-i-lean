import CoulombR3.Section3.StopTrigger
import CoulombR3.Section3.StartTheorem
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

lemma no_local (m : (0:ℝ) ∈ Icc 0 P.t₁)
    (u : Start.Clear (l.slice m) p B.T B.Tbar A) : ¬localAt B p A P 0 := by
  rintro (⟨e,f,a,q⟩|⟨e,_,i,j,_,_,_,_,_,v⟩)
  · have w := l.part_mass m f univ
    unfold Pins.lawOf at w
    rcases q with ⟨k,_,(hw|⟨hw,hd⟩),g⟩|⟨g,_⟩|⟨g,b⟩
    · rw [←w] at g
      exact (u.weight (l.part m e) (l.part m f) a k (by rw [←l.wt_window m] at hw; exact hw)).not_ge g
    · rw [←w] at g
      exact (u.slow (l.part m e) (l.part m f) a k hw (by rw [←l.d_window m] at hd; exact hd)).not_ge g
    · rw [←w] at g; exact (u.spread _).not_ge g
    · rw [←w] at b
      exact (u.deflection (l.part m e) (l.part m f) a (by rw [←l.part_mass m] at g; exact g)).not_ge b
  have z := u.interval (l.part m e) (Icc i j)
  have d : (∑ f ∈ (l.part m e).neighbors, f.localD (Icc i j)) =
      ∑ f ∈ e.neighbors, Dt f B.Tbar (Icc i j ∩ Ioi 0) 0 :=
    Finset.sum_congr (rfl : e.neighbors = e.neighbors) fun f _ => l.localD m f i j
  exact z.not_ge (v.trans d.ge)

end Track

end
end CoulombR3.Section3.Stop
