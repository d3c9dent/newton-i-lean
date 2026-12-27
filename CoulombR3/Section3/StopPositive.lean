import CoulombR3.Section3.StopInitialLoop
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

include l
lemma outset {b : ℝ} (fl : Floor r b) (k : 200 ≤ r.K)
    (u : Start.Outcome B r.p A b r.δ r.R (Start.snap P)) :
    ¬ fires r B A D₀ Z l.size3 l.one 0 := by
  have m : (0:ℝ) ∈ Icc 0 P.t₁ := ⟨le_rfl,l.nn⟩
  have v : (l.slice m).t₁ = 0 := rfl
  have reg : Start.Regular B (Start.snap (l.slice m)) := u.regular
  rintro (⟨g,h,w⟩|⟨i,b₁,j,b₂,c⟩|⟨i,_,t⟩)
  · rw [l.posted m] at w
    change boundAt r n g ≤ FirstEquality.mass r B A D₀ Z (labels l.size3 (l.sliced m).one) g at w
    rw [(l.sliced m).initialZ v reg] at w
    have a : r.ν 0 ≤ 1/100 := by rw [r.start]; linarith [r.p.hnu_lt,r.hz,r.hu']
    exact (u.ranks ⊤ _ D₀ Z _ _ _ _ r.hu'.le a k (Nat.le_of_lt_succ
      (Finset.mem_range.mp h))).not_ge w
  · obtain ⟨a,b⟩ := fl i (Nat.le_of_lt_succ (Finset.mem_range.mp b₁)) j (Finset.mem_range.mp b₂)
    apply u.cycles ⊤ _ _ _ _ _ a b
    apply test_route _ c
    intro j nd
    exact (l.total_slice m _).symm.trans ((l.sliced m).initialW v reg nd)
  · exact l.no_local m (clear_more r (u.clear (l.slice m) (l.sliced m).size v rfl _ _ B.hTbar)
      ((by norm_num : (1:ℝ) ≤ 3).trans (l.sliced m).three) i) t

lemma positive {b : ℝ} (fl : Floor r b) (k : 200 ≤ r.K)
    (u : Start.Outcome B r.p A b r.δ r.R (Start.snap P))
    (h : First (fires r B A D₀ Z l.size3 l.one) B.T s) : 0 < s := by
  refine lt_of_le_of_ne h.mem.1 ?_
  rintro rfl
  exact h.hit.elim B.hT.ne (l.outset fl k u)
end Track

end
end CoulombR3.Section3.Stop
