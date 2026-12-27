import CoulombR3.Section3.PinsTable
open SimpleGraph MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.Pins
open Section1 Section2
noncomputable section
set_option maxHeartbeats 2300000

open Section2.Repeat Section2.Sync
variable {n : ℕ} {P : GroupSystem n}



variable {V : Type} [Fintype V] {G : SimpleGraph V} {m : ℕ} {M : ℝ}
  {w w' : Sym2 V → ℝ} {wl wl' : Sym2 V → Fin m → ℝ}

theorem cap_same (hm : 0 < M) (H : G.Subgraph)
    (pos : ∀ e ∈ H.edgeSet, 0 ≤ w e) (same : ∀ e ∈ H.edgeSet, w e = w' e) :
    capFactor M w H = capFactor M w' H := by
  have pos' (e) (h : e ∈ H.edgeSet) : 0 ≤ w' e := (pos e h).trans_eq (same e h)
  have eq (t : ℝ) : subgraphAbove w H t = subgraphAbove w' H t := by
    apply le_antisymm
    · refine ⟨le_rfl,fun {i j} h => ⟨h.1,?_⟩⟩
      exact h.2.trans_eq (same s(i,j) h.1)
    refine ⟨le_rfl,fun {i j} h => ⟨h.1,?_⟩⟩
    exact h.2.trans_eq (same s(i,j) h.1).symm
  unfold capFactor
  rw [negLogCap_eq_integral M hm w H pos,negLogCap_eq_integral M hm w' H pos']
  have cr (t : ℝ) : cycleRankAbove w H t = cycleRankAbove w' H t :=
    congrArg (fun D : G.Subgraph => graphNullity D.coe) (eq t)
  simp_rw [cr]

theorem costs_same (hm : 0 < M) (c B L : ℝ)
    (pos : ∀ e ∈ G.edgeSet, 0 ≤ w e) (same : ∀ e ∈ G.edgeSet, w e = w' e)
    (bins : ∀ e ∈ G.edgeSet, ∀ j, wl e j = wl' e j) :
    weightP (G:=G) M c B L w wl = weightP M c B L w' wl' := by
  funext X
  have ok := X.1.sub.edgeSet_subset
  unfold weightP
  rw [cap_same hm X.1.sub (fun e h => pos e (ok h)) (fun e h => same e (ok h))]
  congr 1
  apply Finset.prod_congr rfl
  intro e he
  have eq := funext (bins e (ok ((Set.Finite.mem_toFinset _).mp he)))
  simp [eq]


end
end CoulombR3.Section3.Pins
