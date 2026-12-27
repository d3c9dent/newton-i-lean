import NewtonI.Cycles.Nullity

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Cycles
noncomputable section
set_option maxHeartbeats 950000

open SimpleGraph CoulombR3.Section2 CoulombR3.Section3 Sync
open scoped Classical Sym2
set_option maxRecDepth 3400
variable {V : Type} [Fintype V] {G D H : SimpleGraph V} {S : Finset (Sym2 V)}

variable {U W : G.Subgraph} {B : Set (Sym2 V)} {M : ℝ}

theorem cap (f : Words.Frame U W B) (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e) (hm : 0 < M)
    (h : ∀ e ∈ cyclic (above W.spanningCoe w M), e ∉ B) :
    capFactor M w U = capFactor M w W := by
  rw [← cap_spanning U w hw hm,← cap_spanning W w hw hm]
  unfold capFactor
  rw [negLogCap_eq_integral M hm w _ (fun e _ => hw e),
      negLogCap_eq_integral M hm w _ (fun e _ => hw e)]
  congr 2
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [rank_above,rank_above]
  suffices graphNullity (above U.spanningCoe w x) = graphNullity (above W.spanningCoe w x) by rw [this]
  have sub : U.edgeSet ⊆ W.edgeSet := by
    intro e he
    exact (Set.Finite.mem_toFinset _).mp (f.sub ((Set.Finite.mem_toFinset _).mpr he))
  apply le_antisymm
  · apply rank_mono
    rw [← SimpleGraph.edgeSet_subset_edgeSet]
    intro e he
    rw [mem_above,Subgraph.edgeSet_spanningCoe] at he ⊢
    exact ⟨sub he.1,he.2⟩
  apply rank_le
  intro T ht e he
  have ha : above W.spanningCoe w x ≤ above W.spanningCoe w M := by
    rw [← SimpleGraph.edgeSet_subset_edgeSet]
    exact fun _ h' => mem_above.mpr ⟨(mem_above.mp h').1,
      (show M < x from hx).trans (mem_above.mp h').2⟩
  have hn := h e (cyclic_iff.mpr ⟨_,loop_mono ha ht,he⟩)
  have hw' := edge_mem ht he
  rw [mem_above,Subgraph.edgeSet_spanningCoe] at hw' ⊢
  refine ⟨?_,hw'.2⟩
  have hi : e ∈ Words.support W := by simpa [Words.support] using hw'.1
  have hd : e ∈ Words.support U := by_contradiction fun hh => hn ((f.outside e hi).mp hh)
  simpa [Words.support] using hd

end
end NewtonI.Cycles
