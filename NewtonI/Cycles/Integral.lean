import NewtonI.Cycles.Payment

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing Sync SimpleGraph
open scoped Classical Sym2
set_option maxRecDepth 3800
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {l : PairId A.n}
variable {ζ a b δ : ℝ} {r g : ℕ} {G : SimpleGraph (Fin A.n)} {D H : G.Subgraph}

open Words Focus CoulombR3.Section3
variable (S : Trial A) {k d c C ξ ε : ℝ} {M : ℕ}

def paidWords (k ξ : ℝ) (D H : G.Subgraph) (r M m : ℕ) :=
  ENNReal.ofReal (R.N^visitPower ξ r M) * R.priceWords S k D H R.binarySet r M m

lemma support_mono (F : Frame D H R.binarySet) :
    graphNullity D.spanningCoe ≤ graphNullity H.spanningCoe := by
  apply rank_mono
  rw [← SimpleGraph.edgeSet_subset_edgeSet,Subgraph.edgeSet_spanningCoe,Subgraph.edgeSet_spanningCoe]
  exact fun _ h => (Set.Finite.mem_toFinset _).mp (F.sub ((Set.Finite.mem_toFinset _).mpr h))

/-- l:walkintegral. The kernel includes the step multiplier k. The price
on the left pays the maximal number of visits for every word. -/
theorem lemma_walkintegral (w : R.WordData S k c d)
    (t : R.CycleData g ζ δ a b) (u : S.CycleData g ζ δ a b)
    (hagree : ∀ e ∈ support H, e ∈ R.binarySet ↔ e ∈ S.binarySet)
    (F : Frame D H R.binarySet)
    (hr : graphNullity H.spanningCoe ≤ r)
    (hn : (support H).card ≤ 200*blockCount R.N)
    (hc : extraConst k ≤ A.b)
    (hf : priceFits R.q (profilePower A) k d ξ ε r M (size g b))
    (hC : complexity r M (size g b) ≤ C) (m : ℕ) :
    R.paidWords S k ξ D H r M m ≤ ENNReal.ofReal (
      R.N^(ε-(m:ℝ)*(R.L.chi/5)) * (R.wordC S k c*R.P.a.A₀*Real.log R.N)^(support D).card *
        walkLn r (support D).card A.T *
          Real.sqrt (R.eventF H (R.N^ζ) C * S.eventF H (R.N^ζ) C)) := by
  have hr' := (R.support_mono F).trans hr
  have F' : Frame D H S.binarySet := by
    refine ⟨F.sub, ?_⟩
    intro e he
    exact (F.outside e he).trans (hagree e he)
  have hz : 1 ≤ R.N^ζ := Real.one_le_rpow R.one (by linarith [t.cutoff,R.L.hlam_pos])
  have hp : ∀ l ∈ support D, R.nonTiny l ∧ S.nonTiny l := by
    intro l hl
    exact ⟨fun h => (F.outside l (F.sub hl)).mpr h hl,
      fun h => (F'.outside l (F'.sub hl)).mpr h hl⟩
  have hu := w.sum F (t.realLayer w.left F hr') (u.realLayer w.right F' hr') hp hn hz M m C hC
  have hv := Real.rpow_pos_of_pos R.nn (visitPower ξ r M)
  apply (mul_le_mul' (le_refl (ENNReal.ofReal (R.N^visitPower ξ r M))) hu).trans
  rw [← ENNReal.ofReal_mul hv.le]
  apply ENNReal.ofReal_le_ofReal
  have hw := R.visit_payment S w.step hc hf c
  rw [mul_assoc (R.N^(ε-(m:ℝ)*(R.L.chi/5)))]
  refine le_trans (le_of_eq ?_) (R.payment hw
    (mul_nonneg (pow_nonneg (R.wordFactor_nn S w.step c) (support D).card)
      (walkLn_nonneg r (support D).card A.D.B.hT.le)) (Real.sqrt_nonneg _) m)
  simp only [mul_assoc]

end
end NewtonI.Physical.Trial
