-- Adapted from CoulombR3/Section3/SpreadSelected.lean for Newton-I §8.7.
import NewtonI.Spread.Bill
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Spread
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread
open VelocityTest hiding gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

variable {X : Type} [MeasurableSpace X] {Ω : Type} [Fintype Ω] {μ : Measure X}
    {E : Set X} {keep : Ω → Prop} {time : Ω → X → ℝ} {density test : Ω → ℝ → ℝ≥0∞}

theorem omitted_sum (m : ∀ i, Measurable (test i)) (small : μ univ ≤ 1)
    (mt : ∀ i, keep i → Measurable (time i))
    (f : ∀ i, keep i → Measurable (density i))
    (h : ∀ i, keep i → μ.map (time i) = volume.withDensity (density i))
    (pay : ∀ x ∈ E, ∃ i, keep i ∧
      (density i (time i x) ≤ test i (time i x) ∨ 1 ≤ ∫⁻ t, test i t)) :
    μ E ≤ ∑ i, ∫⁻ t, test i t := by
  by_cases l : ∃ i, 1 ≤ ∫⁻ t, test i t
  · obtain ⟨i,t⟩ := l
    exact (measure_mono (subset_univ E)).trans (small.trans (t.trans
      (Finset.single_le_sum (f:=fun i => ∫⁻ t, test i t) (fun _ _ => bot_le) (Finset.mem_univ i))))
  let S i := {t | density i t ≤ test i t}
  let W (i : Ω) := if keep i then time i ⁻¹' S i else ∅
  have b (i : Ω) : μ (W i) ≤ ∫⁻ t, test i t := by
    by_cases r : keep i
    · have a : MeasurableSet (S i) := measurableSet_le (f i r) (m i)
      unfold W
      rw [ite_eq_left r,←Measure.map_apply (mt i r) a,h i r,withDensity_apply _ a]
      exact (setLIntegral_mono' a (fun t k => show density i t ≤ test i t from k)).trans
        (setLIntegral_le_lintegral _ _)
    simp [W,r]
  have sub : E ⊆ ⋃ i, W i := by
    intro x e
    obtain ⟨i,r,v⟩ := pay x e
    refine mem_iUnion.mpr ⟨i,?_⟩
    unfold W
    rw [ite_eq_left r]
    exact v.resolve_right fun y => l ⟨_,y⟩
  refine ((measure_mono sub).trans (measure_iUnion_le W)).trans ?_
  rw [tsum_fintype]
  exact Finset.sum_le_sum (fun i _ => b i)

end
end NewtonI.Spread
