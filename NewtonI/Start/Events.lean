import NewtonI.Start.Pattern
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Start
/- Adapted from CoulombR3/Section3/StartEvents.lean for the Newtonian initial density. -/
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open CoulombR3.Section3.Counting CoulombR3.Section3.Start
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : NewtonBackground}


def big (F : NewtonBackground) (N A b : ℝ) (I : Type) :=
  {x : I → Pt | ∃ i j, high F N A b x i j}
def clash (F : NewtonBackground) (N A b : ℝ) (I : Type) :=
  {x : I → Pt | ∃ i j k, j ≠ k ∧ high F N A b x i j ∧ high F N A b x i k}
def tripleAt (F : NewtonBackground) (N A b : ℝ) (i j k d l : I) :=
  {x : I → Pt | j ≠ k ∧ d ≠ i ∧ d ≠ j ∧ d ≠ k ∧
    high F N A b x i j ∧ high F N A b x i k ∧ high F N A b x l d}
def crowded (F : NewtonBackground) (N A b : ℝ) (I : Type) :=
  {x : I → Pt | ∃ i j k d, x ∈ tripleAt F N A b i j k d i ∨
    x ∈ tripleAt F N A b i j k d j ∨ x ∈ tripleAt F N A b i j k d k}

lemma any_le {X : Type} [MeasurableSpace X] (μ : Measure X) {p : X → I → Prop} {v : ℝ≥0∞}
    (h : ∀ i, μ {x | p x i} ≤ v) :
    μ {x | ∃ i, p x i} ≤ (Fintype.card I:ℝ≥0∞) * v := by
  have eq : {x | ∃ i, p x i} = ⋃ i, {x | p x i} := by ext; simp
  rw [eq]
  refine (measure_iUnion_le _).trans ?_
  rw [tsum_fintype]
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)).trans (by simp)

lemma or_le {X : Type} [MeasurableSpace X] {μ : Measure X} {p q : X → Prop} {a b : ℝ≥0∞}
    (h : μ {x | p x} ≤ a) (g : μ {x | q x} ≤ b) :
    μ {x | p x ∨ q x} ≤ a + b :=
  (measure_union_le _ _).trans (add_le_add h g)

variable {b : ℝ}
theorem big_le (F : NewtonBackground) (hn : 1 < N) (hl : 1 ≤ Real.log N)
    (ha : 0 < A) (hb : -1 ≤ b) (bt : b ≤ 1) (I : Type) [Fintype I] :
    iid F I (big F N A b I) ≤
      (Fintype.card I:ℝ≥0∞)^2 * ENNReal.ofReal (chance F N A b) := by
  let g := badKernel F hn.le hl ha hb bt
  rw [sq,mul_assoc]
  unfold big
  apply any_le
  intro i
  apply any_le
  intro j
  by_cases ne : i = j
  · simp [high,ne]
  refine le_trans (Kernel.event_le (g.val_meas i j) ?_) (g.single ne)
  exact fun _ h => alert_one hn h

theorem clash_le (F : NewtonBackground) (hn : 1 < N) (hl : 1 ≤ Real.log N)
    (ha : 0 < A) (hb : -1 ≤ b) (bt : b ≤ 1) (I : Type) [Fintype I] :
    iid F I (clash F N A b I) ≤
      (Fintype.card I:ℝ≥0∞)^3 * ENNReal.ofReal (chance F N A b)^2 := by
  let g := badKernel F hn.le hl ha hb bt
  rw [pow_succ' _ 2,sq (Fintype.card I:ℝ≥0∞),mul_assoc,mul_assoc]
  unfold clash
  apply any_le
  intro i
  apply any_le
  intro j
  apply any_le
  intro k
  by_cases h : j ≠ k ∧ i ≠ j ∧ i ≠ k
  · refine le_trans (Kernel.event_le ((g.val_meas i k).mul (g.val_meas i j)) ?_)
      (g.wedge h.2.1 h.2.2 h.1)
    rintro x ⟨_,a,d⟩
    exact (congrArg₂ (· * ·) (alert_one hn d) (alert_one hn a)).trans (one_mul _)
  · have e : {x : I → Pt | j ≠ k ∧ high F N A b x i j ∧ high F N A b x i k} = ∅ :=
      eq_empty_of_forall_notMem fun _ p => h ⟨p.1,p.2.1.1,p.2.2.1⟩
    rw [e]; simp

end
end NewtonI.Start
