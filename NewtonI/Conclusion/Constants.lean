import NewtonI.Conclusion.Symmetry

open Set Filter MeasureTheory Function
open scoped Classical Topology ENNReal
namespace NewtonI.Conclusion
open CoulombR3.Section1 Particles Transport VP.Picard Extreme
noncomputable section
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 3000

variable {T ε C c d L K δ η : ℝ} {n : ℕ} {I : Initial} {ht : 0 < T}
  {hT : T ≤ I.T₀} {U : Set (State n)} {x : State n}


lemma mono_rate (hn : 0 < n) (h : d ≤ δ) (le : L ≤ C) (p : 0 ≤ C) :
    polynomial L δ n ≤ polynomial C d n := by
  have a : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
  exact mul_le_mul le (Real.rpow_le_rpow_of_exponent_le a (neg_le_neg h))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) p

lemma add_rate (hn : 0 < n) (hl : 0 ≤ L) (hk : 0 ≤ K) (le : L+K ≤ C)
    (h : d ≤ δ) (g : d ≤ η) :
    polynomial L δ n + polynomial K η n ≤ polynomial C d n :=
  (add_le_add (mono_rate hn h le_rfl hl) (mono_rate hn g le_rfl hk)).trans
    (by rw [polynomial,polynomial,polynomial,← add_mul]
        exact mul_le_mul_of_nonneg_right le (by positivity))

lemma widen {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {P Q : Measure X}
    (h : AtScale c L n P Q) (le : L ≤ C) : AtScale c C n P Q :=
  ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_right le (by unfold width;positivity))⟩

lemma constants (I : Initial) (ht : 0 < T) (hT : T ≤ I.T₀)
    (L K D : ℝ) :
    ∃ C : ℝ, 0 < C ∧ L ≤ C ∧ I.tvConst ≤ C ∧ (I.ref ht hT).high I.supportBound ≤ C ∧
      D ≤ C ∧ K ≤ C ∧ I.limitCost ht hT L + D ≤ C := by
  exact ((eventually_gt_atTop 0).and ((eventually_ge_atTop L).and
    ((eventually_ge_atTop I.tvConst).and ((eventually_ge_atTop ((I.ref ht hT).high I.supportBound)).and
      ((eventually_ge_atTop D).and ((eventually_ge_atTop K).and
        (eventually_ge_atTop (I.limitCost ht hT L + D)))))))).exists

lemma two_sided {F : NewtonBackground} (hn : 0 < n) (h : F.transportBounds hn L x)
    (le : F.high L ≤ C) :
    AtScale F.low C n (empirical hn (paths hn F.T x)) F.pathMeasure ∧
      ∀ t ∈ Icc 0 F.T, AtScale F.low C n
        (empirical hn (euclidean ∘ evolve t x)) (F.euclideanLaw t) :=
  ⟨widen h.1 le,fun t ht => widen (h.2 t ht) le⟩


end
end NewtonI.Conclusion
