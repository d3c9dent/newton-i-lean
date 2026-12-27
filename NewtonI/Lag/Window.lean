-- Adapted from CoulombR3/Section3/LagWindow.lean for the attractive comparison field.
import NewtonI.Lag.Ranks
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Lag
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section3.Lag TreeVolume VelocityTest
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 80000
variable {V : Type} [Fintype V] [DecidableEq V] {s d : Finset V} {i j k l x y z u v : V}
    {X : Type} [MeasurableSpace X] {μ : V → Measure X} [∀ i, SigmaFinite (μ i)]
    {a b t r R C Q D m U W : ℝ} {K M : ℝ≥0∞} {n : ℕ}
    {B : Coarse.Kit} {data : RoughFieldData B.Tbar B.T} {L : RoughSpatialField}

open Kick
variable {c : Circuit V} {p q τ : V → ℝ} {P P' : V → PhasePoint}
    {Z Z' : PhasePoint} {F : V → V} {u₀ v₀ x₀ : R3}

variable (g : Scales C p q) (hr : 0 ≤ R) (ok : ∀ i, τ i ∈ B.interval)
    (d₁ : 0 < gap c τ i)

def window (B : Coarse.Kit) (C D : ℝ) (τ : V → ℝ) :=
  (∀ i, τ i ∈ B.interval) ∧
    (∃ i j, D ≤ |τ i-τ j|) ∧ ∀ i j, |τ i-τ j| ≤ C*D

lemma window_m : MeasurableSet {τ : V → ℝ | window B C D τ} := by
  simp only [window,ofPred_and,ofPred_forall,ofPred_exists]
  have m (i j : V) : Measurable fun τ : V → ℝ => |τ i-τ j| :=
    ((measurable_pi_apply i).sub (measurable_pi_apply j)).abs
  exact (MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Icc).inter
    ((MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => measurableSet_le
      measurable_const (m i j)).inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        measurableSet_le (m i j) measurable_const))

lemma separated (c : Circuit V) (h : ∃ i j, D ≤ |τ i-τ j|) :
    ∃ i, D ≤ Fintype.card V * gap c τ i := by
  obtain ⟨x,y,u⟩ := h
  obtain ⟨k,h,m⟩ := Finset.exists_max_image Finset.univ (gap c τ)
    ⟨x,Finset.mem_univ _⟩
  have q : 0 ≤ gap c τ k := abs_nonneg _
  have s (n : ℕ) : |τ x - τ (c.pred^[n] x)| ≤ n * gap c τ k := by
    induction n with
    | zero => simp
    | succ n ih =>
      have v := m (c.pred^[n+1] x) (Finset.mem_univ _)
      rw [gap,iterate_succ_apply',c.after_before] at v
      rw [iterate_succ_apply',Nat.cast_succ,add_mul,one_mul]
      exact (abs_sub_le _ (τ (c.pred^[n] x)) _).trans (add_le_add ih v)
  obtain ⟨n,l,rfl⟩ := c.reach x y
  exact ⟨k,(u.trans (s _)).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l.le) q)⟩

include g in
lemma peak_gap (c : Circuit V) (e : Extremes q i j k) (pd : 0 < D)
    (h : ∃ a b, D ≤ |τ a - τ b|) :
    ∃ l, 0 < gap c τ l ∧
      D*q i + gap c τ (c.after i)*q j ≤ (Fintype.card V + 1 : ℝ)*weighted c q τ l := by
  obtain ⟨l,_,m⟩ := Finset.exists_max_image Finset.univ (weighted c q τ)
    ⟨i,Finset.mem_univ _⟩
  obtain ⟨x,u⟩ := separated c h
  have a : D*q i ≤ Fintype.card V * weighted c q τ l := by
    refine (mul_le_mul_of_nonneg_right u (g.vel i).le).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (le_min (e.low x) (e.low (c.after x))) (abs_nonneg _)).trans
        (m x (Finset.mem_univ _))) (Nat.cast_nonneg _)
  refine ⟨l,?_,?_⟩
  · by_contra! no
    have z : gap c τ l = 0 := le_antisymm no (abs_nonneg _)
    rw [weighted,z,zero_mul,mul_zero] at a
    exact (mul_pos pd (g.vel i)).not_ge a
  rw [add_mul,one_mul]
  exact add_le_add a ((mul_le_mul_of_nonneg_left (away_pair c e) (abs_nonneg _)).trans
    (m _ (Finset.mem_univ _)))

end
end NewtonI.Lag
