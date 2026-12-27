-- Adapted from CoulombR3/Section3/LagPropagate.lean for the attractive comparison field.
import NewtonI.Lag.Trail
import NewtonI.Lag.Cross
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

lemma propagate (hj : j ∈ c.trail i)
    (eq : ∀ x, x ≠ i → x ≠ j → pack B L c τ i P x = pack B L c τ i P' x)
    (close : ‖P (c.pred i)-P' (c.pred i)‖ ≤ R) :
    ‖P j-P' j‖ ≤ (gain B L ^ 2)^Fintype.card V * R := by
  let d (k : ℕ) := c.pred^[k] i
  let f (k : ℕ) := ‖P (d k)-P' (d k)‖
  obtain ⟨k,kp,kl,rfl⟩ := c.span_index hj
  have gp := gain_pos B L
  have gn : 1 ≤ gain B L ^ 2 := one_le_pow₀ (gain_one B L)
  have h (u : ℕ) (p : 0 < u) (l : u ≤ k) : f u ≤ (gain B L ^ 2)^u * R := by
    induction u with
    | zero => omega
    | succ u ih =>
      by_cases hu : u = 0
      · subst u
        exact close.trans (le_mul_of_one_le_left ((norm_nonneg _).trans close) (one_le_pow₀ gn))
      have y : d u ≠ c.pred^[k] i := by
        intro e
        have r : (⟨u,by omega⟩ : Fin (Fintype.card V)) = ⟨k,by omega⟩ := (c.index i).1 e
        have := congrArg Fin.val r
        simp at this
        omega
      have z := c.short i (show 0 < u by omega) (by omega)
      have t := eq _ (c.no_return i (by omega) (by omega)) y
      rw [pack_at z,pack_at z,diff,diff] at t
      have q := sub_eq_sub_iff_sub_eq_sub.mp t
      let s := τ (d u)
      have r : f (u+1) ≤ gain B L^2 * f u := by
        change ‖P (c.pred^[u+1] i)-P' (c.pred^[u+1] i)‖ ≤ _
        rw [iterate_succ_apply']
        refine (pull_bound B L s _ _).trans ?_
        rw [sq,mul_assoc]
        unfold s d
        rw [←q]
        exact mul_le_mul_of_nonneg_left (push_bound ..) gp.le
      exact r.trans (by rw [pow_succ' (gain B L ^ 2) u,mul_assoc]; exact
        mul_le_mul_of_nonneg_left (ih (by omega) (by omega)) (sq_nonneg _))
  exact (h k kp le_rfl).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ gn (by omega)) ((norm_nonneg _).trans close))

def stretch (B : Coarse.Kit) (L : RoughSpatialField) (n : ℕ) :=
  gain B L * (gain B L ^ 2)^n

lemma stretch_one (B : Coarse.Kit) (L : RoughSpatialField) (n : ℕ) :
    1 ≤ stretch B L n :=
  one_le_mul_of_one_le_of_one_le (gain_one ..) (one_le_pow₀ (one_le_pow₀ (gain_one ..)))

lemma transfer (hj : j ∈ c.trail i)
    (eq : ∀ x, x ≠ i → x ≠ j → pack B L c τ i P x = pack B L c τ i P' x)
    (l : ‖P (c.pred i)-P (c.after i)‖ ≤ R) (r : ‖P' (c.pred i)-P' (c.after i)‖ ≤ R) :
    ‖pack B L c τ i P j-pack B L c τ i P' j‖ ≤ stretch B L (Fintype.card V) * (2*R) := by
  obtain ⟨a,b⟩ := stop_equal hj eq
  have h := norm_sub_le_norm_sub_add_norm_sub (P (c.pred i)) (P (c.after i)) (P' (c.pred i))
  have q : ‖P (c.pred i)-P' (c.pred i)‖ ≤ 2*R := by
    rw [norm_sub_rev (P (c.after i)) _,b] at h
    rw [b] at l
    linarith only [h,l,r]
  rw [pack_at hj,pack_at hj,diff,diff,a,sub_sub_sub_cancel_right,stretch,mul_assoc]
  exact (push_bound ..).trans (mul_le_mul_of_nonneg_left (propagate hj eq q) (gain_pos ..).le)

end
end NewtonI.Lag
