-- Adapted from CoulombR3/Section3/LagTrail.lean for the attractive comparison field.
import NewtonI.Lag.Motion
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

def pack (B : Coarse.Kit) (L : RoughSpatialField) (c : Circuit V) (τ : V → ℝ)
    (i : V) := patch (diff B L c.pred τ) (c.trail i)

lemma pack_mp (data : RoughFieldData B.Tbar B.T) (c : Circuit V) (τ : V → ℝ) (i : V) :
    MeasurePreserving (pack B data.field c τ i) volume volume ∧
    Injective (pack B data.field c τ i) :=
  diff_mp data (c.chain i) τ

lemma pack_at (h : j ∈ c.trail i) :
    pack B L c τ i P j = diff B L c.pred τ P j := ite_eq_left h

lemma pack_other (h : j ∉ c.trail i) : pack B L c τ i P j = P j := ite_eq_right h

lemma pack_update (B : Coarse.Kit) (L : RoughSpatialField) (c : Circuit V) (τ : V → ℝ)
    (i : V) (P : V → PhasePoint) (Z : PhasePoint) :
    pack B L c τ i (update P i Z) = update (pack B L c τ i P) i Z := by
  funext j
  by_cases a : j = i
  · subst j
    simp [pack_other (show i ∉ c.trail i by simp [Circuit.trail])]
  rw [update_of_ne a]
  by_cases b : j ∈ c.trail i
  · have h : c.pred j ≠ i := fun e => (Finset.mem_erase.mp b).1
      (c.pred.injective (e.trans (c.before_after i).symm))
    rw [pack_at b,pack_at b,diff,diff,update_of_ne h,update_of_ne a]
  rw [pack_other b,pack_other b,update_of_ne a]

lemma stop_equal (hj : j ∈ c.trail i)
    (eq : ∀ x, x ≠ i → x ≠ j → pack B L c τ i P x = pack B L c τ i P' x) :
    P (c.pred j) = P' (c.pred j) ∧ P (c.after i) = P' (c.after i) := by
  have e := eq (c.after i) (c.after_ne i) (Finset.mem_erase.mp hj).1.symm
  rw [pack_other (show c.after i ∉ c.trail i by simp [Circuit.trail]),
    pack_other (show c.after i ∉ c.trail i by simp [Circuit.trail])] at e
  refine ⟨?_,e⟩
  obtain ⟨k,kp,kl,rfl⟩ := c.span_index hj
  rw [←iterate_succ_apply' c.pred k i]
  let rec go (l : ℕ) (h : k < l) (m : l < Fintype.card V) :
      P (c.pred^[l] i) = P' (c.pred^[l] i) := by
      by_cases b : l+1 = Fintype.card V
      · rw [c.last i b]; exact e
      have y : c.pred^[l] i ≠ c.pred^[k] i := by
        intro j
        have r : (⟨l,m⟩ : Fin (Fintype.card V)) = ⟨k,by omega⟩ := (c.index i).1 j
        exact h.ne' (congrArg Fin.val r)
      have t := eq _ (c.no_return i (by omega) m) y
      have z := c.short i (show 0 < l by omega) (by omega)
      rw [pack_at z,pack_at z,diff,diff,←iterate_succ_apply' c.pred l i,go (l+1) (by omega) (by omega)] at t
      exact move_inj _ _ _ (sub_left_inj.mp t)
    termination_by Fintype.card V-l
  exact go _ (Nat.lt_succ_self _) kl

end
end NewtonI.Lag
