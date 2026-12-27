-- Adapted from CoulombR3/Section3/LagFirst.lean for the attractive comparison field.
import NewtonI.Lag.Test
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

lemma same_cut
    (inj : Injective (pack B L c τ i))
    (same : ∀ j, j ≠ i → pack B L c τ i P j = pack B L c τ i P' j)
    (ne : k ≠ i) : P k = P' k := by
  have e : P = update P' i (P i) := by
    apply inj
    rw [pack_update]
    funext j
    by_cases p : j = i
    · subst j;rw [pack_other (by simp [Circuit.trail]),update_self]
    rw [update_of_ne p]
    exact same _ p
  exact (congrFun e k).trans (update_of_ne ne ..)

def firstPrice (c : Circuit V) (C : ℝ) (p τ : V → ℝ) (i : V) :=
  content (C*p i) (3*(C*p (c.after i))/gap c τ i)

include g d₁ ok
lemma first_price (data : RoughFieldData B.Tbar B.T) (base : V → PhasePoint) :
    volume {z | update base i z ∈ slice B data.field c C R p q τ i} ≤
      ENNReal.ofReal (firstPrice c C p τ i) := by
  let E := {z | update base i z ∈ slice B data.field c C R p q τ i}
  have m : MeasurableSet E :=
    (slice_mp i data).1.preimage (measurable_update base)
  by_cases h : E.Nonempty
  · obtain ⟨a,P,u,e⟩ := h
    have agree (P' : V → PhasePoint) (z : PhasePoint) (d : pack B data.field c τ i P' = update base i z)
        (k : V) (ne : k ≠ i) : P' k = P k := by
      refine same_cut (pack_mp data c τ i).2 (fun j l => ?_) ne
      rw [d,e,update_of_ne l,update_of_ne l]
    have here (P' : V → PhasePoint) (z : PhasePoint) (d : pack B data.field c τ i P' = update base i z) :
        P' i = z := by
      rw [←pack_other (P:=P') (B:=B) (L:=data.field) (τ:=τ)
        (show i ∉ c.trail i by simp [Circuit.trail]),d,update_self]
    refine double_hit (x₀:=(move B data.field (τ i) (P (c.pred i))).1)
      (v₀:=(move B data.field (τ (c.after i)) (P (c.after i))).1)
      data (ok i) (ok (c.after i)) d₁ (mul_nonneg g.cp.le (g.pos _).le)
      (mul_nonneg g.cp.le (g.pos _).le) m ?_ ?_
    · rintro z ⟨P',a,b⟩
      rw [←here _ _ b,←agree _ _ b _ (c.ne i)]
      exact (box_mem.mp (a.2 i)).1
    rintro z ⟨P',a,b⟩
    rw [←here _ _ b,←agree _ _ b _ (c.after_ne i),norm_sub_rev]
    have l := (box_mem.mp (a.2 (c.after i))).1
    unfold diff at l
    rw [c.before_after] at l
    exact l
  change volume E ≤ _
  rw [not_nonempty_iff_eq_empty.mp h,measure_empty]
  exact bot_le

end
end NewtonI.Lag
