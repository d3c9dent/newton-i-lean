-- Adapted from CoulombR3/Section3/LedgerPrefix.lean for the Newton comparison dynamics.
import NewtonI.TwoChords.DoubleImproved
import CoulombR3.Section3.CoreRankOrder
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.TwoChords
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph CoulombR3.Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 80000
variable {B : Coarse.Kit} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open CoulombR3.Section3.TwoChords.CoreGraph FirstEquality
open NewtonI.Lag
open CoulombR3.Section3.Lag (Circuit box content box_mem box_m ball_eq box_eq sphere)

variable {V : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V}
    {x y z u v : V} {S T A : Finset V} {e f : Sym2 V} {E : Finset (Sym2 V)}
    {s t a b c p q r d C R K Q : ℝ} {J : Set ℝ} {n k : ℕ}
    {X Y Z : ℝ → PhasePoint} {H : V → ℝ → PhasePoint}
    {P P' : V → PhasePoint} {z₀ : PhasePoint} {α β γ : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω]

open TopologicalSpace
/-- All pairs of times in the completed prefix can be checked on a
countable dense set, keeping the phase and the last time jointly Borel. -/
def tick (B : Coarse.Kit) (t s : ℝ) := (Coarse.rootTime B (min s t)).val

def past (B : Coarse.Kit) (C q : ℝ) (X Y : ℝ → PhasePoint) (t : ℝ) :=
  ∀ i j : ℕ, drift C q X Y (tick B t (denseSeq ℝ i)) (tick B t (denseSeq ℝ j))

lemma tick_c (B : Coarse.Kit) :
    Continuous (uncurry (tick B)) :=
  (continuous_subtypeVal.comp continuous_projIcc).comp (continuous_snd.min continuous_fst)

lemma tick_eq (h : s ∈ untilTime B t) : tick B t s = s := by
  rw [tick, min_eq_left h.2, Coarse.rootTime, projIcc_of_mem _ h.1]

lemma tick_mem (h : t ∈ B.interval) (s : ℝ) : tick B t s ∈ untilTime B t := by
  refine ⟨(Coarse.rootTime B _).property,?_⟩
  change (Coarse.rootTime B (min s t)).val ≤ t
  simp only [Coarse.rootTime, Set.projIcc, sup_le_iff]
  exact ⟨h.1, min_le_of_right_le (min_le_right ..)⟩

lemma past.apply (h : past B C q X Y t)
    (cx : ContinuousOn X (B.interval)) (cy : ContinuousOn Y (B.interval))
    {s' : ℝ} (a : s ∈ untilTime B t) (a' : s' ∈ untilTime B t) :
    drift C q X Y s s' := by
  have d : Continuous (tick B t) :=
    (tick_c B).comp (continuous_const.prodMk continuous_id)
  have mx := cx.comp_continuous d (fun w => (Coarse.rootTime B (min w t)).property)
  have my := cy.comp_continuous d (fun w => (Coarse.rootTime B (min w t)).property)
  have l : IsClosed {z : ℝ × ℝ | drift C q X Y (tick B t z.1) (tick B t z.2)} := by
    have a₀ := mx.fst.sub my.fst
    exact (isClosed_le ((a₀.comp continuous_fst).sub (a₀.comp continuous_snd)).norm
      (continuous_const.mul ((d.comp continuous_fst).sub (d.comp continuous_snd)).abs)).inter
      (isClosed_le ((mx.snd.sub my.snd).comp continuous_fst).norm continuous_const)
  have v := (denseRange_denseSeq ℝ).induction_on₂
    (p := fun i j => drift C q X Y (tick B t i) (tick B t j)) l h s s'
  rwa [tick_eq a, tick_eq a'] at v

lemma past.intro (ht : t ∈ B.interval)
    (h : ∀ i ∈ untilTime B t, ∀ j ∈ untilTime B t, drift C q X Y i j) :
    past B C q X Y t :=
  fun _ _ => h _ (tick_mem ht _) _ (tick_mem ht _)

variable {A₁ A₂ : Ω → ℝ → PhasePoint} {τ : Ω → ℝ}
lemma past_m (m₁ : Measurable (uncurry A₁)) (m₂ : Measurable (uncurry A₂))
    (m : Measurable τ) : Known (fun o => past B C q (A₁ o) (A₂ o) (τ o)) := by
  have at₁ (i : ℕ) : Measurable (fun o => tick B (τ o) (denseSeq ℝ i)) :=
    (tick_c B).measurable.comp (m.prodMk measurable_const)
  have dif (i : ℕ) := (m₁.comp (measurable_id.prodMk (at₁ i))).sub
    (m₂.comp (measurable_id.prodMk (at₁ i)))
  refine Known.all fun i => Known.all fun j => Known.both ?_ ?_
  · exact Known.le ((dif i).fst.sub (dif j).fst).norm
      (measurable_const.mul ((at₁ i).sub (at₁ j)).abs)
  · exact Known.le (dif i).snd.norm measurable_const

end
end NewtonI.TwoChords
