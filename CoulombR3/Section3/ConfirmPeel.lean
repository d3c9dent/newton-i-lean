import CoulombR3.Section3.ConfirmBounds
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.TwoChords
open Section1 Section2 SimpleGraph Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {B : ExtendedBackground} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open Section2.Particles Diagonal Orbit TreeVolume.Kick FirstEquality
open PinMoment
open CoreGraph Lag Spread Residence


variable {V : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V}
    {x y z u v : V} {S T : Finset V} {e f : Sym2 V} {E H F : Finset (Sym2 V)}
    {n k : ℕ} {τ : Sym2 V → ℝ} {p q Q r₀ R C K A b t s d μ : ℝ}
    {r : Coordinates.Range} {U : Pins.Calibration} {P : GroupSystem n}
    {L₁ : TwoChords.Scene B V} {Z : V → PhasePoint} {Y : V → ℝ → PhasePoint}
    {X W : ℝ → PhasePoint}
    {Ω : Type} [MeasurableSpace Ω] {α β γ : ℝ≥0∞}

namespace Paper

variable {l : Level n K μ C} {O : Set (Fin n)} {o : Option (LocalEdge P)}
    {a : V → Fin n} {w : Grid n V} {M : TwoChords.Model V}

variable {I W₀ D₀ : Type} [Fintype I]

variable {h : Slots G I} {α₀ β₀ : I → ℝ≥0∞} {t₀ : I → ℝ}

open Anchor
variable {g : Frame D I} {X₀ : ℝ → Anchor.Pair}


/-- A row may also have a fixed parent, as happens on both sides of the
distinguished pair. The depth order includes both rooted components. -/
theorem rows [DecidableEq I] (depth : I → ℕ)
    (f : (I → PhasePoint) → I → PhasePoint)
    (mf : Measurable f)
    (dep : ∀ i p q, (∀ j, (j = i ∨ depth j < depth i) → p j = q j) → f p i = f q i)
    (slice : ∀ i p, MeasurePreserving (fun z => f (update p i z) i) volume volume)
    (s : Finset I) :
    MeasurePreserving (Lag.patch f s) volume volume := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ne
    · rw [show Lag.patch f ∅ = id from by funext p j; simp [Lag.patch] ]
      exact MeasurePreserving.id _
    obtain ⟨i,hi,hp⟩ := s.exists_min_image depth ne
    let u := fun p => update p i (f p i)
    have e : Lag.patch f s = u ∘ Lag.patch f (s.erase i) := by
      funext p j
      by_cases m : j = i
      · subst j
        simp only [comp_apply,u,update_self,Lag.patch,ite_eq_left hi]
        apply dep
        intro j hj
        rcases hj with rfl | hj
        · simp [Lag.patch]
        by_cases k : j ∈ s
        · exact False.elim (by have := hp j k; omega)
        simp [Lag.patch,k]
      simp [comp_apply,u,m,Lag.patch]
    rw [e]
    exact (Lag.update_mp (μ:=fun _ => volume) (i:=i)
      ((measurable_pi_apply i).comp mf) (slice i)).comp (ih _ (Finset.erase_ssubset hi))

lemma reversed : MeasurePreserving (fun z : PhasePoint => -z) volume volume := by
  exact (Measure.measurePreserving_neg (volume : Measure R3)).prod (Measure.measurePreserving_neg _)

lemma direct_mp (g : Frame D I) (i : I) :
    MeasurePreserving (g.direct i) volume volume := by
  unfold Frame.direct
  split_ifs
  · exact MeasurePreserving.id _
  exact reversed
end Paper

end
end CoulombR3.Section3.TwoChords
