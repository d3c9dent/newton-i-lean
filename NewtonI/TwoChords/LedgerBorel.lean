-- Adapted from CoulombR3/Section3/LedgerBorel.lean for the Newton comparison dynamics.
import NewtonI.TwoChords.LedgerModel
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

variable {M : Model V} {L₁ : Scene B V}

namespace Model

variable {X₁ X₂ : Ω → ℝ → PhasePoint} {τ : Ω → ℝ} {H₁ : Ω → V → ℝ → PhasePoint}

lemma peak_m (m₁ : Measurable (uncurry X₁)) (m₂ : Measurable (uncurry X₂))
    (m : Measurable τ) : Measurable fun o => peak (untilTime B (τ o)) b r (X₁ o) (X₂ o) := by
  have h : Measurable (fun w : Ω × ℝ =>
      (untilTime B (τ w.1)).indicator
        (BIntegrand r (fun t => (X₁ w.1 t).1) (fun t => (X₂ w.1 t).1)) w.2) := by
    have a : MeasurableSet {w : Ω × ℝ | w.2 ∈ untilTime B (τ w.1)} :=
      (measurable_snd measurableSet_Icc).inter
        (measurableSet_le measurable_snd (m.comp measurable_fst))
    exact ((measurable_const.add (m₁.fst.sub m₂.fst).norm).pow_const 2).inv.ennreal_ofReal.indicator a
  unfold peak BTest
  simp_rw [← lintegral_indicator (until_meas B _)]
  exact measurable_const.mul h.lintegral_prod_right'

lemma cap_m (m₁ : Measurable (uncurry X₁)) (m₂ : Measurable (uncurry X₂))
    (m : Measurable τ) : Known fun o => M.cap B (X₁ o) (X₂ o) (τ o) α :=
  Known.all fun _ => Known.all fun _ => Known.all fun _ =>
    measurableSet_le (peak_m m₁ m₂ m) measurable_const

def Family (H₁ : Ω → V → ℝ → PhasePoint) :=
  ∀ i, Measurable (fun w : Ω × ℝ => H₁ w.1 i w.2)

lemma Family.comp {Ω' : Type} [MeasurableSpace Ω'] {g : Ω' → Ω}
    (h : Family H₁) (m : Measurable g) : Family (H₁ ∘ g) :=
  fun i => (h i).comp ((m.comp measurable_fst).prodMk measurable_snd)

lemma Family.eval (h : Family H₁) (m : Measurable τ) (i : V) :
    Measurable (fun o => H₁ o i (τ o)) := (h i).comp (measurable_id.prodMk m)

lemma Family.window (h : Family H₁) (m : Measurable τ) :
    Known fun o => τ o ∈ M.window B G S (H₁ o) := by
  refine Known.both (m measurableSet_Icc) (Known.both ?_ ?_)
  · exact Known.all fun i => Known.all fun j => (Known.const _).imp
      ((past_m (h i) (h j) m).both (cap_m (h i) (h j) m))
  · exact Known.all fun i => (Known.const _).imp (Known.all fun j =>
      (Known.const _).imp ((Known.const _).imp (cap_m (h i) (h j) m)))

lemma Family.test (h : Family H₁) (m : Measurable τ) (e : Sym2 V) :
    Measurable (fun o => M.test (H₁ o) e (τ o)) := by
  induction e using Sym2.inductionOn with
  | mk i j =>
    exact Measurable.ite
      ((Known.le ((h.eval m i).fst.sub (h.eval m j).fst).norm measurable_const).both
        (Known.le ((h.eval m i).snd.sub (h.eval m j).snd).norm measurable_const))
      measurable_const measurable_const

lemma Family.mark (h : Family H₁) (e : Sym2 V) :
    Measurable (fun o => M.mark B G S (H₁ o) e) := by
  have w (o : Ω) : MeasurableSet (M.window B G S (H₁ o)) :=
    (h.comp (measurable_const (a:=o))).window measurable_id
  have q := h.comp (measurable_fst (β := ℝ))
  have m : Measurable (fun u : Ω × ℝ =>
      (M.window B G S (H₁ u.1)).indicator (M.test (H₁ u.1) e) u.2) :=
    (q.test measurable_snd e).indicator (q.window measurable_snd)
  unfold Model.mark
  simp_rw [←lintegral_indicator (w _)]
  exact m.lintegral_prod_right'

lemma Family.product (h : Family H₁) :
    Measurable (fun o => M.product B G S (H₁ o)) :=
  Finset.measurable_prod _ fun i _ => h.mark i

lemma family (L₁ : Scene B V) : Family L₁.lines :=
  fun i => (L₁.borel i).comp (((show Measurable (fun P : V → PhasePoint => P i) from measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)

lemma cost_m (M : Model V) (L₁ : Scene B V) (G : SimpleGraph V) (S : Finset V) :
    Measurable (M.cost L₁ G S) := (family L₁).product

end Model

end
end NewtonI.TwoChords
