-- Adapted from CoulombR3/Section3/LedgerPair.lean for the Newton comparison dynamics.
import NewtonI.TwoChords.LedgerErase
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

def sheet (M : Model V) (L₁ : Scene B V) (G : SimpleGraph V) (S : Finset V)
    (P : V → PhasePoint) (x : V) (z₀ : PhasePoint) :=
  M.window B G S (L₁.lines (update P x z₀))

def factor (M : Model V) (L₁ : Scene B V) (G : SimpleGraph V) (S : Finset V)
    (P : V → PhasePoint) (x y : V) (z₀ : PhasePoint) :=
  (M.sheet L₁ G S P x z₀).indicator (M.test (L₁.lines (update P x z₀)) s(x,y))

lemma factor_m (M : Model V) (L₁ : Scene B V) (G : SimpleGraph V) (S : Finset V)
    (P : V → PhasePoint) (x y : V) :
    Measurable (uncurry (M.factor L₁ G S P x y)) := by
  have h := (family L₁).comp ((measurable_update (a:=x) P).comp
    (measurable_fst (β:=ℝ)))
  exact (h.test measurable_snd s(x,y)).indicator (h.window measurable_snd)

lemma sheet_m (M : Model V) (L₁ : Scene B V) (G : SimpleGraph V) (S : Finset V)
    (P : V → PhasePoint) (x : V) (z₀ : PhasePoint) :
    MeasurableSet (M.sheet L₁ G S P x z₀) :=
  ((family L₁).comp (measurable_const (a:=update P x z₀))).window measurable_id

lemma mark_eq (s : M.sheet L₁ G S P x z₀ ⊆ J) :
    M.mark B G S (L₁.lines (update P x z₀)) s(x,y) =
      ∫⁻ t in J, M.factor L₁ G S P x y z₀ t := by
  unfold factor
  rw [setLIntegral_indicator (sheet_m ..), inter_eq_self_of_subset_left s]
  rfl

lemma factor_le (M : Model V) (L₁ : Scene B V) (G : SimpleGraph V) (S : Finset V)
    (P : V → PhasePoint) (x y : V) (z₀ : PhasePoint) (t : ℝ) :
    M.factor L₁ G S P x y z₀ t ≤ ENNReal.ofReal (((M.p s(x,y))^3 * M.q s(x,y))⁻¹) := by
  unfold factor
  by_cases h : t ∈ M.sheet L₁ G S P x z₀
  · rw [indicator_of_mem h, test_pair, WIntegrand]
    split
    · exact le_rfl
    exact bot_le
  rw [indicator_of_notMem h]; exact bot_le

lemma factor_hit (r : M.ready L₁ G S) (hx : x ∈ S) (a : G.Adj x y)
    (m : M.factor L₁ G S P x y z₀ t ≠ 0) :
    t ∈ M.sheet L₁ G S P x z₀ ∧ checkHit M.C (M.p s(x,y)) (M.q s(x,y))
      (path B L₁.data.field z₀) (L₁.lines P y) t := by
  have c : t ∈ M.sheet L₁ G S P x z₀ :=
    Classical.byContradiction fun h => m (indicator_of_notMem h _)
  refine ⟨c,?_⟩
  rw [factor,indicator_of_mem c,test_pair,lines_free r hx,lines_ne a.ne.symm,WIntegrand] at m
  exact of_not_not fun q => m (ite_eq_right q)

lemma travel (r : M.ready L₁ G S) (hx : x ∈ S) (a : G.Adj x u)
    (c : G.Adj x v) {t' : ℝ} (m : M.factor L₁ G S P x u z₀ t ≠ 0)
    (l : M.factor L₁ G S P x v z₀ t' ≠ 0) :
    Pinned M.C (M.p s(x,u)) (M.q s(x,u)) (M.p s(x,v)) (M.q s(x,v)) (M.rate s(x,v))
      (L₁.lines P u) (path B L₁.data.field z₀) (L₁.lines P v) t t' := by
  obtain ⟨i,j⟩ := factor_hit r hx a m
  obtain ⟨i',j'⟩ := factor_hit r hx c l
  refine ⟨?_,j',?_⟩
  · unfold checkHit at *
    rw [norm_sub_rev, norm_sub_rev ((L₁.lines P u t).2)]
    exact j
  have e : max t t' ∈ M.sheet L₁ G S P x z₀ := by
    rcases max_choice t t' with h|h <;> rwa [h]
  have h := (e.2.1 _ _ c).1.apply (L₁.cont _ _) (L₁.cont _ _)
    (show t ∈ untilTime B (max t t') from ⟨i.1,le_max_left t t'⟩)
    (show t' ∈ untilTime B (max t t') from ⟨i'.1,le_max_right t t'⟩)
  rw [lines_free r hx, lines_ne c.ne.symm] at h
  exact h

end Model

end
end NewtonI.TwoChords
