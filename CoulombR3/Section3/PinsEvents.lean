import CoulombR3.Section3.PinsProfile
open SimpleGraph MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.Pins
open Section1 Section2
noncomputable section
set_option maxHeartbeats 2300000

open Section2.Repeat Section2.Sync
variable {n : ℕ} {P : GroupSystem n}


variable (B : ExtendedBackground) (u : Calibration) (p : LocalTestParams)
  (A d M : ℝ) (e : LocalEdge P)

abbrev lawOf := e.omega B.T B.Tbar A
abbrev weight := (lawOf B A e).real univ

def domain := Icc (-P.pulseInitialWindow e.left e.right B.Tbar) P.t₁
def centred := e.IsolatedAtSpeed B.toVlasovBackground u.ε ∧ P.N^(-1/10:ℝ) ≤ weight B A e
def recent := ¬ e.IsolatedAtSpeed B.toVlasovBackground u.ε ∧
  P.N^(-p.a/2) < (e.dStar B.Tbar).real univ
def centralBand (a : ℝ) := {t | |t - u.centre B e| ≤ a * u.width B e}
def core (l r : ℝ) := Icc (edgeQ e B.T B.Tbar A P.t₁ l) (edgeQ e B.T B.Tbar A P.t₁ r)
def mid := core B A e (1/4) (3/4)
def short {n : ℕ} {P : GroupSystem n} (z : ℝ) := Icc (z-P.N^(-(3/100:ℝ))) (z+P.N^(-(3/100:ℝ)))
def isSpan (z : ℝ) :=
  z ∈ Icc (-B.Tbar) B.T ∧
  (lawOf B A e).real {t | P.N^(-(3/100:ℝ)) < |t-z|} ≤ P.N^(-(1/1000:ℝ)) ∧
  core B A e (1/10) (9/10) ⊆ short (P:=P) z

def location := firstMin (-B.Tbar) B.T
  (fun z => PrefixMass.mass (lawOf B A e) (PrefixMass.tailSet (P.N^(-(3/100:ℝ))) z) P.t₁)
def recentBand := short (P:=P) (location B A e)
def enforced (ν : ℝ) (prescribed : Prop) := centred B u A e ∧
  (prescribed ∨ P.N^(7/10:ℝ) < weight B A e ∨ P.N^(-(ν/1000)) ≤ u.angle B e)

def exceptions :=
  (domain B e)ᶜ ∪ pointFailure B A d e ∪
  (if centred B u A e then (centralBand B u e (P.N^d))ᶜ else ∅) ∪
  (if recent B u p e then (recentBand B A e)ᶜ else ∅)

/-- Optional restrictions are selected for the unstamped graph before sampling. -/
def restricted (ν : ℝ) (pr sy : Prop) (U : Set ℝ) :=
  (if pr then U else if sy then mid B A e else univ) ∩
  (if enforced B u A e ν pr then centralBand B u e M else univ)

theorem point_meas (h0 : P.t₀ = 0) : MeasurableSet (pointFailure B A d e) := by
  have hs : 0 ≤ P.t₁ := h0 ▸ P.ht
  let k := fun t : ℝ => min (max t 0) P.t₁
  have hm : MapsTo k univ P.J := by
    intro t _
    rw [GroupSystem.J,h0]
    exact ⟨le_min (le_max_right ..) hs,min_le_right ..⟩
  have hc : Continuous k := (continuous_id.sup continuous_const).inf continuous_const
  have r : ContinuousOn (P.r e.left e.right) P.J :=
    ((P.hx_cont e.left).sub (P.hx_cont e.right)).norm
  have s : Continuous (scaleAt e) := continuousOn_univ.mp
    ((r.mul (P.qScale_continuousOn e.property.2)).comp hc.continuousOn hm)
  exact measurableSet_lt measurable_const s.measurable

theorem centralBand_meas (a : ℝ) : MeasurableSet (centralBand B u e a) :=
  measurableSet_le ((measurable_id.sub_const _).abs) measurable_const

theorem exceptions_meas (h0 : P.t₀ = 0) : MeasurableSet (exceptions B u p A d e) := by
  refine (((measurableSet_Icc.compl.union (point_meas B A d e h0)).union ?_).union ?_)
  · split
    · exact (centralBand_meas ..).compl
    · exact MeasurableSet.empty
  split
  · exact measurableSet_Icc.compl
  · exact MeasurableSet.empty

theorem restricted_meas (ν : ℝ) (pr sy : Prop) {U : Set ℝ} (hu : pr → MeasurableSet U) :
    MeasurableSet (restricted B u A M e ν pr sy U) := by
  apply MeasurableSet.inter
  · split
    · exact hu ‹pr›
    split
    · exact measurableSet_Icc
    exact MeasurableSet.univ
  split
  · exact centralBand_meas ..
  exact MeasurableSet.univ

theorem accepted {t : ℝ} (ht : t ∉ exceptions B u p A d e) :
    t ∈ domain B e ∧ scaleAt e t ≤ scaleBudget P.N d (weight B A e) ∧
    (centred B u A e → t ∈ centralBand B u e (P.N^d)) ∧
    (recent B u p e → t ∈ recentBand B A e) := by
  have r : t ∉ (domain B e)ᶜ := fun h => ht (.inl (.inl (.inl h)))
  refine ⟨not_not.mp r,le_of_not_gt (fun h => ht (.inl (.inl (.inr h)))),?_,?_⟩
  · intro a
    by_contra h
    apply ht
    refine .inl (.inr ?_)
    rw [ite_eq_left a]; exact h
  intro a
  by_contra h
  apply ht
  refine .inr ?_
  rw [ite_eq_left a]; exact h

lemma accepted_limit (hs : P.t₁ ≤ B.T) (t : ℝ) (ht : t ∉ exceptions B u p A d e) :
    t ≤ B.T := (accepted B u p A d e ht).1.2.trans hs


end
end CoulombR3.Section3.Pins
