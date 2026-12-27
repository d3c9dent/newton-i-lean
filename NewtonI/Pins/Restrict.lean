import NewtonI.Pins.Resample
import NewtonI.Pins.Goodtimes

open MeasureTheory Set Filter Function
open scoped ENNReal Topology
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph
open scoped Classical

variable {A : Cover.Family} (R : Trial A)

lemma strongCentreBad_meas (e : Edge A.n) (bg : Background) :
    MeasurableSet (strongCentreBad R e bg) :=
  measurableSet_lt measurable_const
    (measurable_id.sub measurable_const).abs

/-- Prescribed sets, fixed before the time draws. The number of prescribed
edges is bounded independently of `N`, the graph, and the draws. -/
structure Prescribed (Mp : ℕ) where
  edges : Finset (PairId A.n)
  set : PairId A.n → Set ℝ
  card_le : edges.card ≤ Mp
  measurable : ∀ e ∈ edges, MeasurableSet (set e)
  mass : ∀ e ∈ edges, R.eventW e / 20 ≤ (R.eventμ e).real (set e)

/-- Strong centre is required on an isolated edge of weight at least
`N^{-1/10}` when the edge is prescribed, heavier than `N^{7/10}`, or has
depth at least `N^{-χ}` for the local parameter of this layer. -/
def strongCentreReq {Mp : ℕ} (P : Prescribed R Mp) (e : PairId A.n) : Prop :=
  R.G.isolated R.L (R.label e) ∧
    R.N ^ (-(1 : ℝ) / 10) ≤ R.G.w (R.label e) ∧
    (e ∈ P.edges ∨ R.N ^ (7 / 10 : ℝ) < R.G.w (R.label e) ∨
      R.N ^ (-R.L.chi) ≤ R.G.θ (R.label e))

/-- Further restriction `Q(e)`. The ordinary exception set is left out:
`Windows.pay` removes it through `reserve`. -/
def goodQ {Mp : ℕ} (bg : Background) (P : Prescribed R Mp)
    (iq : PairId A.n → Prop) (e : PairId A.n) : Set ℝ :=
  let base := if e ∈ P.edges then P.set e else univ
  let mid := if iq e then base ∩ R.interquartile (R.label e) else base
  if strongCentreReq R P e then
    mid \ strongCentreBad R (R.label e) bg
  else mid

lemma goodQ_meas {Mp : ℕ} (bg : Background) (P : Prescribed R Mp)
    (iq : PairId A.n → Prop) (e : PairId A.n) :
    MeasurableSet (goodQ R bg P iq e) := by
  have hI := R.interquartile_meas (R.label e)
  have hS := strongCentreBad_meas R (R.label e) bg
  unfold goodQ
  by_cases hp : e ∈ P.edges
  · have hP := P.measurable e hp
    by_cases hiq : iq e
    · by_cases hs : strongCentreReq R P e
      · simpa [hp, hiq, hs] using (hP.inter hI).diff hS
      · simpa [hp, hiq, hs] using hP.inter hI
    · by_cases hs : strongCentreReq R P e
      · simpa [hp, hiq, hs] using hP.diff hS
      · simpa [hp, hiq, hs] using hP
  · by_cases hiq : iq e
    · by_cases hs : strongCentreReq R P e
      · simpa [hp, hiq, hs] using hI.diff hS
      · simpa [hp, hiq, hs] using hI
    · by_cases hs : strongCentreReq R P e
      · simpa [hp, hiq, hs] using MeasurableSet.univ.diff hS
      · simp [hp, hiq, hs]

lemma goodQ_subset_interquartile {Mp : ℕ} (bg : Background)
    (P : Prescribed R Mp) (iq : PairId A.n → Prop) {e : PairId A.n}
    (hiq : iq e) :
    goodQ R bg P iq e ⊆ R.interquartile (R.label e) := by
  intro t ht
  unfold goodQ at ht
  by_cases hs : strongCentreReq R P e
  · simp only [hs, if_pos] at ht
    by_cases hi : iq e
    · simp only [hi, if_pos] at ht
      exact ht.1.2
    · exact (hi hiq).elim
  · simp only [hs, if_neg] at ht
    by_cases hi : iq e
    · simp only [hi, if_pos] at ht
      exact ht.2
    · exact (hi hiq).elim

/-- Compatibility required by the unsync convention: a prescribed set on an
interquartile edge already lies in `I_e^0`. -/
def CompatibleIQ {Mp : ℕ} (P : Prescribed R Mp) (iq : PairId A.n → Prop) : Prop :=
  ∀ e ∈ P.edges, iq e → P.set e ⊆ R.interquartile (R.label e)

lemma measure_sdiff_le {μ : Measure ℝ} [IsFiniteMeasure μ] (Q S : Set ℝ) :
    μ.real Q ≤ μ.real (Q \ S) + μ.real S := by
  have hsub : Q ⊆ (Q \ S) ∪ S := by
    intro t ht
    by_cases h : t ∈ S
    · exact Or.inr h
    · exact Or.inl ⟨ht, h⟩
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)

lemma prescribed_base_mass {Mp : ℕ} (P : Prescribed R Mp)
    (iq : PairId A.n → Prop) (hcompat : CompatibleIQ R P iq)
    {e : PairId A.n} (hp : e ∈ P.edges) :
    R.eventW e / 20 ≤
      (R.eventμ e).real
        (if iq e then P.set e ∩ R.interquartile (R.label e) else P.set e) := by
  have hmass := P.mass e hp
  split_ifs with hiq
  · have hsub := hcompat e hp hiq
    have : P.set e ∩ R.interquartile (R.label e) = P.set e :=
      inter_eq_left.mpr hsub
    simpa [this] using hmass
  · exact hmass

/-- `μ(Q)/w ≥ 1/30`. A prescribed strong-centre edge keeps
`1/20 - 1/100`. An unprescribed strong-centre edge keeps `1 - 1/100`,
or `1/2 - 1/100` when the interquartile restriction is also present. -/
lemma goodQ_mass {Mp : ℕ} (bg : Background) (P : Prescribed R Mp)
    (iq : PairId A.n → Prop) (hcompat : CompatibleIQ R P iq)
    (hstrong : ∀ e : Edge A.n, R.G.isolated R.L e →
      R.N ^ (-(1 : ℝ) / 10) ≤ R.G.w e →
      (R.G.μ e).real (strongCentreBad R e bg) ≤ (1 : ℝ) / 100 * R.G.w e)
    (e : PairId A.n) :
    (R.eventμ e).real univ ≤ 30 * (R.eventμ e).real (goodQ R bg P iq e) := by
  haveI : IsFiniteMeasure (R.eventμ e) := R.event_finite e
  have hw : (R.eventμ e).real univ = R.eventW e := R.event_mass e
  have hw0 : 0 ≤ R.eventW e := (R.event_pos e).le
  rw [hw]
  by_cases hp : e ∈ P.edges
  · have hbase := prescribed_base_mass R P iq hcompat hp
    by_cases hs : strongCentreReq R P e
    · have hQ : goodQ R bg P iq e =
          (if iq e then P.set e ∩ R.interquartile (R.label e) else P.set e) \
            strongCentreBad R (R.label e) bg := by
        unfold goodQ
        simp [hp, hs]
      have hloss := hstrong (R.label e) hs.1 hs.2.1
      have hdiff := measure_sdiff_le (μ := R.eventμ e)
        (if iq e then P.set e ∩ R.interquartile (R.label e) else P.set e)
        (strongCentreBad R (R.label e) bg)
      have : R.eventW e / 25 ≤ (R.eventμ e).real (goodQ R bg P iq e) := by
        rw [hQ]
        have := hbase
        have hloss' : (R.eventμ e).real (strongCentreBad R (R.label e) bg) ≤
            (1 / 100 : ℝ) * R.eventW e := by
          simpa [eventμ, eventW] using hloss
        linarith
      linarith
    · have hQ : goodQ R bg P iq e =
          if iq e then P.set e ∩ R.interquartile (R.label e) else P.set e := by
        unfold goodQ
        simp [hp, hs]
      have : R.eventW e / 20 ≤ (R.eventμ e).real (goodQ R bg P iq e) := by
        rw [hQ]
        exact hbase
      linarith
  · by_cases hs : strongCentreReq R P e
    · have hloss := hstrong (R.label e) hs.1 hs.2.1
      have hloss' : (R.eventμ e).real (strongCentreBad R (R.label e) bg) ≤
          (1 / 100 : ℝ) * R.eventW e := by
        simpa [eventμ, eventW] using hloss
      by_cases hiq : iq e
      · have hQ : goodQ R bg P iq e =
            R.interquartile (R.label e) \ strongCentreBad R (R.label e) bg := by
          unfold goodQ
          simp [hp, hiq, hs]
        have hhalf := R.interquartile_mass (R.label e)
        have hhalf' : R.eventW e / 2 ≤
            (R.eventμ e).real (R.interquartile (R.label e)) := by
          simpa [eventμ, eventW] using hhalf
        have hdiff := measure_sdiff_le (μ := R.eventμ e)
          (R.interquartile (R.label e)) (strongCentreBad R (R.label e) bg)
        have : R.eventW e * (1 / 2 - 1 / 100) ≤
            (R.eventμ e).real (goodQ R bg P iq e) := by
          rw [hQ]
          linarith
        have hcoef : (1 : ℝ) / 30 ≤ 1 / 2 - 1 / 100 := by norm_num
        have := mul_le_mul_of_nonneg_left hcoef hw0
        linarith
      · have hQ : goodQ R bg P iq e =
            univ \ strongCentreBad R (R.label e) bg := by
          unfold goodQ
          simp [hp, hiq, hs]
        have hdiff := measure_sdiff_le (μ := R.eventμ e) univ
          (strongCentreBad R (R.label e) bg)
        rw [hw] at hdiff
        have : R.eventW e * (1 - 1 / 100) ≤
            (R.eventμ e).real (goodQ R bg P iq e) := by
          rw [hQ]
          linarith
        have hcoef : (1 : ℝ) / 30 ≤ 1 - 1 / 100 := by norm_num
        have := mul_le_mul_of_nonneg_left hcoef hw0
        linarith
    · by_cases hiq : iq e
      · have hQ : goodQ R bg P iq e = R.interquartile (R.label e) := by
          unfold goodQ
          simp [hp, hiq, hs]
        have hhalf := R.interquartile_mass (R.label e)
        rw [hQ]
        have : R.eventW e / 2 ≤
            (R.eventμ e).real (R.interquartile (R.label e)) := by
          simpa [eventμ, eventW] using hhalf
        linarith
      · have hQ : goodQ R bg P iq e = univ := by
          unfold goodQ
          simp [hp, hiq, hs]
        rw [hQ, hw]
        linarith

lemma goodQ_eq_univ {Mp : ℕ} (bg : Background) (P : Prescribed R Mp)
    (iq : PairId A.n → Prop) {e : PairId A.n}
    (hp : e ∉ P.edges) (hiq : ¬ iq e) (hs : ¬ strongCentreReq R P e) :
    goodQ R bg P iq e = univ := by
  unfold goodQ
  simp [hp, hiq, hs]

end
end NewtonI.Physical.Trial
