import NewtonI.Pins.Exceptions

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

/-- Interquartile window `I_e^0`. -/
def interquartile (e : Edge A.n) : Set ℝ :=
  Icc (R.quant e (1 / 4)) (R.quant e (3 / 4))

lemma interquartile_meas (e : Edge A.n) : MeasurableSet (R.interquartile e) :=
  measurableSet_Icc

lemma interquartile_mass (e : Edge A.n) :
    R.G.w e / 2 ≤ (R.G.μ e).real (R.interquartile e) := by
  haveI : IsFiniteMeasure (R.G.μ e) := (R.G.extra e).ω.finite
  haveI : NullSingletonClass (R.G.μ e) := (R.G.extra e).ω.nonatomic
  have hmono := (R.G.extra e).quantile_mono
  have h14 : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have h34 : (3 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hle : R.quant e (1 / 4) ≤ R.quant e (3 / 4) := hmono (by norm_num)
  have hmass14 := (R.G.extra e).quantile_mass h14
  have hmass34 := (R.G.extra e).quantile_mass h34
  have hsplit : Iic (R.quant e (3 / 4)) =
      Iio (R.quant e (1 / 4)) ∪ R.interquartile e := by
    ext t
    constructor
    · intro ht
      by_cases h : t < R.quant e (1 / 4)
      · exact Or.inl h
      · exact Or.inr ⟨le_of_not_gt h, ht⟩
    · intro ht
      rcases ht with ht | ht
      · exact ht.le.trans hle
      · exact ht.2
  have hdisj : Disjoint (Iio (R.quant e (1 / 4))) (R.interquartile e) := by
    refine Set.disjoint_left.2 ?_
    intro t ht hq
    exact (not_lt_of_ge hq.1) ht
  have hIio : (R.G.μ e).real (Iio (R.quant e (1 / 4))) ≤
      (R.G.μ e).real (Iic (R.quant e (1 / 4))) :=
    measureReal_mono Iio_subset_Iic_self (measure_ne_top _ _)
  have hsum : (R.G.μ e).real (Iic (R.quant e (3 / 4))) =
      (R.G.μ e).real (Iio (R.quant e (1 / 4))) +
        (R.G.μ e).real (R.interquartile e) := by
    rw [hsplit, measureReal_union hdisj (R.interquartile_meas e)]
  have : (3 / 4 : ℝ) * R.G.w e ≤
      (1 / 4 : ℝ) * R.G.w e + (R.G.μ e).real (R.interquartile e) := by
    rw [← hmass34, hsum]
    exact add_le_add hIio le_rfl |>.trans_eq (by rw [hmass14])
  linarith

lemma recent_interquartile_subset (e : Edge A.n)
    (hr : R.G.recent R.L e) (hd : R.N ^ (-R.L.a / 2) < R.G.star e) :
    R.interquartile e ⊆
      Icc (recentCentre R e - R.G.Δ) (recentCentre R e + R.G.Δ) := by
  have hspan := recentCentre_span R e hr hd
  have hmono := (R.G.extra e).quantile_mono
  intro t ht
  apply hspan
  constructor
  · exact (hmono (by norm_num : (1 / 10 : ℝ) ≤ 1 / 4)).trans ht.1
  · exact ht.2.trans (hmono (by norm_num : (3 / 4 : ℝ) ≤ 9 / 10))

lemma measure_sdiff_union {μ : Measure ℝ} [IsFiniteMeasure μ]
    {Q E S : Set ℝ} {w δ : ℝ}
    (hQ : w / 20 ≤ μ.real Q)
    (hE : μ.real E ≤ δ * w) (hS : μ.real S ≤ (1 / 100 : ℝ) * w)
    (hw : 0 ≤ w) (hsmall : δ ≤ (3 : ℝ) / 200) :
    w / 40 ≤ μ.real (Q \ (E ∪ S)) := by
  have hsub : Q ⊆ (Q \ (E ∪ S)) ∪ (E ∪ S) := by
    intro t ht
    by_cases hbad : t ∈ E ∪ S
    · exact Or.inr hbad
    · exact Or.inl ⟨ht, hbad⟩
  have hmass := (measureReal_mono (μ := μ) hsub (measure_ne_top _ _)).trans
    ((measureReal_union_le (μ := μ) (Q \ (E ∪ S)) (E ∪ S)).trans
      (add_le_add le_rfl (measureReal_union_le (μ := μ) E S)))
  have hδ : δ * w ≤ (3 / 200 : ℝ) * w := mul_le_mul_of_nonneg_right hsmall hw
  linarith

lemma resample_prescribed {bg : Background} (e : Edge A.n) {Q : Set ℝ}
    (hQ : R.G.w e / 20 ≤ (R.G.μ e).real Q)
    (hE : (R.G.μ e).real (edgeException R e (d2 bg)) ≤
      R.N ^ (-d2 bg) * R.G.w e)
    (hS : (R.G.μ e).real (strongCentreBad R e bg) ≤ (1 / 100 : ℝ) * R.G.w e)
    (hsmall : R.N ^ (-d2 bg) ≤ (3 : ℝ) / 200) :
    R.G.w e / 40 ≤
      (R.G.μ e).real (Q \ (edgeException R e (d2 bg) ∪ strongCentreBad R e bg)) :=
  haveI : IsFiniteMeasure (R.G.μ e) := (R.G.extra e).ω.finite
  measure_sdiff_union (μ := R.G.μ e) hQ hE hS (R.G.extra e).w_pos.le hsmall

lemma measure_sdiff_half {μ : Measure ℝ} [IsFiniteMeasure μ]
    {Q E : Set ℝ} {w δ : ℝ}
    (hQ : w / 2 ≤ μ.real Q) (hE : μ.real E ≤ δ * w)
    (hw : 0 ≤ w) (hsmall : δ ≤ (1 : ℝ) / 4) :
    w / 4 ≤ μ.real (Q \ E) := by
  have hsub : Q ⊆ (Q \ E) ∪ E := by
    intro t ht
    by_cases hbad : t ∈ E
    · exact Or.inr hbad
    · exact Or.inl ⟨ht, hbad⟩
  have hmass := (measureReal_mono (μ := μ) hsub (measure_ne_top _ _)).trans
    (measureReal_union_le (μ := μ) _ _)
  have hδ : δ * w ≤ (1 / 4 : ℝ) * w := mul_le_mul_of_nonneg_right hsmall hw
  linarith

lemma resample_interquartile {bg : Background} (e : Edge A.n)
    (hE : (R.G.μ e).real (edgeException R e (d2 bg)) ≤
      R.N ^ (-d2 bg) * R.G.w e)
    (hsmall : R.N ^ (-d2 bg) ≤ (1 : ℝ) / 4) :
    R.G.w e / 4 ≤
      (R.G.μ e).real (R.interquartile e \ edgeException R e (d2 bg)) :=
  haveI : IsFiniteMeasure (R.G.μ e) := (R.G.extra e).ω.finite
  measure_sdiff_half (μ := R.G.μ e) (R.interquartile_mass e) hE
    (R.G.extra e).w_pos.le hsmall

lemma prescribed_inside_interquartile {bg : Background} {Q : Set ℝ} {e : Edge A.n}
    (hQ : Q ⊆ R.interquartile e) :
    Q \ (edgeException R e (d2 bg) ∪ strongCentreBad R e bg) ⊆
      R.interquartile e :=
  sdiff_subset.trans hQ

end
end NewtonI.Physical.Trial
