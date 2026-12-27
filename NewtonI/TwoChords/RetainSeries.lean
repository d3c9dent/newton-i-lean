-- Adapted from CoulombR3/Section3/RetainSeries.lean for the Newton comparison dynamics.
import NewtonI.TwoChords.RetainSlice
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.TwoChords
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph CoulombR3.Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 80000
open CoulombR3.Section3.TwoChords (many_marks separate)
variable {B : Coarse.Kit} [NewtonI.Spread.Short B] {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open CoulombR3.Section3.TwoChords.CoreGraph FirstEquality
open NewtonI.Lag
open CoulombR3.Section3.Lag (Circuit box content box_mem box_m ball_eq box_eq sphere)
open SimpleGraph.Walk Reduction.Blocks

variable {V : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V}
    {x y z u v : V} {S T A : Finset V} {e f : Sym2 V} {E H F : Finset (Sym2 V)}
    {p : G.Walk x y} {q : G.Walk y x} {c : G.Walk x x} {n k : ℕ}
    {τ : Sym2 V → ℝ} {d a b : ℝ}

variable {M : Model V} {L₁ : Scene B V} {l : CoulombR3.Section3.TwoChords.CoreGraph.Ring G} {R : ℝ}
    {P : V → PhasePoint} {Y : V → ℝ → PhasePoint} {J : Set ℝ}
    {Ω : Type} [MeasurableSpace Ω] {α β : ℝ≥0∞}
namespace Model

variable {R₁ : ℝ} {h : CoulombR3.Section3.Lag.Circuit V} {P₀ : l.rim → PhasePoint}
    {H₀ : l.rim → ℝ}

def sumBands (d : ℝ) (f : ℝ → Ω → ℝ≥0∞) (u : Ω) :=
  ∑' n, if octave d n ≤ 1 then f (octave d n) u else 0

lemma sumBands_m {f : ℝ → Ω → ℝ≥0∞} (h : ∀ t, Measurable (f t)) :
    Measurable (sumBands d f) := by
  apply Measurable.tsum
  intro i
  by_cases m : octave d i ≤ 1
  · simpa only [m,↓reduceIte] using h (octave d i)
  · simp only [m,↓reduceIte]; exact measurable_const

lemma band_lower {f : ℝ → Ω → ℝ≥0∞} {u : Ω} (h : octave d n ≤ 1)
    (t : α ≤ f (octave d n) u) : α ≤ sumBands d f u := by
  unfold sumBands
  refine le_trans ?_ (le_tsum _ n)
  rwa [ite_eq_left h]

lemma sumBands_swap {f : ℝ → Ω → ℝ≥0∞} {μ : Measure Ω} (h : ∀ t, Measurable (f t)) :
    (∫⁻ u, sumBands d f u ∂μ) =
    ∑' n, if octave d n ≤ 1 then (∫⁻ u, f (octave d n) u ∂μ) else 0 := by
  unfold sumBands
  rw [lintegral_tsum]
  · apply tsum_congr
    intro n
    by_cases m : octave d n ≤ 1 <;> simp [m]
  intro n
  by_cases m : octave d n ≤ 1
  · simpa only [m,↓reduceIte] using (h (octave d n)).aemeasurable (μ:=μ)
  · simp only [m,↓reduceIte]; exact aemeasurable_const

lemma sumBands_le {f : ℝ → Ω → ℝ≥0∞} {μ : Measure Ω} (p : 0 < d)
    (m : ∀ t, Measurable (f t))
    (h : ∀ t, 0 < t → t ≤ 1 → ∫⁻ u, f t u ∂μ ≤ α * ENNReal.ofReal t⁻¹) :
    (∫⁻ u, sumBands d f u ∂μ) ≤ α * ENNReal.ofReal d⁻¹ * 4 := by
  rw [sumBands_swap m]
  calc
    _ ≤ ∑' n : ℕ, (α * ENNReal.ofReal d⁻¹ * 2) * (2:ℝ≥0∞)⁻¹ ^ n := by
      apply tsum_le_tsum
      intro n
      dsimp only
      split
      next i =>
        refine (h _ (by unfold octave; positivity) i).trans_eq ?_
        rw [show (octave d n)⁻¹ = d⁻¹ * 2 * ((2:ℝ)⁻¹)^n by
          rw [octave, inv_pow]; field_simp,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2),
          ENNReal.ofReal_ofNat]
        simp only [mul_assoc]
      exact bot_le
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two,inv_inv,
        mul_assoc,show (2:ℝ≥0∞)*2 = 4 by norm_num]

lemma time_bands (M : Model V) (data : RoughFieldData B.Tbar B.T)
    (l : CoulombR3.Section3.TwoChords.CoreGraph.Ring G) (R d : ℝ) (P : V → PhasePoint) :
    timeMass G.edgeFinset (sumBands d (fun t => M.band B data.field l R t P)) ≤
      sumBands d (M.bandMajor data l R) P := by
  unfold timeMass lmarginal
  rw [show (fun t => sumBands d (fun a => M.band B data.field l R a P)
      (updateFinset 0 G.edgeFinset t)) = sumBands d (fun a t => M.band B data.field l R a P
        (updateFinset 0 G.edgeFinset t)) from rfl]
  rw [sumBands_swap (f:=fun a t => M.band B data.field l R a P (updateFinset 0 G.edgeFinset t))
    (fun i => (M.band_m B data.field l R i P).comp measurable_updateFinset)]
  refine tsum_le_tsum fun n => ?_
  by_cases h : octave d n ≤ 1
  · simp only [h,↓reduceIte]
    exact time_slice ..
  simp [h]

end Model

end
end NewtonI.TwoChords
