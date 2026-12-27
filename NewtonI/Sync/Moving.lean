import NewtonI.Sync.Quantile

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Timing
noncomputable section
set_option maxHeartbeats 950000

open CoulombR3.Section2 Pair Weights Particles Physical Physical.Prefix
open scoped Classical Sym2
set_option maxRecDepth 3800
variable {A : Cover.Family} {q : Settings} {n : ℕ} {t u p d U C D K N L r b s : ℝ}

open Sync
/-- Inverting a continuous family of distribution functions. We only
require continuity at each fixed query and continuity of total mass.
The endpoints and the density may both vary. -/
theorem moving {a b : ℝ → ℝ} {μ : ℝ → Measure ℝ}
    (ha : Continuous a) (hb : Continuous b)
    (law : ∀ t, Law (μ t) (a t) (b t))
    (hc : ∀ x, Continuous (fun t => cdf (μ t) x))
    (hm : Continuous (fun t => (μ t).real univ)) (p : ℝ) :
    Continuous (fun t => quant (μ t) (a t) (b t) (b t) p) := by
  let q := fun t => quant (μ t) (a t) (b t) (b t) p
  let y := fun t => (max 0 (min p 1))*(μ t).real univ
  have hy : Continuous y := continuous_const.mul hm
  have he (t) : cdf (μ t) (q t) = y t := by
    unfold q y
    rw [((law t).spec _ _).2,(law t).right]
  have hq (t) : q t ∈ Icc (a t) (b t) := ((law t).spec _ _).1
  have mono (t) : Monotone (cdf (μ t)) := by
    let := (law t).finite
    exact fun x y h => measureReal_mono (Iic_subset_Iic.mpr h)
  change Continuous q
  rw [continuous_iff_continuousAt]
  intro t
  apply tendsto_order.mpr
  constructor
  · intro x hx
    by_cases h : a t ≤ x
    · have hu := (law t).strict (show x ∈ Icc (a t) (b t) from
        ⟨h,hx.le.trans (hq _).2⟩) (hq t) hx
      rw [he] at hu
      filter_upwards [((hc x).continuousAt.eventually_lt hy.continuousAt hu)] with v hv
      exact lt_of_not_ge (fun hh => hv.not_ge ((he v).ge.trans (mono v hh)))
    · filter_upwards [ha.continuousAt.eventually (lt_mem_nhds (lt_of_not_ge h))] with v hv
      exact hv.trans_le (hq v).1
  · intro x hx
    by_cases h : x ≤ b t
    · have hu := (law t).strict (hq t) (show x ∈ Icc (a t) (b t) from
        ⟨(hq _).1.trans hx.le,h⟩) hx
      rw [he] at hu
      filter_upwards [hy.continuousAt.eventually_lt (hc x).continuousAt hu] with v hv
      exact lt_of_not_ge (fun hh => hv.not_ge ((mono v hh).trans_eq (he v)))
    · filter_upwards [hb.continuousAt.eventually (gt_mem_nhds (lt_of_not_ge h))] with v hv
      exact (hq v).2.trans_lt hv

end
end NewtonI.Timing
