import NewtonI.Secant.Combine

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2
open scoped Classical
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u : ℝ} {i j : Fin A.n}

variable (S : Trial A) {J : Set ℝ}

lemma due_product (hz : R.P.a.A₀ = S.P.a.A₀) (e f : Edge A.n) :
    (R.G.path e).due (R.G.w e)*(S.G.path f).due (S.G.w f) =
      R.N*R.Z*Real.sqrt (R.G.w e*S.G.w f) := by
  have hn := R.nn
  have hz' : 0 < R.Z := (R.G.path e).ZZ
  have hw := R.G.ww e
  have he : (S.G.path f).Z = R.Z := congrArg (fun x : ℝ => x*Real.log R.N) hz.symm
  change Real.sqrt (R.N*(R.Z*R.G.w e))*Real.sqrt (R.N*((S.G.path f).Z*S.G.w f)) = _
  rw [he,← Real.sqrt_mul (by positivity)]
  conv_rhs => rw [← Real.sqrt_mul_self (mul_pos hn hz').le,← Real.sqrt_mul (by positivity)]
  congr 1
  ring

/-- Whole prefix including binaries. -/
theorem any_secant (s : R.Stopped) (s' : S.Stopped) (a : R.traceSize) (a' : S.traceSize)
    (hz : R.P.a.A₀ = S.P.a.A₀) (e f : Edge A.n) (hm : MeasurableSet J)
    (hj : J ⊆ R.P.J ∩ S.P.J) :
    (∫ t in J, R.kernel S e f t) ≤ 4*A.b^202*R.Z*Real.sqrt (R.G.w e*S.G.w f) := by
  apply (mul_le_mul_iff_right₀ R.nn).mp
  refine (R.cross_bound S (R.any_trace s a e) (S.any_trace s' a' f)
    (hj.trans inter_subset_left) (hj.trans inter_subset_right) hm).trans_eq ?_
  calc
    _ = 4*A.b^202*((R.G.path e).due (R.G.w e)*(S.G.path f).due (S.G.w f)) := by ring
    _ = _ := by rw [R.due_product S hz]; ring

end
end NewtonI.Physical.Trial
