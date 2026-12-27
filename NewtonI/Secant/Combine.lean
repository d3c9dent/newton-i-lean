import NewtonI.Secant.Kernel
import NewtonI.Secant.Enhanced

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

variable {k : ℕ} {B D J : Set ℝ} {x y w v : ℝ}

abbrev price (e : Edge A.n) (w : ℝ) := (R.G.extra e).cost (R.plus e) w
lemma price_nn (e : Edge A.n) (w : ℝ) : 0 ≤ R.price e w := Real.sqrt_nonneg _

abbrev Enhanced (e : Edge A.n) (B : Set ℝ) (w : ℝ) :=
  R.Trace e B (R.RC*R.price e w) (R.IC*R.price e w)

lemma pay_trace (h : R.Trace e B (R.RC*R.amp e*(R.G.path e).due x)
    (R.IC*(R.G.path e).due y)) (hx : 0 ≤ x) (hy : y ≤ x) (he : (R.G.extra e).Λ*x ≤ w) :
    R.Enhanced e B w := by
  refine ⟨h.measurable,h.sub,mul_nonneg R.RC_pos.le (R.price_nn _ _),
    fun t ht => (h.inverse t ht).trans ?_,h.impulse.trans ?_⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((R.G.extra e).cost_bound (R.plus_one e) hx he) R.RC_pos.le
  · exact mul_le_mul_of_nonneg_left
      ((R.G.extra e).cost_i (R.plus_one e) hx he hy) R.IC_nn

lemma enhanced_block (s : R.Stopped) (a : R.traceSize) (hb : ¬ R.P.tiny e) (hk : 1 ≤ k) :
    R.Enhanced e ((R.G.path e).slice k) ((R.G.extra e).both k) :=
  R.pay_trace (R.block_trace s a hb hk) ((R.G.path e).dual_nn _)
    (le_add_of_nonneg_left ((R.G.path e).mass_nn _)) ((R.G.extra e).both_bound _)

lemma enhanced_full (s : R.Stopped) (a : R.traceSize) (hb : ¬ R.P.tiny e) :
    R.Enhanced e R.P.J (R.G.w e) :=
  R.pay_trace (R.full_trace s a hb) measureReal_nonneg le_rfl (R.G.extra e).total_bound

variable (S : Trial A)
abbrev secantC := 2*(R.RC*S.IC+S.RC*R.IC)
abbrev secantScale (e f : Edge A.n) :=
  Real.sqrt (R.plus e*S.plus f/((R.G.extra e).Λ*(S.G.extra f).Λ))
abbrev Z := R.P.a.A₀*Real.log R.N
abbrev bill (e f : Edge A.n) (w v : ℝ) := R.secantC S * R.Z * R.secantScale S e f * Real.sqrt (w*v)

lemma combine (hz : R.P.a.A₀ = S.P.a.A₀) (hw : 0 ≤ w) (hv : 0 ≤ v)
    (h : R.Enhanced e B w) (g : S.Enhanced f D v)
    (hr : J ⊆ B) (hs : J ⊆ D) (hm : MeasurableSet J) :
    (∫ t in J, R.kernel S e f t) ≤ R.bill S e f w v := by
  apply (mul_le_mul_iff_right₀ R.nn).mp
  refine (R.cross_bound S h g hr hs hm).trans_eq ?_
  have hp : R.price e w*S.price f v = R.N*R.Z*R.secantScale S e f*Real.sqrt (w*v) :=
    (R.G.extra e).cost_mul (S.G.extra f) rfl
      (congrArg (fun x : ℝ => x*Real.log R.N) hz)
      (R.plus_one e) (S.plus_one f) hw hv
  calc
    _ = R.secantC S * (R.price e w*S.price f v) := by unfold secantC; ring
    _ = _ := by rw [hp,bill]; ring

/-- Lemma l:secant on an arbitrary measurable part of the common block.
Both the index pair and the prefix length can differ. -/
theorem lemma_secant (s : R.Stopped) (s' : S.Stopped) (a : R.traceSize) (a' : S.traceSize)
    (hz : R.P.a.A₀ = S.P.a.A₀) (hb : ¬ R.P.tiny e) (hb' : ¬ S.P.tiny f) (hk : 1 ≤ k)
    (hm : MeasurableSet J) (hj : J ⊆ blockTrunc A.T R.N (min R.P.s S.P.s) k) :
    (∫ t in J, R.kernel S e f t) ≤
      R.bill S e f ((R.G.extra e).both k) ((S.G.extra f).both k) := by
  apply R.combine S hz ((R.G.extra e).both_nn _) ((S.G.extra f).both_nn _)
    (R.enhanced_block s a hb hk) (S.enhanced_block s' a' hb' hk) _ _ hm
  · exact fun _ ht => ⟨(hj ht).1,(hj ht).2.1,(le_min_iff.mp (hj ht).2.2).1⟩
  · exact fun _ ht => ⟨(hj ht).1,(hj ht).2.1,(le_min_iff.mp (hj ht).2.2).2⟩

theorem full_secant (s : R.Stopped) (s' : S.Stopped) (a : R.traceSize) (a' : S.traceSize)
    (hz : R.P.a.A₀ = S.P.a.A₀) (hb : ¬ R.P.tiny e) (hb' : ¬ S.P.tiny f)
    (hm : MeasurableSet J) (hj : J ⊆ R.P.J ∩ S.P.J) :
    (∫ t in J, R.kernel S e f t) ≤ R.bill S e f (R.G.w e) (S.G.w f) :=
  R.combine S hz (R.G.ww _).le (S.G.ww _).le (R.enhanced_full s a hb)
    (S.enhanced_full s' a' hb') (hj.trans inter_subset_left) (hj.trans inter_subset_right) hm

end
end NewtonI.Physical.Trial
