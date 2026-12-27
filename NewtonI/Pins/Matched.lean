import NewtonI.Pins.ListedMoments

/-! All three estimates of (matchpin), simultaneously at the selected level. -/
open SimpleGraph MeasureTheory Set Filter Function
open scoped ENNReal Topology Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
open Trial Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing
open CoulombR3.Section3 CoulombR3.Section3.Pins
open CoulombR3.Section2.Reduction CoulombR3.Section2.Reduction.Blocks
open CoulombR3.Section2.Sync NewtonI.Forest
namespace Trial
variable {A : Cover.Family} {R S : Trial A} {e : Edge A.n} {i : ℕ}
  {bg : Background} {π t : ℝ}


def pinWindow (R S : Trial A) (v π : ℝ) :=
  R.commonSet S ∩ {x | |x - π| ≤ R.N ^ (-v) / 8}

lemma pinWindow_meas (R S : Trial A) (v π : ℝ) :
    MeasurableSet (R.pinWindow S v π) :=
  measurableSet_Icc.inter (measurableSet_le (measurable_id.sub measurable_const).abs
    measurable_const)

lemma pin_contains (P : LocalTestParams)
    (hc : |π - R.G.τ e| ≤ R.G.H P / 16)
    {x : ℝ} (hx : x ∈ R.P.J) (hw : |x - π| ≤ R.G.H P / 8) :
    x ∈ R.G.window P e := by
  have hd : |x - R.G.τ e| ≤ R.G.H P / 4 := by
    linarith only [R.G.H_pos P, abs_sub_le x π (R.G.τ e), hc, hw]
  obtain ⟨l,u⟩ := abs_le.mp hd
  exact ⟨_root_.max_le ((neg_nonpos.mpr (R.G.path e).back.le).trans hx.1) (by linarith only [l]),
    le_min (hx.2.trans R.P.duration) (by linarith only [u])⟩

lemma pin_kernel_integrable (R S : Trial A) (e : Edge A.n) (π : ℝ) :
    IntegrableOn (fun x => |x-π| * R.kernel S e e x) (R.commonSet S) :=
  (((continuous_id.sub continuous_const).abs.continuousOn).mul
    (R.kernel_cont S e e (R.common_left S) (R.common_right S))).integrableOn_Icc

lemma pin_far_both (f : R.PinFacts bg i) (g : S.PinFacts bg i)
    (r : R.Stopped) (s : S.Stopped) (hr : R.passing e) (hs : S.passing e)
    (qr : R.N ^ (-(1/3:ℝ)+pinLevels bg i) ≤ R.G.Q e)
    (qs : S.N ^ (-(1/3:ℝ)+pinLevels bg i) ≤ S.G.Q e)
    (cr : |π - R.G.τ e| ≤ R.N ^ (-pinLevels bg i) / 16)
    (cs : |π - S.G.τ e| ≤ S.N ^ (-pinLevels bg i) / 16) :
    (∫ x in R.commonSet S \ R.pinWindow S (pinLevels bg i) π, |x - π| * R.kernel S e e x) ≤
      R.N ^ (-pinLevels bg i) := by
  let J := R.commonSet S ∩ {x | R.N ^ (-pinLevels bg i) / 8 ≤ |x-π|}
  have hJ : IsCompact J := isCompact_Icc.inter_right
    (isClosed_le continuous_const (continuous_id.sub continuous_const).abs)
  have sub : J ⊆ R.commonSet S := inter_subset_left
  have a := R.matched_far r hr qr f.margin cr (sub.trans (R.common_left S))
    hJ.measurableSet (fun _ hx => hx.2)
  have b := S.matched_far s hs qs g.margin cs (sub.trans (R.common_right S))
    hJ.measurableSet (fun _ hx => hx.2)
  have hsub : R.commonSet S \ R.pinWindow S (pinLevels bg i) π ⊆ J :=
    fun x hx => ⟨hx.1, (lt_of_not_ge (fun h : |x-π| ≤ R.N ^ (-pinLevels bg i) / 8 => hx.2 ⟨hx.1,h⟩)).le⟩
  have mono := setIntegral_mono_set ((R.pin_kernel_integrable S e π).mono_set sub)
    (Eventually.of_forall (fun x => mul_nonneg (abs_nonneg _) (R.kernel_nonneg S e e x)))
    (Eventually.of_forall (fun _ hx => hsub hx))
  exact mono.trans ((R.kernel_moment_le (e := e) S π hJ.measurableSet hJ
    (sub.trans (R.common_left S)) (sub.trans (R.common_right S))).trans
      ((mul_le_mul_of_nonneg_left (add_le_add a b) (by norm_num : (0:ℝ) ≤ 4)).trans_eq
        (by rw [show S.N = R.N from rfl]; ring)))

def MatchedBounds (R S : Trial A) (bg : Background) (i : ℕ) (e : Edge A.n) (π : ℝ) : Prop :=
  let U := R.pinWindow S (pinLevels bg i) π
  (∫ x in R.commonSet S, |x - π| * R.kernel S e e x) ≤ A.b ^ (3 * centrePow bg + 4) ∧
  (∫ x in R.commonSet S \ U, |x - π| * R.kernel S e e x) ≤ R.N ^ (-pinLevels bg i) ∧
  (∑ l ∈ R.G.neighbors e, ∫ x in U, R.kernel S l l x) ≤
    8 * R.N ^ (-10 * (pinParam bg i).chi)

theorem PinFacts.matched_both (f : R.PinFacts bg i) (g : S.PinFacts bg i)
    (r : R.Stopped) (s : S.Stopped)
    (tr : R.G.Tests (pinParam bg i)) (ts : S.G.Tests (pinParam bg i))
    (qr : R.N ^ (-(1/3:ℝ)+pinLevels bg i) ≤ R.G.Q e)
    (qs : S.N ^ (-(1/3:ℝ)+pinLevels bg i) ≤ S.G.Q e)
    (ar : R.G.angle (pinParam bg i) e) (as' : S.G.angle (pinParam bg i) e)
    (hr : |π - R.G.τ e| ≤ A.b ^ centrePow bg * R.G.h e)
    (hs : |π - S.G.τ e| ≤ A.b ^ centrePow bg * S.G.h e) :
    R.MatchedBounds S bg i e π := by
  let P := pinParam bg i
  let U := R.pinWindow S (pinLevels bg i) π
  have sub : U ⊆ R.commonSet S := inter_subset_left
  have pr : R.passing e := ⟨(f.angle ar).1, f.nonbinary qr⟩
  have ps : S.passing e := ⟨(g.angle as').1, g.nonbinary qs⟩
  have cr := f.centre16 tr qr ar hr
  have cs := g.centre16 ts qs as' hs
  refine ⟨R.pin_mass_both S bg f.matched f.base r s pr ps hr hs,
    pin_far_both f g r s pr ps qr qs cr cs, ?_⟩
  have ur : U ⊆ R.G.window P e :=
    fun _ hx => pin_contains P cr (R.common_left S hx.1) hx.2
  have us : U ⊆ S.G.window P e :=
    fun _ hx => pin_contains P cs (R.common_right S hx.1) hx.2
  have a := (R.totalD_mono ur measurableSet_Icc).trans
    (R.G.angular_window P f.sizes tr ar qr).2.2
  have b := (S.totalD_mono us measurableSet_Icc).trans
    (S.G.angular_window P g.sizes ts as' qs).2.2
  change S.N ^ (-10 * P.chi) ≥ S.G.totalD e U at b
  change R.G.totalD e U ≤ R.N ^ (-10 * P.chi) at a
  exact (R.adjacent_on_part S e (R.pinWindow_meas S _ _) sub).trans
    ((mul_le_mul_of_nonneg_left (add_le_add a b) (by norm_num : (0:ℝ) ≤ 4)).trans_eq
      (by rw [show S.N = R.N from rfl]; ring))

end Trial
end
end NewtonI.Physical
