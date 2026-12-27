import NewtonI.Single.Pinned
import NewtonI.Slow.Passages
import NewtonI.Pins.Newtime
import NewtonI.Pins.PinMoments

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2 Interval
open CoulombR3.Section1
namespace NewtonI.Slow
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 1600
set_option synthInstance.maxHeartbeats 90000

variable {N m q M a b c K B d : ℝ}
variable {J z u t E : ℝ} {X V F : ℝ → ℝ}
open Particles Physical Physical.Trial Physical.Prefix
variable {A : Cover.Family} {R S : Trial A} {bg : Background} {e : Edge A.n}
  {s v Z Y : ℝ} {i j : Fin A.n}

lemma recent_moment (hm : profilePower A = bg.p) (p : R.Stopped) (h : R.deep e)
    (pin : s ∈ R.traverse p h)
    {I : Set ℝ} (sub : I ⊆ R.P.J) (me : MeasurableSet I) :
    (∫ t in I, |t-s| * (R.G.path e).D t) ≤
      3456002 * A.b^centrePow bg + 241*(A.b^centrePow bg)^2 := by
  let Y := R.G.path e
  have a := R.arc_moment p h.1
  rw [intervalIntegral.integral_of_le Y.origin,←integral_Icc_eq_integral_Ioc] at a
  have d (u : ℝ) : IntegrableOn (fun t => |t-u| * Y.D t) R.P.J :=
    (((continuousOn_id.sub continuousOn_const).abs).mul Y.cD).integrableOn_Icc
  have shift := R.traverse_centre p h pin (le_refl (241:ℝ))
  have w : |s-R.G.τ e| * R.G.star e ≤ 241*(A.b^centrePow bg)^2 := by
    have k := (angle hm p h.1).1
    refine (mul_le_mul_of_nonneg_right shift (show 0 ≤ R.G.star e from measureReal_nonneg)).trans ?_
    rw [mul_assoc,sq]
    exact mul_le_mul_of_nonneg_left ((R.star_mul_width_le p h.1.1).trans
      (mul_le_mul (R.pin_K_bound hm A.large) k (R.G.θ_pos e).le (pow_nonneg A.bp.le _))) (by norm_num)
  have f : IntegrableOn Y.D I := Y.cD.integrableOn_Icc.mono_set sub
  have m := (d (R.G.τ e)).mono_set sub
  refine (setIntegral_mono_on ((d s).mono_set sub) (m.add (f.const_mul |s-R.G.τ e|)) me
    (fun t ht => ?_)).trans ?_
  · change |t-s| * Y.D t ≤ |t-R.G.τ e| * Y.D t + |s-R.G.τ e| * Y.D t
    rw [←add_mul,abs_sub_comm s]
    exact mul_le_mul_of_nonneg_right (abs_sub_le ..) (Y.D_nn (sub ht))
  simp only [Pi.add_apply]
  rw [integral_add m (f.const_mul _),integral_const_mul]
  refine add_le_add ?_ ((mul_le_mul_of_nonneg_left (R.integral_D_le_star (e:=e) sub)
    (abs_nonneg _)).trans w)
  have b := setIntegral_mono_set (d (R.G.τ e)) (ae_restrict_of_forall_mem measurableSet_Icc
    (fun t ht => mul_nonneg (abs_nonneg _) (Y.D_nn ht))) sub.eventuallySubset
  exact b.trans (a.trans (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans
    (angle hm p h.1).1) (by norm_num)))

lemma through_pin (hm : profilePower A = bg.p)
    (p : R.Stopped) (q : S.Stopped) (h : R.deep e) (k : S.deep e)
    (pin : s ∈ R.traverse p h) (pin' : s ∈ S.traverse q k) :
    (∫ t in R.commonSet S, |t-s| * R.kernel S e e t) ≤ common (A.b^centrePow bg) := by
  have l := R.common_left S
  have r := R.common_right S
  apply (R.kernel_moment_le (e:=e) S s measurableSet_Icc isCompact_Icc l r).trans
  have a := recent_moment hm p h pin l measurableSet_Icc
  have b := recent_moment hm q k pin' r measurableSet_Icc
  unfold common
  linarith only [a,b,sq_nonneg (A.b^centrePow bg),pow_nonneg A.bp.le (centrePow bg)]

end
end NewtonI.Slow

