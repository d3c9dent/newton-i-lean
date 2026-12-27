import NewtonI.Pins.PinMoments

/-! §6.2. The far part of a matched passage costs O(1 / (N Q³ H)).
This avoids any loss of a factor θ when moving the pin. -/
open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 3600
open Pair Weights Particles Prefix Passage CoulombR3.Section2 NewtonI.Occupation
open scoped Classical Sym2
variable {A : Cover.Family} (R : Trial A) {e : Edge A.n}


lemma passage_moment_far (s : R.Stopped) (hp : R.passing e) {d : ℝ} (hd : 0 < d) :
    (∫ x in R.P.J ∩ {x | d ≤ |x - R.G.τ e|}, |x - R.G.τ e| * (R.G.path e).D x) ≤
      3456000 * R.N⁻¹ / (R.G.Q e ^ 3 * d) := by
  let X := R.arc s hp
  have hQ := X.QQ
  have hm := X.mm
  have ht := X.tails X.cmoment hd.le
    (show 0 ≤ (120^3*X.m/X.Q^3)/d by positivity) (fun J => J.tail_moment hd)
  have eq : X.D = (R.G.path e).D := by
    rw [← R.signal s hp]
    rfl
  change (∫ x in X.tail d, |x - X.τ| * X.D x) ≤ _ at ht
  rw [eq] at ht
  refine ht.trans_eq ?_
  have hq : X.Q = R.G.Q e := R.arc_Q s hp
  have hn : X.m = R.N⁻¹ := rfl
  rw [hq, hn]
  ring

/-- Outside the window, the distance to the pin is at most twice the distance
to periapsis, also for an incomplete passage ending at the minimum. -/
lemma passage_moment_outside (s : R.Stopped) (hp : R.passing e)
    {d π : ℝ} (hd : 0 < d) (hc : |π - R.G.τ e| ≤ d)
    {J : Set ℝ} (hJ : J ⊆ R.P.J) (hJm : MeasurableSet J)
    (hf : ∀ x ∈ J, 2*d ≤ |x - π|) :
    (∫ x in J, |x - π| * (R.G.path e).D x) ≤
      2 * (3456000 * R.N⁻¹ / (R.G.Q e ^ 3 * d)) := by
  let Y := R.G.path e
  let U := R.P.J ∩ {x | d ≤ |x - R.G.τ e|}
  have hU : MeasurableSet U :=
    measurableSet_Icc.inter (measurableSet_le measurable_const
      (measurable_id.sub measurable_const).abs)
  have tri (x : ℝ) : |x - π| ≤ |x - R.G.τ e| + d :=
    (abs_sub_le x (R.G.τ e) π).trans (add_le_add le_rfl ((abs_sub_comm _ _).le.trans hc))
  have hx (x : ℝ) (h : x ∈ J) : d ≤ |x - R.G.τ e| := by
    linarith only [tri x, hf x h]
  have sub : J ⊆ U := fun x h => ⟨hJ h, hx x h⟩
  have int (a : ℝ) : IntegrableOn (fun x => |x-a| * Y.D x) Y.J :=
    Y.interval Subset.rfl (((continuous_id.sub continuous_const).abs.continuousOn).mul Y.cD)
  have mono : (∫ x in J, |x - R.G.τ e| * Y.D x) ≤
      ∫ x in U, |x - R.G.τ e| * Y.D x := by
    apply setIntegral_mono_set ((int _).mono_set (show U ⊆ Y.J from inter_subset_left))
    · filter_upwards [ae_restrict_mem hU] with x h
      exact mul_nonneg (abs_nonneg _) (Y.D_nn h.1)
    · exact Eventually.of_forall (fun x h => sub h)
  have cmp := setIntegral_mono_on ((int π).mono_set hJ)
    (((int (R.G.τ e)).mono_set hJ).const_mul 2) hJm (by
      intro x h
      change |x - π| * Y.D x ≤ 2 * (|x - R.G.τ e| * Y.D x)
      rw [← mul_assoc (2:ℝ) |x - R.G.τ e|]
      exact mul_le_mul_of_nonneg_right (by linarith only [tri x, hx x h]) (Y.D_nn (hJ h)))
  rw [integral_const_mul] at cmp
  exact cmp.trans (mul_le_mul_of_nonneg_left
    (mono.trans (R.passage_moment_far s hp hd)) (by norm_num))

lemma tail_scale {N Q ν : ℝ} (hn : 0 < N) (hq : N ^ (-(1/3:ℝ)+ν) ≤ Q)
    (hlarge : 884736000 ≤ N ^ ν) :
    2 * (3456000 * N⁻¹ / (Q ^ 3 * (N ^ (-ν) / 16))) ≤ N ^ (-ν) / 8 := by
  have hQ := (Real.rpow_pos_of_pos hn _).trans_le hq
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  have hh : (N ^ (-(1/3:ℝ)+ν)) ^ 3 * N ^ (-ν) * N ^ (-ν) = N⁻¹ * N ^ ν := by
    rw [← Real.rpow_mul_natCast hn.le, ← Real.rpow_add hn, ← Real.rpow_add hn,
      ← Real.rpow_neg_one, ← Real.rpow_add hn]
    congr 1
    push_cast
    ring
  calc
    _ ≤ N⁻¹ * N ^ ν / 128 := by
      linarith only [mul_le_mul_of_nonneg_left hlarge (inv_pos.mpr hn).le]
    _ = N ^ (-ν) / 8 * ((N ^ (-(1/3:ℝ)+ν)) ^ 3 * (N ^ (-ν) / 16)) := by
      rw [← hh]; ring
    _ ≤ _ := by gcongr

lemma matched_far (s : R.Stopped) (hp : R.passing e) {ν π : ℝ}
    (hq : R.N ^ (-(1/3:ℝ)+ν) ≤ R.G.Q e) (hlarge : 884736000 ≤ R.N ^ ν)
    (hc : |π - R.G.τ e| ≤ R.N ^ (-ν) / 16)
    {J : Set ℝ} (hJ : J ⊆ R.P.J) (hJm : MeasurableSet J)
    (hf : ∀ x ∈ J, R.N ^ (-ν)/8 ≤ |x - π|) :
    (∫ x in J, |x - π| * (R.G.path e).D x) ≤ R.N ^ (-ν) / 8 :=
  (R.passage_moment_outside s hp (div_pos (Real.rpow_pos_of_pos R.nn _) (by norm_num))
    hc hJ hJm (fun x h => by linarith only [hf x h])).trans (tail_scale R.nn hq hlarge)

end
end NewtonI.Physical.Trial
