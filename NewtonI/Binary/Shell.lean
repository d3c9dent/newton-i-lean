import NewtonI.Binary.Coordinates

/-! The thin velocity shell in l:binaryvolume. Controlling only velocity
by a ball would lose the required power of the small radius. -/
open MeasureTheory Set Function Filter Metric
open scoped ENNReal Topology Classical
open CoulombR3.Section1
namespace NewtonI.Binary
noncomputable section
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 8192

def shell (a δ : ℝ) := {v : R3 | |‖v‖^2 - a| ≤ δ}

lemma cube_diff {a c δ : ℝ} (ha : 0 ≤ a) (hc : a ≤ c) (h : c^2-a^2 ≤ 2*δ) :
    c^3-a^3 ≤ 4*δ*c := by
  have hc' := ha.trans hc
  have h1 : 0 ≤ c^2+c*a-a^2 := by nlinarith
  linarith [mul_nonneg (sub_nonneg.mpr hc) h1,mul_le_mul_of_nonneg_right h hc']

theorem shell_volume {a δ V : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ δ) (hv : 0 ≤ V)
    (h : a+δ ≤ V^2) :
    volume (shell a δ) ≤ ENNReal.ofReal (Pair.ballC * (4*δ*V)) := by
  let l := Real.sqrt (a-δ)
  let r := Real.sqrt (a+δ)
  have hl : 0 ≤ l := Real.sqrt_nonneg _
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hle : l ≤ r := Real.sqrt_le_sqrt (by linarith)
  have hsq : r^2-l^2 ≤ 2*δ := by
    unfold r l
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt']
    linarith [le_max_left (a-δ) 0]
  have hV : r ≤ V := (Real.sqrt_le_iff.mpr ⟨hv,h⟩)
  have hs : shell a δ ⊆ closedBall 0 r \ ball (0:R3) l := by
    intro v hx
    change |‖v‖^2 - a| ≤ δ at hx
    obtain ⟨h1,h2⟩ := abs_le.mp hx
    rw [Set.mem_sdiff,mem_closedBall,mem_ball,dist_zero_right,not_lt]
    exact ⟨(Real.le_sqrt (norm_nonneg v) (by positivity)).mpr (by linarith),
      Real.sqrt_le_iff.mpr ⟨norm_nonneg v,by linarith⟩⟩
  have hsub : ball (0:R3) l ⊆ closedBall 0 r :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall hle)
  have hp := Pair.ballC_pos
  apply (measure_mono hs).trans
  rw [measure_sdiff hsub measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
    ColdMeanField.volume_closedBall_R3 _ hr,ColdMeanField.volume_ball_R3 _ hl,
    ← ENNReal.ofReal_sub _ (by positivity),← mul_sub]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    ((cube_diff hl hle hsq).trans (mul_le_mul_of_nonneg_left hV (by positivity))) hp.le)

def annulus (R E : ℝ) : Set PhasePoint :=
  {z | R ≤ ‖z.1‖ ∧ ‖z.1‖ ≤ 2*R ∧ |Pair.energy 1 z.1 z.2| ≤ E}

lemma annulus_meas (R E : ℝ) : MeasurableSet (annulus R E) := by
  have hy : Measurable (fun z : PhasePoint => ‖z.1‖) := measurable_fst.norm
  have hf : Measurable (fun z : PhasePoint => |Pair.energy 1 z.1 z.2|) := by
    unfold Pair.energy; fun_prop
  exact (measurableSet_le measurable_const hy).inter
    ((measurableSet_le hy measurable_const).inter (measurableSet_le hf measurable_const))

theorem annulus_volume {R E V : ℝ} (hr : 0 < R) (he : 0 ≤ E) (hv : 0 ≤ V)
    (h : 4*R⁻¹ + 2*E ≤ V^2) :
    volume (annulus R E) ≤ ENNReal.ofReal
      ((Pair.ballC*(8*E*V)) * (Pair.ballC*(2*R)^3)) := by
  let C := Pair.ballC*(8*E*V)
  let U := closedBall (0:R3) (2*R)
  have hh (y : R3) : volume (Prod.mk y ⁻¹' annulus R E) ≤
      U.indicator (fun _ => ENNReal.ofReal C) y := by
    by_cases hy : y ∈ U ∧ R ≤ ‖y‖
    · rw [indicator_of_mem hy.1]
      have ht : 4*‖y‖⁻¹ + 2*E ≤ V^2 :=
        le_trans (add_le_add (mul_le_mul_of_nonneg_left (inv_anti₀ hr hy.2)
          (by norm_num : (0:ℝ) ≤ 4)) le_rfl) h
      have hsub : Prod.mk y ⁻¹' annulus R E ⊆ shell (4*‖y‖⁻¹) (2*E) := by
        intro v hv'
        have he' : |Pair.energy 1 y v| ≤ E := hv'.2.2
        unfold Pair.energy at he'
        change |‖v‖^2 - 4*‖y‖⁻¹| ≤ 2*E
        exact abs_le.mpr ⟨by linarith [(abs_le.mp he').1],by linarith [(abs_le.mp he').2]⟩
      apply (measure_mono hsub).trans
      have hb := shell_volume (by positivity : 0 ≤ 4*‖y‖⁻¹) (by positivity : 0 ≤ 2*E) hv ht
      rwa [show 4*(2*E) = 8*E by ring] at hb
    · have h0 : Prod.mk y ⁻¹' annulus R E = ∅ := eq_empty_of_forall_notMem fun v h' =>
        hy ⟨by rw [show U = _ from rfl,mem_closedBall,dist_zero_right]; exact h'.2.1,h'.1⟩
      rw [h0,measure_empty]; exact zero_le
  have hp := Pair.ballC_pos
  change (volume.prod volume) (annulus R E) ≤ _
  rw [Measure.prod_apply (annulus_meas _ _)]
  apply (lintegral_mono hh).trans
  rw [lintegral_indicator (show MeasurableSet U from measurableSet_closedBall),
    setLIntegral_const,ENNReal.ofReal_mul (show 0 ≤ Pair.ballC*(8*E*V) by positivity)]
  exact le_of_eq (congrArg (fun x => ENNReal.ofReal C * x)
    (ColdMeanField.volume_closedBall_R3 0 (by positivity : 0 ≤ 2*R)))

end
end NewtonI.Binary
