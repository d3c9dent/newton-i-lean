import CoulombR3.Section3.VolumeBlock
import CoulombR3.Section3.VolumeSlow
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}


variable {N T R c a A r u q t y s p d : ℝ} {z z' : PhasePoint}


variable {U : Pins.Calibration} {ν : ℝ}

variable {X : ℝ}

lemma slow_box (a T N ν X : ℝ) :
    InBox (slowPin a T N ν X) a T (X*slowScale N ν) (X*slowScale N ν) (slowHeight N ν) := by
  intro j h
  by_cases y : j ∈ slowBox a T N ν X
  · refine ⟨⟨y.1,?_,?_⟩,by simp [slowPin,y]⟩
    · simpa [FreePin.ball] using (le_trans (le_add_of_nonneg_right (norm_nonneg _)) y.2)
    simpa [FreePin.ball] using (le_trans (le_add_of_nonneg_left (norm_nonneg _)) y.2)
  simp [slowPin,y] at h

def slowVol (a T X : ℝ) := (T+a) * unitBallVolumeR3 ^ 2 * X^6

theorem slow_mass (hp : 0 < N) (tp : 0 < T) (ap : 0 < a) (xp : 0 < X)
    (h : slowVol a T X ≤ N^ν) :
    volume.withDensity (slowPin a T N ν X) univ ≤ ENNReal.ofReal (N^(-(2/3:ℝ)+15*ν)) := by
  have x : 0 < X*slowScale N ν := by unfold slowScale; positivity
  have z : 0 < slowHeight N ν := by unfold slowHeight; positivity
  refine ((slow_box a T N ν X).mass x.le x.le tp ap z.le).trans (ENNReal.ofReal_le_ofReal ?_)
  apply le_trans _ (slowpin_mass_bound hp h)
  exact le_of_eq (by unfold slowHeight slowVol slowScale; ring)

lemma slow_four (hp : 0 < N) (ν : ℝ) :
    slowHeight N ν * slowScale N ν ^ 4 = N^(12*ν) := by
  unfold slowHeight slowScale
  rw [←Real.rpow_mul_natCast hp.le,←Real.rpow_add hp]
  push_cast; ring_nf

theorem slow_rough (hp : 0 < N) (xp : 0 < X) (rp : 0 < R)
    (h : unitBallVolumeR3*X^4 ≤ N^ν) (u : X*slowScale N ν ≤ R) (a T : ℝ) :
    ∃ m : Measure R3, IsProbabilityMeasure m ∧
      volume.withDensity (slowPin a T N ν X) ≤ ENNReal.ofReal (N^(13*ν)) • FreePin.ref a T R m := by
  have x : 0 < X*slowScale N ν := by unfold slowScale; positivity
  have z : 0 < slowHeight N ν := by unfold slowHeight; positivity
  obtain ⟨m,g,e⟩ := (slow_box a T N ν X).rough x.le x.le z.le rp u
  refine ⟨m,g,e.trans ?_⟩
  intro E
  rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = unitBallVolumeR3 * X^4 * (slowHeight N ν * slowScale N ν^4) := by ring
    _ ≤ N^ν * (slowHeight N ν * slowScale N ν^4) := by gcongr
    _ = _ := by rw [slow_four hp,←Real.rpow_add hp]; ring_nf

theorem slow_laws (tp : 0 < T) (ap : 0 < a) (xp : 0 < X) (rp : 0 < R)
    (v : 0 < ν) (l : ν < 1/3) : ∀ᶠ N in atTop,
    volume.withDensity (slowPin a T N ν X) univ ≤ ENNReal.ofReal (N^(-(2/3:ℝ)+15*ν)) ∧
    ∃ m : Measure R3, IsProbabilityMeasure m ∧
      volume.withDensity (slowPin a T N ν X) ≤ ENNReal.ofReal (N^(13*ν)) • FreePin.ref a T R m := by
  have t := tendsto_rpow_atTop v
  have f := (tendsto_rpow_neg_atTop (sub_pos.mpr l)).const_mul X
  rw [mul_zero] at f
  filter_upwards [eventually_gt_atTop (0:ℝ),t.eventually (eventually_ge_atTop (slowVol a T X)),
    t.eventually (eventually_ge_atTop (unitBallVolumeR3*X^4)),f.eventually (ge_mem_nhds rp)]
    with N hn u p g
  exact ⟨slow_mass hn tp ap xp u, slow_rough hn xp rp p
    (by unfold slowScale; rw [show -(1/3:ℝ)+ν = -(1/3-ν) by ring]; exact g) a T⟩

end
end CoulombR3.Section3.TreeVolume
