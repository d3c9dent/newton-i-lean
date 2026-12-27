import CoulombR3.Section3.VolumeMark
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


def markFee (T a R A : ℝ) := ((1+R/a)+(2/T*R+4))/A

lemma markFee_pos (tp : 0 < T) (ap : 0 < a) (rp : 0 < R) (p : 0 < A) :
    0 < markFee T a R A := by unfold markFee; positivity

lemma rate_sub (l A : ℝ) (h : s ≤ T) (p : RoughPin) :
    rate N a l A s p ≤ rate N a l A T p := by
  apply mul_le_mul_right
  apply add_le_add le_rfl
  by_cases b : p.1 ∈ Ioc 0 s
  · simp [b,show p.1 ∈ Ioc 0 T from ⟨b.1,b.2.trans h⟩]
  simp [b]

lemma supported {l : ℝ} (r : rate N a l A s (t,z) ≠ 0) (p : 0 < T) :
    t ∈ Icc (-a) T ∧ |min t 0| ≤ band N a z ∨ t ∈ Ioc 0 s := by
  by_cases b : t ∈ Ioc 0 s
  · exact .inr b
  have a : t ∈ Icc (-band N a z) 0 := by
    by_contra q; simp [rate,q,b] at r
  left
  exact ⟨⟨(neg_le_neg (min_le_left ..)).trans a.1,a.2.trans p.le⟩,by
    rw [min_eq_left a.2,abs_of_nonpos a.2]; exact neg_le.mp a.1⟩

namespace Mark
variable (m : Mark N R z)
include m

lemma point (tp : 0 < T) (ap : 0 < a) (p : 0 < A) (s t : ℝ) :
    rate N a (blockLen T N) A s (t,z) ≤
      ENNReal.ofReal (markFee T a R A * Real.log N / (‖z.1‖^3 * scale N z)) := by
  have hl := m.large
  have lp : 0 < Real.log N := by linarith
  have q := m.qp
  have f := m.pos
  have r := m.rpos
  let X := ‖z.1‖^3 * scale N z
  have u : 0 ≤ (1+R/a)*Real.log N ^ 2 / X := by unfold X; positivity
  have v : 0 ≤ ((2/T*R+4)*Real.log N ^ 2) / X := by unfold X; positivity
  have e : (A * Real.log N)⁻¹ * ((1+R/a)*Real.log N ^ 2 / X +
      ((2/T*R+4)*Real.log N ^ 2) / X) = markFee T a R A * Real.log N / X := by
    unfold markFee X; field_simp
  unfold rate factor
  change _ ≤ ENNReal.ofReal (markFee T a R A * Real.log N / X)
  rw [← e,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add u v]
  apply mul_le_mul_right
  apply add_le_add
  · split
    · apply ENNReal.ofReal_le_ofReal
      refine (m.start_bound ap).trans ?_
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)
    simp
  · split
    · exact ENNReal.ofReal_le_ofReal (m.out_bound tp)
    simp

lemma cast_bound {l : ℝ} (r : rate N a l A s (t,z) ≠ 0) (h : s ≤ T)
    (tp : 0 < T) (ap : 0 < a) :
    t ∈ Icc (-a) T ∧ ‖(Restoration.castPin t z).1‖ ≤ (1+R)*‖z.1‖ ∧
    ‖(Restoration.castPin t z).2‖ ≤ R * scale N z := by
  obtain ⟨t₁,f⟩ : t ∈ Icc (-a) T ∧ |min t 0| ≤ band N a z := by
    rcases supported r tp with j|j
    · exact j
    exact ⟨⟨by linarith [j.1],j.2.trans h⟩,by simpa [min_eq_right j.1.le] using (m.band_pos ap).le⟩
  refine ⟨t₁, (norm_add_le ..).trans ?_,m.uq⟩
  rw [norm_smul,Real.norm_eq_abs]
  have g : band N a z * scale N z ≤ ‖z.1‖ := (le_div_iff₀ m.qp).mp (min_le_right ..)
  have b := mul_le_mul f m.uq (norm_nonneg _) (m.band_pos ap).le
  linarith [mul_le_mul_of_nonneg_left g m.rpos.le]

end Mark

end
end CoulombR3.Section3.TreeVolume
