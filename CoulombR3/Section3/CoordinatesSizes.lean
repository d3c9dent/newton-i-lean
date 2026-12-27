import CoulombR3.Section3.CoordinatesBands
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open PinMoment
variable {J i : ℕ} {W : CoordPowers J} {N σ A g δ X : ℝ} {p : LocalTestParams}

theorem bands (W : CoordPowers J) (j : 0 < J) (q : W.ν = p.nu) (h : p.chi/5 ≤ σ)
    (a : 0 ≤ A) (d : 0 < δ) (g0 : 0 ≤ g) :
    ∀ᶠ N : ℝ in atTop, Bands W p A σ g N δ := by
  have eq : W.ν/1000 = p.chi := by rw [q]; rfl
  have l : p.chi/1000 < p.a/2 := by
    rw [p.a_eq]
    unfold LocalTestParams.chi
    linarith [p.hnu_lt,p.hnu_pos]
  have e : ∀ᶠ N : ℝ in atTop, ∀ i : Fin J, Slot A (W.a i) (W.b i) σ g N δ ∧
      2*cap W (i.val+1) N ≤ start (W.a i) N := by
    rw [Filter.eventually_all]
    intro i
    exact (slot a (W.ha_pos i) (W.ha_le_b i) (by linarith [W.b_lt_chi_div i]) d g0).and
      (power' (next_level W i.isLt) (by norm_num))
  have b : ∀ᶠ N : ℝ in atTop, ∀ i ≤ J, 2*cap W i N ≤ N^(p.chi/1000) := by
    apply (Filter.eventually_all_finite (Set.finite_Iic J)).mpr
    intro i _
    apply power' (by rw [← eq]; exact roof_level W j i) (by norm_num)
  filter_upwards [eventually_gt_atTop 1,e,b,extra_room l d] with N u q r x
  exact ⟨u,fun i => (q i).1,fun i h => (q ⟨i,h⟩).2,r,x⟩

def toll (J : ℕ) := Real.log 2 / (J+2:ℝ)
lemma toll_pos (J : ℕ) : 0 < toll J := by
  unfold toll
  exact div_pos (Real.log_pos (by norm_num)) (by positivity)

lemma half {M : ℝ} (b : M ≤ (J+2:ℝ)*toll J) : 1/2 ≤ Real.exp (-M) := by
  unfold toll at b
  rw [mul_div_cancel₀ _ (by positivity)] at b
  apply le_trans _ (Real.exp_le_exp.mpr (neg_le_neg b))
  rw [Real.exp_neg,Real.exp_log (by norm_num),one_div]

lemma Bands.cap_nn (u : Bands W p A σ g N δ) (i : ℕ) : 0 ≤ cap W i N :=
  Real.rpow_nonneg (by linarith [u.nn]) _

lemma Bands.initial (u : Bands W p A σ g N δ) (i : ℕ) :
    N^(100*((W.G:ℝ)+1)*(W.ε+W.ν')) ≤ cap W i N :=
  Real.rpow_le_rpow_of_exponent_le u.nn.le (floor_level W i)

end
end CoulombR3.Section3.Coordinates
