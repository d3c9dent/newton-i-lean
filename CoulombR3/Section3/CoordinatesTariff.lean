import CoulombR3.Section3.CoordinatesPairAt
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
variable {s t C δ ρ Y β K : ℝ} {I W : Set ℝ} {k : ℝ → ℝ}

def rem (C δ ρ : ℝ) := gain (2*C) * (10*δ+2*ρ)
def tariff (C δ ρ β : ℝ) := rem C δ ρ * C + 2*β
def env (C δ ρ : ℝ) (I W : Set ℝ) (k : ℝ → ℝ) (t : ℝ) :=
  rem C δ ρ * k t + 2 * (I \ W).indicator k t

lemma gain_nn (c : 0 ≤ C) : 0 ≤ gain (2*C) := by unfold gain; positivity
lemma rem_nn (c : 0 ≤ C) (d : 0 ≤ δ) (b : 0 ≤ ρ) : 0 ≤ rem C δ ρ :=
  mul_nonneg (gain_nn c) (by positivity)

lemma env_int (mi : MeasurableSet I) (mw : MeasurableSet W)
    (ik : IntegrableOn k I) (total : (∫ t in I, k t) ≤ C) (tail : (∫ t in I \ W, k t) ≤ β)
    (c : 0 ≤ C) (d : 0 ≤ δ) (b : 0 ≤ ρ) :
    IntegrableOn (env C δ ρ I W k) I ∧
      (∫ t in I, env C δ ρ I W k t) ≤ tariff C δ ρ β := by
  have e := ik.indicator (mi.diff mw)
  refine ⟨(ik.const_mul _).add (e.const_mul 2),?_⟩
  unfold env tariff
  rw [integral_add (ik.const_mul _) (e.const_mul 2),integral_const_mul,integral_const_mul,
    setIntegral_indicator (mi.diff mw),inter_eq_right.mpr sdiff_subset]
  exact add_le_add (mul_le_mul_of_nonneg_left total (rem_nn c d b))
    (mul_le_mul_of_nonneg_left tail (by norm_num))

lemma env_point {z : ℝ} (ht : t ∈ I) (c : 0 ≤ C) (d : 0 ≤ δ) (b : 0 ≤ ρ)
    (y : 0 ≤ Y) (h : 0 ≤ K) (m : 0 ≤ k t)
    (a : t ∈ W → z ≤ gain (2*C) * (K + (10*δ+2*ρ)*Y) * k t)
    (q : z ≤ 2*Y*k t) :
    z ≤ gain (2*C) * K * k t + env C δ ρ I W k t * Y := by
  unfold env
  by_cases w : t ∈ W
  · rw [indicator_of_notMem (by simp [w] : t ∉ I \ W)]
    exact (a w).trans_eq (by unfold rem; ring)
  rw [indicator_of_mem (show t ∈ I \ W from ⟨ht,w⟩)]
  have g := gain_nn c
  have f := rem_nn c d b
  linarith [show 0 ≤ gain (2*C) * K * k t by positivity,
    show 0 ≤ rem C δ ρ * k t * Y by positivity]

end
end CoulombR3.Section3.Coordinates
