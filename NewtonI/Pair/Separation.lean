import NewtonI.Pair.Volume

/-! Newton-I §1.2. A small nonbinary initial energy scale forces membership
in a phase region of small volume. Retaining the velocity condition is
essential for the power of the binary-scale parameter b. -/
open MeasureTheory Metric Set Filter Function
open scoped ENNReal Topology Classical
open CoulombR3.Section1
namespace NewtonI.Pair
noncomputable section
set_option maxHeartbeats 850000
variable {n : ℕ} {b C : ℝ}

lemma scale_norm (hn : 0 < n) : n * scale n ^ 3 = 1 := by
  rw [scale_cube,mul_inv_cancel₀ (by positivity)]

lemma speed_le_q {y v : R3} (hc : 1 ≤ C) (hv : ‖v‖ ≤ C) :
    ‖v‖ ≤ C * q n y v := by
  unfold q
  rw [mul_min_of_nonneg _ _ (zero_le_one.trans hc)]
  exact le_min (by simpa using hv)
    ((le_add_of_nonneg_left (norm_nonneg _)).trans
      ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
        (le_mul_of_one_le_left (by positivity) hc)))

lemma small_radius {r q₀ : ℝ} (hn : 0 < n) (hb : 0 < b)
    (hr : 0 ≤ r) (h : scale n * b < q₀) (ht : n*r*q₀^2 ≤ Real.sqrt b) :
    r * (Real.sqrt b)^3 ≤ scale n := by
  have hs := scale_pos hn
  have hv : n*r*(scale n*b)^2 ≤ Real.sqrt b :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h.le 2)
      (by positivity)).trans ht
  have hx : r*(scale n*b)^2 ≤ (scale n)^3 * Real.sqrt b := by
    apply (mul_le_mul_iff_right₀ (show 0 < (n:ℝ) by positivity)).mp
    rw [← mul_assoc (n:ℝ) (scale n^3),scale_norm hn,one_mul,← mul_assoc]
    exact hv
  apply (mul_le_mul_iff_right₀ (show 0 < scale n^2 * Real.sqrt b by positivity)).mp
  calc
    _ = r*(scale n*b)^2 := by
      rw [show Real.sqrt b^3 = b*Real.sqrt b by rw [pow_succ,Real.sq_sqrt hb.le]]
      linear_combination (scale n ^ 2 * r * b) * Real.sq_sqrt hb.le
    _ ≤ _ := hx.trans_eq (by ring)

lemma horn_ineq {r v : ℝ} (hn : 0 < n) (_hb : 0 < b) (hc : 0 < C)
    (hr : 0 < r) (hv : 0 ≤ v)
    (hy : r * (Real.sqrt b)^3 ≤ scale n)
    (hq : n*r*v^2 ≤ C^2 * Real.sqrt b) :
    v^3 ≤ C^3 * scale n^5 * (r^2)⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have hs := scale_pos hn
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show 2 ≠ (0:ℕ) by decide)).mp
  apply (mul_le_mul_iff_right₀ (show 0 < (n:ℝ)^3 by positivity)).mp
  calc
    _ = ((n:ℝ)*r*v^2)^3 * r := by ring
    _ ≤ (C^2 * Real.sqrt b)^3 * r :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hq 3) hr.le
    _ = C^6 * (r * (Real.sqrt b)^3) := by ring
    _ ≤ C^6 * scale n := mul_le_mul_of_nonneg_left hy (by positivity)
    _ = (n:ℝ)^3 * (C^3 * scale n^5)^2 := by
      calc
        _ = C^6 * scale n * ((n:ℝ) * scale n^3)^3 := by rw [scale_norm hn,one_pow,mul_one]
        _ = _ := by ring

def exceptional (n : ℕ) (b : ℝ) : Set PhasePoint :=
  {z | ‖z.1‖ ≤ (n:ℝ)⁻¹ ∨
    scale n*b < q n z.1 z.2 ∧ n*‖z.1‖*(q n z.1 z.2)^2 ≤ Real.sqrt b}

lemma exceptional_meas (n : ℕ) (b : ℝ) : MeasurableSet (exceptional n b) := by
  have hq : Measurable (fun z : PhasePoint => q n z.1 z.2) := q_measurable n
  exact (measurableSet_le measurable_fst.norm measurable_const).union
    ((measurableSet_lt measurable_const hq).inter (measurableSet_le
      ((measurable_const.mul measurable_fst.norm).mul (hq.pow_const 2)) measurable_const))

def smallSet (n : ℕ) (b C : ℝ) : Set PhasePoint :=
  (closedBall 0 (n:ℝ)⁻¹ ×ˢ closedBall 0 C) ∪
    horn (2 * scale n / (Real.sqrt b)^3) (C^3 * (scale n)^5)

lemma smallSet_meas (n : ℕ) (b C : ℝ) : MeasurableSet (smallSet n b C) :=
  (measurableSet_closedBall.prod measurableSet_closedBall).union (horn_meas _ _)

lemma exceptional_subset (hn : 0 < n) (hb : 0 < b) (hc : 1 ≤ C)
    {z : PhasePoint} (hv : ‖z.2‖ ≤ C) (hz : z ∈ exceptional n b) :
    z ∈ smallSet n b C := by
  have hs := scale_pos hn
  by_cases hy : ‖z.1‖ ≤ (n:ℝ)⁻¹
  · exact Or.inl ⟨by rwa [mem_closedBall,dist_zero_right],by rwa [mem_closedBall,dist_zero_right]⟩
  obtain ⟨h1,h2⟩ := hz.resolve_left hy
  have h3 := small_radius hn hb (norm_nonneg _) h1 h2
  have hr : 0 < ‖z.1‖ := (show 0 < (n:ℝ)⁻¹ by positivity).trans (lt_of_not_ge hy)
  refine Or.inr ⟨?_,horn_ineq hn hb (zero_lt_one.trans_le hc) hr (norm_nonneg _) h3 ?_⟩
  · rw [mem_ball,dist_zero_right,lt_div_iff₀ (by positivity)]
    linarith
  calc
    _ ≤ n*‖z.1‖*(C*q n z.1 z.2)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (speed_le_q hc hv) 2) (by positivity)
    _ = C^2 * (n*‖z.1‖*(q n z.1 z.2)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)

def sepCost (C : ℝ) := (ballC*C^3)*(ballC+8*Real.pi)
lemma sepCost_pos (h : 0 < C) : 0 < sepCost C := by
  have := ballC_pos; unfold sepCost; positivity

lemma smallSet_volume (hn : 0 < n) (hb : 0 < b) (hc : 1 ≤ C) :
    volume (smallSet n b C) ≤ ENNReal.ofReal (sepCost C *
      ((n:ℝ)⁻¹ + ((Real.sqrt b)^3)⁻¹) / (n:ℝ)^2) := by
  have hs := scale_pos hn
  have hp := ballC_pos
  have hc' := zero_lt_one.trans_le hc
  have h₀ : 0 < (n:ℝ) := by positivity
  have h₁ : 0 < Real.sqrt b := by positivity
  unfold smallSet
  apply (measure_union_le _ _).trans
  change (volume.prod volume) (closedBall (0:R3) (n:ℝ)⁻¹ ×ˢ closedBall (0:R3) C) + _ ≤ _
  rw [Measure.prod_prod,ColdMeanField.volume_closedBall_R3 _ (by positivity),
    ColdMeanField.volume_closedBall_R3 _ hc'.le,horn_volume (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change ballC * ((n:ℝ)⁻¹)^3 * (ballC*C^3) + _ ≤ _
  have hx : (ballC * (C^3 * scale n^5)) * (4 * Real.pi * (2*scale n / (Real.sqrt b)^3)) =
      (ballC*C^3)*(8*Real.pi) * ((Real.sqrt b)^3)⁻¹ / (n:ℝ)^2 := by
    rw [← one_mul ((ballC*C^3)*(8*Real.pi) * ((Real.sqrt b)^3)⁻¹ / (n:ℝ)^2),
      ← show ((n:ℝ) * scale n^3)^2 = (1:ℝ) by rw [scale_norm hn,one_pow]]
    field_simp
    ring
  rw [hx]
  have h₁' : ballC ≤ ballC+8*Real.pi := le_add_of_nonneg_right (by positivity)
  have h₂' : 8 * Real.pi ≤ ballC + 8 * Real.pi := le_add_of_nonneg_left hp.le
  calc
    _ = ((ballC*C^3) * ballC * (n:ℝ)⁻¹ +
        (ballC*C^3)*(8*Real.pi) * ((Real.sqrt b)^3)⁻¹) / (n:ℝ)^2 := by field_simp
    _ ≤ _ := by
      unfold sepCost
      rw [mul_add (ballC*C^3*(ballC+8*Real.pi))]
      gcongr

end
end NewtonI.Pair
