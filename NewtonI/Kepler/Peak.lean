import NewtonI.Kepler.LocalDrive

/-! Simultaneous short-arc bounds, before absorption. The auxiliary
maximum does not contain the initial energy variation. -/
open Set Function
open scoped RealInnerProductSpace
namespace NewtonI.Kepler.Variation
noncomputable section
set_option maxHeartbeats 1000000
variable {P : Arc} (V : Variation P) {M t u : ℝ}

def peak (t : ℝ) := max (max ‖V.W t‖ |V.B t|)
  (max (P.q*‖V.X t‖) (max (P.q*|V.R t|) (P.q^2*|V.θ t|)))
lemma peak_le : V.peak u ≤ M ↔
    (‖V.W u‖ ≤ M ∧ |V.B u| ≤ M) ∧
    P.q*‖V.X u‖ ≤ M ∧ P.q*|V.R u| ≤ M ∧ P.q^2*|V.θ u| ≤ M := by
  simp only [peak,max_le_iff]
lemma peak_nn (t : ℝ) : 0 ≤ V.peak t :=
  (norm_nonneg _).trans (V.peak_le.mp (le_refl (V.peak t))).1.1

lemma cpeak : ContinuousOn V.peak P.I := by
  have hw : ContinuousOn V.W P.I := fun _ h => (V.dW h).continuous
  have hb : ContinuousOn V.B P.I := fun _ h => (V.dB h).continuous
  have hx : ContinuousOn V.X P.I := fun _ h => (V.dX h).continuous
  have hr : ContinuousOn V.R P.I := fun _ h => (V.dR h).continuous
  have hθ : ContinuousOn V.θ P.I := fun _ h => (V.dθ h).continuous
  exact (hw.norm.sup hb.abs).sup ((continuousOn_const.mul hx.norm).sup
    ((continuousOn_const.mul hr.abs).sup (continuousOn_const.mul hθ.abs)))

lemma tidal_peak (hu : u ∈ P.I) (hh : V.peak u ≤ M) :
    ‖V.W u+(V.θ u*P.r u) • P.F u‖ ≤ 2*P.C^3*M ∧
    |V.B u+V.θ u*⟪P.y u,P.F u⟫| ≤ 2*P.C^3*M := by
  have hm := (V.peak_nn u).trans hh
  have hc := P.Cpos
  have hr := P.rpos hu
  obtain ⟨⟨hw,hb⟩,_,_,hθ⟩ := V.peak_le.mp hh
  have h₀ := (le_mul_of_one_le_left (abs_nonneg _) P.q2).trans hθ
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le (P.rC hu) 2) hc.le
  have h₂ := mul_le_mul h₀ h₁ (by positivity) hm
  have h₃ := le_mul_of_one_le_left hm (one_le_pow₀ (n:=3) P.C1)
  constructor
  · apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos hr]
    linarith only [hw,h₂,h₃,mul_le_mul_of_nonneg_left (P.tidal hu)
      (mul_nonneg (abs_nonneg (V.θ u)) hr.le)]
  · apply (abs_add_le _ _).trans
    rw [abs_mul]
    linarith only [hb,h₂,h₃,mul_le_mul_of_nonneg_left (P.yF hu) (abs_nonneg (V.θ u))]

lemma oscillatory_peak (hu : u ∈ P.I) (hh : V.peak u ≤ M) :
    ‖(2*P.h u) • V.X u‖ ≤ 2*P.C^3*P.q*M ∧ |2*P.h u*V.R u| ≤ 2*P.C^3*P.q*M := by
  have hm := (V.peak_nn u).trans hh
  have hc := P.Cpos
  have hp := P.qpos
  obtain ⟨_,hx,hr,_⟩ := V.peak_le.mp hh
  have h₀ : P.C ≤ P.C^3 := le_self_pow₀ P.C1 (by decide)
  have h₁ := (P.hC hu).trans (mul_le_mul_of_nonneg_right h₀ (sq_nonneg P.q))
  have ha := mul_le_mul_of_nonneg_left hx (show 0 ≤ P.C^3*P.q by positivity)
  have hb := mul_le_mul_of_nonneg_left hr (show 0 ≤ P.C^3*P.q by positivity)
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_mul (2*P.h u),abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  constructor
  · linarith only [ha,mul_le_mul_of_nonneg_right h₁ (norm_nonneg (V.X u))]
  · linarith only [hb,mul_le_mul_of_nonneg_right h₁ (abs_nonneg (V.R u))]

lemma driven_peak (h : V.d V.s = 0) (ht : t ∈ P.I)
    (hb : P.Brief V.s t) (hu : u ∈ uIcc V.s t) (hh : V.peak u ≤ M) :
    ‖(2*P.h u) • V.X u - V.D u + V.extraW u‖ ≤ 2*P.C^3*P.q*M+3*V.budget t ∧
    |2*P.h u*V.R u + V.extraB u| ≤ 2*P.C^3*P.q*M+3*V.budget t := by
  obtain ⟨h₁,h₂⟩ := V.oscillatory_peak (uIcc_subset_Icc V.start ht hu) hh
  obtain ⟨h₃,h₄⟩ := V.local_extra h ht hu
  constructor
  · apply (norm_add_le _ _).trans
    apply (add_le_add (norm_sub_le _ _) h₃).trans
    linarith only [h₁,V.local_D h ht hb hu]
  · apply (abs_add_le _ _).trans
    linarith only [h₂,h₄,V.budget_nn t]

end
end NewtonI.Kepler.Variation
