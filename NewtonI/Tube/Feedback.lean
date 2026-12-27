import NewtonI.Transfer.Proposition

/-! Turn a continuous force satisfying an affine displacement bound
into a continuous bounded position matrix and a uniformly small
remainder in excess of the allowed inhomogeneity. -/
open MeasureTheory Set Function Filter InnerProductSpace
open scoped RealInnerProductSpace Topology
namespace NewtonI.Tube
open Linear
noncomputable section
set_option maxHeartbeats 900000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ε B F s t r : ℝ} {x g : E}

def denom (B F ε r : ℝ) := B*r^2+F*r+B*ε^2
def matrix (B F ε : ℝ) (x g : E) : Endo E :=
  (B/denom B F ε ‖x‖) • rankOne ℝ g x

lemma denom_pos (hb : 0 < B) (hf : 0 ≤ F) (he : 0 < ε) (hr : 0 ≤ r) :
    0 < denom B F ε r := by unfold denom; positivity

lemma matrix_apply (B F ε : ℝ) (x g y : E) :
    matrix B F ε x g y = (B/denom B F ε ‖x‖) • (⟪x,y⟫ • g) := rfl

lemma matrix_norm (hb : 0 < B) (hf : 0 ≤ F) (he : 0 < ε)
    (h : ‖g‖ ≤ B*‖x‖+F) : ‖matrix B F ε x g‖ ≤ B := by
  have hd := denom_pos hb hf he (norm_nonneg x)
  rw [matrix,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ B/denom B F ε ‖x‖),
    norm_rankOne,div_mul_eq_mul_div,div_le_iff₀ hd]
  apply mul_le_mul_of_nonneg_left _ hb.le
  unfold denom
  linarith only [mul_le_mul_of_nonneg_right h (norm_nonneg x),mul_nonneg hb.le (sq_nonneg ε)]

lemma matrix_error (hb : 0 < B) (hf : 0 ≤ F) (he : 0 < ε)
    (h : ‖g‖ ≤ B*‖x‖+F) : ‖g - matrix B F ε x g x‖ ≤ F+B*ε := by
  have hd := denom_pos hb hf he (norm_nonneg x)
  have hh : 1 - B/denom B F ε ‖x‖ * ‖x‖^2 =
      (F*‖x‖+B*ε^2)/denom B F ε ‖x‖ := by
    field_simp
    unfold denom; ring
  have hn (c : ℝ) : g - c • g = (1-c) • g := by rw [sub_smul,one_smul]
  rw [matrix_apply,real_inner_self_eq_norm_sq,smul_smul,
    hn,hh,norm_smul,Real.norm_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left h (by positivity)).trans
  rw [div_mul_eq_mul_div,div_le_iff₀ hd]
  unfold denom
  have h₁ := mul_nonneg (mul_nonneg (sq_nonneg B) he.le) (sq_nonneg (‖x‖-ε))
  linarith only [h₁,show 0 ≤ B^2*ε^2*‖x‖ by positivity,
    show 0 ≤ B*ε*F*‖x‖ by positivity]

variable [FiniteDimensional ℝ E] {X G : ℝ → E}
lemma matrix_cont (hb : 0 < B) (hf : 0 ≤ F) (he : 0 < ε)
    (hx : ContinuousOn X (uIcc s t)) (hg : ContinuousOn G (uIcc s t)) :
    ContinuousOn (fun u => matrix B F ε (X u) (G u)) (uIcc s t) := by
  have hd : ContinuousOn (fun u => denom B F ε ‖X u‖) (uIcc s t) :=
    ((continuousOn_const.mul (hx.norm.pow 2)).add (continuousOn_const.mul hx.norm)).add
      continuousOn_const
  apply continuousOn_clm_apply.mpr
  intro y
  simp only [matrix_apply]
  exact (continuousOn_const.div hd (fun _ _ =>
    (denom_pos hb hf he (norm_nonneg _)).ne')).smul ((hx.inner continuousOn_const).smul hg)

theorem approximate (hb : 0 < B) (hf : 0 ≤ F) (he : 0 < ε)
    (hx : ContinuousOn X (uIcc s t)) (hg : ContinuousOn G (uIcc s t))
    (h : ∀ u ∈ uIcc s t, ‖G u‖ ≤ B*‖X u‖+F) :
    ∃ L : ℝ → Endo E, Continuous L ∧ (∀ u, ‖L u‖ ≤ B) ∧
      ∀ u ∈ uIcc s t, ‖G u - L u (X u)‖ ≤ F+B*ε := by
  let p (v : ℝ) := projIcc (min s t) (max s t) min_le_max v
  let A (u : ℝ) := matrix B F ε (X u) (G u)
  have hc : ContinuousOn A (uIcc s t) := matrix_cont hb hf he hx hg
  refine ⟨fun v => A (p v),hc.domRestrict.comp continuous_projIcc,
    fun u => matrix_norm hb hf he (h _ (p u).property),?_⟩
  intro u hu
  have hp : (p u : ℝ) = u := congrArg Subtype.val (projIcc_of_mem min_le_max hu)
  change ‖G u - A (p u) (X u)‖ ≤ _
  rw [hp]
  exact matrix_error hb hf he (h u hu)

end
end NewtonI.Tube
