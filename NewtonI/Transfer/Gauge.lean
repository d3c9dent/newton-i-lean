import NewtonI.Transfer.Fast

/-! A monotone weight for the escaping transfer. On either side of τ
its logarithmic derivative is 1/(δ+|t-τ|). This gives an elementary
alternative to exponentiating a time-integrated majorant. -/
open MeasureTheory Set Filter Function
open scoped Topology RealInnerProductSpace
namespace NewtonI.Transfer
noncomputable section
set_option maxHeartbeats 700000

def width (δ τ t : ℝ) := δ + |t-τ|
def gauge (δ τ t : ℝ) := (δ + max (t-τ) 0) / (δ + max (τ-t) 0)

variable {δ τ a b t : ℝ}
lemma width_pos (hd : 0 < δ) (τ t : ℝ) : 0 < width δ τ t :=
  add_pos_of_pos_of_nonneg hd (abs_nonneg _)
lemma gauge_pos (hd : 0 < δ) (τ t : ℝ) : 0 < gauge δ τ t := by
  unfold gauge; positivity

lemma gauge_mono (hd : 0 < δ) (τ : ℝ) : Monotone (gauge δ τ) := by
  intro a b hab
  exact div_le_div₀ (by positivity) (by gcongr) (by positivity) (by gcongr)

lemma width_left (δ : ℝ) (ht : t ≤ τ) : width δ τ t = δ + (τ-t) := by
  rw [width,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ht)]
lemma width_right (δ : ℝ) (ht : τ ≤ t) : width δ τ t = δ + (t-τ) := by
  rw [width,abs_of_nonneg (sub_nonneg.mpr ht)]

lemma gauge_left (δ : ℝ) (ht : t ≤ τ) : gauge δ τ t = δ / (δ+(τ-t)) := by
  rw [gauge,max_eq_right (sub_nonpos.mpr ht),add_zero,max_eq_left (sub_nonneg.mpr ht)]
lemma gauge_right (δ : ℝ) (ht : τ ≤ t) : gauge δ τ t = (δ+(t-τ))/δ := by
  rw [gauge,max_eq_right (sub_nonpos.mpr ht),add_zero,max_eq_left (sub_nonneg.mpr ht)]

structure Piece (δ τ a b σ : ℝ) : Prop where
  slope : |σ| ≤ 1
  dw : ∀ t ∈ Icc a b, HasDerivWithinAt (width δ τ) σ (Icc a b) t
  dg : ∀ t ∈ Icc a b, HasDerivWithinAt (gauge δ τ)
    (gauge δ τ t / width δ τ t) (Icc a b) t

lemma left_piece (hd : 0 < δ) (h : b ≤ τ) : Piece δ τ a b (-1) := by
  have hw (v) (hv : v ∈ Icc a b) : width δ τ v = δ+(τ-v) := width_left δ (hv.2.trans h)
  have hg (v) (hv : v ∈ Icc a b) : gauge δ τ v = δ/(δ+(τ-v)) := gauge_left δ (hv.2.trans h)
  refine ⟨by norm_num,?_,?_⟩
  · intro v hv
    have d := ((hasDerivAt_id' v).const_sub τ).const_add δ
    exact d.hasDerivWithinAt.congr hw (hw v hv)
  · intro v hv
    have hp : 0 < δ+(τ-v) := add_pos_of_pos_of_nonneg hd (sub_nonneg.mpr (hv.2.trans h))
    have d := (hasDerivAt_const v δ).div (((hasDerivAt_id' v).const_sub τ).const_add δ) hp.ne'
    rw [hw v hv,hg v hv]
    refine (d.hasDerivWithinAt.congr hg (hg v hv)).congr_deriv ?_
    field_simp
    ring

lemma right_piece (hd : 0 < δ) (h : τ ≤ a) : Piece δ τ a b 1 := by
  have hw (v) (hv : v ∈ Icc a b) : width δ τ v = δ+(v-τ) := width_right δ (h.trans hv.1)
  have hg (v) (hv : v ∈ Icc a b) : gauge δ τ v = (δ+(v-τ))/δ := gauge_right δ (h.trans hv.1)
  refine ⟨by norm_num,?_,?_⟩
  · intro v hv
    have d := ((hasDerivAt_id' v).sub_const τ).const_add δ
    exact d.hasDerivWithinAt.congr hw (hw v hv)
  · intro v hv
    have hp : 0 < δ+(v-τ) := add_pos_of_pos_of_nonneg hd (sub_nonneg.mpr (h.trans hv.1))
    have d := (((hasDerivAt_id' v).sub_const τ).const_add δ).div_const δ
    rw [hw v hv,hg v hv]
    refine (d.hasDerivWithinAt.congr hg (hg v hv)).congr_deriv ?_
    field_simp

lemma gauge_span (hd : 0 < δ) (hd' : δ ≤ 1) {T : ℝ} (ht : τ ∈ Icc 0 T) (hT : T ≤ 1) :
    gauge δ τ T / gauge δ τ 0 ≤ (2 / δ)^2 := by
  rw [gauge_left δ ht.1,gauge_right δ ht.2]
  have hp : 0 < δ + (τ-0) := by linarith [ht.1]
  field_simp
  nlinarith [mul_le_mul (show δ + (T-τ) ≤ 2 by linarith [ht.1])
    (show δ + (τ-0) ≤ 2 by linarith [ht.2]) hp.le (by norm_num)]

end
end NewtonI.Transfer
