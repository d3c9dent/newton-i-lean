import NewtonI.Kepler.Energy

/-! The Sundman clock used for comparison estimates. This module
works directly with derivatives within the original physical window. -/
open MeasureTheory Set Filter Function
open scoped Topology RealInnerProductSpace
namespace NewtonI.Kepler.Arc
open Transfer
noncomputable section
set_option maxHeartbeats 900000
variable (P : Arc) {s t u c : ℝ}

def clock (t : ℝ) := ∫ x in (0:ℝ)..t, (P.r x)⁻¹
def elapsed (s t : ℝ) := |P.clock t-P.clock s|
lemma zero : (0:ℝ) ∈ P.I := left_mem_Icc.mpr P.time
lemma endpt : P.T ∈ P.I := right_mem_Icc.mpr P.time
lemma inv_cont : ContinuousOn (fun t => (P.r t)⁻¹) P.I :=
  P.cr.inv₀ (fun _ ht => (P.rpos ht).ne')

lemma clock_deriv (ht : t ∈ P.I) :
    HasDerivWithinAt P.clock (P.r t)⁻¹ P.I t := by
  have : Fact (t ∈ Icc 0 P.T) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right (a:=0) (s:=Icc 0 P.T)
    (P.inv_cont.mono (uIcc_subset_Icc P.zero ht) |>.intervalIntegrable)
    (P.inv_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (P.inv_cont t ht)
lemma dclock (ht : t ∈ P.I) : Sigma (P.r t) P.clock 1 P.I t := by
  rw [Sigma,smul_eq_mul,mul_one]; exact P.clock_deriv ht
lemma dt (ht : t ∈ P.I) : Sigma (P.r t) (fun t => t) (P.r t) P.I t := by
  rw [Sigma,smul_eq_mul,inv_mul_cancel₀ (P.rpos ht).ne']
  exact (hasDerivAt_id' t).hasDerivWithinAt

lemma cclock : ContinuousOn P.clock P.I := fun _ h => (P.dclock h).continuous
lemma clock_mono : MonotoneOn P.clock P.I :=
  nondec (g:=fun u => (P.r u)⁻¹) (fun _ => P.clock_deriv)
    (fun _ ht => (inv_pos.mpr (P.rpos ht)).le)

lemma elapsed_le_of_le (hs : s ∈ P.I) (ht : t ∈ P.I) (h : s ≤ t) :
    P.elapsed s t = P.clock t - P.clock s := abs_of_nonneg (sub_nonneg.mpr (P.clock_mono hs ht h))
lemma elapsed_symm (s t : ℝ) : P.elapsed t s = P.elapsed s t := abs_sub_comm _ _
lemma elapsed_nn (s t : ℝ) : 0 ≤ P.elapsed s t := abs_nonneg _
lemma elapsed_add (hs : s ∈ P.I) (ht : t ∈ P.I) (hu : u ∈ uIcc s t) :
    P.elapsed s u + P.elapsed u t = P.elapsed s t := by
  have hu' := uIcc_subset_Icc hs ht hu
  rcases mem_uIcc.mp hu with h|h
  · rw [P.elapsed_le_of_le hs hu' h.1,P.elapsed_le_of_le hu' ht h.2,
      P.elapsed_le_of_le hs ht (h.1.trans h.2)]
    ring
  · rw [P.elapsed_symm u s,P.elapsed_symm t u,P.elapsed_symm t s,
      P.elapsed_le_of_le ht hu' h.1,P.elapsed_le_of_le hu' hs h.2,
      P.elapsed_le_of_le ht hs (h.1.trans h.2)]
    ring

lemma elapsed_mono (hs : s ∈ P.I) (ht : t ∈ P.I) (hu : u ∈ uIcc s t) :
    P.elapsed s u ≤ P.elapsed s t := by linarith [P.elapsed_add hs ht hu,P.elapsed_nn u t]

lemma inc {f g : ℝ → ℝ} (hs : s ∈ P.I) (ht : t ∈ P.I) (h : s ≤ t)
    (d : ∀ v ∈ Icc s t, Sigma (P.r v) f (g v) P.I v)
    (hg : ∀ v ∈ Icc s t, c ≤ g v) : c*(P.clock t-P.clock s) ≤ f t-f s := by
  have hi := Icc_subset_Icc hs.1 ht.2
  have hd (v) (hv : v ∈ Icc s t) :=
    (d v hv).sub ((P.dclock (hi hv)).times c)
  have hm : MonotoneOn (fun u => f u-c*P.clock u) (Icc s t) :=
    nondec (g:=fun v => (P.r v)⁻¹ • (g v-c*1)) (fun v hv => (hd v hv).deriv.mono hi)
      (fun v hv => by
        rw [smul_eq_mul,mul_one]
        exact mul_nonneg (inv_pos.mpr (P.rpos (hi hv))).le (sub_nonneg.mpr (hg v hv)))
  have h' : f s-c*P.clock s ≤ f t-c*P.clock t := hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  linarith

section Vector
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f g : ℝ → E}

lemma move_forward (hs : s ∈ P.I) (ht : t ∈ P.I) (h : s ≤ t)
    (d : ∀ v ∈ Icc s t, Sigma (P.r v) f (g v) P.I v)
    (hg : ∀ v ∈ Icc s t, ‖g v‖ ≤ c) :
    ‖f t-f s‖ ≤ c*P.elapsed s t := by
  let z := f s-f t
  rw [norm_sub_rev,P.elapsed_le_of_le hs ht h]
  by_cases h0 : z = 0
  · rw [show f s-f t = 0 from h0,norm_zero]
    exact mul_nonneg ((norm_nonneg _).trans (hg s (left_mem_Icc.mpr h)))
      (sub_nonneg.mpr (P.clock_mono hs ht h))
  have hp (v) (hv : v ∈ Icc s t) : -(‖z‖*c) ≤ ⟪z,g v⟫ := by
    have hb := (norm_inner_le_norm (𝕜:=ℝ) z (g v)).trans
      (mul_le_mul_of_nonneg_left (hg v hv) (norm_nonneg _))
    rw [Real.norm_eq_abs] at hb
    exact (abs_le.mp hb).1
  have hder (v) (hv : v ∈ Icc s t) :
      Sigma (P.r v) (fun w => ⟪z,f w⟫) ⟪z,g v⟫ P.I v := by
    refine ((Sigma.const z).inner (d v hv)).eq ?_
    simp
  have hh := P.inc hs ht h hder hp
  have he : ⟪z,f s⟫ - ⟪z,f t⟫ = ‖z‖^2 := by rw [← inner_sub_right]; exact real_inner_self_eq_norm_sq z
  apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr h0)).mp
  change ‖z‖ * ‖z‖ ≤ _
  linarith

theorem move (hs : s ∈ P.I) (ht : t ∈ P.I)
    (d : ∀ v ∈ uIcc s t, Sigma (P.r v) f (g v) P.I v)
    (hg : ∀ v ∈ uIcc s t, ‖g v‖ ≤ c) :
    ‖f t-f s‖ ≤ c*P.elapsed s t := by
  rcases le_total s t with h|h
  · rw [uIcc_of_le h] at d hg
    exact P.move_forward hs ht h d hg
  · rw [uIcc_of_ge h] at d hg
    rw [norm_sub_rev,P.elapsed_symm]
    exact P.move_forward ht hs h d hg
end Vector
end
end NewtonI.Kepler.Arc
