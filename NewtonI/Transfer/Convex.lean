import NewtonI.Transfer.Regular

/-! One-sided second-derivative inequalities, including endpoint minima.
Only derivatives within closed intervals enter these statements. -/
open MeasureTheory Set Filter Function
open scoped Topology RealInnerProductSpace
namespace NewtonI.Transfer
noncomputable section
set_option maxHeartbeats 650000
variable {a b s t c τ : ℝ} {f g h : ℝ → ℝ}

lemma nondec (d : ∀ v ∈ Icc a b, HasDerivWithinAt f (g v) (Icc a b) v)
    (hp : ∀ v ∈ Icc a b, 0 ≤ g v) : MonotoneOn f (Icc a b) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (f':=g) (convex_Icc _ _)
    (fun v hv => (d v hv).continuousWithinAt)
    (fun v hv => (d v (interior_subset hv)).mono interior_subset)
    (fun v hv => hp v (interior_subset hv))

lemma noninc (d : ∀ v ∈ Icc a b, HasDerivWithinAt f (g v) (Icc a b) v)
    (hp : ∀ v ∈ Icc a b, g v ≤ 0) : AntitoneOn f (Icc a b) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (f':=g) (convex_Icc _ _)
    (fun v hv => (d v hv).continuousWithinAt)
    (fun v hv => (d v (interior_subset hv)).mono interior_subset)
    (fun v hv => hp v (interior_subset hv))

lemma growth (d : ∀ v ∈ Icc a b, HasDerivWithinAt f (g v) (Icc a b) v)
    (hp : ∀ v ∈ Icc a b, c ≤ g v) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hst : s ≤ t) : c * (t-s) ≤ f t - f s := by
  have hmono : MonotoneOn (fun v => f v - c*v) (Icc a b) :=
    nondec (g:=fun v => g v - c)
    (fun v hv => (d v hv).sub ((hasDerivAt_mul_const c).hasDerivWithinAt.congr_of_eventuallyEq
      (by filter_upwards with x; exact mul_comm _ _) (mul_comm _ _)))
    (fun v hv => sub_nonneg.mpr (hp v hv))
  have he : f s - c*s ≤ f t - c*t := hmono hs ht hst
  linarith

lemma tangent (df : ∀ v ∈ Icc a b, HasDerivWithinAt f (2*g v) (Icc a b) v)
    (dg : ∀ v ∈ Icc a b, HasDerivWithinAt g (h v) (Icc a b) v)
    (hp : ∀ v ∈ Icc a b, c ≤ h v) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    f s + 2*g s*(t-s) + c*(t-s)^2 ≤ f t := by
  let F v := f v - 2*g s*(v-s) - c*(v-s)^2
  let D v := 2*g v - 2*g s - c*(2*(v-s))
  have d (v) (hv : v ∈ Icc a b) : HasDerivWithinAt F (D v) (Icc a b) v := by
    have hi := (hasDerivAt_id' v).sub_const s
    have hd := (df v hv).sub (hi.const_mul (2*g s)).hasDerivWithinAt
    refine (hd.sub ((hi.pow 2).const_mul c).hasDerivWithinAt).congr_deriv ?_
    simp [D]
  have hl : F s ≤ F t := by
    rcases le_total s t with hst | hts
    · have hi := Icc_subset_Icc hs.1 ht.2
      refine nondec (g:=D) (f:=F) (fun v hv => (d v (hi hv)).mono hi) ?_
        (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst
      intro v hv
      unfold D
      linarith [growth dg hp hs (hi hv) hv.1]
    · have hi := Icc_subset_Icc ht.1 hs.2
      refine noninc (g:=D) (f:=F) (fun v hv => (d v (hi hv)).mono hi) ?_
        (left_mem_Icc.mpr hts) (right_mem_Icc.mpr hts) hts
      intro v hv
      unfold D
      linarith [growth dg hp (hi hv) hs hv.2]
  unfold F at hl
  linarith

lemma zero_or_end (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) :
    ∃ τ ∈ Icc a b, ∀ t ∈ Icc a b, 0 ≤ g τ*(t-τ) := by
  by_cases ha : 0 ≤ g a
  · exact ⟨a,left_mem_Icc.mpr hab,fun _ ht => mul_nonneg ha (sub_nonneg.mpr ht.1)⟩
  by_cases hb : g b ≤ 0
  · exact ⟨b,right_mem_Icc.mpr hab,fun _ ht => mul_nonneg_of_nonpos_of_nonpos hb
      (sub_nonpos.mpr ht.2)⟩
  obtain ⟨τ,hτ,hz⟩ := intermediate_value_Icc hab hg
    (show (0:ℝ) ∈ Icc (g a) (g b) from ⟨(not_le.mp ha).le,(not_le.mp hb).le⟩)
  exact ⟨τ,hτ,fun _ _ => by rw [hz,zero_mul]⟩

lemma below_ends (df : ∀ v ∈ Icc a b, HasDerivWithinAt f (2*g v) (Icc a b) v)
    (dg : ∀ v ∈ Icc a b, HasDerivWithinAt g (h v) (Icc a b) v)
    (hp : ∀ v ∈ Icc a b, 0 ≤ h v) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hmin : f s ≤ f t) {w : ℝ} (hw : w ∈ uIcc s t) : f w ≤ f t := by
  have hw' := uIcc_subset_Icc hs ht hw
  have hl := tangent df dg hp hw' hs
  have hr := tangent df dg hp hw' ht
  rcases mem_uIcc.mp hw with hh|hh <;> rcases le_total 0 (g w) with h0|h0
  · linarith [mul_nonneg h0 (sub_nonneg.mpr hh.2)]
  · linarith [mul_nonneg_of_nonpos_of_nonpos h0 (sub_nonpos.mpr hh.1)]
  · linarith [mul_nonneg h0 (sub_nonneg.mpr hh.2)]
  · linarith [mul_nonneg_of_nonpos_of_nonpos h0 (sub_nonpos.mpr hh.1)]

end
end NewtonI.Transfer
