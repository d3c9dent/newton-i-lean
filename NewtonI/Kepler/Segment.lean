import NewtonI.Kepler.Long

/-! Elementary comparison on an unoriented subarc in physical time.
The endpoints need not be ordered and may coincide. -/
open Set Function
open scoped RealInnerProductSpace
namespace NewtonI.Kepler.Arc
noncomputable section
set_option maxHeartbeats 900000
variable (P : Arc) {s t u c : ℝ}

lemma crossing (hs : s ∈ P.I) (ht : t ∈ P.I)
    (h : 0 ≤ c) (h' : c ≤ P.elapsed s t) :
    ∃ u ∈ uIcc s t, P.elapsed s u = c := by
  have hc : ContinuousOn (P.elapsed s) (uIcc s t) :=
    ((P.cclock.mono (uIcc_subset_Icc hs ht)).sub continuousOn_const).abs
  apply intermediate_value_uIcc hc
  exact mem_uIcc.mpr (Or.inl ⟨by simpa [elapsed] using h,h'⟩)

lemma abs_sub_mono (hu : u ∈ uIcc s t) : |u-s| ≤ |t-s| := by
  rcases mem_uIcc.mp hu with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h.1),abs_of_nonneg (sub_nonneg.mpr (h.1.trans h.2))]
    linarith [h.2]
  · rw [abs_of_nonpos (sub_nonpos.mpr h.2),abs_of_nonpos (sub_nonpos.mpr (h.1.trans h.2))]
    linarith [h.1]

lemma advance {f g : ℝ → ℝ} (hs : s ∈ P.I) (ht : t ∈ P.I)
    (hd : ∀ v ∈ P.I, Sigma (P.r v) f (g v) P.I v)
    (hg : ∀ v ∈ uIcc s t, c ≤ g v) : c*P.elapsed s t ≤ |f t-f s| := by
  have hi := uIcc_subset_Icc hs ht
  rcases le_total s t with h|h
  · rw [uIcc_of_le h] at hi hg
    rw [P.elapsed_le_of_le hs ht h]
    exact (P.inc hs ht h (fun v hv => hd v (hi hv)) hg).trans (le_abs_self _)
  · rw [uIcc_of_ge h] at hi hg
    rw [P.elapsed_symm,P.elapsed_le_of_le ht hs h,abs_sub_comm]
    exact (P.inc ht hs h (fun v hv => hd v (hi hv)) hg).trans (le_abs_self _)

lemma transit (hs : s ∈ P.I) (ht : t ∈ P.I)
    (hg : ∀ v ∈ uIcc s t, c ≤ P.r v) : c*P.elapsed s t ≤ |t-s| :=
  P.advance hs ht (fun _ => P.dt) hg

lemma lipschitz (hs : s ∈ P.I) (ht : t ∈ P.I) : |P.a t - P.a s| ≤ P.C * P.elapsed s t := by
  have hi := uIcc_subset_Icc hs ht
  have h := P.move hs ht (fun _ hv => P.da (hi hv))
    (fun v hv => show ‖P.α v/(2*P.a v)‖ ≤ P.C by
      rw [Real.norm_eq_abs]; exact P.slope (hi hv))
  rwa [Real.norm_eq_abs] at h

lemma lipschitz_on (hs : s ∈ P.I) (ht : t ∈ P.I) (hu : u ∈ uIcc s t) :
    |P.a u - P.a s| ≤ P.C * P.elapsed s t :=
  (P.lipschitz hs (uIcc_subset_Icc hs ht hu)).trans
    (mul_le_mul_of_nonneg_left (P.elapsed_mono hs ht hu) P.Cpos.le)

def width (s t : ℝ) := P.a s + P.elapsed s t
lemma width_pos (hs : s ∈ P.I) (t : ℝ) : 0 < P.width s t :=
  add_pos_of_pos_of_nonneg (P.apos hs) (P.elapsed_nn s t)
lemma width_ge (s t : ℝ) : P.a s ≤ P.width s t := le_add_of_nonneg_right (P.elapsed_nn _ _)
lemma width_rad (hs : s ∈ P.I) (ht : t ∈ P.I) (hu : u ∈ uIcc s t) :
    P.r u ≤ P.C^2 * P.width s t^2 := by
  rw [← P.a2,← mul_pow]
  apply pow_le_pow_left₀ (P.apos (uIcc_subset_Icc hs ht hu)).le
  unfold width
  linarith only [(abs_le.mp (P.lipschitz_on hs ht hu)).2,
    le_mul_of_one_le_left (P.apos hs).le P.C1]

lemma lower_radius (hs : s ∈ P.I) (ht : t ∈ P.I) (h : 2*P.C*P.elapsed s t ≤ P.a s) :
    P.a s^2 * P.elapsed s t ≤ 4*|t-s| := by
  have hl (u) (hu : u ∈ uIcc s t) : (P.a s/2)^2 ≤ P.r u := by
    rw [← P.a2]
    apply pow_le_pow_left₀ (half_pos (P.apos hs)).le
    linarith only [h,(abs_le.mp (P.lipschitz_on hs ht hu)).1]
  linarith only [P.transit hs ht hl]

end
end NewtonI.Kepler.Arc
