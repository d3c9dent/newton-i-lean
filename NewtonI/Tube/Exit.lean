import NewtonI.Tube.Reference

/-! First exit along an unoriented interval, by minimizing distance to
the starting point among all crossings. -/
open Set Function
namespace NewtonI.Tube
noncomputable section
set_option maxHeartbeats 850000
variable {s t v w r c : ℝ} {f : ℝ → ℝ}

lemma inside_duration (hv : v ∈ uIcc s t) (hne : v ≠ t) : |v-s| < |t-s| := by
  rcases mem_uIcc.mp hv with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h.1),abs_of_nonneg (sub_nonneg.mpr (h.1.trans h.2))]
    exact sub_lt_sub_right (lt_of_le_of_ne h.2 hne) _
  · rw [abs_of_nonpos (sub_nonpos.mpr h.2),abs_of_nonpos (sub_nonpos.mpr (h.1.trans h.2))]
    linarith only [lt_of_le_of_ne h.1 (Ne.symm hne)]

theorem first_exit (hc : ContinuousOn f (uIcc s t)) (h0 : f s ≤ r) (h1 : r ≤ f t) :
    ∃ u ∈ uIcc s t, f u = r ∧ ∀ v ∈ uIcc s u, f v ≤ r := by
  let A := uIcc s t ∩ f ⁻¹' {r}
  have ha : IsCompact A := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨v,hv,he⟩ := intermediate_value_uIcc hc (mem_uIcc.mpr (Or.inl ⟨h0,h1⟩))
  obtain ⟨u,hu,hmin⟩ := ha.exists_isMinOn ⟨v,hv,he⟩
    (show ContinuousOn (fun v => |v-s|) A from (continuous_id.sub continuous_const).abs.continuousOn)
  have h' : f u = r := hu.2
  refine ⟨u,hu.1,h',?_⟩
  intro z hz
  by_contra! hx
  have hzu : z ≠ u := by rintro rfl; linarith
  have hzt := uIcc_subset_uIcc_left hu.1 hz
  obtain ⟨w,hw,hh⟩ := intermediate_value_uIcc (hc.mono (uIcc_subset_uIcc_left hzt))
    (mem_uIcc.mpr (Or.inl ⟨h0,hx.le⟩))
  have hmu : |u-s| ≤ |w-s| := hmin (show w ∈ A from ⟨uIcc_subset_uIcc_left hzt hw,hh⟩)
  exact (inside_duration hz hzu).not_ge (hmu.trans (Kepler.Arc.abs_sub_mono hw))

theorem prevent_exit (hc : ContinuousOn f (uIcc s t)) (h0 : f s ≤ r) (hr : c < r)
    (he : ∀ u ∈ uIcc s t, (∀ v ∈ uIcc s u, f v ≤ r) → f u ≤ c) :
    ∀ u ∈ uIcc s t, f u ≤ c := by
  have hh (u) (hu : u ∈ uIcc s t) : f u < r := by
    by_contra! h
    obtain ⟨v,hv,heq,hv'⟩ := first_exit (hc.mono (uIcc_subset_uIcc_left hu)) h0 h
    exact hr.not_ge (heq.ge.trans (he _ (uIcc_subset_uIcc_left hu hv) hv'))
  exact fun u hu => he u hu (fun _ hv => (hh _ (uIcc_subset_uIcc_left hu hv)).le)

end
end NewtonI.Tube
