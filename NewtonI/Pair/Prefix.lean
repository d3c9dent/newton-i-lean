import NewtonI.Pair.Work

/-! First and last level crossings and differential estimates on closed
time prefixes, including one-sided endpoint derivatives. -/
open MeasureTheory Set Filter Function
open scoped Topology RealInnerProductSpace
namespace NewtonI.Pair
noncomputable section
set_option maxHeartbeats 600000
variable {s t u a b c : ℝ}

theorem first_level {f : ℝ → ℝ} (hs : 0 ≤ s) (hc : ContinuousOn f (Icc 0 s))
    (h0 : f 0 ≤ c) (h1 : c ≤ f s) :
    ∃ t ∈ Icc 0 s, f t = c ∧ ∀ v ∈ Icc 0 t, f v ≤ c := by
  let A := Icc 0 s ∩ f ⁻¹' {c}
  have ha : IsCompact A := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨v,hv,h⟩ := intermediate_value_Icc hs hc (show c ∈ Icc (f 0) (f s) from ⟨h0,h1⟩)
  obtain ⟨t,ht,hmin⟩ := ha.exists_isLeast ⟨v,hv,h⟩
  have he : f t = c := ht.2
  refine ⟨t,ht.1,he,?_⟩
  intro w hw
  by_contra! hx
  have hw' := hw.2.trans ht.1.2
  obtain ⟨r,hr,hr'⟩ := intermediate_value_Icc hw.1 (hc.mono (Icc_subset_Icc_right hw'))
    (show c ∈ Icc (f 0) (f w) from ⟨h0,hx.le⟩)
  have htr := hmin (show r ∈ A from ⟨Icc_subset_Icc_right hw' hr,hr'⟩)
  exact hx.ne ((congrArg f (le_antisymm (htr.trans hr.2) hw.2)).symm.trans he).symm

theorem first_lower {f : ℝ → ℝ} (hs : 0 ≤ s) (hc : ContinuousOn f (Icc 0 s))
    (h0 : c ≤ f 0) (h1 : f s ≤ c) :
    ∃ t ∈ Icc 0 s, f t = c ∧ ∀ v ∈ Icc 0 t, c ≤ f v := by
  obtain ⟨t,ht,he,h⟩ := first_level hs hc.neg (neg_le_neg h0) (neg_le_neg h1)
  exact ⟨t,ht,neg_injective he,fun v hv => neg_le_neg_iff.mp (h v hv)⟩

theorem last_above {f : ℝ → ℝ} (hs : 0 ≤ s) (hc : ContinuousOn f (Icc 0 s))
    (h1 : c ≤ f s) :
    ∃ t ∈ Icc 0 s, f t ≤ max (f 0) c ∧ ∀ v ∈ Icc t s, c ≤ f v := by
  let A := Icc 0 s ∩ f ⁻¹' {c}
  have ha : IsCompact A := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have level (v) (hv : v ∈ Icc 0 s) (hv' : f v < c) :
      ∃ w ∈ A, v < w := by
    obtain ⟨w,hw,he⟩ := intermediate_value_Icc hv.2 (hc.mono (Icc_subset_Icc_left hv.1))
      (show c ∈ Icc (f v) (f s) from ⟨hv'.le,h1⟩)
    exact ⟨w,⟨Icc_subset_Icc_left hv.1 hw,he⟩,lt_of_le_of_ne hw.1
      (fun e => hv'.ne ((congrArg f e).trans he))⟩
  rcases A.eq_empty_or_nonempty with he|he
  · refine ⟨0,⟨le_rfl,hs⟩,le_max_left ..,fun v hv => le_of_not_gt (fun h => ?_)⟩
    obtain ⟨w,hw,_⟩ := level v hv h
    rw [he] at hw
    exact hw
  · obtain ⟨t,ht,hmax⟩ := ha.exists_isGreatest he
    refine ⟨t,ht.1,(show f t = c from ht.2).le.trans (le_max_right ..),?_⟩
    intro v hv
    by_contra! h
    obtain ⟨w,hw,hw'⟩ := level v (Icc_subset_Icc_left ht.1.1 hv) h
    exact (hv.1.trans_lt hw').not_ge (hmax hw)

theorem bootstrap_two {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 s))
    (hg : ContinuousOn g (Icc 0 s)) (hf0 : f 0 ≤ a) (hg0 : g 0 ≤ b)
    (h : ∀ t ∈ Icc 0 s, (∀ u ∈ Icc 0 t, f u ≤ a ∧ g u ≤ b) → f t < a ∧ g t < b) :
    ∀ t ∈ Icc 0 s, f t < a ∧ g t < b := by
  let z (u : ℝ) := max (f u-a) (g u-b)
  have hz : ContinuousOn z (Icc 0 s) :=
    (hf.sub (continuousOn_const (c:=a))).sup (hg.sub (continuousOn_const (c:=b)))
  have he (u) : z u < 0 ↔ f u < a ∧ g u < b := by simp [z]
  intro t ht
  apply (he t).mp
  by_contra! hbad
  obtain ⟨v,hv,hv0,hpre⟩ := first_level ht.1 (hz.mono (Icc_subset_Icc_right ht.2))
    (show z 0 ≤ 0 from max_le (sub_nonpos.mpr hf0) (sub_nonpos.mpr hg0)) hbad
  exact ((he v).mpr (h v (Icc_subset_Icc_right ht.2 hv) (fun u hu => by
    simpa [z] using hpre u hu))).ne hv0

section Vector
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {y v : ℝ → E}

lemma right_derivative (h : HasDerivWithinAt y (v t) (Icc 0 s) t)
    (ht : t ∈ Ico 0 s) : HasDerivWithinAt y (v t) (Ici t) t :=
  h.mono_of_mem_nhdsWithin (mem_of_superset (inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds ht.2))) (fun _ hx => ⟨ht.1.trans hx.1,hx.2⟩))

lemma displacement (h : ∀ t ∈ Icc 0 s, HasDerivWithinAt y (v t) (Icc 0 s) t)
    (ha : 0 ≤ a) (hb : b ≤ s) (hab : a ≤ b) (hv : ∀ t ∈ Icc a b, ‖v t‖ ≤ c) :
    ‖y b - y a‖ ≤ c * (b-a) := by
  have hsub := Icc_subset_Icc ha hb
  have hm := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (h t (hsub ht)).mono hsub) hv (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  rwa [Real.norm_of_nonneg (sub_nonneg.mpr hab)] at hm

lemma increment [CompleteSpace E] (h : ∀ t ∈ Icc 0 s, HasDerivWithinAt y (v t) (Icc 0 s) t)
    (hv : ContinuousOn v (Icc 0 s)) (ht : t ∈ Icc 0 s) :
    (∫ r in (0:ℝ)..t, v r) = y t - y 0 := by
  have hs : Icc 0 t ⊆ Icc 0 s := Icc_subset_Icc_right ht.2
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right
  · rw [uIcc_of_le ht.1]
    exact fun r hr => ((h r (hs hr)).mono hs).continuousWithinAt
  · rw [min_eq_left ht.1,max_eq_right ht.1]
    exact fun r hr => ((h r (hs (Ioo_subset_Icc_self hr))).mono hs).hasDerivAt
      (Icc_mem_nhds hr.1 hr.2) |>.hasDerivWithinAt
  · exact (hv.mono (by rwa [uIcc_of_le ht.1])).intervalIntegrable

end Vector
end
end NewtonI.Pair
