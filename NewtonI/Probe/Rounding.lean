import NewtonI.Probe.Trimming
import NewtonI.Probe.Pairing

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Probe
noncomputable section
set_option maxHeartbeats 950000

open scoped Classical
set_option maxRecDepth 3600


abbrev grid (N j : ℕ) := timeGridPoint N j
abbrev gap (N : ℕ) := timeGridStep N
abbrev slots (N : ℕ) := N^20+1
variable {N j : ℕ} {s : ℝ} {J : Set ℝ}

lemma grid_nonneg (N j : ℕ) : 0 ≤ grid N j := by
  unfold grid timeGridPoint timeGridStep
  positivity

lemma slot_mem (hn : 1 ≤ N) (hj : grid N j ≤ 1) : j < slots N := by
  have hh : grid N (N^20) = 1 := by
    have hp : 0 < (N:ℝ) := by exact_mod_cast hn
    unfold grid timeGridPoint timeGridStep
    rw [Nat.cast_pow,mul_inv_cancel₀ (by positivity)]
  exact Nat.lt_succ_of_le ((probe_timeGridPoint_le_iff hn).mp (hj.trans hh.ge))

structure Rounded (N : ℕ) (s u : ℝ) (J G : Set ℝ) : Prop where
  test : IsTestInterval s (probeH N) J
  early : 0 ≤ u
  valid : u ≤ s
  endpt : s-u ≤ gap N
  short : IsTestInterval u (2*probeH N) G
  clip : ∀ t ∈ J, min t u ∈ G
  trim : Trimming J G (J ∩ G) (2*gap N)

lemma endpoint (hn : 1 ≤ N) (ha : 0 ≤ s) (hb : s ≤ 1) :
    ∃ j : Fin (slots N), grid N j ≤ s ∧ s-grid N j ≤ gap N := by
  obtain ⟨j,hj,h⟩ := exists_timeGridPoint_le N hn ha
  exact ⟨⟨j,slot_mem hn (hj.trans hb)⟩,hj,h.le⟩

lemma round (hn : 1 ≤ N) (hg : 2*gap N ≤ probeH N)
    (hu : grid N j ≤ s) (hs : s ≤ 1) (he : s-grid N j ≤ gap N)
    (h : IsTestInterval s (probeH N) J) :
    ∃ a b : Fin (slots N), Rounded N s (grid N j) J (Icc (grid N a) (grid N b)) := by
  obtain ⟨l,r,hl,hlr,hr,hlen,rfl⟩ := h
  let u := grid N j
  have hz := grid_nonneg N j
  have hle := min_le_min_right u hlr
  obtain ⟨a,b,hab,hbj,hla,hrb,hlg⟩ :=
    probe_exists_timeGridInterval_prefix N hn j (le_min hl hz) hle (min_le_right _ _)
  have hab' : grid N a ≤ grid N b := (probe_timeGridPoint_le_iff hn).mpr hab
  have hb : grid N b ≤ u := (probe_timeGridPoint_le_iff hn).mpr hbj
  have hbj' := slot_mem hn (hb.trans (hu.trans hs))
  have hgap : 0 ≤ gap N := (timeGridStep_pos hn).le
  have hw : min r u - min l u ≤ r-l := by
    rcases le_total l u with h|h
    · rw [min_eq_left h]
      linarith [min_le_left r u]
    · rw [min_eq_right h,min_eq_right (h.trans hlr)]
      linarith
  refine ⟨⟨a,hab.trans_lt hbj'⟩,⟨b,hbj'⟩,⟨l,r,hl,hlr,hr,hlen,rfl⟩,hz,hu,he,
    ⟨grid N a,grid N b,grid_nonneg _ _,hab',hb,by linarith,rfl⟩,?_,
    ⟨measurableSet_Icc,measurableSet_Icc,measurableSet_Icc.inter measurableSet_Icc,
      inter_subset_left,inter_subset_right,?_,?_⟩⟩
  · exact fun _ ht => ⟨hla.trans (min_le_min_right _ ht.1),
      (min_le_min_right _ ht.2).trans hrb⟩
  all_goals
    have hlow : min r u-min l u ≤ volume.real (Icc l r ∩ Icc (grid N a) (grid N b)) := by
      rcases le_total l u with h|h
      · have hh : Icc (min l u) (min r u) ⊆ Icc l r ∩ Icc (grid N a) (grid N b) :=
          subset_inter (Icc_subset_Icc (min_eq_left h).ge (min_le_left _ _))
            (Icc_subset_Icc hla hrb)
        have hm := measureReal_mono hh ((measure_mono inter_subset_left).trans_lt
          (measure_Icc_lt_top (μ:=volume))).ne
        rw [Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hle)] at hm
        exact hm
      · rw [min_eq_right h,min_eq_right (h.trans hlr),sub_self]
        exact measureReal_nonneg
  · change volume.real (Icc l r \ (Icc l r ∩ Icc (grid N a) (grid N b))) ≤ _
    rw [measureReal_sdiff inter_subset_left (measurableSet_Icc.inter measurableSet_Icc),
      Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hlr)]
    have hm : r-min r u ≤ gap N := by
      rcases le_total r u with h|h
      · rw [min_eq_left h,sub_self]; exact hgap
      · rw [min_eq_right h]; linarith
    linarith [min_le_left l u]
  · change volume.real (Icc (grid N a) (grid N b) \ (Icc l r ∩ Icc (grid N a) (grid N b))) ≤ _
    rw [measureReal_sdiff inter_subset_right (measurableSet_Icc.inter measurableSet_Icc),
      Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hab')]
    linarith


end
end NewtonI.Probe
