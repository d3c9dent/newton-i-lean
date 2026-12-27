import NewtonI.Predict.Radius

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical RealInnerProductSpace
open CoulombR3.Section1 CoulombR3.Section2
namespace NewtonI.Predict
open Particles
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 85000
variable {m ρ R S T a b c d s t u v w k r q p N X Y Z D W M : ℝ} {x y : R3}

open scoped Interval
lemma barrier {f : ℝ → ℝ} (hf : ContinuousOn f (uIcc a b)) (hi : f a < 0)
    (step : ∀ u ∈ uIcc a b, (∀ v ∈ uIcc a u, f v ≤ 0) → f u < 0) : f b < 0 := by
  by_contra! h
  let S := uIcc a b ∩ f ⁻¹' {0}
  have hs : IsCompact S := isCompact_uIcc.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed isClosed_uIcc isClosed_singleton) inter_subset_left
  have ne : S.Nonempty := intermediate_value_uIcc hf (mem_uIcc.mpr (Or.inl ⟨hi.le,h⟩))
  have cross {u : ℝ} (hu : u ∈ uIcc a b) (pos : 0 < f u) :
      ∃ v ∈ S, v ∈ uIcc a u := by
    have sb := uIcc_subset_uIcc_left hu
    obtain ⟨v,hv,hq⟩ := intermediate_value_uIcc (hf.mono sb)
      (mem_uIcc.mpr (Or.inl ⟨hi.le,pos.le⟩))
    exact ⟨v,⟨sb hv,hq⟩,hv⟩
  rcases le_total a b with g|g
  · obtain ⟨u,hu,min⟩ := hs.exists_isLeast ne
    have hg := (uIcc_of_le g ▸ hu.1 : u ∈ Icc a b)
    refine (step u hu.1 ?_).ne hu.2
    intro r hr
    by_contra! hpos
    obtain ⟨v,hv,hc⟩ := cross (uIcc_subset_uIcc_left hu.1 hr) hpos
    rw [uIcc_of_le hg.1] at hr
    rw [uIcc_of_le hr.1] at hc
    exact hpos.ne' ((congrArg f (le_antisymm hr.2 ((min hv).trans hc.2))).trans hu.2)
  obtain ⟨u,hu,top⟩ := hs.exists_isGreatest ne
  have hg := (uIcc_of_ge g ▸ hu.1 : u ∈ Icc b a)
  refine (step u hu.1 ?_).ne hu.2
  intro r hr
  by_contra! hpos
  obtain ⟨v,hv,hc⟩ := cross (uIcc_subset_uIcc_left hu.1 hr) hpos
  rw [uIcc_of_ge hg.2] at hr
  rw [uIcc_of_ge hr.2] at hc
  exact hpos.ne' ((congrArg f (le_antisymm (hc.1.trans (top hv)) hr.1)).trans hu.2)

end
end NewtonI.Predict
