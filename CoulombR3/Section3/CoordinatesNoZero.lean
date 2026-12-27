import CoulombR3.Section3.CoordinatesPeak
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


lemma no_zero {y : ℝ → ℝ} {δ : ℝ} (nd : 0 ≤ δ) (c : Continuous y) (p : 0 < y 0)
    (d : ∀ r ∈ Icc (0:ℝ) 1, 0 < y r →
      ∃ v : ℝ, -δ ≤ v ∧ HasDerivAt (fun t => Real.log (y t)) v r) :
    ∀ r ∈ Icc (0:ℝ) 1, Real.exp (-δ)*y 0 ≤ y r := by
  intro r hr
  let m := Real.exp (-δ)*y 0
  have mp : 0 < m := mul_pos (Real.exp_pos _) p
  have m0 : m ≤ y 0 := mul_le_of_le_one_left p.le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr nd))
  by_contra! bad
  let b := (max 0 (y r)+m)/2
  have lb : y r < b := by
    unfold b m
    linarith [le_max_right 0 (y r)]
  have ub : b < m := by
    have hb : max 0 (y r) < m := max_lt mp bad
    unfold b
    linarith
  have pb : 0 < b := by unfold b; linarith [le_max_left 0 (y r)]
  have cmp : b ≤ y 0 := ub.le.trans m0
  have q : ∃ s ∈ Icc 0 r, y s = b :=
    intermediate_value_Icc' hr.1 c.continuousOn ⟨lb.le,cmp⟩
  have comp : IsCompact (Icc (0:ℝ) r ∩ y ⁻¹' {b}) :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage c)
  obtain ⟨s,⟨hs,eq⟩,first⟩ := comp.exists_isLeast (by
    obtain ⟨s,hs,hy⟩ := q
    exact ⟨s,hs,hy⟩)
  change y s = b at eq
  have positive (t) (ht : t ∈ Icc 0 s) : 0 < y t := by
    by_contra! neg
    obtain ⟨u,hu,f⟩ := intermediate_value_Icc' ht.1 c.continuousOn
      (show b ∈ Icc (y t) (y 0) from ⟨neg.trans pb.le,cmp⟩)
    have e : s ≤ u := first ⟨⟨hu.1,hu.2.trans (ht.2.trans hs.2)⟩,f⟩
    have st := le_antisymm (e.trans hu.2) ht.2
    subst t
    linarith
  have mono : MonotoneOn (fun t => Real.log (y t) + δ*t) (Icc 0 s) := by
    have deriv (t) (ht : t ∈ interior (Icc 0 s)) :
        ∃ v : ℝ, 0 ≤ v ∧ HasDerivAt (fun t => Real.log (y t)+δ*t) v t := by
      have m' := interior_subset ht
      obtain ⟨v,w,h⟩ := d t ⟨m'.1,m'.2.trans (hs.2.trans hr.2)⟩ (positive t m')
      exact ⟨_,by linarith,(h.add ((hasDerivAt_id' t).const_mul δ))⟩
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
    · exact (c.continuousOn.log (fun t ht => (positive t ht).ne')).add
        (continuous_const.mul continuous_id).continuousOn
    · intro t ht; obtain ⟨_,_,e⟩ := deriv t ht; exact e.differentiableAt.differentiableWithinAt
    · intro t ht; obtain ⟨_,h,e⟩ := deriv t ht; rwa [e.deriv]
  have h := mono (show (0:ℝ) ∈ Icc 0 s from ⟨le_rfl,hs.1⟩) ⟨hs.1,le_rfl⟩ hs.1
  have l := Real.log_lt_log pb ub
  dsimp only at h
  rw [eq] at h
  unfold m at l
  rw [Real.log_mul (Real.exp_pos _).ne' p.ne',Real.log_exp] at l
  linarith [mul_le_of_le_one_right nd (hs.2.trans hr.2)]

end
end CoulombR3.Section3.Coordinates
