import CoulombR3.Section3.SpreadSpan
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Spread
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

variable {S : Finset (Sym2 V)} {u v z : V} {e f : Sym2 V} {c t : Sym2 V → ℝ}
    {tree : D.IsTree}
open Reduction.Blocks

lemma width_nn (tree : D.IsTree) (t : Sym2 V → ℝ) (e : Sym2 V) : 0 ≤ width tree t e :=
  sub_nonneg.mpr (let a := bracket t (self_mem tree e); a.1.trans a.2)

lemma sum_width (tree : D.IsTree) (cy : loopSet G S) (m : e ∈ S) (w : f ∈ S)
    (t : Sym2 V → ℝ) :
    t f - t e ≤ ∑ d ∈ closing D S, width tree t d := by
  have h := (measureReal_mono (μ:=volume) (spans_cover (t:=t) tree cy m w)
    (measure_biUnion_lt_top (closing D S).finite_toSet (fun d _ => by finiteness)).ne).trans
      (measureReal_biUnion_finset_le _ _)
  rw [Real.volume_real_Ico] at h
  refine ((le_max_left ..).trans h).trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [Real.volume_real_Icc]
  exact max_le le_rfl (width_nn ..)

/-- The two bounds of (fundgap) use one and the same chord. -/
theorem fundgap (tree : D.IsTree) (cy : loopSet G S) (m : e ∈ S) (l : f ∈ S)
    (hc : S.Nonempty) (short : (closing D S).card ≤ k)
    (t : Sym2 V → ℝ) {delta a : ℝ} (h : delta / 3 ≤ t f - t e)
    (wp : ∀ d ∈ S, 0 < w d) (pa : 0 < a) (test : a ≤ delta * cycleMinWeight w S hc) :
    ∃ d ∈ closing D S, delta ≤ 3*k*width tree t d ∧
      a ≤ 3*k*width tree t d*w d := by
  have p : 0 < cycleMinWeight w S hc := (Finset.lt_inf'_iff _).mpr wp
  have b : 0 < delta := pos_of_mul_pos_left (pa.trans_le test) p.le
  have h₁ := h.trans (sum_width tree cy m l t)
  have nz : (closing D S).Nonempty := by
    by_contra y
    rw [Finset.not_nonempty_iff_eq_empty.mp y,Finset.sum_empty] at h₁
    linarith
  obtain ⟨d,u,v⟩ := Finset.exists_max_image _ (width tree t) nz
  have a₁ : delta ≤ 3*k*width tree t d := by
    have a' := h₁.trans (Finset.sum_le_card_nsmul _ _ _ v)
    rw [nsmul_eq_mul] at a'
    have a'' := a'.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr short) (width_nn ..))
    linarith
  exact ⟨d,u,a₁,test.trans (mul_le_mul a₁ (Finset.inf'_le w (Finset.mem_filter.mp u).1)
    p.le (b.le.trans a₁))⟩

end
end CoulombR3.Section3.Spread
