import NewtonI.Transfer.Escape

/-! Strongly bound arcs in Step 1 of p:binarytransfer. The gain from
the tide is O(1/q) in energy, with q² the binding energy. -/
open MeasureTheory Set Function Filter
open scoped Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Kepler
open Pair
noncomputable section
set_option maxHeartbeats 800000

def frequency (h : ℝ) := Real.sqrt (max 1 (-h))
lemma freq_sq (h : ℝ) : frequency h ^ 2 = max 1 (-h) :=
  Real.sq_sqrt (by positivity)
lemma freq_one (h : ℝ) : 1 ≤ frequency h :=
  (Real.le_sqrt zero_le_one (by positivity)).mpr (by rw [one_pow]; exact le_max_left ..)

variable {T H q t : ℝ} {y v F : ℝ → R3}

lemma negative_radius {r h w : ℝ} (hr : 0 < r)
    (hn : h ≤ -q^2/2) (hw : w^2 = 2*h + 4*r⁻¹) :
    q^2*r ≤ 4 ∧ (Real.sqrt r)*w ≤ 2 ∧ q*(r*w) ≤ 4 := by
  have hmid : r*w^2 = 2*h*r+4 := by rw [hw]; field_simp
  have hm : 0 ≤ r*w^2 := by positivity
  have hs : q^2*r ≤ 4 := by linarith [mul_le_mul_of_nonneg_right hn hr.le]
  have hl : h ≤ 0 := by linarith [sq_nonneg q]
  have hle : r * w^2 ≤ 4 := by linarith [mul_nonpos_of_nonpos_of_nonneg hl hr.le]
  refine ⟨hs,?_,?_⟩
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,Real.sq_sqrt hr.le]; linarith
  · apply le_of_sq_le_sq _ (by norm_num)
    linarith [mul_le_mul hs hle hm (by norm_num)]

variable (o : Orbit T 1 H y v 0 F)
include o

lemma negative_parts (ht : t ∈ Icc 0 T)
    (h : en 1 y v t ≤ -q^2/2) :
    q^2 * ‖y t‖ ≤ 4 ∧ Real.sqrt ‖y t‖ * ‖v t‖ ≤ 2 ∧ q*(‖y t‖*‖v t‖) ≤ 4 :=
  negative_radius (o.pos t ht) h (by simpa only [mul_one] using Orbit.energy_exact 1 y v t)

theorem negative_energy (hT : T ≤ 1) (hq : 1 ≤ q)
    (he : en 1 y v 0 = -q^2) (hl : 8*(H+1) ≤ q^2) (ht : t ∈ Icc 0 T) :
    q*|en 1 y v t+q^2| ≤ 4*H ∧ q^2*‖y t‖ ≤ 4 := by
  have hp : 0 < q := by linarith
  have hh := o.strength
  have hstep (s) (hs : s ∈ Icc 0 T) (h : ∀ u ∈ Icc 0 s, en 1 y v u ≤ -q^2/2) :
      q*|en 1 y v s+q^2| ≤ 4*H := by
    have hd : ‖en 1 y v s-en 1 y v 0‖ ≤ 4*H/q*(s-0) := by
      refine displacement (v:=fun u => ⟪v u,F u⟫) (fun _ hu => o.de_zero hu)
        le_rfl hs.2 hs.1 ?_
      intro u hu
      have hu' := Icc_subset_Icc_right hs.2 hu
      apply (norm_inner_le_norm _ _).trans
      apply (mul_le_mul_of_nonneg_left (o.bound u hu') (norm_nonneg _)).trans
      rw [le_div_iff₀ hp]
      linarith [mul_le_mul_of_nonneg_left (negative_parts o hu' (h u hu)).2.2 hh]
    rw [he,sub_neg_eq_add,Real.norm_eq_abs,sub_zero] at hd
    rw [mul_comm,← le_div_iff₀ hp]
    exact hd.trans (mul_le_of_le_one_right (by positivity) (hs.2.trans hT))
  have hb (s) (hs : s ∈ Icc 0 T) : en 1 y v s ≤ -q^2/2 := by
    by_contra! hbad
    obtain ⟨u,hu,hue,hpre⟩ := first_level hs.1 (o.ce.mono (Icc_subset_Icc_right hs.2))
      (show en 1 y v 0 ≤ -q^2/2 by rw [he]; linarith [sq_nonneg q]) hbad.le
    have h := hstep u (Icc_subset_Icc_right hs.2 hu) hpre
    rw [hue,abs_of_nonneg (by linarith [sq_nonneg q] : 0 ≤ -q^2/2 + q^2)] at h
    linarith [le_mul_of_one_le_left (sq_nonneg q) hq]
  exact ⟨hstep t ht (fun u hu => hb u (Icc_subset_Icc_right ht.2 hu)),
    (negative_parts o ht (hb t ht)).1⟩

end
end NewtonI.Kepler
