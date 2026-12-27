import NewtonI.Passage.Virial

open MeasureTheory Set Filter Function
open scoped Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Passage
open NewtonI Pair Transfer
noncomputable section
set_option maxHeartbeats 900000

/-! A closed arc lies inside a ball of radius twice its largest
endpoint radius. Passing through a minimum in the interior, or at
either endpoint, requires no sign assumption on the actual radial speed. -/

lemma nearly_convex {l r t B D : ℝ} {f v j : ℝ → ℝ} (ht : t ∈ Icc l r)
    (df : ∀ x ∈ Icc l r, HasDerivWithinAt f (v x) (Icc l r) x)
    (hj : MonotoneOn j (Icc l r)) (he : ∀ x ∈ Icc l r, |v x - 2*j x| ≤ D)
    (hd : 0 ≤ D) (hl : f l ≤ B) (hr : f r ≤ B) : f t ≤ B + D*(r-l) := by
  rcases le_total 0 (j t) with hp|hp
  · have sub := Icc_subset_Icc_left (b:=r) ht.1
    have h := growth (f:=f) (g:=v) (c:=-D) (fun x hx => (df x (sub hx)).mono sub)
      (fun x hx => by linarith [(abs_le.mp (he _ (sub hx))).1,hj ht (sub hx) hx.1])
      (left_mem_Icc.mpr ht.2) (right_mem_Icc.mpr ht.2) ht.2
    linarith [mul_le_mul_of_nonneg_left ht.1 hd]
  · have sub : Icc l t ⊆ Icc l r := Icc_subset_Icc_right ht.2
    have h := growth (f:=fun x => -f x) (g:=fun x => -v x) (c:=-D)
      (fun x hx => ((df x (sub hx)).mono sub).neg)
      (fun x hx => by linarith [(abs_le.mp (he _ (sub hx))).2,hj (sub hx) ht hx.2])
      (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1
    linarith [mul_le_mul_of_nonneg_left ht.2 hd]

variable {s m H t a T G R l r τ : ℝ} {y u g F : ℝ → R3}
    (o : Orbit s m H y u g F) (w : WorkTest s m H T a G y u g)
include o w

theorem span (hl : l ∈ Icc 0 s) (hr : r ∈ Icc 0 s) (hlr : l ≤ r)
    (hb : ∀ x ∈ Icc l r, ‖y x‖ ≤ R) :
    slope a m R * (r-l) ≤ 20*R := by
  have sub := Icc_subset_Icc hl.1 hr.2
  have bl := hb l (left_mem_Icc.mpr hlr)
  have br := hb r (right_mem_Icc.mpr hlr)
  have hR := (o.pos _ hl).trans_le bl
  have hm := o.mass
  have he (x) (hx : x ∈ Icc l r) : slope a m R ^ 2 / 5 ≤ rate m y u g F x := by
    rw [slope_sq hm hR]
    linarith [rate_lower o w (sub hx),mul_le_mul_of_nonneg_left
      (inv_anti₀ (o.pos _ (sub hx)) (hb _ hx)) hm.le,show 0 < m*R⁻¹ by positivity]
  have hd := growth (f:=J y u) (g:=rate m y u g F)
    (fun x hx => (dJ o (sub hx)).mono sub) he
    (left_mem_Icc.mpr hlr) (right_mem_Icc.mpr hlr) hlr
  apply (mul_le_mul_iff_right₀ (w.positive.trans_le (le_slope hm hR))).mp
  linarith [(abs_le.mp (J_bound o w hl bl)).1,(abs_le.mp (J_bound o w hr br)).2]

theorem diameter {b : ℝ} (hl : l ∈ Icc 0 s) (hr : r ∈ Icc 0 s) (hlr : l ≤ r)
    (bl : ‖y l‖ ≤ b) (br : ‖y r‖ ≤ b) (ht : t ∈ Icc l r) :
    ‖y t‖ ≤ 2*b := by
  have sub := Icc_subset_Icc hl.1 hr.2
  obtain ⟨v,hv,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlr)
    (o.cy.norm.mono sub)
  let R := ‖y v‖
  have hR : 0 < R := o.pos _ (sub hv)
  have hb (x) (hx : x ∈ Icc l r) : ‖y x‖ ≤ R := hmax hx
  have hd : G * (r-l) ≤ R/5 := by
    have h1 : a*(r-l) ≤ 20*R := (mul_le_mul_of_nonneg_right (le_slope o.mass hR)
      (sub_nonneg.mpr hlr)).trans (span o w hl hr hlr hb)
    linarith [mul_le_mul_of_nonneg_right w.short (sub_nonneg.mpr hlr)]
  have hg := (norm_nonneg _).trans (w.primitive _ hl)
  have he : R^2 ≤ b^2 + 2*R*G*(r-l) :=
    nearly_convex (f:=fun x => ‖y x‖^2) (v:=dr y u g) hv
      (fun x hx => (dr_sq o (sub hx)).mono sub)
      ((J_mono o w).mono sub) (fun x hx => dr_err w (sub hx) (hb x hx)) (by positivity)
      (pow_le_pow_left₀ (norm_nonneg _) bl _) (pow_le_pow_left₀ (norm_nonneg _) br _)
  apply (hb t ht).trans
  apply le_of_sq_le_sq _ (by linarith [o.pos _ hl])
  linarith [mul_le_mul_of_nonneg_left hd hR.le,sq_nonneg b]

end
end NewtonI.Passage
