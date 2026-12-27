import NewtonI.Passage.Increment

open MeasureTheory Set Filter Function
open scoped Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Passage
open NewtonI Pair Transfer
noncomputable section
set_option maxHeartbeats 900000

def coarse (H : ℝ) := 5 + 4*H
def incidentC (H M : ℝ) := 2*coarse H*(2*M+1)

variable {s m H t a T G R V Z M δ Q : ℝ} {y u g F : ℝ → R3}
    (o : Orbit s m H y u g F)
lemma coarse_one (h : 0 ≤ H) : 1 ≤ coarse H := by unfold coarse; linarith
lemma incidentC_one (h : 0 ≤ H) (hM : 1 ≤ M) : 1 ≤ incidentC H M := by
  unfold incidentC
  exact one_le_mul_of_one_le_of_one_le
    (by linarith [coarse_one h]) (by linarith)

include o

lemma coarse_pv (hs : s ≤ 1) (hh : H*s^2 ≤ 1/64)
    (hg : ∀ z ∈ Icc 0 s, ‖g z‖ ≤ G)
    (hb : ‖y 0‖+‖u 0‖+2*total s m y+G ≤ Z) (ht : t ∈ Icc 0 s) :
    ‖y t‖ ≤ 2*Z ∧ ‖u t+g t‖ ≤ (1+2*H)*Z := by
  obtain ⟨z,hz,hz'⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr o.time) o.cy.norm
  let R := ‖y z‖
  have hr : 0 ≤ R := norm_nonneg _
  have hZ : 0 ≤ Z := by linarith [norm_nonneg (y 0),norm_nonneg (u 0),total_nonneg o,hg 0 o.zero, norm_nonneg (g 0)]
  have hH := o.strength
  have hs' := o.time
  have hv (v) (hv : v ∈ Icc 0 s) : ‖u v+g v‖ ≤ ‖u 0‖+2*total s m y+G+H*R*s := by
    linarith [norm_add_le (u v) (g v),velocity_increment o hr hz' hv,hg _ hv]
  have hu : 0 ≤ ‖u 0‖+2*total s m y+G+H*R*s :=
    (norm_nonneg _).trans (hv 0 o.zero)
  have hd := displacement o.dy (a:=0) le_rfl hz.2 hz.1
    (fun x hx => hv x (Icc_subset_Icc_right hz.2 hx))
  rw [sub_zero,norm_sub_rev] at hd
  have hR : R ≤ 2*Z := by
    have he : R ≤ ‖y 0‖ + (‖u 0‖+2*total s m y+G+H*R*s)*s :=
      (norm_le_norm_add_norm_sub (y 0) (y z)).trans
        (add_le_add le_rfl (hd.trans (mul_le_mul_of_nonneg_left hz.2 hu)))
    linarith [mul_le_mul_of_nonneg_right hh hr,
      mul_le_of_le_one_right (show 0 ≤ ‖u 0‖+2*total s m y+G by
        linarith [total_nonneg o,norm_nonneg (u 0),hg 0 o.zero,norm_nonneg (g 0)]) hs]
  exact ⟨(show ‖y t‖ ≤ R from hz' ht).trans hR,by
    linarith [hv _ ht,mul_le_of_le_one_right (mul_nonneg hH hr) hs,
      mul_le_mul_of_nonneg_left hR hH,norm_nonneg (y 0)]⟩

lemma coarse_scale (hs : s ≤ 1) (hh : H*s^2 ≤ 1/64)
    (hg : ∀ z ∈ Icc 0 s, ‖g z‖ ≤ G)
    (hb : ‖y 0‖+‖u 0‖+Real.sqrt (m*‖y 0‖⁻¹)+2*total s m y+G ≤ Z)
    (ht : t ∈ Icc 0 s) : scaleAt m y u g t ≤ coarse H * Z := by
  have hi := total_nonneg o
  have hG := (norm_nonneg _).trans (hg _ o.zero)
  have hm := o.mass
  have hH := o.strength
  have hf : Real.sqrt (m*‖y 0‖⁻¹) ≤ Z := by linarith [norm_nonneg (y 0),norm_nonneg (u 0)]
  have hZ := (Real.sqrt_nonneg _).trans hf
  have h (v) (h' : v ∈ Icc 0 s) := coarse_pv o hs hh hg (show ‖y 0‖+‖u 0‖+2*total s m y+G ≤ Z by
    linarith [Real.sqrt_nonneg (m*‖y 0‖⁻¹)]) h'
  have h₁ : m*‖y 0‖⁻¹ ≤ Z^2 := by
    have he := pow_le_pow_left₀ (Real.sqrt_nonneg _) hf 2
    rwa [Real.sq_sqrt (by positivity)] at he
  have h₂ : total s m y ≤ Z := by linarith [norm_nonneg (y 0),norm_nonneg (u 0), Real.sqrt_nonneg (m*‖y 0‖⁻¹)]
  have h₃ : Real.sqrt (m*‖y t‖⁻¹) ≤ (2+2*H)*Z := by
    have hv : 0 ≤ (1+2*H)*Z := by positivity
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    linarith [inverse_increment o hv (fun v h' => (h v h').2) ht,
      mul_le_mul_of_nonneg_left h₂ hv,sq_nonneg Z,mul_nonneg hH (sq_nonneg Z),sq_nonneg (H*Z)]
  unfold scaleAt coarse
  linarith [(h t ht).1,(h t ht).2]

end
end NewtonI.Passage
