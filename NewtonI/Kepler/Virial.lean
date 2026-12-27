import NewtonI.Kepler.Segment

/-! Duration of a short arc. If the radius starts very small, the
scaled derivative of y·v is positive, so at least one endpoint has
square-root radius comparable to the length in the new clock. -/
open Set Function
open scoped RealInnerProductSpace
namespace NewtonI.Kepler.Arc
noncomputable section
set_option maxHeartbeats 1050000
variable (P : Arc) {s t u : ℝ}

def scale (K : ℝ) := 128*(16*K^2)^4
def Brief (s t : ℝ) : Prop := scale P.K*(P.q*P.elapsed s t) ≤ 1
lemma scale_eq : scale P.K = 128*P.C^4 := rfl
lemma scale_one : 1 ≤ scale P.K := by
  rw [P.scale_eq]; linarith [one_le_pow₀ (n:=4) P.C1]
lemma scale_pos : 0 < scale P.K := zero_lt_one.trans_le P.scale_one
lemma brief_q (h : P.Brief s t) : P.q*P.elapsed s t ≤ 1 :=
  (le_mul_of_one_le_left (mul_nonneg P.qpos.le (P.elapsed_nn _ _)) P.scale_one).trans h
lemma brief_l (h : P.Brief s t) : P.elapsed s t ≤ 1 :=
  (le_mul_of_one_le_left (P.elapsed_nn _ _) P.q1).trans (P.brief_q h)

lemma virial_defect (hu : u ∈ P.I) :
    2-3*P.C^3*(P.q^2*P.r u) ≤ P.m u+P.r u*⟪P.y u,P.F u⟫ := by
  have hc := P.Cpos
  have hr := P.rpos hu
  have ha := (P.yF hu).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hr.le (P.rC hu) 2) hc.le)
  have h₁ := mul_le_mul_of_nonneg_right (abs_le.mp ha).1 hr.le
  have h₂ := mul_le_mul_of_nonneg_right (abs_le.mp (P.hC hu)).1 hr.le
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ P.C1 (by decide : 1 ≤ 3))
    (mul_nonneg (sq_nonneg P.q) hr.le)
  have h₄ := le_mul_of_one_le_left (mul_nonneg (pow_nonneg hc.le 3) hr.le) P.q2
  unfold m
  linarith only [h₁,h₂,h₃,h₄]

lemma rapid (hs : s ∈ P.I) (ht : t ∈ P.I) (h : P.Brief s t)
    (h₀ : P.a s ≤ 2*P.C*P.elapsed s t) (hu : u ∈ uIcc s t) :
    1 ≤ P.m u+P.r u*⟪P.y u,P.F u⟫ := by
  have hu' := uIcc_subset_Icc hs ht hu
  have hc := P.Cpos
  have hp := P.qpos
  have he := P.elapsed_nn s t
  have h₁ : P.a u ≤ 3*P.C*P.elapsed s t := by
    linarith only [h₀,(abs_le.mp (P.lipschitz_on hs ht hu)).2]
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (P.apos hu').le h₁ 2)
    (by positivity : 0 ≤ 3*P.C^3*P.q^2)
  rw [P.a2] at h₂
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ P.C1 (by decide : 5 ≤ 8))
    (sq_nonneg (P.q*P.elapsed s t))
  change 128*P.C^4*(P.q*P.elapsed s t) ≤ 1 at h
  have h₄ := pow_le_pow_left₀ (by positivity) h 2
  linarith only [h₂,h₃,h₄,show 0 ≤ P.C^8*(P.q*P.elapsed s t)^2 by positivity,
    P.virial_defect hu']

lemma cube_at_endpoint (hs : s ∈ P.I) (ht : t ∈ P.I)
    (h : P.elapsed s t ≤ 2*P.C*P.a s) :
    P.elapsed s t ^ 3 ≤ 64 * P.C^4 * |t-s| := by
  let e := P.elapsed s t
  have he : 0 ≤ e := P.elapsed_nn _ _
  have hc := P.Cpos
  have hp : 0 < 4*P.C^2 := by positivity
  have h₀ : e/(4*P.C^2) ≤ e :=
    div_le_self he (by linarith [one_le_pow₀ (n:=2) P.C1])
  obtain ⟨u,hu,hu'⟩ := P.crossing hs ht (div_nonneg he hp.le) h₀
  have h₁ : 2*P.C*P.elapsed s u ≤ P.a s := by
    rw [hu',← mul_div_assoc,div_le_iff₀ hp]
    change e ≤ _ at h
    linarith only [mul_le_mul_of_nonneg_left h hc.le]
  have h₂ := P.lower_radius hs (uIcc_subset_Icc hs ht hu) h₁
  rw [hu',← mul_div_assoc,div_le_iff₀ hp] at h₂
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he h 2) he
  have h₄ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg P.C)
  have h₅ := mul_le_mul_of_nonneg_left (abs_sub_mono hu) (pow_nonneg hc.le 4)
  unfold e at *
  linarith only [h₃,h₄,h₅]

theorem cube (hs : s ∈ P.I) (ht : t ∈ P.I) (h : P.Brief s t) :
    P.elapsed s t^3 ≤ 64 * P.C^4 * |t-s| := by
  by_cases h₁ : P.elapsed s t ≤ 2*P.C*P.a s
  · exact P.cube_at_endpoint hs ht h₁
  by_cases h₂ : P.elapsed s t ≤ 2*P.C*P.a t
  · rw [P.elapsed_symm,abs_sub_comm]
    exact P.cube_at_endpoint ht hs (by rwa [P.elapsed_symm])
  have h₀ : P.a s ≤ 2*P.C*P.elapsed s t := by
    linarith only [h₁,le_mul_of_one_le_left (P.apos hs).le P.C1,
      le_mul_of_one_le_left (P.elapsed_nn s t) P.C1,P.apos hs]
  have hv := P.advance hs ht (fun _ => P.dα) (fun _ => P.rapid hs ht h h₀)
  linarith only [hv,abs_sub (P.α t) (P.α s),P.α_bound hs,P.α_bound ht,h₁,h₂]

end
end NewtonI.Kepler.Arc
