import NewtonI.Local.Tests

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Local
noncomputable section
set_option maxHeartbeats 950000

open CoulombR3.Section2 Weights
open scoped Classical

namespace Edges
variable {ι : Type*} (G : Edges ι) (P : LocalTestParams) {e f : ι}

def Count (x : ℝ) := (bins x:ℝ) < x^P.lam ∧ (bins x:ℝ) ≤ x^(P.a/2)

theorem count_limit : ∀ᶠ x : ℝ in atTop, Count P x := by
  have hlog := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have h := eventually_log_lt_power (half_pos P.a_pos)
    (show 0 < (Real.log 2)⁻¹ + 2 by positivity)
  filter_upwards [h,eventually_ge_atTop 3] with x hx h₃
  have h1 : 1 ≤ x := by linarith
  have hi := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1:ℝ) < 2) h1)
  have hd : (bins x:ℝ) < x^(P.a/2) := by
    rw [bins,Nat.cast_add,Nat.cast_one]
    rw [Real.logb,div_eq_mul_inv] at hi ⊢
    linarith [one_lt_log_of_three_le h₃]
  exact ⟨hd.trans_le (Real.rpow_le_rpow_of_exponent_le h1 (by linarith [P.a_eq,P.hlam_pos])),hd.le⟩

lemma no_iso (h : ¬ G.isolated P e) (j : ℕ)
    (hj : 0 < G.wQ e j ∨ 0 < G.DQ e j) :
    ∃ f, G.adj e f ∧ G.N^(1-P.rho)*dyad j^2 < G.w f := by
  by_contra! hn
  exact h ⟨j,(G.extra e).shell_positive hj,hn⟩

lemma sum_weights (h : Count P G.N) (e : ι)
    (hw : ∀ j, G.wQ e j ≤ G.N^P.lam) : G.w e < G.N^P.lam * G.N^P.lam := by
  let := (G.extra e).ω.finite
  have he := (G.path e).sum_bound (G.μ e) hw
  rw [Pulse.N,G.same] at he
  exact he.trans_lt (mul_lt_mul_of_pos_right h.1 (Real.rpow_pos_of_pos G.nn _))

lemma high_D (h : Count P G.N) (e : ι) (hd : G.N^(-P.a/2) < G.star e)
    (hl : ∀ j, dyad j ≤ G.N^(-P.sigma) → G.DQ e j ≤ G.N^(-P.a)) :
    ∃ j, 0 < G.DQ e j ∧ G.N^(-P.sigma) < dyad j := by
  by_contra! hn
  have he (j) : G.DQ e j ≤ G.N^(-P.a) := by
    by_contra! hh
    exact hh.not_ge (hl j (hn j ((Real.rpow_pos_of_pos G.nn _).trans hh)))
  let := (G.path e).dStar.finite
  have h₁ := (G.path e).sum_bound (G.path e).dStar.μ he
  rw [Pulse.N,G.same] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right h.2 (Real.rpow_nonneg G.nn.le _))
  rw [← Real.rpow_add G.nn,show P.a/2 + -P.a = -P.a/2 by ring] at h₂
  exact hd.not_ge h₂

/-- Part (a), up to the conversion from adjacent weights to a primitive.
This invocation uses the same graph statement as the companion paper. -/
theorem classification (h : Count P G.N) (t : G.Tests P) :
    (∀ e, G.N^(2*P.lam) ≤ G.w e → G.isolated P e) ∧
    (∀ e, G.isolated P e ∨ G.star e ≤ G.N^(-P.a/2) ∨ G.recent P e) ∧
    (∀ e f, G.adj e f → G.N^(7/10:ℝ) < G.w e →
      G.w f ≤ G.N^(3/10+P.deltaStar) ∧ Real.sqrt (G.w f/G.N) ≤ G.N^(-(3/10:ℝ))) :=
  proposition_2_4_local_a G.adj P G.N_one le_rfl G.w G.star G.R
    (fun e => (G.ww e).le) (G.isolated P) ℕ dyad G.wQ G.DQ
    (fun _ he => G.no_iso P he) (G.sum_weights P h) (G.high_D P h)
    t.tree t.weight t.slow t.spread

lemma shell_witness (h : G.isolated P e) :
    ∃ t ∈ (G.path e).J, ∀ f, G.adj e f →
      G.w f ≤ G.N^(1-P.rho) * (2*(G.path e).q t)^2 := by
  obtain ⟨j,hj,hw⟩ := h
  have hn : ((G.path e).shell j).Nonempty := by
    by_contra h
    rw [wQ,Extra.mass,not_nonempty_iff_eq_empty.mp h,measureReal_empty] at hj
    exact lt_irrefl _ hj
  obtain ⟨x,hx⟩ := hn
  refine ⟨_,(G.path e).clip_mem x,fun f hf => (hw f hf).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (dyad_pos j).le
    (show dyad j ≤ 2*(G.path e).q ((G.path e).clip x) by linarith [hx.1]) 2)
    (Real.rpow_nonneg G.nn.le _)

end Edges

end
end NewtonI.Local
