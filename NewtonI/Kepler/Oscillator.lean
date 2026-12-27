import NewtonI.Kepler.Bounds

/-! Shift the position variation by the eccentricity variation before
taking oscillator energy. This keeps the sign through arbitrarily many
periods. The energy variation η is accounted for separately. -/
open MeasureTheory Set Function
open scoped RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Kepler.Variation
noncomputable section
set_option maxHeartbeats 1000000

variable {P : Arc} (V : Variation P) {t : ℝ}

def U (t : ℝ) := P.q⁻¹ • V.D t
def ξ (t : ℝ) := P.q • V.X t + (1/2:ℝ) • V.U t
def ρ (t : ℝ) := P.q*V.R t
def N (t : ℝ) := 2*‖V.ξ t‖^2 + ‖V.W t‖^2 + 2*(V.ρ t)^2 +
  (V.B t)^2 + (V.Z t)^2 + ‖V.U t‖^2
def Y (t : ℝ) := Real.sqrt (V.N t)
def total (t : ℝ) := V.N t + (V.η t)^2

def Ud (t : ℝ) := P.q⁻¹ • V.Ddot t
def ξd (t : ℝ) := (P.q*V.θ t*P.r t) • P.F t + (1/2:ℝ) • V.Ud t
def Wd (t : ℝ) := (2*(P.h t+P.q^2)) • V.X t + V.extraW t
def ρd (t : ℝ) := P.q*V.θ t*⟪P.y t,P.F t⟫
def Zd (t : ℝ) := 2*(P.h t+P.q^2)*V.R t + V.extraB t
def Nd (t : ℝ) := 4*⟪V.ξ t,V.ξd t⟫ + 2*⟪V.W t,V.Wd t⟫ + 4*V.ρ t*V.ρd t +
  2*V.B t*V.Zd t + 2*V.Z t*V.Zd t + 2*⟪V.U t,V.Ud t⟫

lemma dU (ht : t ∈ P.I) : Sigma (P.r t) V.U (V.Ud t) P.I t :=
  (V.dD ht).scale P.q⁻¹

lemma dξ (ht : t ∈ P.I) :
    Sigma (P.r t) V.ξ (P.q • V.W t + V.ξd t) P.I t := by
  refine (((V.dX ht).scale P.q).add ((V.dU ht).scale (1/2))).eq ?_
  unfold ξd
  module

lemma dWs (ht : t ∈ P.I) :
    Sigma (P.r t) V.W ((-2*P.q) • V.ξ t + V.Wd t) P.I t := by
  refine (V.dW ht).eq ?_
  have hp := P.qpos
  unfold ξ Wd U
  ext i
  simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  field_simp
  ring

lemma dρ (ht : t ∈ P.I) :
    Sigma (P.r t) V.ρ (P.q*V.B t + V.ρd t) P.I t := by
  refine ((V.dR ht).times P.q).eq ?_
  unfold ρd
  ring

lemma dBs (ht : t ∈ P.I) :
    Sigma (P.r t) V.B (-2*P.q*V.ρ t + V.Zd t) P.I t := by
  refine (V.dB ht).eq ?_
  unfold ρ Zd
  ring

/-- The terms with the unbounded oscillator frequency cancel exactly. -/
theorem dN (ht : t ∈ P.I) : Sigma (P.r t) V.N (V.Nd t) P.I t := by
  have d₁ := (((V.dξ ht).norm_sq.times 2).add (V.dWs ht).norm_sq).add ((V.dρ ht).sq.times 2)
  have d₂ := (d₁.add (V.dBs ht).sq).add (V.dZ ht).sq
  refine (d₂.add (V.dU ht).norm_sq).eq ?_
  unfold Nd Zd
  simp only [inner_add_right,real_inner_smul_right,real_inner_comm (V.ξ t) (V.W t)]
  ring

lemma dtotal (ht : t ∈ P.I) :
    Sigma (P.r t) V.total (V.Nd t+2*V.η t*V.ηdot t) P.I t :=
  (V.dN ht).add (V.dη ht).sq

lemma cN : ContinuousOn V.N P.I := fun _ h => (V.dN h).continuous
lemma cY : ContinuousOn V.Y P.I := V.cN.sqrt
lemma ctotal : ContinuousOn V.total P.I := fun _ h => (V.dtotal h).continuous
lemma Nnn (t : ℝ) : 0 ≤ V.N t := by unfold N; positivity
lemma Ynn (t : ℝ) : 0 ≤ V.Y t := Real.sqrt_nonneg _
lemma Y2 (t : ℝ) : V.Y t ^ 2 = V.N t := Real.sq_sqrt (V.Nnn t)
lemma total_nn (t : ℝ) : 0 ≤ V.total t := add_nonneg (V.Nnn _) (sq_nonneg _)
lemma parts (t : ℝ) :
    ‖V.ξ t‖ ≤ V.Y t ∧ ‖V.W t‖ ≤ V.Y t ∧ |V.ρ t| ≤ V.Y t ∧
      |V.B t| ≤ V.Y t ∧ |V.Z t| ≤ V.Y t ∧ ‖V.U t‖ ≤ V.Y t := by
  have he := V.Y2 t
  unfold N at he
  have h1 := sq_nonneg ‖V.ξ t‖
  have h2 := sq_nonneg ‖V.W t‖
  have h3 := sq_nonneg (V.ρ t)
  have h4 := sq_nonneg (V.B t)
  have h5 := sq_nonneg (V.Z t)
  have h6 := sq_nonneg ‖V.U t‖
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply le_of_sq_le_sq _ (V.Ynn _) <;>
    (try rw [sq_abs]) <;> linarith

lemma W_le (t : ℝ) : ‖V.W t‖ ≤ V.Y t := (V.parts t).2.1
lemma B_le (t : ℝ) : |V.B t| ≤ V.Y t := (V.parts t).2.2.2.1
lemma D_le (t : ℝ) : ‖V.D t‖ ≤ P.q*V.Y t := by
  have h := (V.parts t).2.2.2.2.2
  have hp := P.qpos
  rw [U,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ P.q⁻¹),inv_mul_le_iff₀ hp] at h
  exact h
lemma R_le (t : ℝ) : P.q*|V.R t| ≤ V.Y t := by
  have h := (V.parts t).2.2.1
  rwa [ρ,abs_mul,abs_of_pos P.qpos] at h
lemma X_le (t : ℝ) : P.q*‖V.X t‖ ≤ 2*V.Y t := by
  have h := norm_sub_le (V.ξ t) ((1/2:ℝ) • V.U t)
  rw [show V.ξ t - (1/2:ℝ) • V.U t = P.q • V.X t from add_sub_cancel_right _ _,
    norm_smul,Real.norm_of_nonneg P.qpos.le,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at h
  linarith [V.Ynn t,(V.parts t).1,(V.parts t).2.2.2.2.2]
lemma θ_le (t : ℝ) : P.q^2*|V.θ t| ≤ V.Y t := by
  have h := abs_sub (V.Z t) (V.B t)
  rw [show V.Z t - V.B t = 2*P.q^2*V.θ t from add_sub_cancel_right _ _,
    abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*P.q^2)] at h
  linarith [V.B_le t,(V.parts t).2.2.2.2.1]

end
end NewtonI.Kepler.Variation
