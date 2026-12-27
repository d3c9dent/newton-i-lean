import NewtonI.Probe.Good

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Probe
noncomputable section
set_option maxHeartbeats 950000

open scoped Classical
set_option maxRecDepth 3600

open Net Physical Occupation
variable {A : Cover.Family} {q : Settings} {K k N : ℕ} {R C c D W u : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {S : NewtonSample A.D.B A.n Ω}

/-- Lower and upper probe scales, allowing an arbitrary common exponent. -/
def Listed (N : ℕ) (γ R : ℝ) :=
  (N:ℝ)^(-(1/2:ℝ)+γ) ≤ R ∧ R ≤ (N:ℝ)^(-(1/2:ℝ)+2*γ)
variable {γ : ℝ} {B : NewtonBackground}

lemma scale_min (hn : 1 ≤ (N:ℝ)) (h : ProbeScaleOK N R) : (N:ℝ)⁻¹ ≤ R := by
  rw [← Real.rpow_neg_one]
  exact (Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (-1:ℝ) ≤ -(1/2:ℝ))).trans h.2.2.1

lemma last_step (hn : 256 ≤ (N:ℝ)) (h : ProbeScaleOK N R) :
    3*(N:ℝ)^3 * gap N ≤ R/10 := by
  have hp : 0 < (N:ℝ) := by linarith
  have h₁ : 1 ≤ (N:ℝ) := by linarith
  apply le_trans _ (div_le_div_of_nonneg_right (scale_min h₁ h) (by norm_num : (0:ℝ) ≤ 10))
  rw [gap,timeGridStep]
  field_simp
  linarith [le_self_pow₀ h₁ (by decide : (16:ℕ) ≠ 0)]

lemma last_cube (hn : 256 ≤ (N:ℝ)) (hl : 1 ≤ probeLog N) (h : ProbeScaleOK N R) :
    2 * gap N ≤ R^3 * probeH N := by
  have hp : 0 < (N:ℝ) := by linarith
  have h₁ : 1 ≤ (N:ℝ) := by linarith
  have hl' : 0 < probeLog N := by linarith
  have hu : probeLog N ≤ (N:ℝ) := (Real.log_le_sub_one_of_pos hp).trans (by linarith)
  have hh := (inv_anti₀ hl' hu).trans (probe_probeH_ge_inv_log hl)
  apply le_trans _ (mul_le_mul (pow_le_pow_left₀ (by positivity) (scale_min h₁ h) 3)
    hh (by positivity) (pow_nonneg h.1.le _))
  rw [gap,timeGridStep]
  field_simp
  linarith [le_self_pow₀ h₁ (by decide : (16:ℕ) ≠ 0)]

lemma uniform_scales (B : NewtonBackground) (hg : 0 < γ) (hu : γ < 1/20) (hW : 1 ≤ W) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)⁻¹ ≤ delta N W ∧ delta N W ≤ 1 ∧
      ∀ R, Listed N γ R → Scaled B N R := by
  have h₁ : 0 < ratio W := by
    have : 0 < W := by linarith
    unfold ratio; positivity
  have h₂ : ratio W ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  obtain ⟨n,h⟩ := probe_exists_N0_step3ScaleOK hg hu _ h₁ h₂
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop 256,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (B.C0+B.Emax))] with N hn hN hB
  obtain ⟨hl,hd,hd',h₀⟩ := h N hn
  have hn' : 256 ≤ (N:ℝ) := by exact_mod_cast hN
  refine ⟨hd,hd',?_⟩
  intro R hR
  have hh := h₀ R hR.1 hR.2
  exact ⟨hN,hh,hl,hB.trans (le_self_pow₀ (by linarith) (by decide)),
    last_cube hn' hl hh,last_step hn' hh⟩

lemma sqrt_upper (hn : 1 ≤ (N:ℝ)) (h : Listed N γ R) :
    Real.sqrt R ≤ (N:ℝ)^(-(1/4:ℝ)+γ) := by
  apply (Real.sqrt_le_sqrt h.2).trans
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul (zero_le_one.trans hn)]
  exact le_of_eq (congrArg (fun x : ℝ => (N:ℝ)^x) (by ring))

lemma log_le (j : ℕ) (C : ℝ) (hc : 0 ≤ C) (hg : 0 < γ) :
    ∀ᶠ N : ℕ in atTop, C*(probeLog N)^j ≤ (N:ℝ)^γ := by
  obtain ⟨n,h⟩ := probe_exists_nat_log_pow_le_rpow hg j C hc
  exact (eventually_ge_atTop n).mono h


end
end NewtonI.Probe
