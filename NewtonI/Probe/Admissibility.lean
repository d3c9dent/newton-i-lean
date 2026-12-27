import NewtonI.Probe.Scales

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

variable {γ H M E : ℝ} {B : NewtonBackground}
lemma sqrt_close (hu : γ < 1/20) (hW : 1 ≤ W) :
    ∀ᶠ N : ℕ in atTop, ∀ R, Listed N γ R → 0 < R →
      W*slope N R ≤ Real.sqrt R/8 := by
  have hw : 0 < W := by linarith
  filter_upwards [eventually_ge_atTop 1,log_le 2 (8*W) (by positivity)
    (show 0 < 1/4-γ by linarith)] with N hn hl
  intro R h hR
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hi := mul_le_mul hl (sqrt_upper hn' h) (Real.sqrt_nonneg R)
    (Real.rpow_nonneg (by positivity) _)
  rw [← Real.rpow_add (zero_lt_one.trans_le hn'),
    show 1/4-γ+(-(1/4:ℝ)+γ) = 0 by ring,Real.rpow_zero] at hi
  have hh := mul_le_mul_of_nonneg_right hi (Real.sqrt_nonneg R)
  unfold slope
  nlinarith only [hh, congrArg (fun t : ℝ => 8*W*(probeLog N)^2*t) (Real.sq_sqrt hR.le)]

lemma variation_budget (K : ℕ) (he : 0 ≤ E) (hu : γ < 1/20) (hk : 30*q.κ < γ) :
    ∀ᶠ N : ℕ in atTop, ∀ R, Listed N γ R → 0 < R → 1 ≤ probeLog N →
      K*(q.b N)^100+E ≤ probeH N / Real.sqrt R := by
  have hd : 0 < 1/4-γ-q.κ*↑(100:ℕ) := by norm_num; linarith
  filter_upwards [eventually_ge_atTop 1,log_le 1 (K+E) (by positivity) hd] with N hn hl
  intro R h hR hL
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hp := zero_lt_one.trans_le hn'
  have hb : 1 ≤ (q.b N)^100 := one_le_pow₀ (Real.one_le_rpow hn' q.hk.le)
  apply le_trans (b:=((K:ℝ)+E)*(q.b N)^100)
  · linarith only [le_mul_of_one_le_right he hb]
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hR)]
  apply le_trans _ (probe_probeH_ge_inv_log hL)
  rw [← one_div,le_div_iff₀ (zero_lt_one.trans_le hL)]
  have hb' := Real.rpow_mul_natCast hp.le q.κ 100
  rw [pow_one] at hl
  have h₁ := mul_le_mul_of_nonneg_right hl (show 0 ≤ (q.b N)^100 by unfold Settings.b; positivity)
  have h₂ := mul_le_mul h₁ (sqrt_upper hn' h) (Real.sqrt_nonneg R)
    (by have := q.hk; unfold Settings.b; positivity)
  rw [Settings.b,← hb',← Real.rpow_add hp,← Real.rpow_add hp,
    show 1/4-γ-q.κ*↑(100:ℕ)+q.κ*↑(100:ℕ)+(-(1/4:ℝ)+γ) = 0 by ring,Real.rpow_zero] at h₂
  rw [Settings.b,← hb']
  linarith only [h₂]

/-- The covering size is enlarged once, before taking the large N limit. -/
lemma capacity_exists (B : NewtonBackground) (M H : ℝ) (q : Settings) (k : ℕ) :
    ∃ K : ℕ, k ≤ K ∧ Curve.fastCost q.K ≤ probeCap K ∧
      M+Trial.speedLimit q.K M H B.Emax + 12 ≤ probeCap K := by
  obtain ⟨K,hK⟩ := exists_nat_gt (max (k:ℝ) (max (Curve.fastCost q.K)
    (M+Trial.speedLimit q.K M H B.Emax + 12)))
  obtain ⟨hk,hc,hx⟩ := (max_lt_iff.mp hK).imp_right max_lt_iff.mp
  exact ⟨K,by exact_mod_cast hk.le,by unfold probeCap;linarith,by unfold probeCap;linarith⟩

lemma ready_large (B : NewtonBackground) (M H : ℝ) (q : Settings)
    (hu : γ < 1/20) (hk : 30*q.κ < γ)
    (hc : Curve.fastCost q.K ≤ probeCap K)
    (hx : M + Trial.speedLimit q.K M H B.Emax + 12 ≤ probeCap K)
    (net : Uniform K B.L0 M B.Emax W) :
    ∀ᶠ N : ℕ in atTop, ∀ A : Cover.Family, A.n = N → A.D.B = B → A.M = M → A.H = H →
      A.b = q.b N → ∀ R, Listed N γ R → Ready A q K R W := by
  have hg : 0 < γ := by linarith [q.hk]
  filter_upwards [uniform_scales B hg hu net.large,sqrt_close hu net.large,
    variation_budget K B.hEmax hu hk,cells_eventual q K] with N hn hs hv hf
  intro A hN hB hM hH hb R hr
  subst N B M H
  obtain ⟨hd,hd',s⟩ := hn
  have h := s R hr
  exact ⟨h,hc,hx,by rw [hb]; exact hv R hr h.positive h.log,
    hb,by rw [hb]; exact hf,hd,hd',hs R hr h.positive,net⟩


end
end NewtonI.Probe
