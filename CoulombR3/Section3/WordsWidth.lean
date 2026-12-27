import CoulombR3.Section3.WordsMoment
import CoulombR3.Section2.MixedJoined
import CoulombR3.Section2.MixedSubinterval
import CoulombR3.Section2.SyncJoin
open Filter SimpleGraph Set MeasureTheory
open scoped Classical ENNReal
namespace CoulombR3.Section3
open Section1 Section2 Section2.Repeat Section2.Sync
noncomputable section
set_option maxHeartbeats 3000000

def profileFee (H A c C d Θ : ℝ) :=
  2 * (H+1) / c * (1 + 2 * (Real.log (1+Θ)+1) / c) *
    Real.sqrt (A / min ((4*C^2*d^2)⁻¹) ((8*C^3*(d*(1+Real.log d)^2))⁻¹)) *
    Real.sqrt A

def weight {n : ℕ} (B : ExtendedBackground) (A : ℝ) {P : GroupSystem n} (e : LocalEdge P) :=
  P.totalWeight e.left e.right B.T A

lemma omega_weight {n : ℕ} {P : GroupSystem n} {B : ExtendedBackground} {p : LocalTestParams}
    {β γ C A c : ℝ} (hp : Prefix B p β γ C A c P) (hn : 3 ≤ P.N) (ha : 0 < A) (e : LocalEdge P) :
    (e.omega B.T B.Tbar A).real univ = weight B A e :=
  P.pulseWeightMeasure_real_univ _ _ (prefix_info hp).2.1 e.property.2
    (regular e (prefix_info hp).2.1 le_rfl).pos B.hT B.hTbar ha hn (prefix_info hp).2.2.2

lemma scale_fee {H A c C d Θ N x : ℝ} (hh : 0 < H) (ha : 0 < A) (hc : 0 < c)
    (hθ : 0 < Θ) (hl : 0 ≤ Real.log N) (hx : x ≤ Real.log (1+Θ) + Real.log N)
    {w v : ℝ} (hw : 0 ≤ w) (hv : 0 ≤ v) :
    let D := min ((4*C^2*d^2)⁻¹) ((8*C^3*(d*(1+Real.log d)^2))⁻¹)
    2 * (H+1) / c * (1 + 2*x/c) * Real.sqrt (A*Real.log N/D) *
      Real.sqrt (w*(A*Real.log N*v)) ≤
      profileFee H A c C d Θ * (1+Real.log N)^2 * Real.sqrt (w*v) := by
  intro D
  have ht := Real.log_nonneg (show 1 ≤ 1+Θ by linarith)
  have cmp : 1 + 2*x/c ≤ (1 + 2*(Real.log (1+Θ)+1)/c)*(1+Real.log N) := by
    field_simp
    nlinarith [mul_nonneg ht hl,mul_nonneg hc.le hl]
  rw [show A*Real.log N/D = Real.log N*(A/D) by ring,
      show w*(A*Real.log N*v) = Real.log N*(A*(w*v)) by ring,
      Real.sqrt_mul hl,Real.sqrt_mul hl,Real.sqrt_mul ha.le]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left cmp (by positivity)) (by positivity)) (by positivity))
  unfold profileFee
  change _ ≤ 2*(H+1)/c*(1+2*(Real.log (1+Θ)+1)/c)*Real.sqrt (A/D)*Real.sqrt A*_ * _
  calc
    _ = (2*(H+1)/c*(1+2*(Real.log (1+Θ)+1)/c)*Real.sqrt (A/D)*Real.sqrt A*Real.sqrt (w*v)) *
          ((1+Real.log N)*Real.log N) := by
        conv => rhs; arg 2; arg 2; rw [← Real.sq_sqrt hl]
        ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (show (1+Real.log N)*Real.log N ≤ (1+Real.log N)^2 by nlinarith)
        (show 0 ≤ 2*(H+1)/c*(1+2*(Real.log (1+Θ)+1)/c)*Real.sqrt (A/D)*Real.sqrt A*Real.sqrt (w*v) by positivity)
      convert h using 1 <;> ring

def Mix (N s : ℝ) (r q : ℝ → ℝ) (h τ : ℝ) :=
  ∫⁻ t in Icc (0:ℝ) s, wordKernel 2 N s r q t * ENNReal.ofReal (1+|t-τ|/h)

theorem windows_mix (B : ExtendedBackground)
    (params : LocalTestParams) {β γ Cstar A₀ Cprobe ζ : ℝ}
    (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 1 / 20)
    (hCstar : 0 < Cstar) (hA₀ : 0 < A₀) (hCprobe : 0 < Cprobe) (hz : 10*params.lam ≤ ζ) :
    ∃ K M Cw : ℝ, 0 < K ∧ 1 ≤ M ∧ 1 ≤ Cw ∧ ∃ N₀ : ℕ,
      ∀ {N : ℕ}, N₀ ≤ N → ∀ P : GroupSystem N, Prefix B params β γ Cstar A₀ Cprobe P →
        ∀ e : LocalEdge P, (N:ℝ)^ζ < weight B A₀ e →
        ∃ h τ : ℝ, 0 < h ∧ Window (edgeQ e B.T B.Tbar A₀ P.t₁) h τ (K*Real.log N^2) M ∧
        ∀ Q : GroupSystem N, Prefix B params β γ Cstar A₀ Cprobe Q → ∀ f : LocalEdge Q,
          Mix N (min P.t₁ Q.t₁) (radius e) (radius f) h τ ≤
            ENNReal.ofReal (Cw * (1+Real.log N)^2 * Real.sqrt (weight B A₀ e * weight B A₀ f)) := by
  classical
  obtain ⟨ε, c, C, Cq, Θ, hε, hc, hC, hCq, hΘ, hprofile⟩ := localProfiles_of_bulk B β
  obtain ⟨R, I, hR, _, _, hbounds⟩ := localPair_profile_bounds B.toVlasovBackground β
  obtain ⟨C₁, _, hC₁, _, Nb, hbulk⟩ :=
    proposition_bulk_proof B.toVlasovBackground β γ hβ hβγ hγ Cstar hCstar A₀ hA₀ Cprobe hCprobe
  have hγ' : γ < 1/6 := by linarith
  obtain ⟨Nl, hlocal⟩ := localClassification_of_bulk_eventually B.toVlasovBackground
    (β := β) params hγ' hA₀ B.hTbar hC₁.le hε
  obtain ⟨K,M,Ni,hK,hM,hi⟩ := isolated_window B.hT B.hTbar hA₀ hR hc hC hCq
  obtain ⟨Nj,hj⟩ := recent_window params B.hT B.hTbar hA₀
  let Nr := max Ni Nj
  let N₀ := 3 + Nb + Nl + ⌈Nr⌉₊
  let H := bulkTraceConst B.toVlasovBackground β
  let fee := profileFee H A₀ c C Cq Θ
  refine ⟨K,M,max 1 fee,hK,hM,le_max_left ..,N₀,?_⟩
  intro N hN P input e big
  obtain ⟨Ω,inst,S,ω,s,hP,hstate,hsep,hprobe,htree,harm,hlocaltree,htest⟩ := input
  have hNb : Nb ≤ N := by dsimp [N₀] at hN; omega
  have hNl : Nl ≤ N := by dsimp [N₀] at hN; omega
  have hNr : Nr ≤ P.N := by
    rw [hP.2.2.2.2.1]
    exact (Nat.le_ceil Nr).trans (by exact_mod_cast (show ⌈Nr⌉₊ ≤ N by dsimp [N₀] at hN; omega))
  obtain ⟨hcomp, hgroups, hrem, _⟩ :=
    hbulk N hNb S ω s P hP hstate hsep hprobe htree harm
  have hrem' i A hA t (ht : t ∈ Icc (0 : ℝ) s) := hrem i A hA t ht.1 ht.2
  obtain ⟨hiso, hclass⟩ := hlocal hNl hP ⟨hcomp, hgroups, hrem'⟩ htest hlocaltree
  have hsT : P.t₁ ≤ B.T := hP.2.2.2.1 ▸ hP.2.1
  have n3 : 3 ≤ N := by unfold N₀ at hN; omega
  have n3r : 3 ≤ (N:ℝ) := by exact_mod_cast n3
  have pn := hP.2.2.2.2.1
  have np : 1 < (N:ℝ) := by linarith
  have wt : (e.omega B.T B.Tbar A₀).real univ = weight B A₀ e :=
    P.pulseWeightMeasure_real_univ _ _ hP.2.2.1 e.property.2 (regular e hP.2.2.1 le_rfl).pos
      B.hT B.hTbar hA₀ (by rw [pn]; exact n3r) hsT
  have iso := hiso e (by rw [pn,wt]; exact le_trans (Real.rpow_le_rpow_of_exponent_le np.le (by linarith [params.hlam_pos] : 2*params.lam ≤ ζ)) big.le)
  obtain ⟨F,hQ,hFc,hFC,hFq,theta⟩ := hprofile hP hgroups e iso
  have hpR : F.p ≤ R := by
    have hh := (hbounds hP hgroups e.left e.right e.property.2.2).1 F.tau F.htau
    unfold PulseProfile.p
    linarith only [hh, norm_nonneg (P.vRel e.left e.right F.tau),
      inv_nonneg.mpr (Real.sqrt_nonneg (P.N * P.r e.left e.right F.tau))]
  have win := hi e F ((le_max_left ..).trans hNr) hsT hFc hFC hFq hpR (by
    rw [pn,wt]
    exact le_trans (Real.rpow_le_rpow_of_exponent_le np.le (by linarith [params.hlam_pos] : (-1/10:ℝ) ≤ ζ)) big.le)
  rw [pn] at win theta
  refine ⟨F.h,F.tau,F.h_pos,win,?_⟩
  rintro Q ⟨_,_,S',ω',s',hQ',st,sp,pr,tr,ar,_⟩ f
  obtain ⟨_,groups,_⟩ := hbulk N hNb S' ω' s' Q hQ' st sp pr tr ar
  have qn := hQ'.2.2.2.2.1
  have qt : Q.t₁ ≤ B.T := hQ'.2.2.2.1 ▸ hQ'.2.1
  let u := min P.t₁ Q.t₁
  have hu : 0 ≤ u := le_min (F.htau.1.trans F.htau.2) (by rw [hQ'.2.2.2.1]; exact hQ'.1)
  have bd := mixed_width_physical (B:=B) hQ' n3 hA₀ (show (0:ℝ) ≤ 2 by norm_num) groups f e F
    (pn.trans qn.symm) hsT le_rfl hu (le_min (min_le_right ..) (min_le_left ..))
  dsimp only [PulseProfile.qFactor] at bd
  rw [qn,hFc,hFC,hFq,intervalIntegral.integral_of_le hu,← integral_Icc_eq_integral_Ioc] at bd
  have re := regular e F.h0 (show u ≤ P.t₁ from min_le_left ..)
  have rf := regular f hQ'.2.2.1 (show u ≤ Q.t₁ from min_le_right ..)
  have np' := zero_lt_one.trans np
  let k := fun t => secantKernel 2 N (radius e t) (radius f t)
  have ck : ContinuousOn k (Icc 0 u) := Repeat.continuous np' re rf 2
  have ig : IntegrableOn (fun t => (1+|t-F.tau|/F.h)*k t) (Icc 0 u) :=
    (ContinuousOn.mul (by fun_prop) ck).integrableOn_compact isCompact_Icc
  have kn (t) (ht : t ∈ Icc 0 u) : 0 ≤ k t := by
    unfold k secantKernel
    positivity [re.pos t ht,rf.pos t ht]
  have eq : Mix N u (radius e) (radius f) F.h F.tau =
      ENNReal.ofReal (∫ t in Icc (0:ℝ) u, (1+|t-F.tau|/F.h)*k t) := by
    rw [ofReal_integral_eq_lintegral_ofReal ig]
    · apply setLIntegral_congr_fun measurableSet_Icc
      intro t ht
      simp only [wordKernel,indicator_of_mem ht,mul_comm (1+|t-F.tau|/F.h),ENNReal.ofReal_mul (kn t ht),k]
    exact ae_restrict_of_forall_mem measurableSet_Icc fun t ht => mul_nonneg (by positivity [F.h_pos]) (kn t ht)
  have wf : 0 ≤ weight B A₀ f := by
    unfold weight
    rw [← Q.pulseWeightMeasure_real_univ f.left f.right hQ'.2.2.1 f.property.2
      (regular f hQ'.2.2.1 le_rfl).pos B.hT B.hTbar hA₀ (by rw [qn]; exact n3r) qt]
    exact measureReal_nonneg
  have we : 0 ≤ weight B A₀ e := le_trans (by positivity) big.le
  have xl := width_log np.le F.p_pos F.hQ F.hQ1 (F.htau.1.trans F.htau.2) (hsT.trans B.hT_le_one) theta
  apply eq.trans_le
  apply ENNReal.ofReal_le_ofReal
  apply bd.trans
  apply le_trans (scale_fee (C:=C) (d:=Cq) (bulkTraceConst_pos B.toVlasovBackground β)
    hA₀ hc hΘ (Real.log_nonneg np.le) xl we wf)
  gcongr
  exact le_max_right ..

end
end CoulombR3.Section3



