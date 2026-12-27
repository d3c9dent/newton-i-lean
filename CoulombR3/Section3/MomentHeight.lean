import CoulombR3.Section3.MomentRemoved
open SimpleGraph MeasureTheory Set Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.PinMoment
open Section1 Section2 Section2.Repeat Section2.Sync Pins
noncomputable section
set_option maxHeartbeats 2200000
variable {n : ℕ} {P Q : GroupSystem n} {e : LocalEdge P} {f : LocalEdge Q}
  {B : ExtendedBackground} {u : Calibration} {p : LocalTestParams} {A d M : ℝ}


structure Alignment (P : GroupSystem n) (B : ExtendedBackground) (u : Calibration)
    (p : LocalTestParams) (A K : ℝ) : Prop where
  pos : 0 < K
  wide : ∀ e : LocalEdge P, centred B u A e →
    let q := edgeQ e B.T B.Tbar A P.t₁
    u.width B e ≤ K*Real.log P.N^2*(q (3/4)-q (1/4))
  high : ∀ e : LocalEdge P, matched B u p e → P.N^p.lamStar < Pins.weight B A e

theorem align (B : ExtendedBackground) (u : Calibration) (p : LocalTestParams) (ha : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ {P : GroupSystem n} {d M : ℝ},
      Lane P B u p A d M → Alignment P B u p A K := by
  obtain ⟨K,M₀,N₀,kp,_,raw⟩ := isolated_window B.hT B.hTbar ha u.hr u.hc u.hC u.hq
  let qf := u.Cq*(1+Real.log u.Cq)^2
  let c := min ((4*u.C^2*u.Cq^2)⁻¹) (((8*u.C^3)*qf)⁻¹)
  have qpos := zero_lt_one.trans_le u.hq
  have qfp : 0 < qf := by unfold qf; positivity [Real.log_nonneg u.hq]
  have cp : 0 < c := lt_min (by positivity [u.hC]) (by positivity [u.hC])
  refine ⟨K,kp,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop N₀),
    tendsto_natCast_atTop_atTop.eventually (eventually_log_lt_power p.chi_pos
      (show 0 < A/c by positivity))] with n hi lg P d M L
  have t := L.table
  have n1 : 1 < P.N := by linarith [t.large]
  have np := P.hN
  have lp := log_pos_of_three_le t.large
  rw [← t.size] at hi lg
  refine ⟨kp,?_,?_⟩
  · intro e cent q
    obtain ⟨F,f⟩ := (t.peak e).mpr cent.1
    obtain ⟨_,a,b,c,_,r,_⟩ := u.peak_fits f
    simp only [Calibration.width,f,Option.elim_some]
    exact (raw e F hi t.maxTime a b c r cent.2).2
  intro e h
  have l := p.hlam_lt
  have l' := p.hlamStar_lt
  norm_num at l l'
  by_cases small : e.initialScale ≤ P.N^(-(1/3:ℝ)+p.nu)
  · exact lt_of_lt_of_le (Real.rpow_lt_rpow_of_exponent_lt n1
      (by linarith [p.hnu_lt] : p.lamStar < 1/3-5*p.nu)) (L.tests.fusion e small).2.1
  obtain ⟨F,hf,ang⟩ := Lane.has_peak e h
  obtain ⟨hQ,_,fC,fq,_⟩ := u.peak_fits hf
  let cw := (A*Real.log P.N)⁻¹*c
  have hl : P.N^(-p.chi) ≤ cw := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ cp] at lg
    unfold cw
    rw [Real.rpow_neg np.le,← div_eq_inv_mul,inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have mass : cw * (P.N * F.Q ^ 2 * pulseTheta P.N F.p F.Q ^ 2) ≤ Pins.weight B A e := by
    have eq : P.N * F.Q ^ 2 * pulseTheta P.N F.p F.Q ^ 2 = F.Wscale := by
      unfold pulseTheta PulseProfile.Wscale pulseAmp
      field_simp [F.hQ.ne',F.p_pos.ne']
    have fq' : F.qFactor = qf := by unfold qf PulseProfile.qFactor; rw [fq]
    have w := F.totalWeight_lower B.hT ha t.large t.maxTime
    rw [fC,fq,fq',← mul_assoc] at w
    unfold Pins.weight lawOf
    rw [eq,show (e.omega B.T B.Tbar A).real univ = P.totalWeight e.left e.right B.T A from
      P.pulseWeightMeasure_real_univ _ _ F.h0 F.hsim F.hsep B.hT B.hTbar ha t.large t.maxTime]
    exact w
  have lower := local_angle_weight np F.hQ.le ang hl ((Real.rpow_nonneg np.le _).trans ang) mass
  have sq := pow_le_pow_left₀ (Real.rpow_nonneg np.le _) ((le_of_not_ge small).trans_eq hQ.symm) 2
  refine lt_of_lt_of_le ?_ ((mul_le_mul_of_nonneg_left sq (Real.rpow_nonneg np.le _)).trans lower)
  rw [← Real.rpow_mul_natCast np.le,← Real.rpow_add np]
  apply Real.rpow_lt_rpow_of_exponent_lt n1
  unfold LocalTestParams.chi
  push_cast
  linarith only [p.hnu_pos,l']

end
end CoulombR3.Section3.PinMoment
