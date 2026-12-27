import NewtonI.VP.Prefix
/-! The first-exit argument in l:window. We only need the integrand
bounds on the open right prefix, including when equality is first attained
at the terminal time. -/
open MeasureTheory Filter Set Function
open scoped Topology
open CoulombR3.Section1
namespace NewtonI.VP
noncomputable section
set_option maxHeartbeats 1100000
open Picard

lemma primitive_lt {T t A B : ℝ} {f : ℝ → ℝ}
    (ht : t ∈ Icc 0 T) (hi : IntegrableOn f (Icc 0 t))
    (ha : 0 ≤ A) (hab : A*T < B)
    (hb : ∀ s ∈ Ico 0 t, f s ≤ A) : (∫ s in (0:ℝ)..t, f s) < B := by
  rw [intervalIntegral.integral_of_le ht.1, setIntegral_congr_set Ico_ae_eq_Ioc.symm]
  refine lt_of_le_of_lt (setIntegral_mono_on (hi.mono_set Ico_subset_Icc_self)
    (integrableOn_const (C:=A) measure_Ico_lt_top.ne) measurableSet_Ico hb) ?_
  rw [setIntegral_const,Real.volume_real_Ico_of_le ht.1,smul_eq_mul,sub_zero,mul_comm]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht.2 ha) hab

namespace ClassicalDensity
variable {T : ℝ} (P : ClassicalDensity T) (I : Initial)

theorem bootstrap (h0 : P.f 0 = I.p) (hT : T ≤ I.T₀) :
    ∀ t ∈ Icc 0 T, P.imp t < 1 ∧ P.jac t < I.H * I.T₀ := by
  intro t ht
  have h := ht.1.trans ht.2
  let bad := (Icc 0 T ∩ P.imp ⁻¹' Ici 1) ∪ (Icc 0 T ∩ P.jac ⁻¹' Ici (I.H*I.T₀))
  have hc : IsCompact bad := isCompact_Icc.of_isClosed_subset
    (((P.imp_cont h).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).union
      ((P.jac_cont h).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici))
    (union_subset inter_subset_left inter_subset_left)
  by_contra hn
  have hb : t ∈ bad := by
    by_cases h' : P.imp t < 1
    · exact Or.inr ⟨ht,le_of_not_gt (fun e => hn ⟨h',e⟩)⟩
    exact Or.inl ⟨ht,le_of_not_gt h'⟩
  obtain ⟨u,hu,hl⟩ := hc.exists_isLeast ⟨t,hb⟩
  have hu' : u ∈ Icc 0 T := hu.elim And.left And.left
  have hgood (s) (hs : s ∈ Ico 0 u) :
      P.E₀ s ≤ I.M ∧ P.D₀ s ≤ 2 + 4*Real.pi*I.A*(2*I.D) := by
    have hs' : s ∈ Icc 0 T := ⟨hs.1,hs.2.le.trans hu'.2⟩
    exact P.improve I h0 hs' hT
      (le_of_not_gt (fun e => hs.2.not_ge (hl (show s ∈ bad from Or.inl ⟨hs',e.le⟩))))
      (le_of_not_gt (fun e => hs.2.not_ge (hl (show s ∈ bad from Or.inr ⟨hs',e.le⟩))))
  rcases hu with he | hj
  · exact (primitive_lt hu' (P.E_int hu') I.M_pos.le
      (((mul_le_mul_of_nonneg_left hT I.M_pos.le).trans I.velocity_time).trans_lt
        (by norm_num : (1:ℝ)/2 < 1)) (fun s hs => (hgood s hs).1)).not_ge he.2
  · have := I.A_pos
    have := I.D_nn
    have hp : 0 ≤ 2 + 4*Real.pi*I.A*(2*I.D) := by positivity
    exact (primitive_lt hu' (P.D_int hu') hp ((mul_le_mul_of_nonneg_left hT hp).trans_lt
      (mul_lt_mul_of_pos_right I.H_strict I.T_pos)) (fun s hs => (hgood s hs).2)).not_ge hj.2

theorem uniform_bounds (h0 : P.f 0 = I.p) (hT : T ≤ I.T₀) (t) (ht : t ∈ Icc 0 T) :
    P.E₀ t ≤ I.M ∧ P.D₀ t ≤ I.H ∧
    (∀ z, P.f t z ≠ 0 → ‖z.2‖ ≤ I.V₀+1) ∧
    (∀ z w, ‖P.f t z-P.f t w‖ ≤ 2*I.D * ‖z-w‖) := by
  obtain ⟨a,b⟩ := P.bootstrap I h0 hT t ht
  obtain ⟨c,d⟩ := P.improve I h0 ht hT a.le b.le
  exact ⟨c,d.trans I.H_strict.le,P.speed_on_prefix I h0 ht a.le,
    P.lip_on_prefix I h0 ht hT b.le⟩

theorem endpoint_support {R : ℝ} (hr : 0 ≤ R) (hs : ∀ z, I.p z ≠ 0 → ‖z‖ ≤ R)
    (h0 : P.f 0 = I.p) (ht : 0 ≤ T) (hT : T ≤ I.T₀) (z) (hz : P.f T z ≠ 0) :
    ‖z‖ ≤ R+(I.V₀+1) := by
  have h : T ∈ Icc 0 T := ⟨ht,le_rfl⟩
  have ho : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,ht⟩
  let U := P.mild.toBox.flow h
  let y := U.atPhase z
  have hc : ContinuousOn y (Icc 0 T) := U.continuousOn z
  have hi := ((P.mild.toBox.vi y hc).mono_set (uIcc_subset_Icc h ho)).intervalIntegrable
  have eq := congrArg (ContinuousLinearMap.fst ℝ R3 R3) (U.equation z 0 ho)
  rw [map_add, ← ContinuousLinearMap.intervalIntegral_comp_comm _ hi] at eq
  have eq' : (y 0).1 - z.1 = ∫ r in T..0, (y r).2 := sub_eq_iff_eq_add'.mpr eq
  have hy (r) (hr : r ∈ Icc 0 T) : P.f r (y r) ≠ 0 :=
    (P.mild.along h z r hr).trans_ne hz
  have hstart := hs (y 0) (by rw [← h0]; exact hy 0 ho)
  have hv (r) (hr : r ∈ Icc 0 T) := (P.uniform_bounds I h0 hT r hr).2.2.1 (y r) (hy r hr)
  have hd : ‖z.1 - (y 0).1‖ ≤ I.V₀+1 := by
    rw [norm_sub_rev,eq',intervalIntegral.integral_symm,norm_neg]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=I.V₀+1) ?_).trans ?_
    · intro r hr
      exact hv r (uIcc_subset_Icc ho h (uIoc_subset_uIcc hr))
    rw [sub_zero,abs_of_nonneg ht]
    have := I.V_nn
    exact mul_le_of_le_one_right (by positivity) (hT.trans I.T_one)
  rw [Prod.norm_def]
  exact max_le ((norm_le_norm_add_norm_sub' z.1 (y 0).1).trans
    (add_le_add ((norm_fst_le _).trans hstart) hd))
    (((P.uniform_bounds I h0 hT T h).2.2.1 z hz).trans (le_add_of_nonneg_left hr))

theorem weighted (h0 : P.f 0 = I.p) (ht : 0 ≤ T) (hT : T ≤ I.T₀) :
    (∫ r in Icc 0 T, r*P.D₀ r) ≤ 1/128 ∧
    (∫ r in Icc 0 T, (r+T)*P.D₀ r) ≤ 1/16 := by
  have he : T ∈ Icc 0 T := ⟨ht,le_rfl⟩
  have hH := I.H_pos
  have hk : I.H*T^2 ≤ 1/64 := by
    refine le_trans ?_ I.quadratic_time
    gcongr
  constructor
  · have hi : IntegrableOn (fun r => r*P.D₀ r) (Icc 0 T) :=
      (P.D_int he).continuousOn_mul continuousOn_id isCompact_Icc
    have hi' : IntegrableOn (fun r => r*I.H) (Icc 0 T) :=
      (continuousOn_id.mul continuousOn_const).integrableOn_Icc
    refine (setIntegral_mono_on hi hi' measurableSet_Icc
      (fun r hr => mul_le_mul_of_nonneg_left (P.uniform_bounds I h0 hT _ hr).2.1 hr.1)).trans ?_
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_mul_const,integral_id]
    linarith
  · have hj := (P.bootstrap I h0 hT T he).2
    refine (P.field_budget he).trans ?_
    have := I.T_pos
    calc
      _ ≤ 2*T*(I.H*I.T₀) := mul_le_mul_of_nonneg_left hj.le (by positivity)
      _ ≤ 2*I.T₀*(I.H*I.T₀) := by gcongr
      _ ≤ 1/16 := by linarith [I.quadratic_time]

end ClassicalDensity
end
end NewtonI.VP
