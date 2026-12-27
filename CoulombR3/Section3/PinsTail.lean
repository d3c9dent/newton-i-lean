import CoulombR3.Section3.PinsWidth
open SimpleGraph MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.Pins
open Section1 Section2
noncomputable section
set_option maxHeartbeats 2300000

open Section2.Repeat Section2.Sync
variable {n : ℕ} {P : GroupSystem n}



/-- The absolute multiplier is chosen before the normalization A₀ and the path budget. -/
theorem centre_tails {T Tbar R c C Cq : ℝ}
    (hT : 0 < T) (ht : 0 < Tbar) (hr : 1 ≤ R)
    (hc : 0 < c) (hC : 0 < C) (hCq : 1 ≤ Cq) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {A₀ d : ℝ}, 0 < A₀ → 0 < d → d < 1/10 →
    ∃ N₀ : ℝ, ∀ {k : ℕ} {P : GroupSystem k}
      (e : LocalEdge P) (F : PulseProfile P e.left e.right),
      N₀ ≤ P.N → P.t₁ ≤ T → F.c = c → F.C = C → F.Cq = Cq → F.p ≤ R →
      let μ := e.omega T Tbar A₀
      P.N^(-1/10:ℝ) ≤ μ.real univ →
      μ.real {t | P.N^d * F.h < |t - F.tau|} ≤ P.N^(-d) * μ.real univ / 4 ∧
      μ.real {t | M * F.h < |t - F.tau|} ≤ μ.real univ / 100 ∧
      (P.N^(7/10:ℝ) < μ.real univ → F.p * F.Q ≤ P.N^(-(4/5):ℝ)) := by
  have hR := zero_lt_one.trans_le hr
  let qf := Cq * (1 + Real.log Cq) ^ 2
  let K := min ((4 * C ^ 2 * Cq ^ 2)⁻¹) (((8 * C ^ 3) * qf)⁻¹)
  let Ct := (Cq / c) ^ 2 * (1 + C * Cq) ^ 2 / K + qf * (c ^ 3)⁻¹ * ((8 * C ^ 3) * qf)
  let Ca := (2 / T) * (2 / c ^ 2) / K
  have hCq' := zero_lt_one.trans_le hCq
  have hqf : 0 < qf := by dsimp [qf]; positivity [Real.log_nonneg hCq]
  have hK : 0 < K := lt_min (by positivity) (by positivity)
  have hCt : 0 ≤ Ct := by dsimp [Ct]; positivity
  have hCa : 0 ≤ Ca := by dsimp [Ca]; positivity
  let M := 1+200*Ct
  have hM : 1 ≤ M := by unfold M; linarith
  have hm : 0 < M := by linarith
  have mt : Ct*(M^2)⁻¹ ≤ 1/200 := by
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    nlinarith [show M = 1+200*Ct from rfl]
  refine ⟨M,hM,?_⟩
  intro A₀ d ha hd hd'
  let W := ((Cq / c) ^ 2 + (2 / T) * (2 / c ^ 2) * R +
    qf * (c ^ 3)⁻¹ * (2 + Real.log Cq) ^ 2) / A₀
  have hW : 0 < W := by dsimp [W]; positivity
  obtain ⟨N₀,budget⟩ := eventually_atTop.mp ((eventually_ge_atTop (3:ℝ)).and
    ((eventually_log_lt_power (show (0:ℝ)<1/10 by norm_num) hW).and
    (((tendsto_rpow_atTop hd).eventually (eventually_ge_atTop (200+8*Ct))).and
      (eventually_log_mul_rpow_small (show (0:ℝ)<2/5-d by linarith) hCa
        (show (0:ℝ)<1/200 by norm_num)))))
  refine ⟨N₀,?_⟩
  intro k P e F hn hs fc fC fq r μ heavy
  obtain ⟨n3,logb,big,tailb⟩ := budget P.N hn
  have law := omega_law e F.h0 hT ht ha n3
  have eq : (e.omega T Tbar A₀).real univ = P.totalWeight e.left e.right T A₀ :=
    P.pulseWeightMeasure_real_univ _ _ F.h0 F.hsim F.hsep hT ht ha n3 hs
  have qeq : F.qFactor = qf := by unfold PulseProfile.qFactor; rw [fq]
  have amp : μ.real univ ≤ W*Real.log P.N*pulseAmp P.N F.p F.Q := by
    unfold μ; rw [eq]
    have up := F.totalWeight_upper hT ha n3 hs r
    rw [fc,fq,qeq] at up
    convert up using 1
    unfold W PulseProfile.Wscale
    ring
  have pq := decay (by linarith : 1 < P.N) F.p_pos F.hQ logb.le (heavy.trans amp)
  have logp := log_pos_of_three_le n3
  have np := P.hN
  have nd := Real.rpow_pos_of_pos np d
  have tail : Ca*Real.log P.N*(F.p*F.Q) ≤ 1/200 * P.N^(-d) := by
    refine (mul_le_mul_of_nonneg_left pq (mul_nonneg hCa logp.le)).trans ?_
    have v := mul_le_mul_of_nonneg_right tailb (Real.rpow_pos_of_pos np (-d)).le
    rw [mul_assoc (Ca*Real.log P.N),← Real.rpow_add np,
      show -(2/5-d)+ -d = -(2/5:ℝ) by ring] at v
    exact v
  have sm : P.N^(-d) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have mass : 0 ≤ μ.real univ := measureReal_nonneg
  refine ⟨?_,?_,fun h => intense_decay (by linarith) F.p_pos F.hQ logb.le (h.le.trans amp)⟩
  · have b := F.weightMeasure_tail hT ht ha n3 hs (show 1 ≤ P.N^d by linarith)
    rw [fc,fC,fq,qeq,← eq] at b
    have tb : Ct*((P.N^d)^2)⁻¹ ≤ 1/8 * P.N^(-d) := by
      rw [Real.rpow_neg np.le]
      field_simp
      linarith
    refine b.trans ?_
    rw [show P.N^(-d)*μ.real univ/4 = P.N^(-d)/4*μ.real univ by ring]
    apply mul_le_mul_of_nonneg_right _ mass
    change Ct*((P.N^d)^2)⁻¹+Ca*Real.log P.N*(F.p*F.Q) ≤ _
    linarith [Real.rpow_pos_of_pos np (-d)]
  · have b := F.weightMeasure_tail hT ht ha n3 hs hM
    rw [fc,fC,fq,qeq,← eq] at b
    refine b.trans ?_
    rw [show μ.real univ / 100 = 1/100*μ.real univ by ring]
    apply mul_le_mul_of_nonneg_right _ mass
    change Ct*(M^2)⁻¹+Ca*Real.log P.N*(F.p*F.Q) ≤ _
    linarith


end
end CoulombR3.Section3.Pins
