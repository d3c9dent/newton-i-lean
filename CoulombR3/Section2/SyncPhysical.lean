import CoulombR3.Section2.SyncQuant
import CoulombR3.Section2.PulseJoined
import CoulombR3.Section2.LocalTheorem
open Filter SimpleGraph Set MeasureTheory
open scoped Classical Topology
namespace CoulombR3.Section2.Sync
open CoulombR3.Section1
variable {k : ℕ} {P : GroupSystem k}
noncomputable section

def edgeQ (e : LocalEdge P) (T a A s : ℝ) :=
  quant (e.omega T a A) (-P.pulseInitialWindow e.left e.right a) P.t₁ s

def Window (q : ℝ → ℝ) (h τ K M : ℝ) :=
  Icc (q (1/10)) (q (9/10)) ⊆ Icc (τ-M*h) (τ+M*h) ∧ h ≤ K*(q (3/4)-q (1/4))

lemma decay {N W p Q : ℝ} (hn : 1 < N) (hp : 0 < p) (hq : 0 < Q)
    (hl : W*Real.log N ≤ N^(1/10:ℝ))
    (hw : N^(-1/10:ℝ) ≤ W*Real.log N*pulseAmp N p Q) :
    p*Q ≤ N^(-(2/5):ℝ) := by
  have np : 0 < N := by linarith
  unfold pulseAmp at hw
  rw [one_div,← div_eq_mul_inv] at hw
  rw [le_div_iff₀ (by positivity)] at hw
  have h := hw.trans hl
  have b : (p*Q)^2 ≤ N^(1/10:ℝ)/(N^(-1/10:ℝ)*N) := by
    rw [le_div_iff₀ (by positivity)]
    convert h using 1; ring
  have eq : N^(1/10:ℝ)/(N^(-1/10:ℝ)*N) = (N^(-(2/5):ℝ))^2 := by
    rw [← Real.rpow_mul_natCast np.le,show N^(-1/10:ℝ)*N = N^((-1/10:ℝ)+1) by rw [Real.rpow_add np,Real.rpow_one],
      ← Real.rpow_sub np]
    norm_num
  rw [eq] at b
  nlinarith [Real.rpow_pos_of_pos np (-(2/5):ℝ)]

set_option maxHeartbeats 1600000 in
theorem isolated_window {T Tbar A₀ R c C Cq : ℝ}
    (hT : 0 < T) (ht : 0 < Tbar) (ha : 0 < A₀) (hr : 1 ≤ R)
    (hc : 0 < c) (hC : 0 < C) (hCq : 1 ≤ Cq) :
    ∃ K₀ M N₀ : ℝ, 0 < K₀ ∧ 1 ≤ M ∧ ∀ {k : ℕ} {P : GroupSystem k}
      (e : LocalEdge P) (F : PulseProfile P e.left e.right),
      N₀ ≤ P.N → P.t₁ ≤ T → F.c = c → F.C = C → F.Cq = Cq → F.p ≤ R →
      P.N^(-1/10:ℝ) ≤ (e.omega T Tbar A₀).real univ →
      Window (edgeQ e T Tbar A₀ P.t₁) F.h F.tau (K₀*Real.log P.N^2) M := by
  have hA₀ := ha
  have hR := zero_lt_one.trans_le hr
  let qf := Cq * (1 + Real.log Cq) ^ 2
  let K := min ((4 * C ^ 2 * Cq ^ 2)⁻¹) (((8 * C ^ 3) * qf)⁻¹)
  let Ct := (Cq / c) ^ 2 * (1 + C * Cq) ^ 2 / K + qf * (c ^ 3)⁻¹ * ((8 * C ^ 3) * qf)
  let Ca := (2 / T) * (2 / c ^ 2) / K
  let W := ((Cq / c) ^ 2 + (2 / T) * (2 / c ^ 2) * R +
    qf * (c ^ 3)⁻¹ * (2 + Real.log Cq) ^ 2) / A₀
  have hCq' := zero_lt_one.trans_le hCq
  have hqf : 0 < qf := by dsimp [qf]; positivity [Real.log_nonneg hCq]
  have hK : 0 < K := lt_min (by positivity) (by positivity)
  have hCt : 0 ≤ Ct := by dsimp [Ct]; positivity
  have hCa : 0 ≤ Ca := by dsimp [Ca]; positivity
  have hW : 0 < W := by dsimp [W]; positivity

  let init := (Cq/c)^2 / min (Tbar/(R*Cq)) (c/Cq)
  let pos := (2/T)*(R*Cq)/c^2 + qf*(c^3)⁻¹*(2+Real.log Cq)^2
  let L := (init+pos)/K
  have hL : 0 < L := by unfold L init pos; positivity
  let M := 1+40*Ct
  have hM : 1 ≤ M := by unfold M; linarith
  have hm : 0 < M := by linarith
  have mt : Ct*(M^2)⁻¹ ≤ 1/40 := by
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    nlinarith [show M = 1+40*Ct from rfl]
  obtain ⟨N₀,budget⟩ := eventually_atTop.mp ((eventually_ge_atTop (3:ℝ)).and
    ((eventually_log_lt_power (show (0:ℝ)<1/10 by norm_num) hW).and
      (eventually_log_mul_rpow_small (show (0:ℝ)<2/5 by norm_num) hCa
        (show (0:ℝ)<1/40 by norm_num))))
  refine ⟨2*L,M,N₀,by positivity,hM,?_⟩
  intro k P e F hn hs fc fC fq r heavy
  obtain ⟨n3,logb,tailb⟩ := budget P.N hn
  have law := omega_law e F.h0 hT ht ha n3
  have eq : (e.omega T Tbar A₀).real univ = P.totalWeight e.left e.right T A₀ :=
    P.pulseWeightMeasure_real_univ _ _ F.h0 F.hsim F.hsep hT ht ha n3 hs
  have qeq : F.qFactor = qf := by unfold PulseProfile.qFactor; rw [fq]
  have pq : F.p * F.Q ≤ P.N^(-(2/5):ℝ) := by
    apply decay (by linarith) F.p_pos F.hQ logb.le
    rw [eq] at heavy
    refine heavy.trans ?_
    have up := F.totalWeight_upper hT ha n3 hs r
    rw [fc,fq,qeq] at up
    convert up using 1
    unfold W PulseProfile.Wscale
    ring
  have logp := log_pos_of_three_le n3
  constructor
  · apply law.central
    have b := F.weightMeasure_tail hT ht ha n3 hs hM
    rw [fc,fC,fq,qeq,← eq] at b
    refine b.trans_lt ?_
    have v := (mul_le_mul_of_nonneg_left pq (mul_nonneg hCa logp.le)).trans tailb
    change (Ct*(M^2)⁻¹+Ca*Real.log P.N*(F.p*F.Q)) * _ < _
    nlinarith [mul_lt_mul_of_pos_right (show Ct*(M^2)⁻¹+Ca*Real.log P.N*(F.p*F.Q)<1/10 by linarith) law.pos]
  · have d := F.weightMeasure_density_upper hT ht ha n3 hs (F.width_of_raw hr r)
    rw [← eq,fc,fC,fq,qeq] at d
    rw [mul_assoc (2:ℝ) L]
    exact law.width (show 0 < L*Real.log P.N^2 by positivity) F.h_pos d


lemma dstar_le (e : LocalEdge P) {T a A : ℝ} (h0 : P.t₀ = 0)
    (ht : 0 < T) (ha : 0 < a) (hA : 0 < A) (hn : 3 ≤ P.N) (hs : P.t₁ ≤ T) :
    (e.dStar a).real univ ≤ A * Real.log P.N * (e.omega T a A).real univ := by
  have hp := P.hN
  have lp := log_pos_of_three_le hn
  have z : 0 ≤ P.t₁ := h0 ▸ P.ht
  have sep (t : ℝ) (h : t ∈ Icc 0 P.t₁) : 0 < P.r e.left e.right t :=
    P.hsep _ _ e.property.2.1 e.property.2.2 t (by simpa only [h0] using h)
  have r := sep 0 (left_mem_Icc.mpr z)
  have q := P.qScale_pos_of_r_pos r
  have q1 : P.qScale e.left e.right 0 ≤ 1 := min_le_left .. 
  rw [LocalEdge.dStar,LocalEdge.omega,P.pulseDStarMeasure_real_univ _ _ h0 sep ha,
    P.pulseWeightMeasure_real_univ e.left e.right h0 e.property.2 sep ht ha hA hn hs,
    P.pulseWeight_total_formula e.left e.right h0 e.property.2 sep ht hn hs,
    ← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  apply add_le_add _ (P.D_int_le_W_int_Icc _ _ h0 e.property.2 sep le_rfl z le_rfl)
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (inv_nonneg.mpr (blockLen_pos ht hn).le)
    (P.I_int_nonneg _ _ _))
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))

theorem recent_window (p : LocalTestParams) {T a A : ℝ}
    (ht : 0 < T) (ha : 0 < a) (hA : 0 < A) :
    ∃ N₀ : ℝ, ∀ {k : ℕ} {P : GroupSystem k} (e : LocalEdge P),
      N₀ ≤ P.N → P.t₀ = 0 → P.t₁ ≤ T →
      P.N ^ (-p.a/2) < (e.dStar a).real univ →
      e.outsideMass T a A ≤ P.N^(-(1/1000:ℝ)) →
      ∃ z ∈ Icc (-a) T, let r := P.N^(-(3/100:ℝ))
                         let q := edgeQ e T a A P.t₁
                         (e.omega T a A).real {t | r < |t-z|} ≤ P.N^(-(1/1000:ℝ)) ∧
                         Icc (q (1/10)) (q (9/10)) ⊆ Icc (z-r) (z+r) := by
  have ex : 0 < 1/1000-p.a/2 := by rw [p.a_eq]; have hh := p.hlam_lt; norm_num at hh; linarith
  obtain ⟨N₀,h⟩ := eventually_atTop.mp ((eventually_ge_atTop (3:ℝ)).and
    (eventually_log_lt_power ex (show 0 < 10*A by positivity)))
  refine ⟨N₀,?_⟩
  intro k P e hn h0 hs hd ho
  obtain ⟨n3,b⟩ := h P.N hn
  have law := omega_law e h0 ht ha hA n3
  have l := log_pos_of_three_le n3
  have hp := P.hN
  letI := law.finite
  letI := law.null
  have u := hd.trans_le (dstar_le e h0 ht ha hA n3 hs)
  have v := mul_lt_mul_of_pos_right b (Real.rpow_pos_of_pos hp (-(1/1000:ℝ)))
  rw [← Real.rpow_add hp,show (1/1000-p.a/2)+ -(1/1000:ℝ) = -p.a/2 by ring] at v
  have frac : P.N^(-(1/1000:ℝ)) < (e.omega T a A).real univ / 10 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ A*Real.log P.N by positivity)
    linarith
  obtain ⟨z,hz,eq⟩ := PrefixMass.attained (e.omega T a A)
    (show 0 ≤ P.N^(-(3/100:ℝ)) by positivity) (show -a ≤ T by linarith) P.t₁
  have endr := PrefixMass.Rend e T a A (h0 ▸ P.ht)
  unfold PrefixMass.Rt at endr
  rw [endr] at eq
  have endm := PrefixMass.Wend e T a A (h0 ▸ P.ht) (PrefixMass.tailSet (P.N^(-(3/100:ℝ))) z)
  unfold PrefixMass.Wt at endm
  rw [endm] at eq
  exact ⟨z,hz,eq.ge.trans ho,law.central (eq.ge.trans_lt (ho.trans_lt frac))⟩

end
end CoulombR3.Section2.Sync


