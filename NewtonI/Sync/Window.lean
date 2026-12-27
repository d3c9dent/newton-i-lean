import NewtonI.Sync.Quantile

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u p d U : ℝ} {i j : Fin A.n}
variable {k : ℕ} {C D K r ρ a b ζ : ℝ}

open Local
abbrev quant (e : Edge A.n) := (R.G.extra e).quantile

lemma sync_large : 200 ≤ R.K := by
  simpa only [pow_zero,mul_one] using Edges.common_le R.unit_C
    (show 0 ≤ (13:ℕ) by decide) (show (200:ℝ) ≤ 288 by norm_num)

lemma sync_small : R.L.chi ≤ 1/10 ∧ R.L.chi + R.L.nu -(1/1000:ℝ) ≤ -R.L.a/2 := by
  have h := R.L.hlam_lt
  norm_num at h
  rw [R.L.a_eq]
  unfold LocalTestParams.chi
  constructor <;> linarith [R.L.hnu_lt]

lemma isolated_decay (s : R.Stopped) (hi : R.G.isolated R.L e)
    (hw : R.N^(-1/10:ℝ) ≤ R.G.w e) : R.G.p e * R.G.Q e ≤ R.N^(-(2/5):ℝ) := by
  have hl : 0 < Real.log R.N := Real.log_pos R.G.N_one
  apply Sync.decay (W:=R.K/Real.log R.N) R.G.N_one (R.G.pp e) (R.G.QQ e)
  · rw [div_mul_cancel₀ _ hl.ne']
    exact R.ready.common.trans (Real.rpow_le_rpow_of_exponent_le R.one R.sync_small.1)
  · rw [div_mul_cancel₀ _ hl.ne',pulseAmp,one_div]
    exact hw.trans ((R.sizes s).profiles _ hi).cap

lemma quantile_tail (s : R.Stopped) (hi : R.G.isolated R.L e) (hw : R.N^(-1/10:ℝ) ≤ R.G.w e) :
    R.G.outer e (R.K*R.G.h e) < R.G.w e / 10 := by
  have hp := R.isolated_decay s hi hw
  have hk := R.sync_large
  have hk' : 0 < R.K := by linarith
  have hl : R.G.p e * R.G.Q e ≤ (R.K^2)⁻¹ := by
    have h₁ : R.K ≤ R.N^(1/10:ℝ) := R.ready.common.trans (Real.rpow_le_rpow_of_exponent_le R.one R.sync_small.1)
    apply hp.trans
    rw [Real.rpow_neg R.nn.le]
    apply inv_anti₀ (pow_pos hk' 2)
    apply (pow_le_pow_left₀ hk'.le h₁ 2).trans
    rw [← Real.rpow_mul_natCast R.nn.le]
    exact Real.rpow_le_rpow_of_exponent_le R.one (by norm_num)
  have h₂ : R.K*((R.K^2)⁻¹+R.G.p e*R.G.Q e) < 1/10 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add le_rfl hl) hk'.le) (by
      field_simp; linarith)
  apply (((R.sizes s).profiles _ hi).tail _ (R.sizes s).one).trans_lt
  exact (mul_lt_mul_of_pos_right h₂ (R.G.ww _)).trans_eq (by ring)

theorem central_span (s : R.Stopped) (hi : R.G.isolated R.L e) (hw : R.N^(-1/10:ℝ) ≤ R.G.w e) :
    Sync.Window (R.quant e) (R.G.h e) (R.G.τ e) R.K R.K := by
  refine ⟨(R.G.extra e).law.central (R.quantile_tail s hi hw),?_⟩
  have h := (R.G.extra e).quantile_width (R.uniform s hi)
  exact h.trans (mul_le_mul_of_nonneg_right
    (Edges.common_le R.unit_C (by decide) (by norm_num))
    (sub_nonneg.mpr ((R.G.extra e).quantile_mono (by norm_num))))

theorem recent_span (hr : R.G.recent R.L e) (hd : R.N^(-R.L.a/2) < R.G.star e) :
    ∃ z ∈ Icc (-(R.G.path e).a) (R.G.path e).T,
      (R.G.μ e).real {t | R.G.Δ < |t-z|} ≤ R.N^(-(1/1000:ℝ)) ∧
      Icc (R.quant e (1/10)) (R.quant e (9/10)) ⊆ Icc (z-R.G.Δ) (z+R.G.Δ) := by
  obtain ⟨z,hz,he⟩ := R.G.tail_attained e
  refine ⟨z,hz,he.ge.trans hr.2,(R.G.extra e).law.central ?_⟩
  have hl : 0 < Real.log R.N := Real.log_pos R.G.N_one
  have h₁ : R.G.star e ≤ Real.log R.N * R.G.w e := (R.G.extra e).star_le
  have h₂ : 10 ≤ R.N^R.L.chi := (show 10 ≤ R.K by linarith [R.sync_large]).trans R.ready.common
  have h₃ := mul_le_mul (mul_le_mul h₂ R.ready.sizes.2.1 hl.le (Real.rpow_pos_of_pos R.nn _).le)
    hr.2 (show 0 ≤ R.G.R e by rw [he]; exact measureReal_nonneg)
    (mul_nonneg (Real.rpow_pos_of_pos R.nn _).le (Real.rpow_pos_of_pos R.nn _).le)
  change 10*Real.log R.N*R.G.R e ≤ R.N^R.L.chi*R.N^R.L.nu*R.N^(-(1/1000:ℝ)) at h₃
  rw [← Real.rpow_add R.nn,← Real.rpow_add R.nn] at h₃
  have h₄ : 10 * Real.log R.N * R.G.R e < Real.log R.N * R.G.w e :=
    (h₃.trans (Real.rpow_le_rpow_of_exponent_le R.one R.sync_small.2)).trans_lt (hd.trans_le h₁)
  change (R.G.μ e).real _ < R.G.w e / 10
  rw [← he]
  apply lt_of_mul_lt_mul_left _ hl.le
  linarith

end
end NewtonI.Physical.Trial
