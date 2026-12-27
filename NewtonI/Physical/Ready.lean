import NewtonI.Physical.Settings

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles
open scoped Classical
set_option maxRecDepth 3200

open CoulombR3.Section2 Prefix Passage Local
namespace Settings
variable (q : Settings) {n p p₁ : ℕ} {T H M L : ℝ} {a : Arc.Parameters}

lemma grows (K : ℝ) : ∀ᶠ n : ℕ in atTop, K ≤ q.b n :=
  ((tendsto_rpow_atTop q.hk).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop K)

lemma log_growth (hK : 0 < L) : ∀ᶠ n : ℕ in atTop, L * Real.log n ≤ q.b n :=
  (tendsto_natCast_atTop_atTop.eventually (eventually_log_lt_power q.hk hK)).mono
    fun _ h => h.le

lemma blocks (ht : 0 < T) : ∀ᶠ n : ℕ in atTop, (blockLen T n)⁻¹ ≤ q.b n := by
  filter_upwards [q.log_growth (show 0 < 2/T by positivity),eventually_ge_atTop 3] with n h h₃
  have hn : 3 ≤ (n:ℝ) := by exact_mod_cast h₃
  rw [blockLen,inv_div]
  apply le_trans _ h
  rw [div_mul_eq_mul_div,blockCount]
  apply div_le_div_of_nonneg_right _ ht.le
  linarith [Nat.ceil_lt_add_one (log_pos_of_three_le hn).le,one_lt_log_of_three_le hn]

lemma dominates (hb : 1 ≤ q.b n) {j : ℕ} (hj : j ≤ 40) :
    q.b n^j ≤ q.C p n :=
  pow_le_pow_right₀ hb (by unfold power; omega)

/-- All numerical requirements, uniformly before any sample or prefix
is chosen. In particular the power in the common estimates is fixed. -/
theorem ready (T H M L : ℝ) (a : Arc.Parameters) (ht : 0 < T)
    (hs : q.Fits p p₁) : ∀ᶠ n : ℕ in atTop, q.Ready T H M L a p p₁ n := by
  have hvi := eventually_viable (H:=H) (M:=2*M) ht q.hk
    (show 200*q.κ < q.test.rho/3 by linarith [q.hk,hs.impulse])
    (show 200*q.κ < 7/30 by linarith [hs.impulse,Costs.rho_lt q.test])
  filter_upwards [eventually_ge_atTop 3,q.tree_eventual,
    costs_eventual q.test T q.K q.cost q.γ_le hs.impulse,hvi,
    tendsto_natCast_atTop_atTop.eventually (Edges.sizes_eventual q.test),
    tendsto_natCast_atTop_atTop.eventually (Edges.size_exponent hs.exponent),
    q.grows 120,q.grows (2/T),q.grows (2*((6+2*H)*(2*M))),q.grows (binaryC L),
    q.blocks ht,q.log_growth (show (0:ℝ) < 1 by norm_num),q.grows a.A₀⁻¹,q.grows a.a⁻¹]
      with n h₃ htree hcost hvi hn hc h120 hT hpa hbi hbl hlog hz ha
  have hn₃ : 3 ≤ (n:ℝ) := by exact_mod_cast h₃
  have hone : 1 ≤ (n:ℝ) := by linarith
  have hb : 1 ≤ q.b n := by linarith
  have hbp := zero_lt_one.trans_le hb
  have hC : q.b n ≤ q.C p n := by simpa using q.dominates (p:=p) hb (show 1 ≤ 40 by decide)
  rw [one_mul] at hlog
  refine ⟨hn₃,htree,hcost,hvi,hn,by rw [q.C_eq]; exact hc,
    Real.rpow_le_rpow_of_exponent_le hone (q.kappa_nu hs),q.tube_bound hs hone,h120.trans hC,
    (div_le_iff₀ ht).mp (hT.trans hC),?_,?_,hbl.trans hC,hlog.trans hC,?_,ha.trans hC⟩
  · apply (mul_le_mul_of_nonneg_right hpa hbp.le).trans
    rw [← sq]; exact q.dominates hb (by decide)
  · apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hbi (pow_pos hbp 10).le) (pow_pos hbp 20).le).trans
    rw [← pow_succ',← pow_add]
    exact q.dominates hb (by decide)
  · exact (inv_anti₀ a.cost (le_mul_of_one_le_right a.cost.le
      (one_lt_log_of_three_le hn₃).le)).trans (hz.trans hC)

end Settings

end
end NewtonI.Physical
